module

public import LocalParametrices.RiemannHilbert.Gluing
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Model Riemann-Hilbert problems on finitely many rays

Conventions.

* A contour is a finite family of open rays `base + r * dir`, `0 < r`, oriented outward.
* The `+` side of a ray is its *left* side, `0 < ((z - base) * conj dir).im`.
* The jump relation is `Ψ₊ = Ψ₋ * J`, with one-sided limits taken through all points of the
  corresponding side, not only along the normal.
* The normalization at infinity is `(leftFactor z)⁻¹ * Ψ z * (rightFactor z)⁻¹ =
  expansion z + O(‖z‖ ^ (-decay))`, uniformly off the contour.

## Main results

* `ModelRHP.Admissible.det_eq_one`: every solution has determinant one.
* `ModelRHP.Admissible.unique`: there is at most one solution.
* `ModelRHP.Regular`: the same two results when the rays may overlap.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator ComplexConjugate

namespace RiemannHilbert

/-- An open ray `{base + r * dir | 0 < r}`, oriented outward from its base point. -/
structure Ray where
  /-- The starting point of the ray. -/
  base : ℂ
  /-- The unit direction of the ray. -/
  dir : ℂ
  norm_dir : ‖dir‖ = 1

namespace Ray

/-- The points of the open ray. -/
def carrier (γ : Ray) : Set ℂ := {z | ∃ r : ℝ, 0 < r ∧ z = γ.base + r * γ.dir}

/-- The left, or `+`, side of the ray. -/
def left (γ : Ray) : Set ℂ := {z | 0 < ((z - γ.base) * conj γ.dir).im}

/-- The right, or `-`, side of the ray. -/
def right (γ : Ray) : Set ℂ := {z | ((z - γ.base) * conj γ.dir).im < 0}

theorem dir_ne_zero (γ : Ray) : γ.dir ≠ 0 := by
  intro h; simpa [h] using γ.norm_dir

theorem dir_mul_conj (γ : Ray) : γ.dir * conj γ.dir = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, γ.norm_dir]; simp

/-- Membership in a ray in terms of the rotated coordinate. -/
theorem mem_carrier_iff (γ : Ray) {z : ℂ} : z ∈ γ.carrier ↔
    0 < ((z - γ.base) * conj γ.dir).re ∧ ((z - γ.base) * conj γ.dir).im = 0 := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    have : (γ.base + r * γ.dir - γ.base) * conj γ.dir = r := by
      linear_combination (r : ℂ) * γ.dir_mul_conj
    rw [this]; simpa using hr
  · rintro ⟨h1, h2⟩
    refine ⟨_, h1, ?_⟩
    have h3 : (((z - γ.base) * conj γ.dir).re : ℂ) = (z - γ.base) * conj γ.dir :=
      Complex.ext (by simp) (by simp [h2])
    rw [h3]
    linear_combination (-(z - γ.base)) * γ.dir_mul_conj

/-- The closed ray. -/
def closedCarrier (γ : Ray) : Set ℂ :=
  {z | 0 ≤ ((z - γ.base) * conj γ.dir).re ∧ ((z - γ.base) * conj γ.dir).im = 0}

theorem isClosed_closedCarrier (γ : Ray) : IsClosed γ.closedCarrier :=
  (isClosed_le (f := fun _ ↦ (0 : ℝ)) (g := fun z ↦ ((z - γ.base) * conj γ.dir).re)
    (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (f := fun z ↦ ((z - γ.base) * conj γ.dir).im) (g := fun _ ↦ (0 : ℝ))
    (by fun_prop) (by fun_prop))

theorem closedCarrier_eq (γ : Ray) : γ.closedCarrier = insert γ.base γ.carrier := by
  ext z
  rw [mem_insert_iff, mem_carrier_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1.eq_or_lt with h | h
    · left
      have : (z - γ.base) * conj γ.dir = 0 := Complex.ext h.symm h2
      have hd : conj γ.dir ≠ 0 := by simpa using γ.dir_ne_zero
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd)
    · exact Or.inr ⟨h, h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · simp [closedCarrier]
    · exact ⟨h1.le, h2⟩

theorem base_mem_closure (γ : Ray) : γ.base ∈ closure γ.carrier := by
  have h : Tendsto (fun r : ℝ ↦ γ.base + r * γ.dir) (𝓝[>] 0) (𝓝 γ.base) := by
    have : Continuous fun r : ℝ ↦ γ.base + r * γ.dir := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto h (by
    filter_upwards [self_mem_nhdsWithin] with r hr using ⟨r, hr, rfl⟩)

theorem closure_carrier (γ : Ray) : closure γ.carrier = γ.closedCarrier := by
  refine (closure_minimal ?_ γ.isClosed_closedCarrier).antisymm ?_
  · rw [closedCarrier_eq]; exact subset_insert _ _
  · rw [closedCarrier_eq]; exact insert_subset γ.base_mem_closure subset_closure

theorem base_notMem_carrier (γ : Ray) : γ.base ∉ γ.carrier := by
  rw [mem_carrier_iff]; simp

/-- Near a point of the open ray, being off the ray means being on one of its two sides. -/
theorem eventually_left_or_right (γ : Ray) {z : ℂ} (hz : z ∈ γ.carrier) :
    ∀ᶠ w in 𝓝 z, w ∉ γ.carrier → w ∈ γ.left ∪ γ.right := by
  have h : ∀ᶠ w in 𝓝 z, 0 < ((w - γ.base) * conj γ.dir).re :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (γ.mem_carrier_iff.1 hz).1
  filter_upwards [h] with w hw hwn
  have : ((w - γ.base) * conj γ.dir).im ≠ 0 := fun h0 ↦ hwn (γ.mem_carrier_iff.2 ⟨hw, h0⟩)
  exact (lt_or_gt_of_ne this).symm

end Ray

/-- `f` tends to `a` as its argument tends to `z` inside `S`. With `S = γ.left` or `S = γ.right`
this is the one-sided boundary value at a point of the ray `γ`. -/
def HasBoundaryValue {E : Type*} [TopologicalSpace E] (f : ℂ → E) (S : Set ℂ) (z : ℂ) (a : E) :
    Prop := Tendsto f (𝓝[S] z) (𝓝 a)

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- A family of rays together with a jump matrix on each of them. -/
structure JumpData (n ι : Type*) where
  /-- The rays. -/
  ray : ι → Ray
  /-- The jump matrix on each ray. -/
  jump : ι → ℂ → Matrix n n ℂ

namespace JumpData

/-- The contour: the union of the closed rays. -/
def contour (D : JumpData n ι) : Set ℂ := ⋃ k, (D.ray k).closedCarrier

/-- The base points of the rays. -/
def basePoints (D : JumpData n ι) : Set ℂ := range fun k ↦ (D.ray k).base

/-- The jump relation `Ψ₊ = Ψ₋ * J` on every ray, `+` being the left side. If a ray passes through
the base point of another one, this point is excluded. -/
def HasJump (D : JumpData n ι) (Ψ : ℂ → Matrix n n ℂ) : Prop :=
  ∀ k, ∀ z ∈ (D.ray k).carrier, z ∉ D.basePoints → ∃ A : Matrix n n ℂ,
    HasBoundaryValue Ψ (D.ray k).right z A ∧ HasBoundaryValue Ψ (D.ray k).left z (A * D.jump k z)

omit [Fintype n] [DecidableEq n] in
/-- If the rays start at the origin, no ray passes through a base point. -/
theorem notMem_basePoints (D : JumpData n ι) (h0 : ∀ k, (D.ray k).base = 0) {k : ι} {z : ℂ}
    (hz : z ∈ (D.ray k).carrier) : z ∉ D.basePoints := by
  rintro ⟨j, rfl⟩
  change (D.ray j).base ∈ _ at hz
  rw [show (D.ray j).base = (D.ray k).base by rw [h0, h0]] at hz
  exact (D.ray k).base_notMem_carrier hz

omit [Fintype n] [DecidableEq n] in
theorem exists_mem_carrier (D : JumpData n ι) {z : ℂ} (hz : z ∈ D.contour \ D.basePoints) :
    ∃ k, z ∈ (D.ray k).carrier := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz.1
  rw [Ray.closedCarrier_eq] at hk
  exact ⟨k, hk.resolve_left fun h ↦ hz.2 ⟨k, h.symm⟩⟩

omit [Fintype n] [DecidableEq n] in
/-- Near a point of one open ray, there are no other rays. -/
theorem eventually_mem_carrier [Finite ι] (D : JumpData n ι)
    (hD : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier) {z : ℂ} {k : ι}
    (hz : z ∈ (D.ray k).carrier) (hzb : z ∉ D.basePoints) :
    ∀ᶠ w in 𝓝 z, w ∈ D.contour → w ∈ (D.ray k).carrier := by
  have h1 : ∀ j, ∀ᶠ w in 𝓝 z, w ∈ (D.ray j).closedCarrier → w ∈ (D.ray k).carrier := by
    intro j
    by_cases hj : j = k
    · subst hj
      filter_upwards [isOpen_ne.mem_nhds fun h ↦ hzb ⟨j, h.symm⟩] with w hw hwj
      rw [Ray.closedCarrier_eq] at hwj
      exact hwj.resolve_left hw
    · have : z ∉ (D.ray j).closedCarrier := by
        rw [Ray.closedCarrier_eq, mem_insert_iff, not_or]
        exact ⟨fun h ↦ hzb ⟨j, h.symm⟩, fun h ↦ disjoint_left.1 (hD hj) h hz⟩
      filter_upwards [(D.ray j).isClosed_closedCarrier.isOpen_compl.mem_nhds this] with w hw hw'
      exact absurd hw' hw
  filter_upwards [eventually_all.2 h1] with w hw hwc
  obtain ⟨j, hj⟩ := mem_iUnion.1 hwc
  exact hw j hj

omit [Fintype n] [DecidableEq n] in
theorem isPiecewiseLinear [Finite ι] (D : JumpData n ι)
    (hD : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier) :
    IsPiecewiseLinear D.contour D.basePoints where
  isClosed := isClosed_iUnion_of_finite fun k ↦ (D.ray k).isClosed_closedCarrier
  finite := finite_range _
  subset := by
    rintro _ ⟨k, rfl⟩
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [Ray.closedCarrier_eq]; exact Or.inl rfl
  line := by
    intro z hz
    obtain ⟨k, hk⟩ := D.exists_mem_carrier hz
    refine ⟨(D.ray k).dir, (D.ray k).dir_ne_zero, ?_⟩
    filter_upwards [D.eventually_mem_carrier hD hk hz.2] with w hw hwc
    have h1 := ((D.ray k).mem_carrier_iff.1 (hw hwc)).2
    have h2 := ((D.ray k).mem_carrier_iff.1 hk).2
    have : (w - z) * conj (D.ray k).dir = (w - (D.ray k).base) * conj (D.ray k).dir -
      (z - (D.ray k).base) * conj (D.ray k).dir := by ring
    rw [this, Complex.sub_im, h1, h2, sub_zero]

omit [Fintype n] [DecidableEq n] in
/-- Equal one-sided limits give a limit off the contour. -/
theorem tendsto_of_left_right (D : JumpData n ι) {z : ℂ} {k : ι}
    (hz : z ∈ (D.ray k).carrier)
    {E : Type*} [TopologicalSpace E] {f : ℂ → E} {a : E}
    (hr : HasBoundaryValue f (D.ray k).right z a) (hl : HasBoundaryValue f (D.ray k).left z a) :
    Tendsto f (𝓝[D.contourᶜ] z) (𝓝 a) := by
  have h : 𝓝[D.contourᶜ] z ≤ 𝓝[(D.ray k).left ∪ (D.ray k).right] z := by
    refine nhdsWithin_le_iff.2 ?_
    filter_upwards [nhdsWithin_le_nhds ((D.ray k).eventually_left_or_right hz),
      self_mem_nhdsWithin] with w hw hwc
    refine hw fun hwk ↦ hwc (mem_iUnion.2 ⟨k, ?_⟩)
    rw [Ray.closedCarrier_eq]; exact mem_insert_of_mem _ hwk
  refine Tendsto.mono_left ?_ h
  rw [nhdsWithin_union]
  exact hl.sup hr

end JumpData

/-- A model Riemann-Hilbert problem: rays and jumps, a condition at the base points, and a
normalization at infinity. -/
structure ModelRHP (n ι : Type*) [Fintype n] [DecidableEq n] extends JumpData n ι where
  /-- The condition imposed near the base points of the rays. -/
  localBehavior : (ℂ → Matrix n n ℂ) → Prop
  /-- The left factor `L` in `Ψ = L * (E + O(‖z‖ ^ (-decay))) * R`. -/
  leftFactor : ℂ → Matrix n n ℂ
  /-- The right factor `R` in `Ψ = L * (E + O(‖z‖ ^ (-decay))) * R`. -/
  rightFactor : ℂ → Matrix n n ℂ
  /-- The prescribed part `E` of the expansion, often just `1`. -/
  expansion : ℂ → Matrix n n ℂ
  /-- The exponent of the error term. -/
  decay : ℝ

namespace ModelRHP

/-- Neighbourhoods of infinity off the contour. -/
noncomputable def atInfinity (R : ModelRHP n ι) : Filter ℂ := cobounded ℂ ⊓ 𝓟 R.contourᶜ

/-- `Ψ` solves the model problem `R`. -/
structure IsSolution (R : ModelRHP n ι) (Ψ : ℂ → Matrix n n ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ Ψ R.contourᶜ
  hasJump : R.HasJump Ψ
  localBehavior : R.localBehavior Ψ
  isBigO : (fun z ↦ (R.leftFactor z)⁻¹ * Ψ z * (R.rightFactor z)⁻¹ - R.expansion z)
    =O[R.atInfinity] fun z ↦ ‖z‖ ^ (-R.decay)

/-- The conditions on the data of a model problem which make its solution unique, with determinant
one, for rays which may overlap. This covers problems on a segment: the segment is the part of a
ray which is not covered by a second one. See `Admissible` for disjoint rays. -/
structure Regular (R : ModelRHP n ι) : Prop where
  isPiecewiseLinear : IsPiecewiseLinear R.contour R.basePoints
  det_jump : ∀ k, ∀ z ∈ (R.ray k).carrier, z ∉ R.basePoints → (R.jump k z).det = 1
  det_factor : ∀ᶠ z in R.atInfinity, (R.leftFactor z).det * (R.rightFactor z).det = 1
  tendsto_expansion : Tendsto R.expansion R.atInfinity (𝓝 1)
  decay_pos : 0 < R.decay
  isLittleO_leftFactor : (fun z ↦ ‖R.leftFactor z‖ * ‖(R.leftFactor z)⁻¹‖)
    =o[R.atInfinity] fun z ↦ ‖z‖ ^ R.decay
  weak_det : ∀ Ψ, R.localBehavior Ψ →
    ∀ s ∈ R.basePoints, HasWeakSingularity (fun z ↦ (Ψ z).det) R.contour s
  weak_mul_adjugate : ∀ Ψ Ψ', R.localBehavior Ψ → R.localBehavior Ψ' →
    ∀ s ∈ R.basePoints, HasWeakSingularity (fun z ↦ Ψ z * (Ψ' z).adjugate) R.contour s

/-- The conditions on the data of a model problem which make its solution unique, with determinant
one. -/
structure Admissible (R : ModelRHP n ι) : Prop where
  disjoint : Pairwise fun j k ↦ Disjoint (R.ray j).carrier (R.ray k).carrier
  det_jump : ∀ k, ∀ z ∈ (R.ray k).carrier, (R.jump k z).det = 1
  det_factor : ∀ᶠ z in R.atInfinity, (R.leftFactor z).det * (R.rightFactor z).det = 1
  tendsto_expansion : Tendsto R.expansion R.atInfinity (𝓝 1)
  decay_pos : 0 < R.decay
  isLittleO_leftFactor : (fun z ↦ ‖R.leftFactor z‖ * ‖(R.leftFactor z)⁻¹‖)
    =o[R.atInfinity] fun z ↦ ‖z‖ ^ R.decay
  weak_det : ∀ Ψ, R.localBehavior Ψ →
    ∀ s ∈ R.basePoints, HasWeakSingularity (fun z ↦ (Ψ z).det) R.contour s
  weak_mul_adjugate : ∀ Ψ Ψ', R.localBehavior Ψ → R.localBehavior Ψ' →
    ∀ s ∈ R.basePoints, HasWeakSingularity (fun z ↦ Ψ z * (Ψ' z).adjugate) R.contour s

variable {R : ModelRHP n ι} {Ψ Ψ' : ℂ → Matrix n n ℂ}

theorem Admissible.regular [Finite ι] (hR : R.Admissible) : R.Regular where
  isPiecewiseLinear := R.isPiecewiseLinear hR.disjoint
  det_jump k z hz _ := hR.det_jump k z hz
  det_factor := hR.det_factor
  tendsto_expansion := hR.tendsto_expansion
  decay_pos := hR.decay_pos
  isLittleO_leftFactor := hR.isLittleO_leftFactor
  weak_det := hR.weak_det
  weak_mul_adjugate := hR.weak_mul_adjugate

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- A matrix-valued function is differentiable if its entries are. -/
theorem differentiableWithinAt_matrix {F : ℂ → Matrix n n ℂ} {s : Set ℂ} {z : ℂ}
    (h : ∀ i j, DifferentiableWithinAt ℂ (fun z ↦ F z i j) s z) :
    DifferentiableWithinAt ℂ F s z := by
  have e : F = fun z ↦ ∑ i, ∑ j, F z i j • Matrix.single i j (1 : ℂ) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (F z)]
    simp
  rw [e]
  fun_prop

theorem differentiable_det : Differentiable ℂ fun A : Matrix n n ℂ ↦ A.det := by
  have h : ∀ i j, Differentiable ℂ fun A : Matrix n n ℂ ↦ A i j := fun i j ↦
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiable
  simp only [Matrix.det_apply]
  fun_prop

theorem differentiable_adjugate : Differentiable ℂ fun A : Matrix n n ℂ ↦ A.adjugate := by
  have e : (fun A : Matrix n n ℂ ↦ A.adjugate) =
      fun A ↦ ∑ i, ∑ j, (A.updateRow j (Pi.single i 1)).det • Matrix.single i j (1 : ℂ) := by
    funext A
    conv_lhs => rw [Matrix.matrix_eq_sum_single A.adjugate]
    simp [Matrix.adjugate_apply]
  have h : ∀ i j, Differentiable ℂ fun A : Matrix n n ℂ ↦ A i j := fun i j ↦
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiable
  have h2 : ∀ i j, Differentiable ℂ fun A : Matrix n n ℂ ↦
      (A.updateRow j (Pi.single i 1)).det := by
    intro i j
    have h3 : ∀ a b, Differentiable ℂ fun A : Matrix n n ℂ ↦ A.updateRow j (Pi.single i 1) a b := by
      intro a b
      by_cases hab : a = j
      · subst hab; simp
      · simpa [Matrix.updateRow_ne hab] using h a b
    simp only [Matrix.det_apply]
    fun_prop
  rw [e]
  fun_prop

theorem tendsto_norm_rpow_neg (R : ModelRHP n ι) (h : 0 < R.decay) :
    Tendsto (fun z : ℂ ↦ ‖z‖ ^ (-R.decay)) R.atInfinity (𝓝 0) :=
  ((tendsto_rpow_neg_atTop h).comp tendsto_norm_cobounded_atTop).mono_left inf_le_left

theorem IsSolution.tendsto_one_of_decay (h : R.IsSolution Ψ) (hd : 0 < R.decay)
    (he : Tendsto R.expansion R.atInfinity (𝓝 1)) :
    Tendsto (fun z ↦ (R.leftFactor z)⁻¹ * Ψ z * (R.rightFactor z)⁻¹) R.atInfinity (𝓝 1) := by
  have h1 := (h.isBigO.trans_tendsto (R.tendsto_norm_rpow_neg hd)).add he
  simp only [sub_add_cancel, zero_add] at h1
  exact h1

theorem IsSolution.tendsto_one (h : R.IsSolution Ψ) (hR : R.Admissible) :
    Tendsto (fun z ↦ (R.leftFactor z)⁻¹ * Ψ z * (R.rightFactor z)⁻¹) R.atInfinity (𝓝 1) :=
  h.tendsto_one_of_decay hR.decay_pos hR.tendsto_expansion

/-- Every solution of a regular model problem has determinant one. -/
theorem Regular.det_eq_one (hR : R.Regular) (h : R.IsSolution Ψ) :
    ∀ z ∈ R.contourᶜ, (Ψ z).det = 1 := by
  refine eq_const_of_noJump hR.isPiecewiseLinear (Φ := fun z ↦ (Ψ z).det)
    (differentiable_det.comp_differentiableOn h.differentiableOn) (fun z hz ↦ ?_)
    (hR.weak_det Ψ h.localBehavior) ?_
  · obtain ⟨k, hk⟩ := R.exists_mem_carrier hz
    obtain ⟨A, hA, hA'⟩ := h.hasJump k z hk hz.2
    refine ⟨A.det, R.tendsto_of_left_right hk
      ((differentiable_det.continuous.tendsto _).comp hA) ?_⟩
    have := (differentiable_det.continuous.tendsto _).comp hA'
    simp only [Matrix.det_mul, hR.det_jump k z hk hz.2, mul_one] at this
    exact this
  · have h1 := (differentiable_det.continuous.tendsto _).comp
      (h.tendsto_one_of_decay hR.decay_pos hR.tendsto_expansion)
    simp only [Matrix.det_one] at h1
    refine h1.congr' ?_
    filter_upwards [hR.det_factor] with z hz
    simp only [Function.comp, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hL : (R.leftFactor z).det ≠ 0 := left_ne_zero_of_mul_eq_one hz
    have hR' : (R.rightFactor z).det ≠ 0 := right_ne_zero_of_mul_eq_one hz
    field_simp
    linear_combination -(Ψ z).det * hz

/-- A regular model problem has at most one solution. -/
theorem Regular.unique (hR : R.Regular) (h : R.IsSolution Ψ)
    (h' : R.IsSolution Ψ') : ∀ z ∈ R.contourᶜ, Ψ z = Ψ' z := by
  have hd' := hR.det_eq_one h'
  have key : ∀ z ∈ R.contourᶜ, Ψ z * (Ψ' z).adjugate = 1 := by
    refine eq_const_of_noJump hR.isPiecewiseLinear
      (h.differentiableOn.mul (differentiable_adjugate.comp_differentiableOn h'.differentiableOn))
      (fun z hz ↦ ?_) (hR.weak_mul_adjugate Ψ Ψ' h.localBehavior h'.localBehavior) ?_
    · obtain ⟨k, hk⟩ := R.exists_mem_carrier hz
      obtain ⟨A, hA, hA'⟩ := h.hasJump k z hk hz.2
      obtain ⟨B, hB, hB'⟩ := h'.hasJump k z hk hz.2
      refine ⟨A * B.adjugate, R.tendsto_of_left_right hk
        (hA.mul ((differentiable_adjugate.continuous.tendsto _).comp hB)) ?_⟩
      have := hA'.mul ((differentiable_adjugate.continuous.tendsto _).comp hB')
      have e : A * R.jump k z * (B * R.jump k z).adjugate = A * B.adjugate := by
        rw [Matrix.adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc (R.jump k z),
          Matrix.mul_adjugate, hR.det_jump k z hk hz.2, one_smul, Matrix.one_mul]
      rwa [e] at this
    · set L := R.leftFactor
      set M := R.rightFactor
      set A := fun z ↦ (L z)⁻¹ * Ψ z * (M z)⁻¹ with hA
      set B := fun z ↦ (L z)⁻¹ * Ψ' z * (M z)⁻¹ with hB
      have hAB : (fun z ↦ A z - B z) =O[R.atInfinity] fun z ↦ ‖z‖ ^ (-R.decay) := by
        simpa using h.isBigO.sub h'.isBigO
      have hB1 : (fun z ↦ (B z).adjugate) =O[R.atInfinity] fun _ ↦ (1 : ℝ) :=
        ((differentiable_adjugate.continuous.tendsto _).comp
          (h'.tendsto_one_of_decay hR.decay_pos hR.tendsto_expansion)).isBigO_one ℝ
      have h0 : Tendsto (fun z ↦ L z * (A z - B z) * (B z).adjugate * (L z)⁻¹)
          R.atInfinity (𝓝 0) := by
        have h1 : (fun z ↦ L z * (A z - B z) * (B z).adjugate * (L z)⁻¹) =O[R.atInfinity]
            fun z ↦ (‖L z‖ * ‖(L z)⁻¹‖) * ‖z‖ ^ (-R.decay) := by
          have := (((isBigO_refl L R.atInfinity).norm_right.mul hAB).mul hB1).mul
            (isBigO_refl (fun z ↦ (L z)⁻¹) R.atInfinity).norm_right
          refine this.congr_right fun z ↦ ?_
          ring
        have h2 : (fun z ↦ (‖L z‖ * ‖(L z)⁻¹‖) * ‖z‖ ^ (-R.decay)) =o[R.atInfinity]
            fun _ ↦ (1 : ℝ) := by
          refine (hR.isLittleO_leftFactor.mul_isBigO
            (isBigO_refl (fun z : ℂ ↦ ‖z‖ ^ (-R.decay)) _)).congr' .rfl ?_
          have : ∀ᶠ z : ℂ in R.atInfinity, 0 < ‖z‖ :=
            (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono inf_le_left
          filter_upwards [this] with z hz
          rw [← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero]
        exact (isLittleO_one_iff ℝ).1 (h1.trans_isLittleO h2)
      have h1 := h0.add_const 1
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [hR.det_factor, mem_inf_of_right (mem_principal_self _)] with z hz hzc
      have hL : IsUnit (L z).det := (left_ne_zero_of_mul_eq_one hz).isUnit
      have hM : IsUnit (M z).det := (right_ne_zero_of_mul_eq_one hz).isUnit
      have hBd : (B z).det = 1 := by
        simp only [hB, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hd' z hzc]
        have := hL.ne_zero
        have := hM.ne_zero
        field_simp
        exact hz.symm
      have e1 : Ψ z = L z * A z * M z := by
        simp only [hA, Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul _ hM, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hL, Matrix.one_mul]
      have e2 : Ψ' z = L z * B z * M z := by
        simp only [hB, Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul _ hM, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hL, Matrix.one_mul]
      have e3 : (Ψ' z).adjugate = (M z)⁻¹ * ((B z).adjugate * (L z)⁻¹) := by
        have h3 : (Ψ' z).adjugate = (Ψ' z)⁻¹ := by simp [Matrix.inv_def, hd' z hzc]
        have h4 : (B z).adjugate = (B z)⁻¹ := by simp [Matrix.inv_def, hBd]
        rw [h3, h4, e2, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
      have e4 : B z * (B z).adjugate = 1 := by rw [Matrix.mul_adjugate, hBd, one_smul]
      calc L z * (A z - B z) * (B z).adjugate * (L z)⁻¹ + 1
          = L z * A z * (B z).adjugate * (L z)⁻¹ - L z * (B z * (B z).adjugate) * (L z)⁻¹ + 1 := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = L z * A z * (B z).adjugate * (L z)⁻¹ := by
            rw [e4, Matrix.mul_one, Matrix.mul_nonsing_inv _ hL, sub_add_cancel]
        _ = L z * A z * (M z * (M z)⁻¹) * (B z).adjugate * (L z)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hM, Matrix.mul_one]
        _ = Ψ z * (Ψ' z).adjugate := by
            rw [e3, e1]; simp only [Matrix.mul_assoc]
  intro z hz
  have h1 := key z hz
  calc Ψ z = Ψ z * ((Ψ' z).adjugate * Ψ' z) := by
        rw [Matrix.adjugate_mul, hd' z hz, one_smul, Matrix.mul_one]
    _ = Ψ' z := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- Every solution of an admissible model problem has determinant one. -/
theorem Admissible.det_eq_one [Finite ι] (hR : R.Admissible) (h : R.IsSolution Ψ) :
    ∀ z ∈ R.contourᶜ, (Ψ z).det = 1 :=
  hR.regular.det_eq_one h

/-- An admissible model problem has at most one solution. -/
theorem Admissible.unique [Finite ι] (hR : R.Admissible) (h : R.IsSolution Ψ)
    (h' : R.IsSolution Ψ') : ∀ z ∈ R.contourᶜ, Ψ z = Ψ' z :=
  hR.regular.unique h h'

end ModelRHP

/-! ### Tools for constructing solutions -/

omit [DecidableEq n] in
/-- To verify a jump it suffices to know continuous formulas for `Ψ` on both sides of the ray. -/
theorem exists_boundaryValues {γ : Ray} {Ψ M M' : ℂ → Matrix n n ℂ} {z : ℂ} {J : Matrix n n ℂ}
    (hr : Ψ =ᶠ[𝓝[γ.right] z] M) (hl : Ψ =ᶠ[𝓝[γ.left] z] M')
    (hM : Tendsto M (𝓝[γ.right] z) (𝓝 (M z)))
    (hM' : Tendsto M' (𝓝[γ.left] z) (𝓝 (M' z))) (hJ : M' z = M z * J) :
    ∃ A : Matrix n n ℂ, HasBoundaryValue Ψ γ.right z A ∧ HasBoundaryValue Ψ γ.left z (A * J) :=
  ⟨M z, hM.congr' hr.symm, hJ ▸ hM'.congr' hl.symm⟩

/-- A matrix-valued function is `O(g)` if its entries are. -/
theorem isBigO_matrix {X : Type*} {F : X → Matrix n n ℂ} {l : Filter X} {g : X → ℝ}
    (h : ∀ i j, (fun z ↦ F z i j) =O[l] g) : F =O[l] g := by
  have e : F = fun z ↦ ∑ i, ∑ j, F z i j • Matrix.single i j (1 : ℂ) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (F z)]
    simp
  rw [e]
  refine IsBigO.fun_sum fun i _ ↦ ?_
  refine IsBigO.fun_sum fun j _ ↦ ?_
  have := (h i j).smul (isBigO_const_const (Matrix.single i j (1 : ℂ)) (one_ne_zero (α := ℝ)) l)
  simpa using this

/-- Near infinity, smaller powers of `‖z‖` are negligible. -/
theorem isLittleO_norm_rpow {a b : ℝ} (h : a < b) {l : Filter ℂ} (hl : l ≤ cobounded ℂ) :
    (fun z : ℂ ↦ ‖z‖ ^ a) =o[l] fun z ↦ ‖z‖ ^ b := by
  have h1 : (fun z : ℂ ↦ ‖z‖ ^ (-(b - a))) =o[l] fun _ ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (((tendsto_rpow_neg_atTop (sub_pos.2 h)).comp
      tendsto_norm_cobounded_atTop).mono_left hl)
  refine ((isBigO_refl (fun z : ℂ ↦ ‖z‖ ^ b) l).mul_isLittleO h1).congr' ?_ (by simp)
  filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl] with z hz
  rw [← Real.rpow_add hz]; congr 1; ring

/-- The entries of an `O(g)` matrix-valued function are `O(g)`. -/
theorem isBigO_entry {F : ℂ → Matrix n n ℂ} {l : Filter ℂ} {g : ℂ → ℝ} (h : F =O[l] g) (i j : n) :
    (fun z ↦ F z i j) =O[l] g :=
  ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).isBigO_comp F l).trans h

theorem inv_eq_of_det_one {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.det = 1) :
    A⁻¹ = !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]

end RiemannHilbert
