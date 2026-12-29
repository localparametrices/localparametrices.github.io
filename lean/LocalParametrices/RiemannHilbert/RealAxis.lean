module

public import LocalParametrices.RiemannHilbert.Angle

/-!
# Problems on the real axis, and problems with bounded local behaviour

* `ModelRHP.Admissible.of_bounded`: admissibility for `2 × 2` problems on rays from the origin whose
  solutions are bounded there and whose left factor is `1`.
* `realRays`: the real axis as the union of two rays from the origin, both oriented outward.
* `hasJump_realRays`: the jump relation from continuous extensions of the two half-planes.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-- A `2 × 2` matrix with continuous entries is continuous. -/
theorem continuous_fin_two {a b c d : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) : Continuous fun z ↦ !![a z, b z; c z, d z] := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  exacts [ha, hb, hc, hd]

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- A matrix-valued function is differentiable if its entries are. -/
theorem hasDerivAt_matrix {n : Type*} [Fintype n] [DecidableEq n] {F : ℂ → Matrix n n ℂ}
    {F' : Matrix n n ℂ} {z : ℂ} (h : ∀ i j, HasDerivAt (fun z ↦ F z i j) (F' i j) z) :
    HasDerivAt F F' z := by
  have e : F = fun z ↦ ∑ i, ∑ j, F z i j • Matrix.single i j (1 : ℂ) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (F z)]
    simp
  have e' : F' = ∑ i, ∑ j, F' i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single F']
    simp
  rw [e, e']
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _

/-- `2 × 2` problems with rays from the origin, solutions bounded at the origin, and left factor
`1`, are admissible as soon as the determinants are right. -/
theorem ModelRHP.Admissible.of_bounded {ι : Type*} [Finite ι] [Nonempty ι]
    {R : ModelRHP (Fin 2) ι} (hbase : ∀ k, (R.ray k).base = 0)
    (disjoint : Pairwise fun j k ↦ Disjoint (R.ray j).carrier (R.ray k).carrier)
    (hloc : ∀ Ψ, R.localBehavior Ψ → Ψ =O[𝓝[R.contourᶜ] 0] fun _ ↦ (1 : ℝ))
    (hleft : ∀ z, R.leftFactor z = 1)
    (det_jump : ∀ k, ∀ z ∈ (R.ray k).carrier, (R.jump k z).det = 1)
    (det_right : ∀ᶠ z in R.atInfinity, (R.rightFactor z).det = 1)
    (tendsto_expansion : Tendsto R.expansion R.atInfinity (𝓝 1))
    (decay_pos : 0 < R.decay) : R.Admissible where
  disjoint := disjoint
  det_jump := det_jump
  det_factor := by filter_upwards [det_right] with z hz; rw [hleft, hz, Matrix.det_one, one_mul]
  tendsto_expansion := tendsto_expansion
  decay_pos := decay_pos
  isLittleO_leftFactor := by
    simp only [hleft]
    have h := isLittleO_norm_rpow decay_pos (l := R.atInfinity) inf_le_left
    simp only [Real.rpow_zero] at h
    exact (isBigO_const_const _ one_ne_zero _).trans_isLittleO h
  weak_det := by
    rintro Ψ hΨ _ ⟨k, rfl⟩
    have hd := R.isPiecewiseLinear disjoint
    have : (𝓝[R.contourᶜ] (0 : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hd.dense_compl 0)
    simp only [hbase]
    refine HasWeakSingularity.of_isBigO_one (hd.subset ⟨k, hbase k⟩) ?_
    have h := isBigO_entry (g := fun _ ↦ 1) (hloc Ψ hΨ)
    simp only [Matrix.det_fin_two]
    have h3 := ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
    simp only [mul_one] at h3
    exact h3
  weak_mul_adjugate := by
    rintro Ψ Ψ' hΨ hΨ' _ ⟨k, rfl⟩
    have hd := R.isPiecewiseLinear disjoint
    have : (𝓝[R.contourᶜ] (0 : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hd.dense_compl 0)
    simp only [hbase]
    refine HasWeakSingularity.of_isBigO_one (hd.subset ⟨k, hbase k⟩) ?_
    have h' := isBigO_entry (g := fun _ ↦ 1) (hloc Ψ' hΨ')
    have h2 : (fun z ↦ (Ψ' z).adjugate) =O[𝓝[R.contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
      refine isBigO_matrix fun i j ↦ ?_
      simp only [Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j
      exacts [h' 1 1, (h' 0 1).neg_left, (h' 1 0).neg_left, h' 0 0]
    have h3 := IsBigO.mul (hloc Ψ hΨ) h2
    simp only [mul_one] at h3
    exact h3

/-! ### Uniqueness when only the limit at infinity is prescribed -/

/-- `Ψ` satisfies the conditions of the problem `R`, with the normalization at infinity replaced by
the weaker `Ψ R⁻¹ → 1`. This is meant for problems whose left factor is `1`. -/
structure ModelRHP.IsLimitSolution {n ι : Type*} [Fintype n] [DecidableEq n] (R : ModelRHP n ι)
    (Ψ : ℂ → Matrix n n ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ Ψ R.contourᶜ
  hasJump : R.HasJump Ψ
  localBehavior : R.localBehavior Ψ
  tendsto : Tendsto (fun z ↦ Ψ z * (R.rightFactor z)⁻¹) R.atInfinity (𝓝 1)

namespace ModelRHP

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Finite ι] {R : ModelRHP n ι}
  {Ψ Ψ' : ℂ → Matrix n n ℂ}

omit [Finite ι] in
theorem IsSolution.isLimitSolution (h : R.IsSolution Ψ) (hR : R.Admissible)
    (hleft : ∀ z, R.leftFactor z = 1) : R.IsLimitSolution Ψ where
  differentiableOn := h.differentiableOn
  hasJump := h.hasJump
  localBehavior := h.localBehavior
  tendsto := by simpa [hleft] using h.tendsto_one hR

/-- Every limit solution has determinant one. -/
theorem Admissible.det_eq_one_of_limit (hR : R.Admissible) (hleft : ∀ z, R.leftFactor z = 1)
    (h : R.IsLimitSolution Ψ) : ∀ z ∈ R.contourᶜ, (Ψ z).det = 1 := by
  refine eq_const_of_noJump (R.isPiecewiseLinear hR.disjoint) (Φ := fun z ↦ (Ψ z).det)
    (differentiable_det.comp_differentiableOn h.differentiableOn) (fun z hz ↦ ?_)
    (hR.weak_det Ψ h.localBehavior) ?_
  · obtain ⟨k, hk⟩ := R.exists_mem_carrier hz
    obtain ⟨A, hA, hA'⟩ := h.hasJump k z hk hz.2
    refine ⟨A.det, R.tendsto_of_left_right hk
      ((differentiable_det.continuous.tendsto _).comp hA) ?_⟩
    have := (differentiable_det.continuous.tendsto _).comp hA'
    simp only [Matrix.det_mul, hR.det_jump k z hk, mul_one] at this
    exact this
  · have h1 := (differentiable_det.continuous.tendsto _).comp h.tendsto
    simp only [Matrix.det_one] at h1
    refine h1.congr' ?_
    filter_upwards [hR.det_factor] with z hz
    rw [hleft, Matrix.det_one, one_mul] at hz
    simp [hz]

/-- There is at most one limit solution. -/
theorem Admissible.unique_of_limit (hR : R.Admissible) (hleft : ∀ z, R.leftFactor z = 1)
    (h : R.IsLimitSolution Ψ) (h' : R.IsLimitSolution Ψ') : ∀ z ∈ R.contourᶜ, Ψ z = Ψ' z := by
  have hd' := hR.det_eq_one_of_limit hleft h'
  have key : ∀ z ∈ R.contourᶜ, Ψ z * (Ψ' z).adjugate = 1 := by
    refine eq_const_of_noJump (R.isPiecewiseLinear hR.disjoint)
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
          Matrix.mul_adjugate, hR.det_jump k z hk, one_smul, Matrix.one_mul]
      rwa [e] at this
    · have h1 := h.tendsto.mul ((differentiable_adjugate.continuous.tendsto _).comp h'.tendsto)
      rw [Matrix.adjugate_one, Matrix.mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [hR.det_factor] with z hz
      rw [hleft, Matrix.det_one, one_mul] at hz
      have hM : IsUnit (R.rightFactor z).det := by rw [hz]; exact isUnit_one
      have e : ((R.rightFactor z)⁻¹).adjugate = R.rightFactor z := by
        have h2 := Matrix.adjugate_mul (R.rightFactor z)⁻¹
        rw [Matrix.det_nonsing_inv, hz, Ring.inverse_one, one_smul] at h2
        calc _ = ((R.rightFactor z)⁻¹).adjugate * ((R.rightFactor z)⁻¹ * R.rightFactor z) := by
              rw [Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]
          _ = _ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
      simp only [Function.comp, Matrix.adjugate_mul_distrib, e]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (R.rightFactor z), Matrix.nonsing_inv_mul _ hM,
        Matrix.one_mul]
  intro z hz
  calc Ψ z = Ψ z * ((Ψ' z).adjugate * Ψ' z) := by
        rw [Matrix.adjugate_mul, hd' z hz, one_smul, Matrix.mul_one]
    _ = Ψ' z := by rw [← Matrix.mul_assoc, key z hz, Matrix.one_mul]

end ModelRHP

/-! ### The real axis -/

/-- The positive and the negative half-axis, both oriented away from the origin. -/
noncomputable def realRays : Fin 2 → Ray := ![Ray.ofAngle 0, Ray.ofAngle π]

theorem realRays_base (k : Fin 2) : (realRays k).base = 0 := by
  fin_cases k <;> simp [realRays]

theorem realRays_disjoint :
    Pairwise fun j k ↦ Disjoint (realRays j).carrier (realRays k).carrier := by
  have hπ := Real.pi_pos
  have h := Ray.disjoint_ofAngle (θ := 0) (φ := π) ⟨by linarith, hπ.le⟩ ⟨by linarith, le_rfl⟩ hπ.ne
  intro j k hjk
  fin_cases j <;> fin_cases k <;> simp only [realRays] <;> first
    | exact absurd rfl hjk
    | exact h
    | exact h.symm

theorem mem_left_zero {w : ℂ} : w ∈ (Ray.ofAngle 0).left ↔ 0 < w.im := by
  simp [Ray.left, Ray.dir_ofAngle]

theorem mem_right_zero {w : ℂ} : w ∈ (Ray.ofAngle 0).right ↔ w.im < 0 := by
  simp [Ray.right, Ray.dir_ofAngle]

theorem im_eq_zero_of_mem_realRays {k : Fin 2} {z : ℂ} (hz : z ∈ (realRays k).carrier) :
    z.im = 0 := by
  have hπ := Real.pi_pos
  fin_cases k
  · exact (arg_eq_zero_iff.1 ((Ray.mem_carrier_ofAngle ⟨by linarith, hπ.le⟩).1 hz).2).2
  · exact (Ray.re_neg_of_mem_pi hz).2

theorem iUnion_realRays : ⋃ k, (realRays k).closedCarrier = {z | z.im = 0} := by
  have hπ := Real.pi_pos
  ext z
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩
    rw [Ray.closedCarrier_eq] at hk
    rcases hk with rfl | hk
    · rw [realRays_base]; rfl
    · exact im_eq_zero_of_mem_realRays hk
  · intro hz
    rcases le_or_gt 0 z.re with h | h
    · exact ⟨0, (Ray.mem_closedCarrier_ofAngle ⟨by linarith, hπ.le⟩).2
        (Or.inr (arg_eq_zero_iff.2 ⟨h, hz⟩))⟩
    · exact ⟨1, (Ray.mem_closedCarrier_ofAngle ⟨by linarith, le_rfl⟩).2
        (Or.inr (arg_eq_pi_iff.2 ⟨h, hz⟩))⟩

set_option linter.unusedDecidableInType false in
/-- The jump relation on the real axis, from continuous extensions `U` and `L` of a function on the
upper and on the lower half-plane. On the negative half-axis the `+` side is the lower one. -/
theorem hasJump_realRays {n : Type*} [Fintype n] [DecidableEq n] {D : JumpData n (Fin 2)}
    (hray : D.ray = realRays) {Ψ U L : ℂ → Matrix n n ℂ} (hU : Continuous U) (hL : Continuous L)
    (hΨU : ∀ z, 0 < z.im → Ψ z = U z) (hΨL : ∀ z, z.im < 0 → Ψ z = L z)
    (h0 : ∀ x : ℝ, 0 < x → U x = L x * D.jump 0 x) (h1 : ∀ x : ℝ, x < 0 → L x = U x * D.jump 1 x) :
    D.HasJump Ψ := by
  have hπ := Real.pi_pos
  intro k z hz _
  rw [hray] at hz ⊢
  have him := im_eq_zero_of_mem_realRays hz
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  fin_cases k
  · obtain ⟨hne, harg⟩ := (Ray.mem_carrier_ofAngle ⟨by linarith, hπ.le⟩).1 hz
    have hre : 0 < z.re := (arg_eq_zero_iff.1 harg).1.lt_of_ne fun h ↦
      hne (Complex.ext h.symm him)
    refine exists_boundaryValues (M := L) (M' := U) ?_ ?_
      ((hL.tendsto z).mono_left nhdsWithin_le_nhds) ((hU.tendsto z).mono_left nhdsWithin_le_nhds) ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw using hΨL w (mem_right_zero.1 hw)
    · filter_upwards [self_mem_nhdsWithin] with w hw using hΨU w (mem_left_zero.1 hw)
    · rw [e]; exact h0 _ hre
  · have hre := (Ray.re_neg_of_mem_pi hz).1
    refine exists_boundaryValues (M := U) (M' := L) ?_ ?_
      ((hU.tendsto z).mono_left nhdsWithin_le_nhds) ((hL.tendsto z).mono_left nhdsWithin_le_nhds) ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw using hΨU w (Ray.mem_right_pi.1 hw)
    · filter_upwards [self_mem_nhdsWithin] with w hw using hΨL w (Ray.mem_left_pi.1 hw)
    · rw [e]; exact h1 _ hre

end RiemannHilbert
