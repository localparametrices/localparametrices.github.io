module

public import LocalParametrices.RiemannHilbert.LaxPair

/-!
# Families of model problems with a Lax pair

A framework for problems `R s` with the same rays and the same constant jumps, normalized by
`Ψ = (1 + c₁ / z + ⋯) R` at infinity, where the explicit factor `R` satisfies `∂_z R = Q R` and
`∂_s R = Q' R`.

* `IsLaxProblem`: the conditions on the data, which only involve explicit functions.
* `IsSolutionFamily`: solutions which depend holomorphically on `s` and have an expansion at
  infinity which is locally uniform in `s`. Existence of such a family is a hypothesis.
* `defectCoeff`: the coefficients of `z ^ (-d) (G' + G Q - P G)`.
* `IsSolutionFamily.lax_z`, `IsSolutionFamily.lax_s`: if the first `d + 1` of them vanish, then
  `Ψ' = P Ψ`.
* `IsSolutionFamily.coeff_z`, `IsSolutionFamily.coeff_s`: conversely, all the others vanish too.
* `IsSolutionFamily.compatibility`: `∂_s A = ∂_z B + B A - A B`, and
  `IsSolutionFamily.compatibility_pole` for `A = z L + A₀ + z⁻¹ Y`, `B = z L + B₀`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator

namespace RiemannHilbert

variable {n ι : Type*} [Fintype n] [DecidableEq n]

set_option linter.unusedFintypeInType false in
omit [DecidableEq n] in
/-- The entries of a differentiable matrix. -/
theorem hasDerivAt_entry {F : ℂ → Matrix n n ℂ} {F' : Matrix n n ℂ} {s : ℂ}
    (h : HasDerivAt F F' s) (i j : n) : HasDerivAt (fun s ↦ F s i j) (F' i j) s :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt s h

/-! ### Laurent polynomials -/

section Laurent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Filter ℂ}

/-- A polynomial in `1 / z` is its own expansion, to every order. -/
theorem HasExpansion.of_sum (hl : l ≤ cobounded ℂ) (N m : ℕ) {p : ℕ → E} {M : ℂ → E}
    (hp : ∀ k, m ≤ k → p k = 0)
    (h : ∀ᶠ z in l, M z = ∑ k ∈ Finset.range m, (z ^ k)⁻¹ • p k) : HasExpansion l N p M := by
  refine HasExpansion.mono (N := max N m) ?_ (le_max_left _ _) hl
  refine (isBigO_zero _ _).congr' ?_ .rfl
  filter_upwards [h] with z hz
  rw [hz, eq_comm, sub_eq_zero]
  refine Finset.sum_subset (Finset.range_subset_range.2 (le_max_right _ _)) fun k _ hk ↦ ?_
  rw [hp k (not_lt.1 fun h ↦ hk (Finset.mem_range.2 h)), smul_zero]

theorem HasExpansion.shift_iterate {N : ℕ} {c : ℕ → E} {M : ℂ → E} (hl : l ≤ cobounded ℂ)
    (h : HasExpansion l N c M) (d : ℕ) :
    HasExpansion l N (shiftCoeff^[d] c) fun z ↦ (z ^ d)⁻¹ • M z := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    refine (ih.shift.mono (Nat.le_succ N) hl).congr (.of_forall fun z ↦ ?_) fun k _ ↦ ?_
    · change z⁻¹ • ((z ^ d)⁻¹ • M z) = (z ^ (d + 1))⁻¹ • M z
      rw [smul_smul, ← mul_inv, pow_succ']
    · rw [Function.iterate_succ_apply']

end Laurent

/-- The coefficients of `z ^ (-d) (G' + G Q - P G)`, if `z ^ (-d) P` and `z ^ (-d) Q` have the
coefficients `p` and `q`, `G` has the coefficients `c` and `G'` has the coefficients `c'`. -/
noncomputable def defectCoeff (d : ℕ) (p q c c' : ℕ → Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ :=
  shiftCoeff^[d] c' k + mulCoeff c q k - mulCoeff p c k

set_option linter.unusedDecidableInType false in
theorem HasExpansion.defect {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {N d : ℕ}
    {p q c c' : ℕ → Matrix n n ℂ} {P Q G G' : ℂ → Matrix n n ℂ}
    (hP : HasExpansion l N p fun z ↦ (z ^ d)⁻¹ • P z)
    (hQ : HasExpansion l N q fun z ↦ (z ^ d)⁻¹ • Q z)
    (hG : HasExpansion l N c G) (hG' : HasExpansion l N c' G') :
    HasExpansion l N (defectCoeff d p q c c') fun z ↦
      (z ^ d)⁻¹ • (G' z + G z * Q z - P z * G z) := by
  refine (((hG'.shift_iterate hl d).add (hG.mul hQ hl)).sub (hP.mul hG hl)).congr
    (.of_forall fun z ↦ ?_) fun _ _ ↦ rfl
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]

/-- The coefficients of `X + z⁻¹ Y + z⁻² Z`. -/
def coeff₃ {E : Type*} [Zero E] (X Y Z : E) : ℕ → E
  | 0 => X
  | 1 => Y
  | 2 => Z
  | _ => 0

/-- `z X + Y + z⁻¹ Z`, divided by `z`, as an expansion. -/
theorem HasExpansion.of_laurent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Filter ℂ}
    (hl : l ≤ cobounded ℂ) (N : ℕ) {P : ℂ → E} {X Y Z : E}
    (h : ∀ᶠ z in l, P z = z • X + Y + z⁻¹ • Z) :
    HasExpansion l N (coeff₃ X Y Z) fun z ↦ (z ^ 1)⁻¹ • P z := by
  refine .of_sum hl N 3 (fun k hk ↦ ?_) ?_
  · match k with
    | k + 3 => rfl
  · filter_upwards [h, (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl]
      with z hz hz0
    have h0 : z ≠ 0 := norm_pos_iff.1 hz0
    simp only [hz, Finset.sum_range_succ, Finset.sum_range_zero, coeff₃, zero_add, smul_add,
      smul_smul, pow_one, pow_zero, inv_one, inv_mul_cancel₀ h0, ← mul_inv, sq]

omit [DecidableEq n] in
theorem defectCoeff_zero {p q c c' : ℕ → Matrix n n ℂ} :
    defectCoeff 1 p q c c' 0 = c 0 * q 0 - p 0 * c 0 := by
  simp [defectCoeff, mulCoeff, shiftCoeff]

omit [DecidableEq n] in
theorem defectCoeff_one {p q c c' : ℕ → Matrix n n ℂ} :
    defectCoeff 1 p q c c' 1 = c' 0 + (c 0 * q 1 + c 1 * q 0) - (p 0 * c 1 + p 1 * c 0) := by
  simp [defectCoeff, mulCoeff, shiftCoeff, Finset.Nat.antidiagonal_succ]

omit [DecidableEq n] in
theorem defectCoeff_two {p q c c' : ℕ → Matrix n n ℂ} :
    defectCoeff 1 p q c c' 2 = c' 1 + (c 0 * q 2 + (c 1 * q 1 + c 2 * q 0)) -
      (p 0 * c 2 + (p 1 * c 1 + p 2 * c 0)) := by
  simp [defectCoeff, mulCoeff, shiftCoeff, Finset.Nat.antidiagonal_succ]

/-- A finite list of coefficients, continued by zero. -/
def coeffs {E : Type*} [Zero E] (L : List E) (k : ℕ) : E := L.getD k 0

theorem HasExpansion.of_list {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N d : ℕ) (L : List E) {P : ℂ → E}
    (h : ∀ᶠ z in l, z ≠ 0 →
      P z = ∑ k ∈ Finset.range L.length, (z ^ d * (z ^ k)⁻¹) • coeffs L k) :
    HasExpansion l N (coeffs L) fun z ↦ (z ^ d)⁻¹ • P z := by
  refine .of_sum hl N L.length
    (fun k hk ↦ by rw [coeffs, List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]; rfl) ?_
  filter_upwards [h, (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl]
    with z hz hz0
  have h0 : z ≠ 0 := norm_pos_iff.1 hz0
  rw [hz h0, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d h0), one_mul]

omit [DecidableEq n] in
/-- Up to the order `d`, the derivative does not contribute to the defect. -/
theorem defectCoeff_le {d k : ℕ} (hk : k ≤ d)
    (a q c : ℕ → Matrix n n ℂ) :
    defectCoeff d a q c (derivCoeff c) k = mulCoeff c q k - mulCoeff a c k := by
  have h : ∀ d k, k ≤ d → ∀ f : ℕ → Matrix n n ℂ, f 0 = 0 →
      shiftCoeff^[d] f k = 0 := by
    intro d
    induction d with
    | zero => intro k hk f hf; rw [Nat.le_zero.1 hk]; exact hf
    | succ d ih =>
      intro k hk f hf
      rw [Function.iterate_succ_apply']
      match k with
      | 0 => rfl
      | k + 1 => exact ih k (by omega) f hf
  rw [defectCoeff, h d k hk _ rfl, zero_add]

theorem coeffs_zero {E : Type*} [Zero E] (x : E) (L : List E) : coeffs (x :: L) 0 = x := rfl

theorem coeffs_succ {E : Type*} [Zero E] (x : E) (L : List E) (k : ℕ) :
    coeffs (x :: L) (k + 1) = coeffs L k := rfl

theorem coeffs_nil {E : Type*} [Zero E] (k : ℕ) : coeffs ([] : List E) k = 0 := rfl

omit [DecidableEq n] in
theorem mulCoeff_zero (a c : ℕ → Matrix n n ℂ) : mulCoeff a c 0 = a 0 * c 0 := by
  simp [mulCoeff]

omit [DecidableEq n] in
theorem mulCoeff_one (a c : ℕ → Matrix n n ℂ) : mulCoeff a c 1 = a 0 * c 1 + a 1 * c 0 := by
  simp [mulCoeff, Finset.Nat.antidiagonal_succ]

omit [DecidableEq n] in
theorem mulCoeff_two (a c : ℕ → Matrix n n ℂ) :
    mulCoeff a c 2 = a 0 * c 2 + a 1 * c 1 + a 2 * c 0 := by
  simp [mulCoeff, Finset.Nat.antidiagonal_succ, add_assoc]

omit [DecidableEq n] in
theorem mulCoeff_three (a c : ℕ → Matrix n n ℂ) :
    mulCoeff a c 3 = a 0 * c 3 + a 1 * c 2 + a 2 * c 1 + a 3 * c 0 := by
  simp [mulCoeff, Finset.Nat.antidiagonal_succ, add_assoc]

/-! ### The problems -/

/-- Problems `R s`, `s ∈ U`, with the same rays and the same piecewise constant jumps, whose right
factors satisfy linear equations with the matrices `Q` in `z` and `Q'` in `s`. Far out, the jumps
are `J`. -/
structure IsLaxProblem (R : ℂ → ModelRHP n ι) (D : JumpData n ι) (J : ι → Matrix n n ℂ) (U : Set ℂ)
    (Q Q' : ℂ → ℂ → Matrix n n ℂ) : Prop where
  isOpen : IsOpen U
  toJumpData : ∀ s, (R s).toJumpData = D
  admissible : ∀ s ∈ U, (R s).Admissible
  jump : D.IsPiecewiseConst J
  leftFactor : ∀ s z, (R s).leftFactor z = 1
  expansion : ∀ s z, (R s).expansion z = 1
  separated : D.Separated 1
  gauge : ∀ s ∈ U, ∀ N : ℕ, ∀ k, ∃ Rr Rl, RayGauge (D.ray k) (R s).rightFactor (J k) 1 N Rr Rl
  det_rightFactor : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, ∀ s ∈ U, ((R s).rightFactor z).det = 1
  hasDerivAt : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, ∀ s ∈ U,
    HasDerivAt (R s).rightFactor (Q s z * (R s).rightFactor z) z
  hasDerivAt_param : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, ∀ s ∈ U,
    HasDerivAt (fun s ↦ (R s).rightFactor z) (Q' s z * (R s).rightFactor z) s
  continuousAt : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, ∀ s ∈ U,
    ContinuousAt (fun p : ℂ × ℂ ↦ (R p.1).rightFactor p.2) (s, z)
  ratio : ∀ s₀ ∈ U, ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ D.contourᶜ, r < ‖z‖ →
    ‖z‖ < r + 1 → ‖(R s).rightFactor z * ((R s₀).rightFactor z)⁻¹‖ ≤ C

/-- Solutions of the problems `R s`, `s ∈ U`, which are holomorphic in `s` and whose expansion at
infinity to the order `N` is locally uniform in `s`. -/
structure IsSolutionFamily (R : ℂ → ModelRHP n ι) (D : JumpData n ι) (U : Set ℂ) (N : ℕ)
    (Ψ : ℂ → ℂ → Matrix n n ℂ) (c : ℕ → ℂ → Matrix n n ℂ) : Prop where
  isSolution : ∀ s ∈ U, (R s).IsSolution (Ψ s)
  differentiableAt : ∀ s ∈ U, ∀ z ∈ D.contourᶜ, DifferentiableAt ℂ (fun s ↦ Ψ s z) s
  expansion : ∀ s ∈ U, HasUniformExpansion s (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N c
    fun s z ↦ Ψ s z * ((R s).rightFactor z)⁻¹

namespace IsSolutionFamily

variable [Finite ι] {R : ℂ → ModelRHP n ι} {D : JumpData n ι} {J : ι → Matrix n n ℂ} {U : Set ℂ}
  {Q Q' : ℂ → ℂ → Matrix n n ℂ} {N d : ℕ} {Ψ : ℂ → ℂ → Matrix n n ℂ} {c : ℕ → ℂ → Matrix n n ℂ}
  {s : ℂ}

omit [Finite ι] in
theorem _root_.RiemannHilbert.IsLaxProblem.disjoint (hR : IsLaxProblem R D J U Q Q') (hs : s ∈ U) :
    Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier := by
  rw [← hR.toJumpData s]; exact (hR.admissible s hs).disjoint

theorem _root_.RiemannHilbert.IsLaxProblem.neBot (hR : IsLaxProblem R D J U Q Q') (hs : s ∈ U) :
    (cobounded ℂ ⊓ 𝓟 D.contourᶜ).NeBot := (D.isPiecewiseLinear (hR.disjoint hs)).neBot_infinity

theorem det_eq_one (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) : ∀ z ∈ D.contourᶜ, (Ψ s z).det = 1 := by
  rw [← hR.toJumpData s]; exact (hR.admissible s hs).det_eq_one (h.isSolution s hs)

omit [Finite ι] in
theorem differentiableOn (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) : DifferentiableOn ℂ (Ψ s) D.contourᶜ := by
  rw [← hR.toJumpData s]; exact (h.isSolution s hs).differentiableOn

omit [Finite ι] in
theorem hasJump (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) : D.HasJump (Ψ s) := by
  rw [← hR.toJumpData s]; exact (h.isSolution s hs).hasJump

omit [Finite ι] in
theorem tendsto_one (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) : Tendsto (fun z ↦ Ψ s z * ((R s).rightFactor z)⁻¹)
      (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (𝓝 1) := by
  have h1 := (h.isSolution s hs).tendsto_one (hR.admissible s hs)
  rw [ModelRHP.atInfinity, hR.toJumpData s] at h1
  simpa only [hR.leftFactor, inv_one, Matrix.one_mul] using h1

theorem coeff_zero (h : IsSolutionFamily R D U (N + 1) Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) : c 0 s = 1 := by
  have := hR.neBot hs
  exact tendsto_nhds_unique ((h.expansion s hs).hasExpansion.tendsto inf_le_left)
    (h.tendsto_one hR hs)

theorem deriv_coeff_zero (h : IsSolutionFamily R D U (N + 1) Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) : deriv (c 0) s = 0 := by
  have h1 : c 0 =ᶠ[𝓝 s] fun _ ↦ 1 := by
    filter_upwards [hR.isOpen.mem_nhds hs] with t ht using h.coeff_zero hR ht
  exact h1.deriv_eq.trans (deriv_const s 1)

omit [Finite ι] in
theorem eventually_param (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) : ∀ᶠ p in 𝓝 s ×ˢ (cobounded ℂ ⊓ 𝓟 D.contourᶜ), ((R p.1).rightFactor p.2).det = 1 ∧
      DifferentiableAt ℂ (fun s ↦ (R s).rightFactor p.2) p.1 ∧
      DifferentiableAt ℂ (fun s ↦ Ψ s p.2) p.1 := by
  have h1 : ∀ᶠ t in 𝓝 s, t ∈ U := hR.isOpen.mem_nhds hs
  filter_upwards [h1.prod_mk ((hR.det_rightFactor.and hR.hasDerivAt_param).and
    (mem_inf_of_right (mem_principal_self _)))] with p hp
  exact ⟨hp.2.1.1 _ hp.1, (hp.2.1.2 _ hp.1).differentiableAt, h.differentiableAt _ hp.1 _ hp.2.2⟩

theorem differentiableAt_coeff (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) {k : ℕ} (hk : k < N) : DifferentiableAt ℂ (c k) s := by
  have := hR.neBot hs
  refine (RiemannHilbert.differentiableAt_coeff (N := N) (c := c)
    (f := fun s z ↦ Ψ s z * ((R s).rightFactor z)⁻¹) inf_le_left ?_
    (h.expansion s hs)).self_of_nhds k hk
  filter_upwards [h.eventually_param hR hs] with p hp
  exact hp.2.2.mul (hp.2.1.matrix_inv_of_ne (by rw [hp.1]; exact one_ne_zero))

/-- The coefficients of a two by two problem are restricted by `det G = 1`. -/
theorem coeff_det {R : ℂ → ModelRHP (Fin 2) ι} {D : JumpData (Fin 2) ι}
    {J : ι → Matrix (Fin 2) (Fin 2) ℂ} {Q Q' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {c : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q') (hs : s ∈ U) :
    ∀ k < N, mulCoeff (fun k ↦ c k s) (fun k ↦ (c k s).adjugate) k = if k = 0 then 1 else 0 := by
  have := hR.neBot hs
  have h1 := (h.expansion s hs).hasExpansion
  have h2 : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N (fun k ↦ (c k s).adjugate)
      fun z ↦ (Ψ s z * ((R s).rightFactor z)⁻¹).adjugate := by
    have e : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.adjugate = !![0, 1; -1, 0] * A.transpose * !![0, -1; 1, 0] := by
      intro A
      ext i j
      fin_cases i <;> fin_cases j <;> 
        simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    simp only [e]
    exact ((h1.map (LinearMap.toContinuousLinearMap
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap)).const_mul _).mul_const _
  have h3 : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N
      (fun k ↦ if k = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0) fun _ ↦ 1 :=
    .of_sum inf_le_left N 1 (fun k hk ↦ ite_eq_right (by omega))
      (.of_forall fun z ↦ by simp)
  refine ((h1.mul h2 inf_le_left).congr ?_ fun _ _ ↦ rfl).unique inf_le_left h3
  filter_upwards [hR.det_rightFactor, mem_inf_of_right (mem_principal_self _)] with z hz hzD
  rw [Matrix.mul_adjugate, Matrix.det_mul, h.det_eq_one hR hs z hzD, Matrix.det_nonsing_inv,
    hz s hs, Ring.inverse_one, one_mul, one_smul]

/-- The first coefficient of a two by two problem has trace zero. -/
theorem coeff_trace {R : ℂ → ModelRHP (Fin 2) ι} {D : JumpData (Fin 2) ι}
    {J : ι → Matrix (Fin 2) (Fin 2) ℂ} {Q Q' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {c : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsSolutionFamily R D U (N + 2) Ψ c) (hR : IsLaxProblem R D J U Q Q') (hs : s ∈ U) :
    c 1 s 1 1 = -c 1 s 0 0 := by
  have h1 := h.coeff_det hR hs 1 (by omega)
  have h0 : c 0 s = 1 := h.coeff_zero hR hs
  have e : mulCoeff (fun k ↦ c k s) (fun k ↦ (c k s).adjugate) 1 =
      c 0 s * (c 1 s).adjugate + c 1 s * (c 0 s).adjugate := by
    simp [mulCoeff, Finset.Nat.antidiagonal_succ]
  rw [e, h0, Matrix.adjugate_one, Matrix.one_mul, Matrix.mul_one, Matrix.adjugate_fin_two] at h1
  have h2 : c 1 s 1 1 + c 1 s 0 0 = 0 := congrFun (congrFun h1 0) 0
  linear_combination h2

/-- The expansion of `∂_z G`. -/
theorem expansion_z (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N (derivCoeff fun k ↦ c k s)
      (deriv fun z ↦ Ψ s z * ((R s).rightFactor z)⁻¹) :=
  (h.expansion s hs).hasExpansion.deriv_of_gauge one_pos (hR.disjoint hs) hR.jump
    (h.differentiableOn hR hs) (h.hasJump hR hs) hR.separated (hR.gauge s hs N) (by
      filter_upwards [hR.hasDerivAt, hR.det_rightFactor] with z h1 h2
      exact ⟨(h1 s hs).differentiableAt, h2 s hs⟩)

/-- The expansion of `∂_s G`. -/
theorem expansion_s (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N (fun k ↦ deriv (c k) s)
      fun z ↦ deriv (fun s ↦ Ψ s z * ((R s).rightFactor z)⁻¹) s := by
  have := hR.neBot hs
  refine (h.expansion s hs).deriv inf_le_left ?_
  filter_upwards [h.eventually_param hR hs] with p hp
  exact hp.2.2.mul (hp.2.1.matrix_inv_of_ne (by rw [hp.1]; exact one_ne_zero))

/-- **The Lax equation in `z`.** -/
theorem lax_z (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) {P : ℂ → Matrix n n ℂ} {p q : ℕ → Matrix n n ℂ}
    (hP : DifferentiableOn ℂ P D.basePointsᶜ)
    (hsing : ∀ b ∈ D.basePoints,
      HasWeakSingularity (fun z ↦ deriv (Ψ s) z * (Ψ s z)⁻¹ - P z) D.contour b)
    (hp : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (d + 1) p fun z ↦ (z ^ d)⁻¹ • P z)
    (hq : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (d + 1) q fun z ↦ (z ^ d)⁻¹ • Q s z)
    (hN : d + 1 ≤ N)
    (h0 : ∀ k < d + 1, defectCoeff d p q (fun k ↦ c k s) (derivCoeff fun k ↦ c k s) k = 0) :
    ∀ z ∈ D.contourᶜ, HasDerivAt (Ψ s) (P z * Ψ s z) z := by
  refine hasDerivAt_of_defect (R := (R s).rightFactor) (Q := Q s) (hR.disjoint hs) hR.jump
    (h.differentiableOn hR hs) (h.hasJump hR hs) (h.det_eq_one hR hs) hP hsing ?_
    (h.tendsto_one hR hs) ?_
  · filter_upwards [hR.hasDerivAt, hR.det_rightFactor] with z h1 h2 using ⟨h1 s hs, h2 s hs⟩
  · exact (HasExpansion.defect inf_le_left hp hq
      ((h.expansion s hs).hasExpansion.mono hN inf_le_left)
      ((h.expansion_z hR hs).mono hN inf_le_left)).tendsto_zero inf_le_left h0

/-- If the Lax equation in `z` holds, then all coefficients of the defect vanish. -/
theorem coeff_z (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) {P : ℂ → Matrix n n ℂ} {p q : ℕ → Matrix n n ℂ}
    (hp : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N p fun z ↦ (z ^ d)⁻¹ • P z)
    (hq : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N q fun z ↦ (z ^ d)⁻¹ • Q s z)
    (hlax : ∀ z ∈ D.contourᶜ, HasDerivAt (Ψ s) (P z * Ψ s z) z) :
    ∀ k < N, defectCoeff d p q (fun k ↦ c k s) (derivCoeff fun k ↦ c k s) k = 0 := by
  have := hR.neBot hs
  refine HasExpansion.eq_zero inf_le_left ((HasExpansion.defect inf_le_left hp hq
    (h.expansion s hs).hasExpansion (h.expansion_z hR hs)).congr ?_ fun _ _ ↦ rfl)
  filter_upwards [hR.hasDerivAt, hR.det_rightFactor, mem_inf_of_right (mem_principal_self _)]
    with z h1 h2 hz
  rw [(hasDerivAt_mul_inv (hlax z hz) (h1 s hs) (h2 s hs)).deriv, sub_add_cancel, sub_self,
    smul_zero]

/-- **The Lax equation in `s`**, if the behaviour at the base points does not depend on `s`. -/
theorem lax_s (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hloc : ∀ s t, (R s).localBehavior = (R t).localBehavior) (hs : s ∈ U)
    {P : ℂ → Matrix n n ℂ} {p q : ℕ → Matrix n n ℂ} (hP : Differentiable ℂ P)
    (hp : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (d + 1) p fun z ↦ (z ^ d)⁻¹ • P z)
    (hq : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (d + 1) q fun z ↦ (z ^ d)⁻¹ • Q' s z)
    (hN : d + 1 ≤ N)
    (h0 : ∀ k < d + 1, defectCoeff d p q (fun k ↦ c k s) (fun k ↦ deriv (c k) s) k = 0) :
    ∀ z ∈ D.contourᶜ, HasDerivAt (fun s ↦ Ψ s z) (P z * Ψ s z) s := by
  have hU : ∀ᶠ t in 𝓝 s, t ∈ U := hR.isOpen.mem_nhds hs
  refine hasDerivAt_param_of_defect (R := fun s ↦ (R s).rightFactor) (Q := Q' s) (hR.disjoint hs)
    hR.jump.det_jump ?_ (h.det_eq_one hR hs) ?_ ?_ (hR.ratio s hs)
    (h.expansion s hs) hP ?_ (h.tendsto_one hR hs) ?_
  · filter_upwards [hU] with t ht
    refine ⟨h.differentiableOn hR ht, h.hasJump hR ht, ?_⟩
    have h1 := (hR.admissible s hs).weak_mul_adjugate (Ψ t) (Ψ s)
      (hloc t s ▸ (h.isSolution t ht).localBehavior) (h.isSolution s hs).localBehavior
    rwa [hR.toJumpData s] at h1
  · filter_upwards [hU] with t ht using h.differentiableAt t ht
  · filter_upwards [h.eventually_param hR hs] with p hp using ⟨hp.1, hp.2.1⟩
  · filter_upwards [hR.hasDerivAt_param] with z hz using hz s hs
  · exact (HasExpansion.defect inf_le_left hp hq
      ((h.expansion s hs).hasExpansion.mono hN inf_le_left)
      ((h.expansion_s hR hs).mono hN inf_le_left)).tendsto_zero inf_le_left h0

/-- If the Lax equation in `s` holds, then all coefficients of the defect vanish. -/
theorem coeff_s (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) {P : ℂ → Matrix n n ℂ} {p q : ℕ → Matrix n n ℂ}
    (hp : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N p fun z ↦ (z ^ d)⁻¹ • P z)
    (hq : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N q fun z ↦ (z ^ d)⁻¹ • Q' s z)
    (hlax : ∀ z ∈ D.contourᶜ, HasDerivAt (fun s ↦ Ψ s z) (P z * Ψ s z) s) :
    ∀ k < N, defectCoeff d p q (fun k ↦ c k s) (fun k ↦ deriv (c k) s) k = 0 := by
  have := hR.neBot hs
  refine HasExpansion.eq_zero inf_le_left ((HasExpansion.defect inf_le_left hp hq
    (h.expansion s hs).hasExpansion (h.expansion_s hR hs)).congr ?_ fun _ _ ↦ rfl)
  filter_upwards [hR.hasDerivAt_param, hR.det_rightFactor, mem_inf_of_right (mem_principal_self _)]
    with z h1 h2 hz
  rw [(hasDerivAt_mul_inv (Ψ := fun s ↦ Ψ s z) (hlax z hz) (h1 s hs) (h2 s hs)).deriv,
    sub_add_cancel, sub_self, smul_zero]

/-- **The compatibility condition.** -/
theorem compatibility (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) {A : ℂ → ℂ → Matrix n n ℂ} {B : ℂ → Matrix n n ℂ}
    (hA : ∀ s ∈ U, ∀ z ∈ D.contourᶜ, HasDerivAt (Ψ s) (A s z * Ψ s z) z)
    (hB : ∀ z ∈ D.contourᶜ, HasDerivAt (fun s ↦ Ψ s z) (B z * Ψ s z) s)
    (hBd : Differentiable ℂ B) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, HasDerivAt (fun s ↦ A s z)
      (deriv B z + B z * A s z - A s z * B z) s := by
  have := hR.neBot hs
  have hU : ∀ᶠ t in 𝓝 s, t ∈ U := hR.isOpen.mem_nhds hs
  have hΓ := (D.isPiecewiseLinear (hR.disjoint hs)).isClosed.isOpen_compl
  refine hasDerivAt_lax_of_expansion (R := fun s ↦ (R s).rightFactor) hΓ ?_ ?_ ?_ ?_
    (h.expansion s hs) ?_ hB hBd
  · filter_upwards [hU] with t ht using h.det_eq_one hR ht
  · filter_upwards [hU] with t ht using h.differentiableAt t ht
  · filter_upwards [h.eventually_param hR hs] with p hp using ⟨hp.1, hp.2.1⟩
  · filter_upwards [hR.continuousAt] with z hz using hz s hs
  · filter_upwards [hU] with t ht using hA t ht

/-- The compatibility condition for `A = z L + A₀ + z⁻¹ Y` and `B = z L + B₀`, where `A₀ - B₀`
commutes with `L`. -/
theorem compatibility_pole (h : IsSolutionFamily R D U N Ψ c) (hR : IsLaxProblem R D J U Q Q')
    (hs : s ∈ U) {L B₀ : Matrix n n ℂ} {A₀ Y : ℂ → Matrix n n ℂ}
    (hA : ∀ s ∈ U, ∀ z ∈ D.contourᶜ, HasDerivAt (Ψ s) ((z • L + A₀ s + z⁻¹ • Y s) * Ψ s z) z)
    (hB : ∀ z ∈ D.contourᶜ, HasDerivAt (fun s ↦ Ψ s z) ((z • L + B₀) * Ψ s z) s)
    (hL : L * A₀ s - A₀ s * L = L * B₀ - B₀ * L) :
    HasDerivAt A₀ (L + (L * Y s - Y s * L) + (B₀ * A₀ s - A₀ s * B₀)) s ∧
      HasDerivAt Y (B₀ * Y s - Y s * B₀) s := by
  have := hR.neBot hs
  have hBd : ∀ z : ℂ, HasDerivAt (fun z : ℂ ↦ z • L + B₀) L z := fun z ↦
    (((hasDerivAt_id z).smul_const L).add_const B₀).congr_deriv (one_smul _ _)
  have h1 := h.compatibility hR hs (A := fun s z ↦ z • L + A₀ s + z⁻¹ • Y s)
    (B := fun z ↦ z • L + B₀) hA hB fun z ↦ (hBd z).differentiableAt
  refine hasDerivAt_of_laurent (l := cobounded ℂ ⊓ 𝓟 D.contourᶜ) inf_le_left ?_
  have hoff : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, z ≠ 0 :=
    (eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left
  filter_upwards [h1, hoff] with z hz h0
  have h2 := hz.sub (hasDerivAt_const s (z • L))
  refine (h2.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply]; abel
  · have e2 : L + (z • L + B₀) * (z • L + A₀ s + z⁻¹ • Y s) -
        (z • L + A₀ s + z⁻¹ • Y s) * (z • L + B₀) =
        L + z • ((L * A₀ s - A₀ s * L) - (L * B₀ - B₀ * L)) +
        (z * z⁻¹) • (L * Y s - Y s * L) + (B₀ * A₀ s - A₀ s * B₀) +
        z⁻¹ • (B₀ * Y s - Y s * B₀) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      module
    rw [(hBd z).deriv, sub_zero, e2, hL, sub_self, smul_zero, add_zero, mul_inv_cancel₀ h0,
      one_smul]

end IsSolutionFamily

end RiemannHilbert
