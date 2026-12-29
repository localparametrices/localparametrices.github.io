module

public import LocalParametrices.Model.HardEdgeMeijer

/-!
# Chapter 8: existence, uniqueness and further properties

* `mgPsi_isSolution`, `mg_unique`, `mg_det_eq_one`: the main theorem, for every `α > -1`.
* `mgPsi_hasDerivAt`: the first order system. `mgM1_row_zero`, `trace_mgM1`: the matrix `M₁`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

variable {α : ℝ}

theorem mg_angle_pos : 0 < 2 * π / 3 := by have := Real.pi_pos; linarith

theorem mg_angle_lt : 2 * π / 3 < π := by have := Real.pi_pos; linarith

/-! ### The condition at the origin -/

theorem mgSign_mul_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (i m : Fin 3) :
    (mgSign * M) i m = (![1, -1, -1] : Fin 3 → ℂ) i * M i m := by
  rw [mgSign, Matrix.diagonal_mul]

/-- The power of the logarithm for `α < 1/2`. -/
noncomputable def mgLogPower (α : ℝ) : ℕ := if α = -1 / 2 then 1 else 0

theorem meijerBeta_two (α : ℝ) : meijerBeta (muttalibBorodin 2 α) 0 = min α (-1 / 2) := by
  rw [meijerBeta, muttalibBorodin_two]; rfl

/-- The three cases of the entrywise bound. -/
theorem mg_rate (α : ℝ) (ζ : ℂ) :
    (if α < -1 / 2 then ‖ζ‖ ^ (1 / 6 + 2 * α / 3)
      else if α = -1 / 2 then ‖ζ‖ ^ (-1 / 6 : ℝ) * (1 + |Real.log ‖ζ‖|)
      else ‖ζ‖ ^ (-1 / 3 - α / 3)) =
    ‖ζ‖ ^ (meijerSigma (muttalibBorodin 2 α) + meijerBeta (muttalibBorodin 2 α) 0) *
      (1 + |Real.log ‖ζ‖|) ^ mgLogPower α := by
  rw [meijerBeta_two, meijerSigma_two, mgLogPower]
  split_ifs with h1 h2 h2
  · exact absurd h2 h1.ne
  · rw [min_eq_left h1.le, pow_zero, mul_one]; congr 1; ring
  · rw [h2, min_self, pow_one]; norm_num
  · rw [min_eq_right (not_lt.1 h1), pow_zero, mul_one]; congr 1; ring

theorem mg_localBehavior_small (h : α < 1 / 2) (Ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ) :
    (mgRHP α).localBehavior Ψ ↔ (meijerEntryRHP (2 * π / 3) (muttalibBorodin 2 α)
      (mgLogPower α)).localBehavior fun z ↦ mgSign * Ψ z := by
  simp only [mgRHP, meijerEntryRHP, ite_eq_left h, mg_rate, mgJumpData_eq, mgSign_mul_apply]
  refine forall_congr' fun i ↦ forall_congr' fun m ↦ ?_
  have h1 : (![1, -1, -1] : Fin 3 → ℂ) i ≠ 0 := by fin_cases i <;> simp
  exact (isBigO_const_mul_left_iff h1).symm

theorem mg_localBehavior_large (h : ¬ α < 1 / 2) (Ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ) :
    (mgRHP α).localBehavior Ψ ↔ (meijerRHP (2 * π / 3) (muttalibBorodin 2 α)
      0).localBehavior fun z ↦ mgSign * Ψ z := by
  have hα : 1 / 2 ≤ α := not_lt.1 h
  have h2 : ∀ m : Fin 3, meijerSigma (muttalibBorodin 2 α) + meijerBeta (muttalibBorodin 2 α) m =
      (![-1 / 3 - α / 3, 1 / 6 - α / 3, 1 / 6 + 2 * α / 3] : Fin 3 → ℝ) m := by
    intro m
    rw [meijerSigma_two, meijerBeta, muttalibBorodin_two]
    fin_cases m
    · change 1 / 6 - α / 3 + min α (-1 / 2) = -1 / 3 - α / 3
      rw [min_eq_right (by linarith)]; ring
    · change 1 / 6 - α / 3 + min α 0 = 1 / 6 - α / 3
      rw [min_eq_right (by linarith)]; ring
    · change 1 / 6 - α / 3 + min α α = 1 / 6 + 2 * α / 3
      rw [min_self]; ring
  simp only [mgRHP, meijerRHP, ite_eq_right h, meijerR_two, h2, Matrix.mul_assoc mgSign,
    mgSign_mul_apply, Pi.zero_apply, pow_zero, mul_one]
  refine forall_congr' fun k ↦ forall_congr' fun i ↦ forall_congr' fun m ↦ ?_
  have h1 : (![1, -1, -1] : Fin 3 → ℂ) i ≠ 0 := by fin_cases i <;> simp
  exact (isBigO_const_mul_left_iff h1).symm

theorem meijerMult_two_small (α : ℝ) :
    meijerMult (muttalibBorodin 2 α) 0 ≤ mgLogPower α := by
  rw [meijerMult, meijerBeta_two, mgLogPower, muttalibBorodin_two, Nat.sub_le_iff_le_add]
  split_ifs with h1
  · refine (Finset.card_le_card (t := {0, 2}) fun j hj ↦ ?_).trans (by decide)
    rw [Finset.mem_filter, h1, min_self] at hj
    fin_cases j
    · decide
    · exact absurd hj.2.2 (by change (0 : ℝ) ≠ -1 / 2; norm_num)
    · decide
  · rw [zero_add, Finset.card_le_one]
    have h2 : ∀ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ Fin.rev 0 ∧
        (![α, 0, -1 / 2] : Fin 3 → ℝ) j = min α (-1 / 2)),
        j = if α < -1 / 2 then 0 else 2 := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have h3 := hj.2.2
      split_ifs with h4
      · rw [min_eq_left h4.le] at h3
        fin_cases j
        · rfl
        · change (0 : ℝ) = α at h3; linarith
        · change (-1 / 2 : ℝ) = α at h3; exact absurd h3.symm h1
      · rw [min_eq_right (not_lt.1 h4)] at h3
        fin_cases j
        · change α = -1 / 2 at h3; exact absurd h3 h1
        · change (0 : ℝ) = -1 / 2 at h3; norm_num at h3
        · rfl
    intro i hi j hj
    rw [h2 i hi, h2 j hj]

theorem meijerMult_two_large (h : 0 < α) (m : Fin 3) : meijerMult (muttalibBorodin 2 α) m = 0 := by
  rw [meijerMult, Nat.sub_eq_zero_iff_le, Finset.card_le_one]
  have h1 : Function.Injective (muttalibBorodin 2 α) := by
    rw [muttalibBorodin_two]
    intro i j hij
    have h2 : α ≠ -(1 / 2) := by linarith
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; norm_num [h.ne', h.ne, h2, h2.symm] at hij)
  intro i hi j hj
  rw [Finset.mem_filter] at hi hj
  exact h1 (hi.2.2.trans hj.2.2.symm)

/-! ### The main theorem -/

theorem mg_expansion_eq (α : ℝ) (z : ℂ) : (1 + z⁻¹ • mgM1 α : Matrix (Fin 3) (Fin 3) ℂ) =
    mgSign * (1 + z⁻¹ • meijerM1 (muttalibBorodin 2 α)) * mgSign := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, mgSign_mul_self, Matrix.mul_smul,
    Matrix.smul_mul, mgM1]

theorem mgSign_cancel (M : Matrix (Fin 3) (Fin 3) ℂ) : mgSign * (mgSign * M) = M := by
  rw [← Matrix.mul_assoc, mgSign_mul_self, Matrix.one_mul]

/-- **Existence**: the explicit matrix solves the Meijer-G hard-edge problem, for all
`α > -1`. -/
theorem mgPsi_isSolution (hα : -1 < α) : (mgRHP α).IsSolution (mgPsi α) := by
  have hb := isMeijerParam_muttalibBorodin (r := 2) hα
  have e : mgPsi α = fun z ↦ mgSign * meijerPsi (2 * π / 3) (muttalibBorodin 2 α) z :=
    funext (mgPsi_eq α)
  have h3 : (fun z ↦ mgSign * (mgSign * meijerPsi (2 * π / 3) (muttalibBorodin 2 α) z)) =
      meijerPsi (2 * π / 3) (muttalibBorodin 2 α) := funext fun z ↦ mgSign_cancel _
  rw [e]
  by_cases h : α < 1 / 2
  · have h1 := meijerPsi_isSolution_entry mg_angle_pos mg_angle_lt two_pos hb
      (meijerMult_two_small α)
    refine h1.const_mul (R := meijerEntryRHP (2 * π / 3) (muttalibBorodin 2 α) (mgLogPower α))
      (R' := mgRHP α) mgSign_mul_self (mgJumpData_eq α) (fun _ ↦ rfl) (fun _ ↦ rfl) mgRight_eq
      (mg_expansion_eq α) rfl ((mg_localBehavior_small h _).2 ?_)
    exact (congrArg (meijerEntryRHP (2 * π / 3) (muttalibBorodin 2 α) (mgLogPower α)).localBehavior
      h3).mpr h1.localBehavior
  · have h1 := meijerPsi_isSolution (μ := 0) mg_angle_pos mg_angle_lt two_pos hb
      fun m ↦ (meijerMult_two_large (by linarith) m).le
    refine h1.const_mul (R := meijerRHP (2 * π / 3) (muttalibBorodin 2 α) 0)
      (R' := mgRHP α) mgSign_mul_self (mgJumpData_eq α) (fun _ ↦ rfl) (fun _ ↦ rfl) mgRight_eq
      (mg_expansion_eq α) rfl ((mg_localBehavior_large h _).2 ?_)
    exact (congrArg (meijerRHP (2 * π / 3) (muttalibBorodin 2 α) 0).localBehavior
      h3).mpr h1.localBehavior

/-- The bound for the columns, which holds for all `α > 0`. -/
theorem mgPsi_columns (hα : 0 < α) (k i m : Fin 3) : (fun ζ ↦ (mgPsi α ζ * mgR α k) i m)
    =O[𝓝[sector (sectorLo (meijerAngle (2 * π / 3)) k) (meijerAngle (2 * π / 3) k)] 0]
      fun ζ ↦ ‖ζ‖ ^ ((![-1 / 3 - α / 3, 1 / 6 - α / 3, 1 / 6 + 2 * α / 3] : Fin 3 → ℝ) m) := by
  have h1 := meijerPsi_localBehavior (μ := 0) mg_angle_pos
    (isMeijerParam_muttalibBorodin (r := 2) (by linarith : -1 < α))
    (fun m ↦ (meijerMult_two_large hα m).le) k i m
  have h2 : meijerSigma (muttalibBorodin 2 α) + meijerBeta (muttalibBorodin 2 α) m =
      (![-1 / 3 - α / 3, 1 / 6 - α / 3, 1 / 6 + 2 * α / 3] : Fin 3 → ℝ) m := by
    rw [meijerSigma_two, meijerBeta, muttalibBorodin_two]
    fin_cases m
    · change 1 / 6 - α / 3 + min α (-1 / 2) = -1 / 3 - α / 3
      rw [min_eq_right (by linarith)]; ring
    · change 1 / 6 - α / 3 + min α 0 = 1 / 6 - α / 3
      rw [min_eq_right (by linarith)]; ring
    · change 1 / 6 - α / 3 + min α α = 1 / 6 + 2 * α / 3
      rw [min_self]; ring
  simp only [h2, Pi.zero_apply, pow_zero, mul_one, meijerR_two] at h1
  simp only [mgPsi_eq, Matrix.mul_assoc, mgSign_mul_apply]
  exact h1.const_mul_left _

theorem muttalibBorodin_two_lt (hα : -1 < α) (h : α < 1 / 2) (i j : Fin 3) :
    muttalibBorodin 2 α i < muttalibBorodin 2 α j + 1 := by
  rw [muttalibBorodin_two]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **Uniqueness**, for all `α > -1`. -/
theorem mg_unique (hα : -1 < α) {Ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hΨ : (mgRHP α).IsSolution Ψ) :
    ∀ z ∈ (mgRHP α).contourᶜ, Ψ z = mgPsi α z := by
  have hb := isMeijerParam_muttalibBorodin (r := 2) hα
  have hc : (mgRHP α).contour = (meijerRHP (2 * π / 3) (muttalibBorodin 2 α) 0).contour :=
    congrArg JumpData.contour (mgJumpData_eq α)
  have hr : ∀ z, meijerRight 2 z = mgSign * (mgP0 z * mgL0 * mgD z) := fun z ↦ by
    rw [mgRight_eq, mgSign_cancel]
  have he : ∀ z : ℂ, (1 + z⁻¹ • meijerM1 (muttalibBorodin 2 α) : Matrix (Fin 3) (Fin 3) ℂ) =
      mgSign * (1 + z⁻¹ • mgM1 α) * mgSign := fun z ↦ by
    rw [mg_expansion_eq, Matrix.mul_assoc mgSign, Matrix.mul_assoc _ mgSign, mgSign_mul_self,
      Matrix.mul_one, mgSign_cancel]
  have key : ∀ z ∈ (mgRHP α).contourᶜ,
      mgSign * Ψ z = meijerPsi (2 * π / 3) (muttalibBorodin 2 α) z := by
    by_cases h : α < 1 / 2
    · have h1 : (meijerEntryRHP (2 * π / 3) (muttalibBorodin 2 α) (mgLogPower α)).IsSolution
          fun z ↦ mgSign * Ψ z :=
        hΨ.const_mul (R := mgRHP α)
          (R' := meijerEntryRHP (2 * π / 3) (muttalibBorodin 2 α) (mgLogPower α))
          mgSign_mul_self (mgJumpData_eq α).symm (fun _ ↦ rfl) (fun _ ↦ rfl) hr he
          rfl ((mg_localBehavior_small h _).1 hΨ.localBehavior)
      intro z hz
      rw [hc] at hz
      exact meijer_unique_entry mg_angle_pos mg_angle_lt two_pos hb (muttalibBorodin_two_lt hα h)
        h1 z hz
    · have h1 : (meijerRHP (2 * π / 3) (muttalibBorodin 2 α) 0).IsSolution
          fun z ↦ mgSign * Ψ z :=
        hΨ.const_mul (R := mgRHP α)
          (R' := meijerRHP (2 * π / 3) (muttalibBorodin 2 α) 0)
          mgSign_mul_self (mgJumpData_eq α).symm (fun _ ↦ rfl) (fun _ ↦ rfl) hr he
          rfl ((mg_localBehavior_large h _).1 hΨ.localBehavior)
      intro z hz
      rw [hc] at hz
      exact meijer_unique mg_angle_pos mg_angle_lt two_pos hb h1 z hz
  intro z hz
  rw [mgPsi_eq, ← key z hz, mgSign_cancel]

theorem det_mgPsi (hα : -1 < α) : ∀ z ∈ (mgRHP α).contourᶜ, (mgPsi α z).det = 1 := by
  intro z hz
  have hc : (mgRHP α).contour = (meijerRHP (2 * π / 3) (muttalibBorodin 2 α) 0).contour :=
    congrArg JumpData.contour (mgJumpData_eq α)
  rw [hc] at hz
  rw [mgPsi_eq, Matrix.det_mul, meijerPsi_det mg_angle_pos mg_angle_lt two_pos
    (isMeijerParam_muttalibBorodin hα) 0 z hz, mgSign, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

/-- Every solution has determinant one. -/
theorem mg_det_eq_one (hα : -1 < α) {Ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hΨ : (mgRHP α).IsSolution Ψ) : ∀ z ∈ (mgRHP α).contourᶜ, (Ψ z).det = 1 := fun z hz ↦ by
  rw [mg_unique hα hΨ z hz, det_mgPsi hα z hz]

/-! ### The differential equation and the matrix `M₁` -/

/-- The matrix `ζ A(ζ; α)`. -/
noncomputable def mgA (α ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 / 6 - α / 3, I, 0; 0, 1 / 6 - α / 3, -I; -ζ, I * α / 2, 2 * α / 3 - 1 / 3]

theorem mgA_eq (α : ℝ) (ζ : ℂ) :
    mgA α ζ = mgSign * meijerCompanion (muttalibBorodin 2 α) ζ * mgSign := by
  obtain ⟨h0, h1, h2⟩ := mgCoeffs α
  ext i j
  rw [mgSign, Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold meijerCompanion
  fin_cases i <;> fin_cases j <;>
    simp [mgA, meijerSigma_two, h0, h1, h2]
  all_goals ring

theorem trace_mgA (α ζ : ℂ) : (mgA α ζ).trace = 0 := by
  rw [Matrix.trace_fin_three]
  change 1 / 6 - α / 3 + (1 / 6 - α / 3) + (2 * α / 3 - 1 / 3) = 0
  ring

theorem sign_mul_sign (C' A C P : Matrix (Fin 3) (Fin 3) ℂ) :
    mgSign * C' * mgSign * (mgSign * A * mgSign) * (mgSign * C * mgSign) * (mgSign * P) =
      mgSign * (C' * A * C * P) := by
  simp only [Matrix.mul_assoc, mgSign_cancel]

/-- **The first order system** `ζ Ψ' = C₀⁻¹ (ζ A(ζ)) C₀ Ψ`. -/
theorem mgPsi_hasDerivAt (α : ℝ) {z : ℂ} (hz : z ∈ (mgRHP α).contourᶜ) : HasDerivAt (mgPsi α)
    (z⁻¹ • ((mgC0 α)⁻¹ * mgA α z * mgC0 α * mgPsi α z)) z := by
  have hc : (mgRHP α).contour = (meijerRHP (2 * π / 3) (muttalibBorodin 2 α) 0).contour :=
    congrArg JumpData.contour (mgJumpData_eq α)
  rw [hc] at hz
  have h1 := (meijerPsi_hasDerivAt mg_angle_pos mg_angle_lt _ _ hz).const_mul mgSign
  have e : mgPsi α = fun z ↦ mgSign * meijerPsi (2 * π / 3) (muttalibBorodin 2 α) z :=
    funext (mgPsi_eq α)
  have h2 : (mgC0 α)⁻¹ * mgA α z * mgC0 α * mgPsi α z =
      mgSign * ((meijerC (muttalibBorodin 2 α) 0)⁻¹ * meijerCompanion (muttalibBorodin 2 α) z *
        meijerC (muttalibBorodin 2 α) 0 * meijerPsi (2 * π / 3) (muttalibBorodin 2 α) z) := by
    rw [inv_mgC0_eq, mgA_eq, mgC0_eq, mgPsi_eq]
    exact sign_mul_sign _ _ _ _
  rw [h2, ← Matrix.mul_smul, e]
  exact h1

/-- The third coefficient of the expansion. -/
noncomputable def mgCoeff3 (α : ℂ) : ℂ :=
  let x := mgCoeff2 α
  let y := mgCoeff2 α + (1 / 3 - (α / 3 - 1 / 2)) * mgCoeff1 α
  (mgB α * x + mgC α * y + mgCoeff1 α * mgZ α - mgCoeff1 α * mgB α * mgC α -
    2 * ((7 / 6 - α / 3) * x) - (5 / 6 - α / 3) * y) / 3

theorem meijerQ_two_three (α : ℝ) : meijerQ (muttalibBorodin 2 α) 0 3 = mgCoeff3 α := by
  obtain ⟨h0, h1, h2⟩ := mgCoeffs α
  have h3 := meijerQ_two_one α
  have h4 := meijerQ_two_two α
  have h5 : meijerQ (muttalibBorodin 2 α) 1 2 =
      mgCoeff2 α + (1 / 3 - (α / 3 - 1 / 2)) * mgCoeff1 α := by
    rw [meijerQ_succ_succ, h4, h3, meijerShift_two]; push_cast; ring
  simp only [meijerQ, meijerGamma_two] at h3 h4 h5
  rw [meijerQ, cyclicQ]
  simp [Finset.sum_range_succ, meijerGamma_two, h0, h1, h2, h3, h4, h5, mgCoeff1, mgCoeff2,
    mgCoeff3, mgB, mgC, mgZ]
  ring

/-- **The first row of `M₁`** is `(d₁, -i M₂, M₁)`. -/
theorem mgM1_row_zero (α : ℝ) :
    mgM1 α 0 = ![mgCoeff3 α, -I * mgCoeff2 α, mgCoeff1 α] := by
  funext l
  rw [mgM1, mgSign, Matrix.mul_diagonal, Matrix.diagonal_mul, meijerM1_row_zero]
  have h1 := meijerQ_two_one α 0
  have h2 := meijerQ_two_two α
  have h3 := meijerQ_two_three α
  fin_cases l <;> simp [h1, h2, h3]

theorem trace_mgM1 (hα : -1 < α) : (mgM1 α).trace = 0 := by
  rw [mgM1, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, mgSign_mul_self,
    Matrix.mul_one, trace_meijerM1 two_pos (isMeijerParam_muttalibBorodin hα)]

end RiemannHilbert
