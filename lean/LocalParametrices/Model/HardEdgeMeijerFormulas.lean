module

public import LocalParametrices.Model.HardEdgeMeijerTheorem

/-!
# Chapter 8: connection formulas, monodromy, symmetry

* `mgG3_sub_eq`, `mgG3_add_eq`, `mgG2_add`, `mgG3_connection`: the connection formulas between the
  functions `g₀, g₁, g₂, g₃`.
* `mgG0_eq_series`: the series of `g₀`.
* `mg_monodromy`, `det_sub_mgMonodromy`: the monodromy matrix and its eigenvalues.
* `mgPsi_schwarz`: Schwarz reflection.
-/

@[expose] public section

open Set Complex
open scoped Real ComplexConjugate

namespace RiemannHilbert

variable {α : ℝ}

/-! ### Connection formulas -/

/-- The function `g₁ = G^{2,0}_{0,3} (α, 0; -1/2)`, as a function of `ℓ = log z`. -/
noncomputable def mgG1 (α : ℝ) (ℓ : ℂ) : ℂ := meijerG ![α, 0, -1 / 2] {0, 1} ℓ

/-- The function `g₂ = G^{2,0}_{0,3} (α, -1/2; 0)`, as a function of `ℓ = log z`. -/
noncomputable def mgG2 (α : ℝ) (ℓ : ℂ) : ℂ := meijerG ![α, 0, -1 / 2] {0, 2} ℓ

/-- `2 π i g₂(e^{iπ} z) = g₃(z) - g₃(e^{2πi} z)`. -/
theorem mgG3_sub_eq (α : ℝ) (ℓ : ℂ) :
    2 * π * I * mgG2 α (ℓ + π * I) = mgG3 α ℓ - mgG3 α (ℓ + 2 * π * I) := by
  have h1 := meijerG_eq_sum (![α, 0, -1 / 2] : Fin 3 → ℝ) {0, 2} (ℓ + π * I)
  have h2 : ({0, 2} : Finset (Fin 3))ᶜ = {1} := by decide
  have h3 := expEsymm_card (![α, 0, -1 / 2] : Fin 3 → ℝ) {1}
  have e1 : ℓ + π * I - I * π * ((1 : ℕ) - 2 * (0 : ℕ)) = ℓ := by push_cast; ring
  have e2 : ℓ + π * I - I * π * ((1 : ℕ) - 2 * (1 : ℕ)) = ℓ + 2 * π * I := by push_cast; ring
  have e3 : (((![α, 0, -1 / 2] : Fin 3 → ℝ) 1 : ℝ) : ℂ) = 0 := ofReal_zero
  rw [Finset.card_singleton, Finset.sum_singleton, e3, mul_zero, neg_zero, exp_zero] at h3
  rw [h2, Finset.card_singleton, Finset.sum_singleton, Finset.sum_range_succ,
    Finset.sum_range_one, expEsymm_zero, h3, e1, e2, e3, mul_zero, exp_zero] at h1
  rw [mgG2, mgG3, mgG3]
  linear_combination h1

/-- `-2 π g₁(e^{iπ} z) = g₃(z) + g₃(e^{2πi} z)`. -/
theorem mgG3_add_eq (α : ℝ) (ℓ : ℂ) :
    -(2 * π) * mgG1 α (ℓ + π * I) = mgG3 α ℓ + mgG3 α (ℓ + 2 * π * I) := by
  have h1 := meijerG_eq_sum (![α, 0, -1 / 2] : Fin 3 → ℝ) {0, 1} (ℓ + π * I)
  have h2 : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by decide
  have h3 := expEsymm_card (![α, 0, -1 / 2] : Fin 3 → ℝ) {2}
  have e1 : ℓ + π * I - I * π * ((1 : ℕ) - 2 * (0 : ℕ)) = ℓ := by push_cast; ring
  have e2 : ℓ + π * I - I * π * ((1 : ℕ) - 2 * (1 : ℕ)) = ℓ + 2 * π * I := by push_cast; ring
  have e3 : (((![α, 0, -1 / 2] : Fin 3 → ℝ) 2 : ℝ) : ℂ) = -(1 / 2) := by
    change ((-1 / 2 : ℝ) : ℂ) = _; push_cast; ring
  have e4 : -(2 * π * I * -(1 / 2) : ℂ) = π * I := by ring
  have e5 : exp (I * π * -(1 / 2)) = -I := by
    rw [show I * π * -(1 / 2) = -(π / 2 * I) by ring, exp_neg, exp_pi_div_two_mul_I, inv_I]
  rw [Finset.card_singleton, Finset.sum_singleton, e3, e4, exp_pi_mul_I] at h3
  rw [h2, Finset.card_singleton, Finset.sum_singleton, Finset.sum_range_succ,
    Finset.sum_range_one, expEsymm_zero, h3, e1, e2, e3, e5] at h1
  rw [mgG1, mgG3, mgG3]
  linear_combination I * h1 - (2 * π * meijerG (![α, 0, -1 / 2] : Fin 3 → ℝ) {0, 1} (ℓ + π * I) +
    meijerG (![α, 0, -1 / 2] : Fin 3 → ℝ) Finset.univ ℓ +
      meijerG (![α, 0, -1 / 2] : Fin 3 → ℝ) Finset.univ (ℓ + 2 * π * I)) * I_sq

/-- `4 π² i g₀(z) = g₃(e^{2πi} z) - g₃(e^{-2πi} z)`. -/
theorem mgG3_connection (α : ℝ) (ℓ : ℂ) :
    4 * π ^ 2 * I * mgG0 α ℓ = mgG3 α (ℓ + 2 * π * I) - mgG3 α (ℓ - 2 * π * I) := by
  have h1 := meijerG_eq_sum (![α, 0, -1 / 2] : Fin 3 → ℝ) {0} ℓ
  have h2 : ({0} : Finset (Fin 3))ᶜ = tailSet 2 2 := by decide
  have h3 : ∀ k ≤ 2, (-1) ^ k * expEsymm (![α, 0, -1 / 2] : Fin 3 → ℝ) (tailSet 2 2) k =
      (Polynomial.X ^ 2 - 1 : Polynomial ℂ).coeff (2 - k) := fun k hk ↦ by
    have := expEsymm_muttalibBorodin (r := 2) two_pos α hk
    rwa [muttalibBorodin_two] at this
  have e1 : ℓ - I * π * ((2 : ℕ) - 2 * (0 : ℕ)) = ℓ - 2 * π * I := by push_cast; ring
  have e2 : ℓ - I * π * ((2 : ℕ) - 2 * (2 : ℕ)) = ℓ + 2 * π * I := by push_cast; ring
  have e3 : ∑ j ∈ tailSet 2 2, (((![α, 0, -1 / 2] : Fin 3 → ℝ) j : ℝ) : ℂ) = -(1 / 2) := by
    rw [tailSet_two_two, Finset.sum_pair (by decide)]
    change ((0 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) = _; push_cast; ring
  have e5 : exp (I * π * -(1 / 2)) = -I := by
    rw [show I * π * -(1 / 2) = -(π / 2 * I) by ring, exp_neg, exp_pi_div_two_mul_I, inv_I]
  have e6 : (tailSet 2 2).card = 2 := card_tailSet (by norm_num)
  rw [h2, e6, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    h3 0 (by norm_num), h3 1 (by norm_num), h3 2 le_rfl, e1, e2, e3, e5] at h1
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one] at h1
  norm_num at h1
  rw [mgG0, mgG3, mgG3]
  have h4 : (![α, 0, -(1 / 2)] : Fin 3 → ℝ) = ![α, 0, -1 / 2] := by norm_num
  rw [h4] at h1
  linear_combination -I * h1 + (4 * π ^ 2 * I * meijerG (![α, 0, -1 / 2] : Fin 3 → ℝ) {0} ℓ +
    meijerG (![α, 0, -1 / 2] : Fin 3 → ℝ) Finset.univ (ℓ - 2 * π * I) -
      meijerG (![α, 0, -1 / 2] : Fin 3 → ℝ) Finset.univ (ℓ + 2 * π * I)) * I_sq

/-- `-2 π g₀(z) = g₂(e^{-iπ} z) + g₂(e^{iπ} z)`. -/
theorem mgG2_add (α : ℝ) (ℓ : ℂ) :
    -(2 * π) * mgG0 α ℓ = mgG2 α (ℓ - π * I) + mgG2 α (ℓ + π * I) := by
  have h1 := mgG3_sub_eq α ℓ
  have h2 := mgG3_sub_eq α (ℓ - 2 * π * I)
  have h3 := mgG3_connection α ℓ
  rw [show ℓ - 2 * π * I + π * I = ℓ - π * I by ring, sub_add_cancel] at h2
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine mul_left_cancel₀ hπ ?_
  linear_combination -h1 - h2 - h3

/-- The series of `g₀`. -/
theorem mgG0_eq_series (hα : -1 < α) (ℓ : ℂ) : mgG0 α ℓ = ∑' k : ℕ,
    (-1) ^ k / (k.factorial * Gamma (1 + α + k) * Gamma (3 / 2 + α + k)) *
      exp ((α + k) * ℓ) := by
  have hb := (isMeijerParam_muttalibBorodin (r := 2) hα).lt
  rw [muttalibBorodin_two] at hb
  rw [mgG0, meijerG_singleton_eq_series hb, expSeries]
  refine tsum_congr fun k ↦ ?_
  congr 1
  rw [meijerSeriesCoeff, Fin.prod_univ_three]
  change (-1) ^ k * ((Gamma (1 + α - α + k))⁻¹ * (Gamma (1 + α - ((0 : ℝ) : ℂ) + k))⁻¹ *
    (Gamma (1 + α - ((-1 / 2 : ℝ) : ℂ) + k))⁻¹) = _
  have e1 : (1 + α - α + k : ℂ) = k + 1 := by ring
  have e2 : (1 + α - ((0 : ℝ) : ℂ) + k : ℂ) = 1 + α + k := by push_cast; ring
  have e3 : (1 + α - ((-1 / 2 : ℝ) : ℂ) + k : ℂ) = 3 / 2 + α + k := by push_cast; ring
  rw [e1, e2, e3, Gamma_nat_eq_factorial, div_eq_mul_inv ((-1) ^ k), mul_inv, mul_inv]

/-! ### Monodromy -/

/-- The monodromy matrix, with `p = exp (-4 π i α / 3)`. -/
noncomputable def mgMonodromy (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  mgOmega • !![-exp (-(4 * π * I * α / 3)), 1, 0; exp (4 * π * I * α / 3), 0, 1; 1, 0, 0]

theorem mgMonodromy_eq (α : ℝ) : mgJ1 α * mgJ2 * mgJ3 α = mgMonodromy α := by
  have h1 : exp (-(4 * π * I * α / 3)) * exp (4 * π * I * α / 3) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  rw [mgJ1, mgJ2, mgJ3, mgMonodromy, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  generalize exp (-(4 * π * I * α / 3)) = p at h1 ⊢
  generalize exp (4 * π * I * α / 3) = q at h1 ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- **Monodromy**: continuation of `Ψ` once around the origin, in the negative direction,
starting in the sector which contains the positive axis. -/
theorem mg_monodromy (hα : -1 < α) (ℓ : ℂ) :
    mgWronskian α (mgU α) (ℓ - 2 * π * I) = mgWronskian α (mgU α) ℓ * mgMonodromy α := by
  have h1 := meijerW_monodromy (isMeijerParam_muttalibBorodin (r := 2) hα) ℓ
  have h := meijerJump_two α
  have j1 : meijerJ1 (muttalibBorodin 2 α) = mgJ1 α := congrFun h 1
  have j2 : meijerJ2 2 = mgJ2 := congrFun h 2
  have j3 : meijerJ3 (muttalibBorodin 2 α) = mgJ3 α := congrFun h 0
  rw [j1, j2, j3, mgMonodromy_eq] at h1
  have e : ∀ ℓ, mgWronskian α (mgU α) ℓ = mgSign * meijerW (muttalibBorodin 2 α) 1 ℓ :=
    mgWronskian_eq α 1
  rw [e, e, h1, Matrix.mul_assoc]

/-- **The eigenvalues of the monodromy matrix.** -/
theorem det_sub_mgMonodromy (α : ℝ) (x : ℂ) : (x • 1 - mgMonodromy α).det =
    (x - exp (-(2 * π * I * (2 * α / 3 + 1 / 6)))) * (x - exp (2 * π * I * (α / 3 + 1 / 3))) *
      (x - exp (2 * π * I * (α / 3 - 1 / 6))) := by
  have h0 := mgOmega_pow_three
  have h1 : exp (-(4 * π * I * α / 3)) * (exp (2 * π * I * α / 3)) ^ 2 = 1 := by
    rw [← exp_natCast_mul, ← exp_add, ← exp_zero]; congr 1; push_cast; ring
  have h2 : exp (4 * π * I * α / 3) = (exp (2 * π * I * α / 3)) ^ 2 := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have e1 : exp (-(2 * π * I * (2 * α / 3 + 1 / 6))) = -(mgOmega * exp (-(4 * π * I * α / 3))) := by
    rw [mgOmega, ← exp_add, ← exp_sub_pi_mul_I]; congr 1; ring
  have e2 : exp (2 * π * I * (α / 3 + 1 / 3)) = mgOmega * exp (2 * π * I * α / 3) := by
    rw [mgOmega, ← exp_add]; congr 1; ring
  have e3 : exp (2 * π * I * (α / 3 - 1 / 6)) = -(mgOmega * exp (2 * π * I * α / 3)) := by
    rw [mgOmega, ← exp_add, ← exp_sub_pi_mul_I]; congr 1; ring
  rw [e1, e2, e3, mgMonodromy, h2]
  generalize exp (-(4 * π * I * α / 3)) = p at h1 ⊢
  generalize exp (2 * π * I * α / 3) = q at h1 ⊢
  rw [Matrix.det_fin_three]
  simp
  linear_combination mgOmega ^ 3 * h1

/-! ### Schwarz reflection -/

/-- **Schwarz reflection** for the Meijer-G hard-edge problem. -/
theorem mgPsi_schwarz (α : ℝ) {ζ : ℂ} (hζ : ζ ∈ (mgRHP α).contourᶜ) :
    (mgPsi α (conj ζ)).map conj = Matrix.diagonal ![1, -1, 1] * mgPsi α ζ *
      !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
  have hc : (mgRHP α).contour = (meijerRHP (2 * π / 3) (muttalibBorodin 2 α) 0).contour :=
    congrArg JumpData.contour (mgJumpData_eq α)
  rw [hc] at hζ
  have h1 := meijerPsi_schwarz mg_angle_pos mg_angle_lt (muttalibBorodin 2 α) 0 hζ
  have h2 : ∀ i j, conj (meijerPsi (2 * π / 3) (muttalibBorodin 2 α) (conj ζ) i j) =
      (-1) ^ (i : ℕ) * meijerPsi (2 * π / 3) (muttalibBorodin 2 α) ζ i j.rev := fun i j ↦ by
    have := congrFun (congrFun h1 i) j
    rwa [meijerSign, Matrix.diagonal_mul] at this
  have h3 : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3),
      (M * !![0, 0, 1; 0, 1, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) i j = M i j.rev := by
    intro M i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp
  ext i j
  rw [Matrix.map_apply, h3, Matrix.diagonal_mul, mgPsi_eq, mgPsi_eq, mgSign_mul_apply,
    mgSign_mul_apply, map_mul, h2]
  fin_cases i <;> simp

end RiemannHilbert
