module

public import LocalParametrices.Model.HardEdgePearcey

/-!
# Chapter 22: the expansion at infinity

* `hp_mode_eq`: the formal solution is `(C₀ + A / ζ + B / ζ²) D L E` with a small remainder.
* `det_hpL`: the constant matrix `L` has determinant one.
* `hpPsi_isBigO`: `Ψ (D L E)⁻¹ = 1 + O(1 / ζ)` in all sectors.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The right factor -/

/-- The shifts of `log ζ` which belong to the three columns. -/
noncomputable def hpShift : Fin 3 → ℂ := ![0, 2 * π * I, -(2 * π * I)]

theorem hpShift_eq (k : Fin 3) : hpShift k / 3 = I * hpAngle k := by
  fin_cases k
  · change (0 : ℂ) / 3 = I * ((0 : ℝ) : ℂ); simp
  · change (2 * π * I : ℂ) / 3 = I * ((2 * π / 3 : ℝ) : ℂ); push_cast; ring
  · change -(2 * π * I : ℂ) / 3 = I * ((-(2 * π / 3) : ℝ) : ℂ); push_cast; ring

theorem hpShift_re (k : Fin 3) : (hpShift k).re = 0 := by
  have h := congrArg re (hpShift_eq k)
  rw [mul_comm, re_ofReal_mul, I_re, mul_zero, show (3 : ℂ) = ((3 : ℝ) : ℂ) by push_cast; rfl,
    div_ofReal_re] at h
  linarith

theorem exp_hpShift (k : Fin 3) : exp (hpShift k) = 1 := by
  fin_cases k
  · exact exp_zero
  · exact exp_two_pi_mul_I
  · change exp (-(2 * π * I)) = 1
    rw [exp_neg, exp_two_pi_mul_I, inv_one]

theorem exp_hpShift_div (k : Fin 3) : exp (hpShift k / 3) = hepOmega ^ (k : ℕ) := by
  fin_cases k
  · change exp (0 / 3) = hepOmega ^ 0; simp
  · change exp (2 * π * I / 3) = hepOmega ^ 1; rw [pow_one]; rfl
  · change exp (-(2 * π * I) / 3) = hepOmega ^ 2
    rw [hepOmega, ← exp_natCast_mul, show ((2 : ℕ) : ℂ) * (2 * π * I / 3) =
      -(2 * π * I) / 3 + 2 * π * I by push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one]

theorem hpTheta_eq (σ : ℝ) (k : Fin 3) {ζ : ℂ} (h : ζ ≠ 0) :
    hpTheta σ k ζ = hepTheta σ (log ζ + hpShift k) := by
  have h1 : exp ((log ζ + hpShift k) / 3) = hepOmega ^ (k : ℕ) * ζ ^ (1 / 3 : ℂ) := by
    rw [cpow_def_of_ne_zero h, ← exp_hpShift_div, ← exp_add]; congr 1; ring
  have h2 : exp (2 * (log ζ + hpShift k) / 3) = hepOmega ^ (2 * (k : ℕ)) * ζ ^ (2 / 3 : ℂ) := by
    rw [cpow_def_of_ne_zero h, mul_comm 2 (k : ℕ), pow_mul, ← exp_hpShift_div, sq, ← exp_add,
      ← exp_add]
    congr 1; ring
  rw [hepTheta, h1, h2, hpTheta]; ring

/-- The common constant `exp (i π / 6) / √3`. -/
noncomputable def hpKappa : ℂ := exp (I * π / 6) / √3

/-- The first entry of the columns, without the exponential. -/
noncomputable def hpLead (α : ℝ) (k : Fin 3) (ℓ : ℂ) : ℂ :=
  exp ((2 - α) / 3 * ℓ) * exp ((α - 1) * (ℓ + hpShift k) / 3)

/-- The root `ζ^(-1/3)` of the sheet `k`. -/
noncomputable def hpRoot (k : Fin 3) (ℓ : ℂ) : ℂ := exp (-((ℓ + hpShift k) / 3))

theorem hpRoot_pow_three (k : Fin 3) (ℓ : ℂ) : hpRoot k ℓ ^ 3 = (exp ℓ)⁻¹ := by
  rw [hpRoot, ← exp_natCast_mul, show ((3 : ℕ) : ℂ) * -((ℓ + hpShift k) / 3) = -(ℓ + hpShift k) by
    push_cast; ring, exp_neg, exp_add, exp_hpShift, mul_one]

theorem norm_hpRoot (k : Fin 3) (ℓ : ℂ) : ‖hpRoot k ℓ‖ = Real.exp (-(ℓ.re / 3)) := by
  rw [hpRoot, norm_exp]; congr 1
  rw [neg_re, show (3 : ℂ) = ((3 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re, add_re, hpShift_re,
    add_zero]

theorem hpLead_mul (α : ℝ) (k : Fin 3) (ℓ : ℂ) (m : ℕ) : hpLead α k ℓ * hpRoot k ℓ ^ m =
    exp ((1 - m) * ℓ / 3) * exp (I * hpAngle k * (α - 1 - m)) := by
  rw [← hpShift_eq, hpLead, hpRoot, ← exp_natCast_mul, ← exp_add, ← exp_add, ← exp_add]
  congr 1; ring

theorem norm_hpLead (α : ℝ) (k : Fin 3) (ℓ : ℂ) : ‖hpLead α k ℓ‖ = Real.exp (ℓ.re / 3) := by
  have h := hpLead_mul α k ℓ 0
  rw [pow_zero, mul_one] at h
  rw [h, norm_mul, norm_exp, norm_exp, ← Real.exp_add]
  congr 1
  have h1 : ((1 - ((0 : ℕ) : ℂ)) * ℓ / 3).re = ℓ.re / 3 := by
    rw [show (1 - ((0 : ℕ) : ℂ)) * ℓ / 3 = ((1 / 3 : ℝ) : ℂ) * ℓ by push_cast; ring, re_ofReal_mul]
    ring
  have h2 : (I * hpAngle k * (α - 1 - ((0 : ℕ) : ℂ))).re = 0 := by
    rw [show I * hpAngle k * (α - 1 - ((0 : ℕ) : ℂ)) = ((hpAngle k * (α - 1) : ℝ) : ℂ) * I by
      push_cast; ring, re_ofReal_mul, I_re, mul_zero]
  rw [h1, h2, add_zero]

theorem hpD_eq {ζ : ℂ} (h : ζ ≠ 0) :
    hpD ζ = Matrix.diagonal fun m : Fin 3 ↦ exp ((1 - (m : ℕ)) * log ζ / 3) := by
  rw [hpD]; congr 1; funext m
  fin_cases m
  · change ζ ^ (1 / 3 : ℂ) = exp ((1 - ((0 : ℕ) : ℂ)) * log ζ / 3)
    rw [cpow_def_of_ne_zero h]; congr 1; push_cast; ring
  · change 1 = exp ((1 - ((1 : ℕ) : ℂ)) * log ζ / 3)
    simp
  · change ζ ^ (-1 / 3 : ℂ) = exp ((1 - ((2 : ℕ) : ℂ)) * log ζ / 3)
    rw [cpow_def_of_ne_zero h]; congr 1; push_cast; ring

/-- The entries of the right factor. -/
theorem hpRight_apply (α σ : ℝ) {ζ : ℂ} (h : ζ ≠ 0) (m k : Fin 3) :
    (hpD ζ * hpL α * hpE σ ζ) m k = hpKappa * (-1) ^ (m : ℕ) *
      (hpLead α k (log ζ) * hpRoot k (log ζ) ^ (m : ℕ)) *
        exp (hepTheta σ (log ζ + hpShift k)) := by
  rw [hpE, Matrix.mul_diagonal, hpD_eq h, Matrix.diagonal_mul, hpL, Matrix.of_apply,
    hpTheta_eq σ k h, hpLead_mul, hpKappa]
  ring

/-- **The determinant of `L`.** -/
theorem det_hpL (α : ℝ) : (hpL α).det = 1 := by
  set A := exp (I * (2 * π / 3) * (α - 1))
  have hA : A * exp (-(I * (2 * π / 3) * (α - 1))) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  set A' := exp (-(I * (2 * π / 3) * (α - 1)))
  have hω := hepOmega_pow_three
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h30 : ((√3 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h3; norm_num at h3
  have e : hpL α = hpKappa • !![1, A, A'; -1, -(A * hepOmega ^ 2), -(A' * hepOmega);
      1, A * hepOmega, A' * hepOmega ^ 2] := by
    have w1 : hepOmega ^ 2 = exp (-(I * (2 * π / 3))) := by
      rw [hepOmega, ← exp_natCast_mul, ← mul_one (exp (-_)), ← exp_two_pi_mul_I, ← exp_add]
      congr 1; push_cast; ring
    have w2 : hepOmega = exp (-(2 * (I * (2 * π / 3)))) := by
      rw [hepOmega, ← mul_one (exp (-_)), ← exp_two_pi_mul_I, ← exp_add]
      congr 1; ring
    have w3 : hepOmega = exp (I * (2 * π / 3)) := by rw [hepOmega]; congr 1; ring
    have c1 : A * hepOmega ^ 2 = exp (I * (2 * π / 3) * (α - 1 - 1)) := by
      rw [w1, ← exp_add]; congr 1; ring
    have c2 : A * hepOmega = exp (I * (2 * π / 3) * (α - 1 - 2)) := by
      rw [w2, ← exp_add]; congr 1; ring
    have c3 : A' * hepOmega = exp (I * -(2 * π / 3) * (α - 1 - 1)) := by
      rw [w3, ← exp_add]; congr 1; ring
    have c4 : A' * hepOmega ^ 2 = exp (I * -(2 * π / 3) * (α - 1 - 2)) := by
      rw [w3, ← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
    have c5 : A' = exp (I * -(2 * π / 3) * (α - 1)) := by
      change exp _ = exp _; congr 1; ring
    rw [c1, c2, c3, c4, c5]
    ext m k
    fin_cases m <;> fin_cases k <;> simp [hpL, hpKappa, hpAngle, A]
  have hκ : hpKappa ^ 3 = I / (√3 * 3) := by
    rw [hpKappa, div_pow, ← exp_natCast_mul, show ((3 : ℕ) : ℂ) * (I * π / 6) = π / 2 * I by
      push_cast; ring, exp_pi_div_two_mul_I, pow_succ, h3]; ring
  have h4 : hepOmega - hepOmega ^ 2 = √3 * I := by
    rw [hepOmega_eq]
    push_cast
    linear_combination (-1 / 4 * (√3 : ℂ) ^ 2) * I_sq + 1 / 4 * h3
  rw [e, Matrix.det_smul, Fintype.card_fin, hκ, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h5 : hepOmega ^ 4 = hepOmega := by rw [pow_succ, hω, one_mul]
  have h6 : I / (√3 * 3) * (3 * -(√3 * I)) = 1 := by
    field_simp; rw [I_sq]; ring
  refine Eq.trans ?_ h6
  rw [← h4]
  congr 1
  linear_combination (-3 * hepOmega + 3 * hepOmega ^ 2) * hA - A * A' * h5

/-! ### The formal solution -/

/-- The coefficients of the formal solution. -/
noncomputable def hpCoeff (α σ : ℝ) (S : Polynomial ℂ) (j l : ℕ) : ℂ := (hepS σ α S j).coeff l

/-- The coefficient of `1 / ζ`. -/
noncomputable def hpA (s : ℕ → ℕ → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![s 0 3, -s 0 4, s 0 5; -s 1 2, s 1 3, -s 1 4; s 2 1, -s 2 2, s 2 3]

/-- The coefficient of `1 / ζ²`. -/
noncomputable def hpB (s : ℕ → ℕ → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; -s 1 5, 0, 0; s 2 4, -s 2 5, 0]

theorem exists_hepS_remainder (α σ : ℝ) (S : Polynomial ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin 3,
    ∀ u : ℂ, ‖u‖ ≤ 1 → ‖(hepS σ α S j).eval u -
      ∑ l ∈ Finset.range 6, hpCoeff α σ S j l * u ^ l‖ ≤ C * ‖u‖ ^ 6 := by
  have h : ∀ j : Fin 3, ∃ C : ℝ, ∀ u : ℂ, ‖u‖ ≤ 1 → ‖(hepS σ α S j).eval u -
      ∑ l ∈ Finset.range 6, hpCoeff α σ S j l * u ^ l‖ ≤ C * ‖u‖ ^ 6 := by
    intro j
    set P := hepS σ α S j
    have h1 : Polynomial.X ^ 6 ∣ P - ∑ l ∈ Finset.range 6,
        Polynomial.C (P.coeff l) * Polynomial.X ^ l := by
      refine Polynomial.X_pow_dvd_iff.2 fun d hd ↦ ?_
      rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hd), sub_self]
    obtain ⟨Q, hQ⟩ := h1
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      Q.differentiable.continuous.continuousOn
    refine ⟨C, fun u hu ↦ ?_⟩
    have h2 := congrArg (Polynomial.eval u) hQ
    simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h2
    change ‖P.eval u - ∑ l ∈ Finset.range 6, P.coeff l * u ^ l‖ ≤ _
    rw [h2, norm_mul, norm_pow, mul_comm]
    gcongr
    exact hC u (by simpa using hu)
  choose C hC using h
  refine ⟨∑ j, |C j|, by positivity, fun j u hu ↦ (hC j u hu).trans ?_⟩
  gcongr
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun s ↦ |C s|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))

theorem hpCoeff_zero {α σ : ℝ} {S : Polynomial ℂ} (hS : IsHepSeries σ α 8 S) (j : Fin 3) :
    hpCoeff α σ S j 0 = 1 := by
  have h1 : (hepS σ α S 1).coeff 0 = 1 := by rw [hepS, coeff_hepT_zero]; exact hS.zero
  fin_cases j
  · exact hS.zero
  · exact h1
  · change (hepS σ α S 2).coeff 0 = 1
    rw [hepS, coeff_hepT_zero, h1]

theorem hpCoeff_one_one {α σ : ℝ} {S : Polynomial ℂ} (hS : IsHepSeries σ α 8 S) :
    hpCoeff α σ S 1 1 = hepD1 σ α - σ / 3 := by
  rw [hpCoeff, hepS, coeff_hepT_one, hepS, hS.zero, hS.one]; ring

theorem hpFactor_mul_const (α σ : ℝ) (ℓ : ℂ) :
    hpFactor α σ ℓ * hepConst σ = hpKappa * exp ((2 - α) / 3 * ℓ) := by
  have h1 : (√(2 * π / 3) : ℝ) = √(2 * π) / √3 := Real.sqrt_div (by positivity) _
  have h2 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h4 : ((Real.exp (σ ^ 2 / 6) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h5 : exp (I * π / 6) = (exp (-(I * π / 6)))⁻¹ := by rw [exp_neg, inv_inv]
  have h6 := exp_ne_zero (-(I * π / 6))
  rw [hpFactor, hepConst, hpKappa, h1, h5, ofReal_mul, ofReal_div]
  field_simp

/-- **The formal solution**, with the remainder of the polynomial. -/
theorem hp_mode_eq {α σ : ℝ} {S : Polynomial ℂ} (hS : IsHepSeries σ α 8 S) {ζ : ℂ} (h : ζ ≠ 0)
    (j k : Fin 3) :
    hpFactor α σ (log ζ) * ((-1) ^ (j : ℕ) * (hepConst σ *
      hepMode α σ S j (log ζ + hpShift k))) =
    ((hpC0 α σ + ζ⁻¹ • hpA (hpCoeff α σ S) + ζ⁻¹ ^ 2 • hpB (hpCoeff α σ S)) *
      (hpD ζ * hpL α * hpE σ ζ)) j k +
    hpKappa * (-1) ^ (j : ℕ) * (hpLead α k (log ζ) * hpRoot k (log ζ) ^ (j : ℕ)) *
      exp (hepTheta σ (log ζ + hpShift k)) *
        ((hepS σ α S j).eval (hpRoot k (log ζ)) -
          ∑ l ∈ Finset.range 6, hpCoeff α σ S j l * hpRoot k (log ζ) ^ l) := by
  have h1 : hpFactor α σ (log ζ) * ((-1) ^ (j : ℕ) * (hepConst σ *
      hepMode α σ S j (log ζ + hpShift k))) = hpKappa * (-1) ^ (j : ℕ) *
      (hpLead α k (log ζ) * hpRoot k (log ζ) ^ (j : ℕ)) *
      exp (hepTheta σ (log ζ + hpShift k)) * (hepS σ α S j).eval (hpRoot k (log ζ)) := by
    have h2 : exp ((α - 1 - (j : ℕ)) * (log ζ + hpShift k) / 3) =
        exp ((α - 1) * (log ζ + hpShift k) / 3) * hpRoot k (log ζ) ^ (j : ℕ) := by
      rw [hpRoot, ← exp_natCast_mul, ← exp_add]; congr 1; ring
    rw [hepMode, h2, hpLead]
    change _ = _ * (hepS σ α S j).eval (exp (-((log ζ + hpShift k) / 3)))
    linear_combination (-1) ^ (j : ℕ) * (exp (hepTheta σ (log ζ + hpShift k)) *
      (exp ((α - 1) * (log ζ + hpShift k) / 3) * hpRoot k (log ζ) ^ (j : ℕ)) *
      (hepS σ α S j).eval (exp (-((log ζ + hpShift k) / 3)))) * hpFactor_mul_const α σ (log ζ)
  rw [h1, mul_sub, add_sub_left_comm, left_eq_add, sub_eq_zero, eq_comm, Matrix.mul_apply,
    Fin.sum_univ_three, hpRight_apply α σ h, hpRight_apply α σ h, hpRight_apply α σ h]
  have h3 : ζ⁻¹ = hpRoot k (log ζ) ^ 3 := by rw [hpRoot_pow_three, exp_log h]
  have s0 := hpCoeff_zero hS
  have s1 := hpCoeff_one_one hS
  have s2 : hpCoeff α σ S 0 1 = hepD1 σ α := hS.one
  have s3 : hpCoeff α σ S 0 2 = hepD2 σ α := hS.two
  rw [h3]
  set u := hpRoot k (log ζ)
  fin_cases j
  · have := s0 0
    simp only [Fin.val_zero] at this
    simp [hpC0, hpA, hpB, Finset.sum_range_succ, this, s2, s3]
    ring
  · have := s0 1
    simp only [Fin.val_one] at this
    simp [hpC0, hpA, hpB, Finset.sum_range_succ, this, s1]
    ring
  · have := s0 2
    simp only [Fin.val_two] at this
    simp [hpC0, hpA, hpB, Finset.sum_range_succ, this]
    ring

/-! ### The error in each sector -/

theorem exists_hpCol_sub_le {α σ : ℝ} {S : Polynomial ℂ} (hS : IsHepSeries σ α 8 S) :
    ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧ ∀ s k : Fin 3, ∀ ζ ∈ sector (sectorLo (meijerAngle (π / 3)) s)
      (meijerAngle (π / 3) s), T ≤ (log ζ).re → ∀ j : Fin 3,
        ‖hpCol σ s k (α - (j : ℕ)) (log ζ) - hepConst σ * hepMode α σ S j (log ζ + hpShift k)‖ ≤
          C * hepSize α σ j (log ζ + hpShift k) (log ζ).re := by
  obtain ⟨C₁, T₁, hC₁, hT₁, h₁⟩ := exists_hepP_sub_le hS
  obtain ⟨C₂, T₂, hC₂, hT₂, h₂⟩ := exists_hepN_sub_le hS
  obtain ⟨C₃, T₃, hC₃, hT₃, h₃⟩ := exists_hepV_sub_le hS
  have hπ := Real.pi_pos
  refine ⟨C₁ + C₂ + C₃, T₁ + T₂ + T₃, by positivity, by positivity, fun s k ζ hζ hT j ↦ ?_⟩
  have hsz : ∀ x : ℂ, 0 ≤ hepSize α σ j x (log ζ).re := fun x ↦ by unfold hepSize; positivity
  have p0 : |(log ζ).im| ≤ 3 * π / 2 → ‖hepP (α - (j : ℕ)) σ (log ζ) -
      hepConst σ * hepMode α σ S j (log ζ + 0)‖ ≤
        (C₁ + C₂ + C₃) * hepSize α σ j (log ζ + 0) (log ζ).re := fun h ↦ by
    rw [add_zero]
    refine (h₁ _ h (by linarith) j).trans (mul_le_mul_of_nonneg_right (by linarith) (hsz _))
  have pu : -π ≤ (log ζ).im → (log ζ).im ≤ π / 3 → ‖hepV (α - (j : ℕ)) σ (π * I) (exp (log ζ)) -
      hepConst σ * hepMode α σ S j (log ζ + 2 * π * I)‖ ≤
        (C₁ + C₂ + C₃) * hepSize α σ j (log ζ + 2 * π * I) (log ζ).re := fun h h' ↦ by
    have := h₃ 1 (Or.inl rfl) (log ζ) (by linarith) (by linarith) (by linarith) j
    rw [ofReal_one, one_mul, ← mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (hsz _))
  have pl : -(π / 3) ≤ (log ζ).im → (log ζ).im ≤ π →
      ‖hepV (α - (j : ℕ)) σ (-(π * I)) (exp (log ζ)) -
      hepConst σ * hepMode α σ S j (log ζ + -(2 * π * I))‖ ≤
        (C₁ + C₂ + C₃) * hepSize α σ j (log ζ + -(2 * π * I)) (log ζ).re := fun h h' ↦ by
    have := h₃ (-1) (Or.inr rfl) (log ζ) (by linarith) (by linarith) (by linarith) j
    rw [show ((-1 : ℝ) : ℂ) * π * I = -(π * I) by push_cast; ring,
      show 2 * -(π * I) = -(2 * π * I) by ring] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (hsz _))
  have im1 : (log ζ - π * I).im = (log ζ).im - π := by simp
  have im2 : (log ζ - -(π * I)).im = (log ζ).im + π := by simp
  obtain ⟨⟨r1, -⟩, r2, -⟩ := hp_shift_facts
  have n1 : 0 ≤ (log ζ).im → (log ζ).im ≤ π → ‖hepN (α - (j : ℕ)) σ (π * I) (log ζ) -
      hepConst σ * hepMode α σ S j (log ζ + 2 * π * I)‖ ≤
        (C₁ + C₂ + C₃) * hepSize α σ j (log ζ + 2 * π * I) (log ζ).re := fun h h' ↦ by
    have := h₂ (π * I) r1 exp_pi_mul_I (log ζ)
      (by rw [im1, abs_le]; constructor <;> linarith) (by linarith) j
    rw [← mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (hsz _))
  have n2 : (log ζ).im ≤ 0 → -π ≤ (log ζ).im → ‖hepN (α - (j : ℕ)) σ (-(π * I)) (log ζ) -
      hepConst σ * hepMode α σ S j (log ζ + -(2 * π * I))‖ ≤
        (C₁ + C₂ + C₃) * hepSize α σ j (log ζ + -(2 * π * I)) (log ζ).re := fun h h' ↦ by
    have := h₂ (-(π * I)) r2 exp_neg_pi_mul_I (log ζ)
      (by rw [im2, abs_le]; constructor <;> linarith) (by linarith) j
    rw [show 2 * -(π * I) = -(2 * π * I) by ring] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (hsz _))
  have b1 := neg_pi_lt_arg ζ
  have b2 := arg_le_pi ζ
  rw [← log_im] at b1 b2
  have b3 : |(log ζ).im| ≤ 3 * π / 2 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨-, lo, hi⟩ := hζ
  rw [← log_im] at lo hi
  fin_cases s
  · change (log ζ).im < -(π / 3) at hi
    fin_cases k
    · exact p0 b3
    · exact pu b1.le (by linarith)
    · exact n2 (by linarith) b1.le
  · change -(π / 3) < (log ζ).im at lo
    change (log ζ).im < π / 3 at hi
    fin_cases k
    · exact p0 b3
    · exact pu b1.le hi.le
    · exact pl lo.le b2
  · change π / 3 < (log ζ).im at lo
    fin_cases k
    · exact p0 b3
    · exact n1 (by linarith) b2
    · exact pl (by linarith) b2

/-- **The error in each sector**, before the normalization. -/
theorem exists_hp_error {α σ : ℝ} {S : Polynomial ℂ} (hS : IsHepSeries σ α 8 S) :
    ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧ ∀ s : Fin 3, ∀ ζ ∈ sector (sectorLo (meijerAngle (π / 3)) s)
      (meijerAngle (π / 3) s), T ≤ (log ζ).re → ∀ j k : Fin 3, ‖hpW α σ s (log ζ) j k -
        ((hpC0 α σ + ζ⁻¹ • hpA (hpCoeff α σ S) + ζ⁻¹ ^ 2 • hpB (hpCoeff α σ S)) *
          (hpD ζ * hpL α * hpE σ ζ)) j k‖ ≤
        C * Real.exp (hepTheta σ (log ζ + hpShift k)).re * Real.exp (-(5 * (log ζ).re / 3)) := by
  obtain ⟨C, T, hC, hT, h⟩ := exists_hpCol_sub_le hS
  obtain ⟨C', hC', h'⟩ := exists_hepS_remainder α σ S
  set c : ℂ := exp (-(I * π / 6)) * √(2 * π) * Real.exp (σ ^ 2 / 6)
  refine ⟨‖c⁻¹‖ * C + ‖hpKappa‖ * C', T, by positivity, hT, fun s ζ hζ hre j k ↦ ?_⟩
  have h0 := hT.trans hre
  have hF : ‖hpFactor α σ (log ζ)‖ = ‖c⁻¹‖ * Real.exp ((2 - α) / 3 * (log ζ).re) := by
    change ‖_ / c‖ = _
    rw [div_eq_inv_mul, norm_mul, norm_exp, show (2 - (α : ℂ)) / 3 = (((2 - α) / 3 : ℝ) : ℂ) by
      push_cast; ring, re_ofReal_mul]
  have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have hs : ∀ n : ℕ, ‖((-1 : ℂ)) ^ n‖ = 1 := fun n ↦ by rw [norm_pow, norm_neg, norm_one, one_pow]
  have e : hpW α σ s (log ζ) j k -
        ((hpC0 α σ + ζ⁻¹ • hpA (hpCoeff α σ S) + ζ⁻¹ ^ 2 • hpB (hpCoeff α σ S)) *
          (hpD ζ * hpL α * hpE σ ζ)) j k =
      hpFactor α σ (log ζ) * ((-1) ^ (j : ℕ) * (hpCol σ s k (α - (j : ℕ)) (log ζ) -
        hepConst σ * hepMode α σ S j (log ζ + hpShift k))) +
      hpKappa * (-1) ^ (j : ℕ) * (hpLead α k (log ζ) * hpRoot k (log ζ) ^ (j : ℕ)) *
      exp (hepTheta σ (log ζ + hpShift k)) *
        ((hepS σ α S j).eval (hpRoot k (log ζ)) -
          ∑ l ∈ Finset.range 6, hpCoeff α σ S j l * hpRoot k (log ζ) ^ l) := by
    have := hp_mode_eq hS hζ.1 j k
    rw [hpW, Matrix.of_apply]
    linear_combination this
  have hu : ‖hpRoot k (log ζ)‖ ≤ 1 := by
    rw [norm_hpRoot, Real.exp_le_one_iff]; linarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul, add_mul]
  refine add_le_add ?_ ?_
  · rw [norm_mul, norm_mul, hs, one_mul, hF]
    calc _ ≤ ‖c⁻¹‖ * Real.exp ((2 - α) / 3 * (log ζ).re) *
          (C * hepSize α σ j (log ζ + hpShift k) (log ζ).re) := by gcongr; exact h s k ζ hζ hre j
      _ = ‖c⁻¹‖ * C * Real.exp (hepTheta σ (log ζ + hpShift k)).re *
          (Real.exp ((2 - α) / 3 * (log ζ).re) *
            Real.exp ((α - 7 - (j : ℕ)) * (log ζ).re / 3)) := by rw [hepSize]; ring
      _ ≤ _ := by
        rw [← Real.exp_add]
        gcongr
        nlinarith
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, hs, mul_one, norm_mul, norm_hpLead, norm_pow,
      norm_exp]
    calc _ ≤ ‖hpKappa‖ * (Real.exp ((log ζ).re / 3) * 1) *
          Real.exp (hepTheta σ (log ζ + hpShift k)).re * (C' * ‖hpRoot k (log ζ)‖ ^ 6) := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg _) hu
          · exact h' j _ hu
      _ = ‖hpKappa‖ * C' * Real.exp (hepTheta σ (log ζ + hpShift k)).re *
          (Real.exp ((log ζ).re / 3) * Real.exp (-((log ζ).re / 3)) ^ 6) := by
          rw [norm_hpRoot]; ring
      _ = _ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 2; push_cast; ring

/-! ### Normalization -/

theorem det_hpC0 (α σ : ℝ) : (hpC0 α σ).det = 1 := by
  simp [hpC0, Matrix.det_fin_three]

theorem isUnit_det_hpC0 (α σ : ℝ) : IsUnit (hpC0 α σ).det := by rw [det_hpC0]; exact isUnit_one

theorem hpD_mul_inv {ζ : ℂ} (h : ζ ≠ 0) :
    (hpD ζ)⁻¹ = Matrix.diagonal fun m : Fin 3 ↦ exp (-((1 - (m : ℕ)) * log ζ / 3)) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [hpD_eq h, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext m
  rw [← exp_add, neg_add_cancel, exp_zero]

theorem hpE_inv (σ : ℝ) (ζ : ℂ) :
    (hpE σ ζ)⁻¹ = Matrix.diagonal fun k : Fin 3 ↦ exp (-hpTheta σ k ζ) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [hpE, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext m
  rw [← exp_add, neg_add_cancel, exp_zero]

theorem det_hpE (σ : ℝ) (ζ : ℂ) : (hpE σ ζ).det = 1 := by
  rw [hpE, Matrix.det_diagonal, ← exp_sum, Fin.sum_univ_three]
  have h1 : hpTheta σ 0 ζ + hpTheta σ 1 ζ + hpTheta σ 2 ζ = 0 := by
    change -(3 / 2) * hepOmega ^ (2 * 0) * _ + σ * hepOmega ^ 0 * _ +
      (-(3 / 2) * hepOmega ^ (2 * 1) * _ + σ * hepOmega ^ 1 * _) +
      (-(3 / 2) * hepOmega ^ (2 * 2) * _ + σ * hepOmega ^ 2 * _) = 0
    linear_combination (-(3 / 2) * ζ ^ (2 / 3 : ℂ) + σ * ζ ^ (1 / 3 : ℂ)) * hepOmega_sum -
      3 / 2 * ζ ^ (2 / 3 : ℂ) * hepOmega * hepOmega_pow_three
  rw [h1, exp_zero]

theorem det_hpD {ζ : ℂ} (h : ζ ≠ 0) : (hpD ζ).det = 1 := by
  rw [hpD_eq h, Matrix.det_diagonal, ← exp_sum, Fin.sum_univ_three]
  convert exp_zero using 2
  change (1 - ((0 : ℕ) : ℂ)) * log ζ / 3 + (1 - ((1 : ℕ) : ℂ)) * log ζ / 3 +
    (1 - ((2 : ℕ) : ℂ)) * log ζ / 3 = 0
  push_cast; ring

theorem det_hpRight (α σ : ℝ) {ζ : ℂ} (h : ζ ≠ 0) : (hpD ζ * hpL α * hpE σ ζ).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, det_hpL, det_hpD h, det_hpE σ ζ, one_mul, one_mul]

theorem isUnit_det_hpRight (α σ : ℝ) {ζ : ℂ} (h : ζ ≠ 0) :
    IsUnit (hpD ζ * hpL α * hpE σ ζ).det := by rw [det_hpRight α σ h]; exact isUnit_one

theorem norm_hpRight_inv_le (α σ : ℝ) {ζ : ℂ} (h : ζ ≠ 0) (h1 : 0 ≤ (log ζ).re) (k m : Fin 3) :
    ‖(hpD ζ * hpL α * hpE σ ζ)⁻¹ k m‖ ≤ ‖(hpL α)⁻¹ k m‖ *
      Real.exp (-(hepTheta σ (log ζ + hpShift k)).re) * Real.exp ((log ζ).re / 3) := by
  have hm : ((m : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 m.isLt
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hpE_inv, hpD_mul_inv h, Matrix.diagonal_mul,
    Matrix.mul_diagonal, norm_mul, norm_mul, norm_exp, norm_exp, hpTheta_eq σ k h, neg_re,
    show -((1 - ((m : ℕ) : ℂ)) * log ζ / 3) = ((-((1 - (m : ℕ)) / 3) : ℝ) : ℂ) * log ζ by
      push_cast; ring, re_ofReal_mul]
  rw [← mul_assoc, mul_comm (Real.exp _)]
  gcongr
  nlinarith

theorem hp_normalized (α σ : ℝ) {ζ : ℂ} (h : ζ ≠ 0) (W A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (hpC0 α σ)⁻¹ * W * (hpD ζ * hpL α * hpE σ ζ)⁻¹ - 1 = (hpC0 α σ)⁻¹ *
      (ζ⁻¹ • A + ζ⁻¹ ^ 2 • B + (W - (hpC0 α σ + ζ⁻¹ • A + ζ⁻¹ ^ 2 • B) *
        (hpD ζ * hpL α * hpE σ ζ)) * (hpD ζ * hpL α * hpE σ ζ)⁻¹) := by
  have h3 := Matrix.nonsing_inv_mul _ (isUnit_det_hpC0 α σ)
  rw [Matrix.sub_mul, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_det_hpRight α σ h)]
  simp only [Matrix.mul_add, Matrix.mul_sub, h3, Matrix.mul_assoc]
  abel

/-- **The asymptotics of the solution at infinity.** -/
theorem hpPsi_isBigO (α σ : ℝ) :
    (fun z ↦ ((hpRHP α σ).leftFactor z)⁻¹ * hpPsi α σ z * ((hpRHP α σ).rightFactor z)⁻¹ -
      (hpRHP α σ).expansion z) =O[(hpRHP α σ).atInfinity] fun z ↦ ‖z‖ ^ (-(hpRHP α σ).decay) := by
  obtain ⟨S, hS⟩ := exists_isHepSeries (σ : ℂ) α 8
  obtain ⟨C, T, hC, hT, h2⟩ := exists_hp_error hS
  set A := hpA (hpCoeff α σ S)
  set B := hpB (hpCoeff α σ S)
  -- it is enough to consider one sector
  suffices h : ∀ s : Fin 3, (fun z ↦ (hpC0 α σ)⁻¹ * hpW α σ s (log z) *
      (hpD z * hpL α * hpE σ z)⁻¹ - 1) =O[cobounded ℂ ⊓
        𝓟 (sector (sectorLo (meijerAngle (π / 3)) s) (meijerAngle (π / 3) s))]
          fun z ↦ ‖z‖ ^ (-1 : ℝ) by
    choose c hc using fun s ↦ (h s).bound
    refine .of_bound (∑ s, |c s|) ?_
    have h2 := eventually_all.2 fun s ↦ eventually_inf_principal.1 (hc s)
    refine eventually_inf_principal.2 ?_
    filter_upwards [h2] with z hz hzc
    obtain ⟨h3, s, h4⟩ := hp_isSectorAngles.exists_sector (fun _ ↦ rfl) hzc
    change ‖(1 : Matrix (Fin 3) (Fin 3) ℂ)⁻¹ * hpPsi α σ z * (hpD z * hpL α * hpE σ z)⁻¹ - 1‖ ≤
      _ * ‖‖z‖ ^ (-1 : ℝ)‖
    rw [inv_one, one_mul, hpPsi_eq ⟨h3, h4⟩]
    refine (hz s ⟨h3, h4⟩).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun s ↦ |c s|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s))
  intro s
  set l := cobounded ℂ ⊓ 𝓟 (sector (sectorLo (meijerAngle (π / 3)) s) (meijerAngle (π / 3) s))
  have hev : ∀ᶠ z in l, z ∈ sector (sectorLo (meijerAngle (π / 3)) s) (meijerAngle (π / 3) s) ∧
      T ≤ (log z).re := by
    refine (eventually_inf_principal.2 (.of_forall fun _ h ↦ h)).and ?_
    refine Eventually.filter_mono inf_le_left ?_
    simp only [log_re]
    exact (Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop).eventually_ge_atTop T
  have hpow : ∀ z : ℂ, z ≠ 0 → ‖z‖ ^ (-1 : ℝ) = Real.exp (-(log z).re) := fun z hz ↦ by
    rw [Real.rpow_neg_one, Real.exp_neg, log_re, Real.exp_log (norm_pos_iff.2 hz)]
  have hinv : ∀ z : ℂ, z ≠ 0 → ‖z⁻¹‖ = Real.exp (-(log z).re) := fun z hz ↦ by
    rw [← hpow z hz, norm_inv, Real.rpow_neg_one]
  refine (isBigO_matrix fun i k ↦ ?_).congr' (hev.mono fun z hz ↦ (hp_normalized α σ hz.1.1
    (hpW α σ s (log z)) A B).symm) .rfl
  simp only [Matrix.mul_apply (M := (hpC0 α σ)⁻¹), Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine .fun_sum fun j _ ↦ IsBigO.const_mul_left (IsBigO.add (IsBigO.add ?_ ?_) ?_) _
  · refine .of_bound ‖A j k‖ ?_
    filter_upwards [hev] with z hz
    rw [hpow z hz.1.1, norm_mul, hinv z hz.1.1, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  · refine .of_bound ‖B j k‖ ?_
    filter_upwards [hev] with z hz
    have h3 : Real.exp (-(log z).re) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith [hz.2]
    rw [hpow z hz.1.1, norm_mul, norm_pow, hinv z hz.1.1, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm]
    gcongr
    exact pow_le_of_le_one (Real.exp_pos _).le h3 two_ne_zero
  · simp only [Matrix.mul_apply (N := (_ * _)⁻¹)]
    refine .fun_sum fun m _ ↦ .of_bound (C * ‖(hpL α)⁻¹ m k‖) ?_
    filter_upwards [hev] with z ⟨hz, hzR⟩
    have h0 := hT.trans hzR
    have h3 := h2 s z hz hzR j m
    have h4 := norm_hpRight_inv_le α σ hz.1 h0 m k
    rw [norm_mul, hpow z hz.1, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul h3 h4 (norm_nonneg _) (by positivity)).trans ?_
    calc _ = C * ‖(hpL α)⁻¹ m k‖ * (Real.exp (hepTheta σ (log z + hpShift m)).re *
          Real.exp (-(hepTheta σ (log z + hpShift m)).re) *
          (Real.exp (-(5 * (log z).re / 3)) * Real.exp ((log z).re / 3))) := by ring
      _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        gcongr
        linarith

end RiemannHilbert
