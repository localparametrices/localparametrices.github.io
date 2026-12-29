module

public import LocalParametrices.Model.Bessel
public import LocalParametrices.SpecialFunctions.Hankel

/-!
# Chapter 2: the Bessel parametrix in terms of Hankel functions

`besselPsiHankel α` is the explicit solution exactly as the chapter prints it: `I_α`, `K_α` of
`2 ζ^(1/2)` in `Ω₁`, and `H⁽¹⁾_α`, `H⁽²⁾_α` of `2 (-ζ)^(1/2)` in `Ω₂` and `Ω₃`, all with principal
branches. The Hankel functions are `J_α ± i Y_α`, see `Complex.hankelH1`.

`besselPsiHankel_eq` proves that it is the same function as `besselPsi α`, for every real `α`. Hence
it is the unique solution of the model problem when `α > -1` (`besselHankel_existsUnique`).
-/

@[expose] public section

open Set Complex
open scoped Real

namespace RiemannHilbert

variable {α : ℝ}

/-- `exp ((iπα/2) σ₃)`. -/
noncomputable def besselPhase (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (π / 2 * α * I), 0; 0, exp (-(π / 2 * α * I))]

/-- The formula of the chapter in `Ω₂`, `2π/3 < arg ζ < π`. -/
noncomputable def besselHankelTwo (α : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2 * hankelH1 α (2 * (-ζ) ^ (1 / 2 : ℂ)), 1 / 2 * hankelH2 α (2 * (-ζ) ^ (1 / 2 : ℂ));
    π * I * (-ζ) ^ (1 / 2 : ℂ) * deriv (hankelH1 α) (2 * (-ζ) ^ (1 / 2 : ℂ)),
    π * I * (-ζ) ^ (1 / 2 : ℂ) * deriv (hankelH2 α) (2 * (-ζ) ^ (1 / 2 : ℂ))] * besselPhase α

/-- The formula of the chapter in `Ω₃`, `-π < arg ζ < -2π/3`. -/
noncomputable def besselHankelThree (α : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2 * hankelH2 α (2 * (-ζ) ^ (1 / 2 : ℂ)), -(1 / 2 * hankelH1 α (2 * (-ζ) ^ (1 / 2 : ℂ)));
    π * I * (-ζ) ^ (1 / 2 : ℂ) * deriv (hankelH2 α) (2 * (-ζ) ^ (1 / 2 : ℂ)),
    -(π * I * (-ζ) ^ (1 / 2 : ℂ) * deriv (hankelH1 α) (2 * (-ζ) ^ (1 / 2 : ℂ)))] *
      besselPhase (-α)

/-- **The Bessel parametrix, as printed in the chapter.** -/
noncomputable def besselPsiHankel (α : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if arg ζ < -(2 * π / 3) then besselHankelThree α ζ
  else if arg ζ < 2 * π / 3 then
    !![besselI α (2 * ζ ^ (1 / 2 : ℂ)), I / π * besselK α (2 * ζ ^ (1 / 2 : ℂ));
      2 * π * I * ζ ^ (1 / 2 : ℂ) * deriv (besselI α) (2 * ζ ^ (1 / 2 : ℂ)),
      -(2 * ζ ^ (1 / 2 : ℂ) * deriv (besselK α) (2 * ζ ^ (1 / 2 : ℂ)))]
  else besselHankelTwo α ζ

/-! ### The two square roots -/

private theorem sqrt_neg_upper {ζ : ℂ} (h0 : ζ ≠ 0) (h : 0 < arg ζ) :
    (-ζ) ^ (1 / 2 : ℂ) = -I * ζ ^ (1 / 2 : ℂ) ∧ arg (-ζ) = arg ζ - π := by
  have hr : arg ζ + -π ∈ Ioc (-π) π := ⟨by linarith, by linarith [arg_le_pi ζ, Real.pi_pos]⟩
  have e : exp ((-π : ℝ) * I) = -1 := by push_cast; rw [neg_mul, exp_neg, exp_pi_mul_I]; norm_num
  have h1 := exp_mul_cpow h0 hr (1 / 2)
  have h2 := arg_exp_mul h0 hr
  rw [e, neg_one_mul] at h1 h2
  refine ⟨?_, by rw [h2]; ring⟩
  rw [h1, show ((-π : ℝ) : ℂ) * (1 / 2) * I = -(π / 2 * I) by push_cast; ring, exp_neg,
    exp_pi_div_two_mul_I, inv_I]

private theorem sqrt_neg_lower {ζ : ℂ} (h0 : ζ ≠ 0) (h : arg ζ ≤ 0) :
    (-ζ) ^ (1 / 2 : ℂ) = I * ζ ^ (1 / 2 : ℂ) ∧ arg (-ζ) = arg ζ + π := by
  have hr : arg ζ + π ∈ Ioc (-π) π := ⟨by linarith [neg_pi_lt_arg ζ, Real.pi_pos], by linarith⟩
  have h1 := exp_mul_cpow h0 hr (1 / 2)
  have h2 := arg_exp_mul h0 hr
  rw [exp_pi_mul_I, neg_one_mul] at h1 h2
  refine ⟨?_, h2⟩
  rw [h1, show (π : ℂ) * (1 / 2) * I = π / 2 * I by ring, exp_pi_div_two_mul_I]

private theorem I_div_pi (x : ℂ) : I / π * (π * I / 2 * x) = -(1 / 2 * x) := by
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  linear_combination x * I_sq

/-! ### The two forms agree -/

/-- In `Ω₂` the form with `K_α` equals the form with Hankel functions. -/
theorem besselPsi_eq_hankel_two {ζ : ℂ} (h : 2 * π / 3 ≤ arg ζ) :
    besselPsi α ζ = besselHankelTwo α ζ := by
  have hπ := Real.pi_pos
  have h0 : ζ ≠ 0 := by rintro rfl; rw [arg_zero] at h; linarith
  obtain ⟨e, ha⟩ := sqrt_neg_upper h0 (by linarith)
  have hu : 0 < (2 * (-ζ) ^ (1 / 2 : ℂ)).re :=
    re_w_pos (neg_ne_zero.2 h0) (by rw [ha]; linarith [arg_le_pi ζ])
  have hw : 2 * ζ ^ (1 / 2 : ℂ) = I * (2 * (-ζ) ^ (1 / 2 : ℂ)) := by
    rw [e]; linear_combination (2 * ζ ^ (1 / 2 : ℂ)) * I_sq
  obtain ⟨-, m1, m2⟩ := mem_besselUpper (w_mem_upper h0 h)
  rw [besselPsi, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  rw [hw] at m1 m2 ⊢
  have k1 := besselK_I_mul α hu m1
  have k2 := besselK_neg_I_mul α hu m2
  have t1 := besselKTheta_I_mul α hu m1
  have t2 := besselKTheta_neg_I_mul α hu m2
  rw [besselMatTwo, besselHankelTwo, besselPhase, k1, k2, t1, t2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · linear_combination -I_div_pi (exp (π / 2 * α * I) * hankelH1 α (2 * (-ζ) ^ (2⁻¹ : ℂ)))
  · linear_combination -I_div_pi (exp (-(π / 2 * α * I)) * hankelH2 α (2 * (-ζ) ^ (2⁻¹ : ℂ)))
  · ring
  · ring

/-- In `Ω₃` the form with `K_α` equals the form with Hankel functions. -/
theorem besselPsi_eq_hankel_three {ζ : ℂ} (h : arg ζ < -(2 * π / 3)) :
    besselPsi α ζ = besselHankelThree α ζ := by
  have hπ := Real.pi_pos
  have h0 : ζ ≠ 0 := by rintro rfl; rw [arg_zero] at h; linarith
  obtain ⟨e, ha⟩ := sqrt_neg_lower h0 (by linarith)
  have hu : 0 < (2 * (-ζ) ^ (1 / 2 : ℂ)).re :=
    re_w_pos (neg_ne_zero.2 h0) (by rw [ha]; linarith)
  have hw : 2 * ζ ^ (1 / 2 : ℂ) = -(I * (2 * (-ζ) ^ (1 / 2 : ℂ))) := by
    rw [e]; linear_combination (2 * ζ ^ (1 / 2 : ℂ)) * I_sq
  obtain ⟨-, m1, m2⟩ := mem_besselUpper (neg_w_mem_upper h0 h.le)
  rw [besselPsi, ite_eq_left h]
  rw [hw, neg_neg] at m1 m2
  rw [hw, besselMatThree, neg_neg]
  have k1 := besselK_I_mul α hu m1
  have k2 := besselK_neg_I_mul α hu m2
  have t1 := besselKTheta_I_mul α hu m1
  have t2 := besselKTheta_neg_I_mul α hu m2
  rw [besselHankelThree, besselPhase, k1, k2, t1, t2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · linear_combination -I_div_pi (exp (-(π / 2 * α * I)) * hankelH2 α (2 * (-ζ) ^ (2⁻¹ : ℂ)))
  · linear_combination I_div_pi (exp (π / 2 * α * I) * hankelH1 α (2 * (-ζ) ^ (2⁻¹ : ℂ)))
  · ring
  · ring

/-- **The two forms of the Bessel parametrix are the same function**, for every real `α`. -/
theorem besselPsiHankel_eq (α : ℝ) : besselPsiHankel α = besselPsi α := by
  funext ζ
  rw [besselPsiHankel]
  split_ifs with h1 h2
  · exact (besselPsi_eq_hankel_three h1).symm
  · rw [besselPsi, ite_eq_right h1, ite_eq_left h2, besselMatOne, besselITheta, besselKTheta]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  · exact (besselPsi_eq_hankel_two (not_lt.1 h2)).symm

/-- **Theorem (Chapter 2), with the formula as printed.** For `α > -1` the form with Hankel
functions solves the Bessel model problem, has determinant one, and is the only solution. -/
theorem besselHankel_existsUnique (hα : -1 < α) : (besselRHP α).IsSolution (besselPsiHankel α) ∧
    (∀ ζ ∈ (besselRHP α).contourᶜ, (besselPsiHankel α ζ).det = 1) ∧
    ∀ Ψ, (besselRHP α).IsSolution Ψ →
      ∀ ζ ∈ (besselRHP α).contourᶜ, Ψ ζ = besselPsiHankel α ζ := by
  rw [besselPsiHankel_eq]
  exact bessel_existsUnique hα

end RiemannHilbert
