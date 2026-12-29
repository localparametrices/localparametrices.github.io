module

public import LocalParametrices.SpecialFunctions.Hypergeometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The Airy function

`Complex.airyAi` is defined through Mathlib's regularized hypergeometric function `₀F₁`
[DLMF 9.4.1, 9.2.3, 9.2.4]. We prove Airy's equation, the values at the origin, the connection
formula
`Ai z + ω Ai (ω z) + ω² Ai (ω² z) = 0`, and the Wronskian of `Ai z` and `ω Ai (ω z)`.
-/

@[expose] public section

open Complex Filter Topology

namespace Complex

/-- The Airy function `Ai`. -/
noncomputable def airyAi (z : ℂ) : ℂ :=
  (3 : ℂ) ^ (-2 / 3 : ℂ) * regularizedHGFun 0 {2 / 3} (z ^ 3 / 9) -
    (3 : ℂ) ^ (-4 / 3 : ℂ) * (z * regularizedHGFun 0 {4 / 3} (z ^ 3 / 9))

private theorem hasDerivAt_comp_cube (u z : ℂ) :
    HasDerivAt (fun z ↦ regularizedHGFun 0 {u} (z ^ 3 / 9))
      (z ^ 2 / 3 * regularizedHGFun 0 {u + 1} (z ^ 3 / 9)) z := by
  have h := (hasDerivAt_regularizedHGFun_zero_singleton u (z ^ 3 / 9)).comp z
    ((hasDerivAt_pow 3 z).div_const 9)
  refine h.congr_deriv ?_
  push_cast; ring

/-- The first basic solution of Airy's equation, and its derivative. -/
theorem hasDerivAt_airySeries₀ (z : ℂ) :
    HasDerivAt (fun z ↦ regularizedHGFun 0 {2 / 3} (z ^ 3 / 9))
      (z ^ 2 / 3 * regularizedHGFun 0 {5 / 3} (z ^ 3 / 9)) z := by
  have := hasDerivAt_comp_cube (2 / 3) z
  norm_num at this ⊢; exact this

theorem hasDerivAt_airySeries₀' (z : ℂ) :
    HasDerivAt (fun z ↦ z ^ 2 / 3 * regularizedHGFun 0 {5 / 3} (z ^ 3 / 9))
      (z * regularizedHGFun 0 {2 / 3} (z ^ 3 / 9)) z := by
  have h := ((hasDerivAt_pow 2 z).div_const 3).mul (hasDerivAt_comp_cube (5 / 3) z)
  refine h.congr_deriv ?_
  have h1 := regularizedHGFun_zero_singleton_eq_mul_add_mul (2 / 3) (z ^ 3 / 9)
  norm_num at h1 ⊢
  rw [h1]; ring

/-- The second basic solution of Airy's equation, and its derivative. -/
theorem hasDerivAt_airySeries₁ (z : ℂ) :
    HasDerivAt (fun z ↦ z * regularizedHGFun 0 {4 / 3} (z ^ 3 / 9))
      (3 * regularizedHGFun 0 {1 / 3} (z ^ 3 / 9)) z := by
  have h := (hasDerivAt_id z).mul (hasDerivAt_comp_cube (4 / 3) z)
  refine h.congr_deriv ?_
  have h1 := regularizedHGFun_zero_singleton_eq_mul_add_mul (1 / 3) (z ^ 3 / 9)
  norm_num at h1 ⊢
  rw [h1]; ring

theorem hasDerivAt_airySeries₁' (z : ℂ) :
    HasDerivAt (fun z ↦ 3 * regularizedHGFun 0 {1 / 3} (z ^ 3 / 9))
      (z * (z * regularizedHGFun 0 {4 / 3} (z ^ 3 / 9))) z := by
  refine ((hasDerivAt_comp_cube (1 / 3) z).const_mul 3).congr_deriv ?_
  norm_num; ring

theorem hasDerivAt_airyAi' (z : ℂ) : HasDerivAt airyAi
    ((3 : ℂ) ^ (-2 / 3 : ℂ) * (z ^ 2 / 3 * regularizedHGFun 0 {5 / 3} (z ^ 3 / 9)) -
      (3 : ℂ) ^ (-4 / 3 : ℂ) * (3 * regularizedHGFun 0 {1 / 3} (z ^ 3 / 9))) z :=
  ((hasDerivAt_airySeries₀ z).const_mul _).sub ((hasDerivAt_airySeries₁ z).const_mul _)

theorem differentiable_airyAi : Differentiable ℂ airyAi := fun z ↦
  (hasDerivAt_airyAi' z).differentiableAt

theorem hasDerivAt_airyAi (z : ℂ) : HasDerivAt airyAi (deriv airyAi z) z :=
  (differentiable_airyAi z).hasDerivAt

/-- **Airy's equation** `Ai'' = z Ai`. -/
theorem hasDerivAt_deriv_airyAi (z : ℂ) : HasDerivAt (deriv airyAi) (z * airyAi z) z := by
  have h : deriv airyAi = _ := funext fun z ↦ (hasDerivAt_airyAi' z).deriv
  rw [h]
  refine (((hasDerivAt_airySeries₀' z).const_mul _).sub
    ((hasDerivAt_airySeries₁' z).const_mul _)).congr_deriv ?_
  rw [airyAi]; ring

theorem airyAi_zero : airyAi 0 = (3 : ℂ) ^ (-2 / 3 : ℂ) * (Gamma (2 / 3))⁻¹ := by
  simp [airyAi, regularizedHGFun_zero_singleton_zero, -regularizedHGFun_zero]

theorem deriv_airyAi_zero : deriv airyAi 0 = -((3 : ℂ) ^ (-1 / 3 : ℂ) * (Gamma (1 / 3))⁻¹) := by
  rw [(hasDerivAt_airyAi' 0).deriv]
  have : (3 : ℂ) ^ (-1 / 3 : ℂ) = (3 : ℂ) ^ (-4 / 3 : ℂ) * 3 := by
    have h := cpow_add (-4 / 3 : ℂ) 1 (show (3 : ℂ) ≠ 0 by norm_num)
    rw [cpow_one] at h
    rw [← h]; norm_num
  rw [this]
  norm_num [regularizedHGFun_zero_singleton_zero, -regularizedHGFun_zero]
  ring

theorem Gamma_one_third_mul_Gamma_two_thirds :
    Gamma (1 / 3) * Gamma (2 / 3) = Real.pi / (Real.sqrt 3 / 2 : ℝ) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 3)
  have e : (Real.pi : ℂ) * (1 / 3) = ((Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
  rw [e, ← Complex.ofReal_sin, Real.sin_pi_div_three] at h
  norm_num at h ⊢
  exact h

theorem airyAi_zero_mul_deriv_airyAi_zero :
    airyAi 0 * deriv airyAi 0 = -(1 / (2 * Real.pi * (Real.sqrt 3 : ℝ))) := by
  rw [airyAi_zero, deriv_airyAi_zero]
  have h1 := Gamma_one_third_mul_Gamma_two_thirds
  have h2 : (3 : ℂ) ^ (-2 / 3 : ℂ) * (3 : ℂ) ^ (-1 / 3 : ℂ) = 1 / 3 := by
    rw [← cpow_add _ _ (by norm_num)]
    norm_num [cpow_neg_one]
  have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  have h4 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    norm_cast; positivity
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  calc _ = -(((3 : ℂ) ^ (-2 / 3 : ℂ) * (3 : ℂ) ^ (-1 / 3 : ℂ)) *
        (Gamma (1 / 3) * Gamma (2 / 3))⁻¹) := by rw [mul_inv]; ring
    _ = _ := by
      rw [h1, h2]; push_cast; field_simp; linear_combination -h3

/-! ### Uniqueness for Airy's equation -/

/-- A solution of Airy's equation vanishing to second order at the origin is zero. -/
theorem eq_zero_of_airy_equation {f f' : ℂ → ℂ} (h1 : ∀ z, HasDerivAt f (f' z) z)
    (h2 : ∀ z, HasDerivAt f' (z * f z) z) (h0 : f 0 = 0) (h0' : f' 0 = 0) (z : ℂ) : f z = 0 := by
  -- Wronskians of `f` with the two basic solutions vanish identically.
  have key : ∀ g g' : ℂ → ℂ, (∀ z, HasDerivAt g (g' z) z) → (∀ z, HasDerivAt g' (z * g z) z) →
      ∀ z, f z * g' z - f' z * g z = 0 := by
    intro g g' hg hg' z
    have hd : ∀ w, HasDerivAt (fun z ↦ f z * g' z - f' z * g z) 0 w := fun w ↦
      (((h1 w).mul (hg' w)).sub ((h2 w).mul (hg w))).congr_deriv (by ring)
    have := is_const_of_deriv_eq_zero (fun w ↦ (hd w).differentiableAt) (fun w ↦ (hd w).deriv) z 0
    simpa [h0, h0'] using this
  have k0 := key _ _ hasDerivAt_airySeries₀ hasDerivAt_airySeries₀' z
  have k1 := key _ _ hasDerivAt_airySeries₁ hasDerivAt_airySeries₁' z
  -- The Wronskian of the two basic solutions is a nonzero constant.
  have hW : ∀ w, HasDerivAt (fun z ↦ regularizedHGFun 0 {2 / 3} (z ^ 3 / 9) *
      (3 * regularizedHGFun 0 {1 / 3} (z ^ 3 / 9)) - (z ^ 2 / 3 *
      regularizedHGFun 0 {5 / 3} (z ^ 3 / 9)) * (z * regularizedHGFun 0 {4 / 3} (z ^ 3 / 9)))
      0 w := fun w ↦ (((hasDerivAt_airySeries₀ w).mul (hasDerivAt_airySeries₁' w)).sub
        ((hasDerivAt_airySeries₀' w).mul (hasDerivAt_airySeries₁ w))).congr_deriv (by ring)
  have hW' := is_const_of_deriv_eq_zero (fun w ↦ (hW w).differentiableAt) (fun w ↦ (hW w).deriv) z 0
  have hne : (Gamma (2 / 3))⁻¹ * (3 * (Gamma (1 / 3))⁻¹) ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero ?_) (mul_ne_zero (by norm_num) (inv_ne_zero ?_)) <;>
    refine Complex.Gamma_ne_zero_of_re_pos ?_ <;> norm_num
  norm_num [regularizedHGFun_zero_singleton_zero, -regularizedHGFun_zero] at hW' hne
  by_contra hf
  have : f z * ((Gamma (2 / 3))⁻¹ * (3 * (Gamma (1 / 3))⁻¹)) = 0 := by
    have e : (Gamma (2 / 3))⁻¹ * (3 * (Gamma (1 / 3))⁻¹) = (regularizedHGFun 0 {2 / 3} (z ^ 3 / 9) *
      (3 * regularizedHGFun 0 {1 / 3} (z ^ 3 / 9)) - (z ^ 2 / 3 *
      regularizedHGFun 0 {5 / 3} (z ^ 3 / 9)) * (z * regularizedHGFun 0 {4 / 3} (z ^ 3 / 9))) := by
      rw [hW']
    rw [e]
    linear_combination regularizedHGFun 0 {2 / 3} (z ^ 3 / 9) * k1 -
      z * regularizedHGFun 0 {4 / 3} (z ^ 3 / 9) * k0
  rcases mul_eq_zero.1 this with h | h
  · exact hf h
  · exact absurd h (by simpa using hne)

/-! ### Rotations by a cube root of unity -/

/-- The primitive cube root of unity `ω = exp (2πi/3) = -1/2 + (√3/2) i`. -/
noncomputable def cubeRoot : ℂ := -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * I

theorem sqrt_three_mul_self : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
  norm_cast; exact Real.mul_self_sqrt (by norm_num)

theorem cubeRoot_sq_add : cubeRoot ^ 2 + cubeRoot + 1 = 0 := by
  rw [cubeRoot]; push_cast
  linear_combination (1 / 4 : ℂ) * I ^ 2 * sqrt_three_mul_self + (3 / 4 : ℂ) * I_sq

theorem cubeRoot_pow_three : cubeRoot ^ 3 = 1 := by
  linear_combination (cubeRoot - 1) * cubeRoot_sq_add

theorem cubeRoot_eq_exp : cubeRoot = exp ((2 * Real.pi / 3 : ℝ) * I) := by
  have e : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, e, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three, cubeRoot]
  push_cast; ring

/-- **Connection formula** [DLMF 9.2.12]: `Ai z + ω Ai (ω z) + ω² Ai (ω² z) = 0`. -/
theorem airyAi_connection (z : ℂ) :
    airyAi z + cubeRoot * airyAi (cubeRoot * z) + cubeRoot ^ 2 * airyAi (cubeRoot ^ 2 * z) = 0 := by
  have h1 : (cubeRoot * z) ^ 3 = z ^ 3 := by rw [mul_pow, cubeRoot_pow_three, one_mul]
  have h2 : (cubeRoot ^ 2 * z) ^ 3 = z ^ 3 := by
    linear_combination z ^ 3 * (cubeRoot ^ 3 + 1) * cubeRoot_pow_three
  simp only [airyAi, h1, h2]
  linear_combination ((3 : ℂ) ^ (-2 / 3 : ℂ) * regularizedHGFun 0 {2 / 3} (z ^ 3 / 9)) *
    cubeRoot_sq_add - ((3 : ℂ) ^ (-4 / 3 : ℂ) * (z * regularizedHGFun 0 {4 / 3} (z ^ 3 / 9))) *
    (cubeRoot_sq_add + cubeRoot * cubeRoot_pow_three)

/-- The derivative of the connection formula. -/
theorem deriv_airyAi_connection (z : ℂ) :
    deriv airyAi z + cubeRoot ^ 2 * deriv airyAi (cubeRoot * z) +
      cubeRoot * deriv airyAi (cubeRoot ^ 2 * z) = 0 := by
  have h : ∀ c : ℂ, HasDerivAt (fun z ↦ airyAi (c * z)) (deriv airyAi (c * z) * c) z := fun c ↦
    (hasDerivAt_airyAi (c * z)).comp z (by simpa using (hasDerivAt_id z).const_mul c)
  have h1 := ((hasDerivAt_airyAi z).add ((h cubeRoot).const_mul cubeRoot)).add
    ((h (cubeRoot ^ 2)).const_mul (cubeRoot ^ 2))
  have h2 : HasDerivAt (fun _ : ℂ ↦ (0 : ℂ)) _ z :=
    h1.congr_of_eventuallyEq (.of_forall fun w ↦ (airyAi_connection w).symm)
  have h3 := h2.unique (hasDerivAt_const z 0)
  linear_combination h3 - cubeRoot * deriv airyAi (cubeRoot ^ 2 * z) * cubeRoot_pow_three

/-- The Wronskian of `Ai z` and `ω Ai (ω z)` is `i / (2π)` [DLMF 9.2.8]. -/
theorem airyAi_wronskian (z : ℂ) :
    airyAi z * (cubeRoot ^ 2 * deriv airyAi (cubeRoot * z)) -
      deriv airyAi z * (cubeRoot * airyAi (cubeRoot * z)) = I / (2 * Real.pi) := by
  have hc : ∀ w : ℂ, HasDerivAt (fun z ↦ cubeRoot * z) cubeRoot w := fun w ↦ by
    simpa using (hasDerivAt_id w).const_mul cubeRoot
  have hd : ∀ w, HasDerivAt (fun z ↦ airyAi z * (cubeRoot ^ 2 * deriv airyAi (cubeRoot * z)) -
      deriv airyAi z * (cubeRoot * airyAi (cubeRoot * z))) 0 w := by
    intro w
    refine (((hasDerivAt_airyAi w).mul (((hasDerivAt_deriv_airyAi (cubeRoot * w)).comp w
      (hc w)).const_mul (cubeRoot ^ 2))).sub ((hasDerivAt_deriv_airyAi w).mul
      (((hasDerivAt_airyAi (cubeRoot * w)).comp w (hc w)).const_mul cubeRoot))).congr_deriv ?_
    simp only [Function.comp]
    linear_combination airyAi w * airyAi (cubeRoot * w) * w * cubeRoot * cubeRoot_pow_three
  have h := is_const_of_deriv_eq_zero (fun w ↦ (hd w).differentiableAt) (fun w ↦ (hd w).deriv) z 0
  refine h.trans ?_
  simp only [mul_zero]
  have h4 : (Real.sqrt 3 : ℂ) ≠ 0 := by norm_cast; positivity
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : cubeRoot ^ 2 - cubeRoot = -(Real.sqrt 3 * I) := by
    have : cubeRoot ^ 2 = -cubeRoot - 1 := by linear_combination cubeRoot_sq_add
    rw [this, cubeRoot]; push_cast; ring
  calc _ = (airyAi 0 * deriv airyAi 0) * (cubeRoot ^ 2 - cubeRoot) := by ring
    _ = _ := by rw [e, airyAi_zero_mul_deriv_airyAi_zero]; field_simp

end Complex
