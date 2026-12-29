module

public import LocalParametrices.Model.ConfluentCH
public import LocalParametrices.SpecialFunctions.Hankel

/-!
# Chapter 4, `β = 0`: the confluent hypergeometric parametrix and Bessel functions

For `β = 0` (a pure root) the parametrix `chPsi α 0` is given by the modified Bessel functions
`K_{α + 1/2}` and `K_{α - 1/2}` of `± i ζ / 2`.

The project's `besselK` is defined by an integral, for real order and `|arg w| < 3π/4`. The chapter
allows complex `α`, and arguments with `|arg w| < π`. For this we use `besselKC`, the function `K_ν`
for complex order and `w ≠ 0`, defined by [DLMF 10.27.4] as a limit in the order, exactly as
`besselY`. The two functions agree where both are defined (`besselKC_ofReal`).

* `kummer_eq_besselI`: Kummer's second transformation [DLMF 13.6.9].
* `tricomiU_eq_besselKC`, `tricomiU_eq_besselK`: `U(ν + 1/2, 2ν + 1, 2w)` in terms of `K_ν`
  [DLMF 13.6.10], for complex and for real order.
* `tricomiU_eq_besselKC_add`, `tricomiU_eq_besselKC_sub`: the two identities of the chapter.
* `chBesselR`, `chBesselL`: the matrices `H_R(ζ; α, 0)` and `H_L(ζ; α, 0)` in terms of `K`.
* `chPsi_zero_eq_right`, `chPsi_zero_eq_left`: `chPsi α 0` in all eight sectors.
* `chPsi_zero_sector_one`, `chPsi_zero_sector_one_real`: the formula in the first sector; for
  real `α` with `besselK`.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace Complex

/-! ### Kummer's second transformation -/

private theorem hasDerivAt_F (u z : ℂ) :
    HasDerivAt (fun z ↦ regularizedHGFun 0 {u} ((z / 4) ^ 2))
      (z / 8 * regularizedHGFun 0 {u + 1} ((z / 4) ^ 2)) z := by
  have h1 : HasDerivAt (fun z : ℂ ↦ (z / 4) ^ 2) (z / 8) z := by
    refine (((hasDerivAt_id z).div_const 4).fun_pow 2).congr_deriv ?_
    simp only [id]; push_cast; ring
  exact ((hasDerivAt_regularizedHGFun_zero_singleton u ((z / 4) ^ 2)).comp z h1).congr_deriv
    (mul_comm _ _)

private theorem hasDerivAt_exp_half (z : ℂ) :
    HasDerivAt (fun z : ℂ ↦ exp (z / 2)) (exp (z / 2) / 2) z := by
  refine ((hasDerivAt_id z).div_const 2).cexp.congr_deriv ?_
  simp only [id]; ring

/-- **Kummer's second transformation** [DLMF 13.6.9], with regularized functions. -/
theorem kummer_eq_besselI {ν : ℂ} (hν : ∀ k : ℕ, 2 * ν + 1 ≠ -k) (z : ℂ) :
    Gamma (2 * ν + 1) * regularizedHGFun {ν + 1 / 2} {2 * ν + 1} z =
      Gamma (ν + 1) * (exp (z / 2) * regularizedHGFun 0 {ν + 1} ((z / 4) ^ 2)) := by
  have hν' : ∀ k : ℕ, ν + 1 ≠ -k := fun k h ↦
    hν (2 * k + 1) (by push_cast; linear_combination 2 * h)
  set A := Gamma (ν + 1)
  set B := Gamma (2 * ν + 1)
  set a := ν + 1 / 2 with ha
  set b := 2 * ν + 1 with hb
  set f₀ : ℂ → ℂ := fun z ↦ regularizedHGFun 0 {ν + 1} ((z / 4) ^ 2)
  set f₁ : ℂ → ℂ := fun z ↦ regularizedHGFun 0 {ν + 1 + 1} ((z / 4) ^ 2)
  set f₂ : ℂ → ℂ := fun z ↦ regularizedHGFun 0 {ν + 1 + 1 + 1} ((z / 4) ^ 2)
  set m := regularizedHGFun {a} {b}
  set m₁ : ℂ → ℂ := fun z ↦ a * regularizedHGFun {a + 1} {b + 1} z
  set m₂ : ℂ → ℂ := fun z ↦ a * ((a + 1) * regularizedHGFun {a + 2} {b + 2} z)
  have hy : ∀ z, HasDerivAt (fun z ↦ B * m z - A * (exp (z / 2) * f₀ z))
      (B * m₁ z - A * (exp (z / 2) * (f₀ z / 2 + z / 8 * f₁ z))) z := fun z ↦
    (((hasDerivAt_kummer a b z).const_mul B).sub (((hasDerivAt_exp_half z).mul
      (hasDerivAt_F (ν + 1) z)).const_mul A)).congr_deriv (by simp only [f₀, f₁, m₁]; ring)
  have hy1 : ∀ z, HasDerivAt
      (fun z ↦ B * m₁ z - A * (exp (z / 2) * (f₀ z / 2 + z / 8 * f₁ z)))
      (B * m₂ z - A * (exp (z / 2) * (f₀ z / 4 + (z / 8 + 1 / 8) * f₁ z +
        z ^ 2 / 64 * f₂ z))) z := fun z ↦
    (((hasDerivAt_kummer_deriv a b z).const_mul B).sub (((hasDerivAt_exp_half z).mul
      (((hasDerivAt_F (ν + 1) z).div_const 2).add
        (((hasDerivAt_id z).div_const 8).mul (hasDerivAt_F (ν + 1 + 1) z)))).const_mul
          A)).congr_deriv (by
            simp only [f₀, f₁, f₂, m₂, id, Pi.add_apply, Pi.mul_apply]; ring)
  have e1 := funext fun z ↦ (hy z).deriv
  have e2 := funext fun z ↦ (hy1 z).deriv
  have h := kummer_unique (a := a) hν (fun z ↦ (hy z).differentiableAt) (fun z ↦ ?_) ?_ z
  · linear_combination h
  · rw [e1, e2]
    have h1 := kummer_contiguous a b z
    have h2 := regularizedHGFun_zero_singleton_eq_mul_add_mul (ν + 1) ((z / 4) ^ 2)
    rw [show ν + 1 + 2 = ν + 1 + 1 + 1 by ring] at h2
    simp only [m, m₁, m₂, f₀, f₁, f₂]
    rw [ha, hb] at *
    linear_combination -B * (ν + 1 / 2) * h1 + A * exp (z / 2) * z / 4 * h2
  · simp only [m, f₀, kummer_zero]
    rw [show ((0 : ℂ) / 4) ^ 2 = 0 by norm_num, zero_div, exp_zero, one_mul,
      regularizedHGFun_zero_singleton_zero, mul_inv_cancel₀ (Gamma_ne_zero hν),
      mul_inv_cancel₀ (Gamma_ne_zero hν'), sub_self]

/-! ### The function `K_ν` for complex order -/

/-- The quotient in the definition of `K_ν`, valid for non-integer order. -/
noncomputable def besselKQuot (w μ : ℂ) : ℂ :=
  π / 2 * (besselI (-μ) w - besselI μ w) / sin (π * μ)

/-- The modified Bessel function `K_ν(w)` for complex order, as a limit in the order
[DLMF 10.27.4]. -/
noncomputable def besselKC (ν w : ℂ) : ℂ := limUnder (𝓝[≠] ν) (besselKQuot w)

private theorem half_cpow {w : ℂ} (hw : w ≠ 0) (μ : ℂ) :
    (w / 2) ^ μ = exp (μ * log (2 * w)) * (2 : ℂ) ^ (-(2 * μ)) := by
  have h1 : (2 * w) = ((4 : ℝ) : ℂ) * (w / 2) := by push_cast; ring
  have h2 : log (4 : ℝ) = 2 * log 2 := by
    rw [← ofReal_log (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    rw [ofReal_log (by norm_num)]; norm_num
  rw [h1, log_ofReal_mul (by norm_num) (half_ne_zero hw), ofReal_log (by norm_num), h2,
    cpow_def_of_ne_zero (half_ne_zero hw), cpow_def_of_ne_zero two_ne_zero, ← exp_add]
  congr 1; ring

private theorem Gamma_facts {μ : ℂ} (h : ∀ k : ℕ, 2 * μ + 1 ≠ -k) :
    (Gamma (1 / 2 - μ))⁻¹ * (Gamma (μ + 1) * (Gamma (2 * μ + 1))⁻¹) =
      (2 : ℂ) ^ (-(2 * μ)) * (Real.sqrt π : ℝ) * (cos (π * μ) / π) := by
  have h1 := Gamma_mul_Gamma_add_half (μ + 1 / 2)
  rw [show μ + 1 / 2 + 1 / 2 = μ + 1 by ring, show 2 * (μ + 1 / 2) = 2 * μ + 1 by ring,
    show 1 - (2 * μ + 1) = -(2 * μ) by ring] at h1
  have h2 := inv_Gamma_mul_inv_Gamma_one_sub (μ + 1 / 2)
  rw [show 1 - (μ + 1 / 2) = 1 / 2 - μ by ring, show π * (μ + 1 / 2) = π * μ + π / 2 by ring,
    sin_add_pi_div_two] at h2
  have h3 : Gamma (μ + 1 / 2) ≠ 0 := Gamma_ne_zero fun k hk ↦
    h (2 * k) (by push_cast; linear_combination 2 * hk)
  have h4 := mul_inv_cancel₀ (Gamma_ne_zero h)
  have h5 := mul_inv_cancel₀ h3
  linear_combination (Gamma (1 / 2 - μ))⁻¹ * (Gamma (2 * μ + 1))⁻¹ * (Gamma (μ + 1 / 2))⁻¹ * h1 -
    (Gamma (1 / 2 - μ))⁻¹ * (Gamma (μ + 1) * (Gamma (2 * μ + 1))⁻¹) * h5 +
    (2 : ℂ) ^ (-(2 * μ)) * (Real.sqrt π : ℝ) * h2 +
    (Gamma (1 / 2 - μ))⁻¹ * (Gamma (μ + 1 / 2))⁻¹ * (2 : ℂ) ^ (-(2 * μ)) *
      (Real.sqrt π : ℝ) * h4

/-- The right-hand side of [DLMF 13.6.10], solved for `K_μ(w)`. -/
private noncomputable def rhs (w μ : ℂ) : ℂ :=
  (Real.sqrt π : ℝ) * exp (-w) * exp (μ * log (2 * w)) *
    tricomi (μ + 1 / 2) (2 * μ + 1) (log (2 * w))

private theorem continuous_rhs (w : ℂ) : Continuous (rhs w) := by
  have h : Continuous fun μ : ℂ ↦ tricomi (μ + 1 / 2) (2 * μ + 1) (log (2 * w)) :=
    Continuous.tricomi (by fun_prop) (by fun_prop) continuous_const
  unfold rhs
  fun_prop

private theorem besselKQuot_eq {w μ : ℂ} (hw : w ≠ 0) (h : sin (π * (2 * μ + 1)) ≠ 0) :
    besselKQuot w μ = rhs w μ := by
  have hw2 : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hw
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hn := ne_neg_nat_of_sin_ne_zero h
  have hs : sin (π * (2 * μ + 1)) = -(2 * sin (π * μ) * cos (π * μ)) := by
    rw [sin_pi_add_one, ← sin_two_mul]; congr 2; ring
  have hn' : ∀ k : ℕ, 2 * -μ + 1 ≠ -k := by
    refine ne_neg_nat_of_sin_ne_zero ?_
    rw [show π * (2 * -μ + 1) = 2 * π - π * (2 * μ + 1) by ring, sin_two_pi_sub]
    exact neg_ne_zero.2 h
  rw [hs] at h
  have hsin : sin (π * μ) ≠ 0 := fun h0 ↦ h (by rw [h0]; ring)
  have hcos : cos (π * μ) ≠ 0 := fun h0 ↦ h (by rw [h0]; ring)
  have k1 := kummer_eq_besselI hn (2 * w)
  have k2 := kummer_eq_besselI hn' (2 * w)
  have g1 := Gamma_facts hn
  have g2 := Gamma_facts hn'
  have i1 := inv_mul_cancel₀ (Gamma_ne_zero hn)
  have i2 := inv_mul_cancel₀ (Gamma_ne_zero hn')
  rw [show 2 * w / 2 = w by ring, show 2 * w / 4 = w / 2 by ring] at k1 k2
  rw [show π * -μ = -(π * μ) by ring, cos_neg, show 1 / 2 - -μ = μ + 1 / 2 by ring] at g2
  -- the two parts of `U`
  have u1 : (Gamma (1 / 2 - μ))⁻¹ * regularizedHGFun {μ + 1 / 2} {2 * μ + 1} (2 * w) =
      (2 : ℂ) ^ (-(2 * μ)) * (Real.sqrt π : ℝ) * (cos (π * μ) / π) *
        (exp w * regularizedHGFun 0 {μ + 1} ((w / 2) ^ 2)) := by
    linear_combination (Gamma (1 / 2 - μ))⁻¹ * (Gamma (2 * μ + 1))⁻¹ * k1 -
      (Gamma (1 / 2 - μ))⁻¹ * regularizedHGFun {μ + 1 / 2} {2 * μ + 1} (2 * w) * i1 +
      exp w * regularizedHGFun 0 {μ + 1} ((w / 2) ^ 2) * g1
  have u2 : (Gamma (μ + 1 / 2))⁻¹ * regularizedHGFun {-μ + 1 / 2} {2 * -μ + 1} (2 * w) =
      (2 : ℂ) ^ (-(2 * -μ)) * (Real.sqrt π : ℝ) * (cos (π * μ) / π) *
        (exp w * regularizedHGFun 0 {-μ + 1} ((w / 2) ^ 2)) := by
    linear_combination (Gamma (μ + 1 / 2))⁻¹ * (Gamma (2 * -μ + 1))⁻¹ * k2 -
      (Gamma (μ + 1 / 2))⁻¹ * regularizedHGFun {-μ + 1 / 2} {2 * -μ + 1} (2 * w) * i2 +
      exp w * regularizedHGFun 0 {-μ + 1} ((w / 2) ^ 2) * g2
  have hsp : ((Real.sqrt π : ℝ) : ℂ) * (Real.sqrt π : ℝ) = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have e1 : exp (-w) * exp w = 1 := by rw [← exp_add]; simp
  have e2 : exp (μ * log (2 * w)) * exp ((1 - (2 * μ + 1)) * log (2 * w)) =
      exp (-μ * log (2 * w)) := by rw [← exp_add]; congr 1; ring
  rw [besselKQuot, rhs, tricomi_eq_tricomiLog (by rw [hs]; exact h), tricomiLog, exp_log hw2,
    show μ + 1 / 2 - (2 * μ + 1) + 1 = 1 / 2 - μ by ring, u1,
    show (1 : ℂ) / 2 - μ = -μ + 1 / 2 by ring, show 2 - (2 * μ + 1) = 2 * -μ + 1 by ring,
    mul_left_comm (Gamma (μ + 1 / 2))⁻¹, u2, besselI, besselI, half_cpow hw, half_cpow hw, hs]
  generalize regularizedHGFun 0 {μ + 1} ((w / 2) ^ 2) = X
  generalize regularizedHGFun 0 {-μ + 1} ((w / 2) ^ 2) = Y
  generalize (2 : ℂ) ^ (-(2 * μ)) = P
  generalize (2 : ℂ) ^ (-(2 * -μ)) = Q
  rw [← e2]
  generalize exp ((1 - (2 * μ + 1)) * log (2 * w)) = S
  generalize exp (μ * log (2 * w)) = T
  generalize ((Real.sqrt π : ℝ) : ℂ) = R at *
  field_simp
  linear_combination -(T * (S * Q * Y - P * X)) * (exp (-w) * exp w) * hsp -
    T * (S * Q * Y - P * X) * π * e1

private theorem eventually_sin_ne (ν : ℂ) : ∀ᶠ μ in 𝓝[≠] ν, sin (π * (2 * μ + 1)) ≠ 0 := by
  by_cases h : sin (π * (2 * ν + 1)) = 0
  · have h1 : HasDerivAt (fun μ : ℂ ↦ sin (π * (2 * μ + 1)))
        (cos (π * (2 * ν + 1)) * (π * 2)) ν := by
      have : HasDerivAt (fun μ : ℂ ↦ (π : ℂ) * (2 * μ + 1)) (π * 2) ν := by
        simpa using (((hasDerivAt_id ν).const_mul 2).add_const 1).const_mul (π : ℂ)
      exact this.csin
    refine h1.eventually_ne (mul_ne_zero (fun h2 ↦ ?_)
      (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) two_ne_zero))
    have h3 := sin_sq_add_cos_sq (π * (2 * ν + 1))
    rw [h, h2] at h3
    norm_num at h3
  · exact (((by fun_prop : Continuous fun μ : ℂ ↦ sin (π * (2 * μ + 1))).continuousAt).eventually_ne
      h).filter_mono nhdsWithin_le_nhds

private theorem tendsto_rhs {w : ℂ} (hw : w ≠ 0) (ν : ℂ) :
    Tendsto (besselKQuot w) (𝓝[≠] ν) (𝓝 (rhs w ν)) :=
  (((continuous_rhs w).tendsto ν).mono_left nhdsWithin_le_nhds).congr' (by
    filter_upwards [eventually_sin_ne ν] with μ hμ using (besselKQuot_eq hw hμ).symm)

private theorem besselKC_eq_rhs {w : ℂ} (hw : w ≠ 0) (ν : ℂ) : besselKC ν w = rhs w ν :=
  (tendsto_rhs hw ν).limUnder_eq

/-- The limit which defines `K_ν(w)` exists, for every complex order and `w ≠ 0`. -/
theorem tendsto_besselKC {w : ℂ} (hw : w ≠ 0) (ν : ℂ) :
    Tendsto (besselKQuot w) (𝓝[≠] ν) (𝓝 (besselKC ν w)) := by
  rw [besselKC_eq_rhs hw]; exact tendsto_rhs hw ν

/-- For non-integer order `K_ν` is given by the usual quotient [DLMF 10.27.4]. -/
theorem besselKC_eq_div {w ν : ℂ} (hw : w ≠ 0) (h : sin (π * ν) ≠ 0) :
    besselKC ν w = π / 2 * (besselI (-ν) w - besselI ν w) / sin (π * ν) := by
  have hI : Continuous fun μ : ℂ ↦ besselI μ w := by
    have h1 : Continuous fun μ : ℂ ↦ (w / 2) ^ μ :=
      continuous_id.const_cpow (Or.inl (half_ne_zero hw))
    exact h1.mul ((differentiable_regularizedHGFun_param ((w / 2) ^ 2)).continuous.comp
      (continuous_id.add continuous_const))
  have h1 : ContinuousAt (besselKQuot w) ν :=
    (continuous_const.mul ((hI.comp continuous_neg).sub hI)).continuousAt.div
      (by fun_prop : Continuous fun μ : ℂ ↦ sin (π * μ)).continuousAt h
  exact tendsto_nhds_unique (tendsto_besselKC hw ν) (h1.tendsto.mono_left nhdsWithin_le_nhds)

/-- For real order and `|arg w| < 3π/4` this is the function `besselK`, defined by an integral. -/
theorem besselKC_ofReal (ν : ℝ) {w : ℂ} (hw : w ∈ besselSector) :
    besselKC ν w = besselK ν w := by
  have ht : Tendsto (fun μ : ℝ ↦ (μ : ℂ)) (𝓝[≠] ν) (𝓝[≠] (ν : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto ν).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with μ hμ using fun h ↦ hμ (ofReal_injective h)⟩
  refine tendsto_nhds_unique ((tendsto_besselKC (ne_zero_of_mem_besselSector hw) ν).comp ht)
    ((((continuous_besselK_order hw).tendsto ν).mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [ht.eventually (eventually_sin_ne ν)] with μ hμ
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : sin (π * (μ : ℂ)) ≠ 0 := fun h ↦ hμ (by
    rw [sin_pi_add_one, show (π : ℂ) * (2 * μ) = 2 * (π * μ) by ring, sin_two_mul, h]; simp)
  rw [Function.comp_apply, besselKQuot, besselI_neg_order_real μ hw]
  field_simp
  ring

/-! ### Tricomi's function -/

/-- **[DLMF 13.6.10]**: `U(ν + 1/2, 2ν + 1, 2w) = π^(-1/2) e^w (2w)^(-ν) K_ν(w)`, for every complex
order `ν` and `w ≠ 0`. -/
theorem tricomiU_eq_besselKC (ν : ℂ) {w : ℂ} (hw : w ≠ 0) :
    tricomiU (ν + 1 / 2) (2 * ν + 1) (2 * w) =
      ((Real.sqrt π : ℝ) : ℂ)⁻¹ * exp w * (2 * w) ^ (-ν) * besselKC ν w := by
  have hsp : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have e1 : exp w * exp (-w) = 1 := by rw [← exp_add]; simp
  have e2 : (2 * w) ^ (-ν) * exp (ν * log (2 * w)) = 1 := by
    rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero hw), ← exp_add, ← exp_zero]; congr 1; ring
  rw [besselKC_eq_rhs hw, rhs, tricomiU]
  generalize tricomi (ν + 1 / 2) (2 * ν + 1) (log (2 * w)) = U
  field_simp
  linear_combination -U * e1 - U * exp w * exp (-w) * e2

/-- **[DLMF 13.6.10]** for real order, with the function `besselK`. -/
theorem tricomiU_eq_besselK (ν : ℝ) {w : ℂ} (hw : w ∈ besselSector) :
    tricomiU (ν + 1 / 2) (2 * ν + 1) (2 * w) =
      ((Real.sqrt π : ℝ) : ℂ)⁻¹ * exp w * (2 * w) ^ (-ν : ℂ) * besselK ν w := by
  rw [tricomiU_eq_besselKC _ (ne_zero_of_mem_besselSector hw), besselKC_ofReal ν hw]

/-- A contiguous relation [DLMF 13.3.9]. -/
theorem tricomi_sub_mul (a b L : ℂ) :
    tricomi a b L - a * tricomi (a + 1) b L = tricomi a (b - 1) L := by
  have h1 := tricomi_symm a b L
  have h2 := tricomi_symm (a + 1) b L
  have h3 := tricomi_symm a (b - 1) L
  have h4 := tricomi_contiguous (a - b + 1) (2 - b) L
  have e : exp ((1 - (b - 1)) * L) = exp ((1 - b) * L) * exp L := by
    rw [← exp_add]; congr 1; ring
  rw [show a - (b - 1) + 1 = a - b + 1 + 1 by ring, show 2 - (b - 1) = 2 - b + 1 by ring, e] at h3
  rw [show a + 1 - b + 1 = a - b + 1 + 1 by ring] at h2
  linear_combination h1 - a * h2 - h3 + exp ((1 - b) * L) * h4

private theorem tricomi_K {α w : ℂ} (hw : w ≠ 0) :
    tricomi (α + 1) (1 + 2 * α + 1) (log (2 * w)) * (2 * w) =
      ((Real.sqrt π : ℝ) : ℂ)⁻¹ * exp w * (2 * w) ^ (1 / 2 - α) * besselKC (α + 1 / 2) w ∧
    tricomi α (1 + 2 * α - 1) (log (2 * w)) =
      ((Real.sqrt π : ℝ) : ℂ)⁻¹ * exp w * (2 * w) ^ (1 / 2 - α) * besselKC (α - 1 / 2) w := by
  have hw2 := mul_ne_zero two_ne_zero hw
  have h1 := tricomiU_eq_besselKC (α + 1 / 2) hw
  have h2 := tricomiU_eq_besselKC (α - 1 / 2) hw
  rw [tricomiU, show α + 1 / 2 + 1 / 2 = α + 1 by ring,
    show 2 * (α + 1 / 2) + 1 = 1 + 2 * α + 1 by ring] at h1
  rw [tricomiU, show α - 1 / 2 + 1 / 2 = α by ring,
    show 2 * (α - 1 / 2) + 1 = 1 + 2 * α - 1 by ring,
    show -(α - 1 / 2) = 1 / 2 - α by ring] at h2
  have e : (2 * w) ^ (1 / 2 - α) = (2 * w) ^ (-(α + 1 / 2)) * (2 * w) := by
    rw [show 1 / 2 - α = -(α + 1 / 2) + 1 by ring, cpow_add _ _ hw2, cpow_one]
  exact ⟨by rw [h1, e]; ring, h2⟩

/-- **The first identity of the chapter**:
`U(α, 1 + 2α, 2w) = e^w / (2 √π) (2w)^(1/2 - α) (K_{α+1/2}(w) + K_{α-1/2}(w))`. -/
theorem tricomiU_eq_besselKC_add (α : ℂ) {w : ℂ} (hw : w ≠ 0) :
    tricomiU α (1 + 2 * α) (2 * w) = exp w / (2 * (Real.sqrt π : ℝ)) * (2 * w) ^ (1 / 2 - α) *
      (besselKC (α + 1 / 2) w + besselKC (α - 1 / 2) w) := by
  obtain ⟨h1, h2⟩ := tricomi_K (α := α) hw
  have h3 := tricomi_sub_mul α (1 + 2 * α) (log (2 * w))
  have h4 := tricomi_contiguous α (1 + 2 * α) (log (2 * w))
  rw [exp_log (mul_ne_zero two_ne_zero hw)] at h4
  rw [tricomiU, div_eq_mul_inv, mul_inv]
  linear_combination (h1 + h2 + h3 + h4) / 2

/-- **The second identity of the chapter**:
`-α U(1 + α, 1 + 2α, 2w) = e^w / (2 √π) (2w)^(1/2 - α) (K_{α-1/2}(w) - K_{α+1/2}(w))`. -/
theorem tricomiU_eq_besselKC_sub (α : ℂ) {w : ℂ} (hw : w ≠ 0) :
    -α * tricomiU (1 + α) (1 + 2 * α) (2 * w) =
      exp w / (2 * (Real.sqrt π : ℝ)) * (2 * w) ^ (1 / 2 - α) *
        (besselKC (α - 1 / 2) w - besselKC (α + 1 / 2) w) := by
  obtain ⟨h1, h2⟩ := tricomi_K (α := α) hw
  have h3 := tricomi_sub_mul α (1 + 2 * α) (log (2 * w))
  have h4 := tricomi_contiguous α (1 + 2 * α) (log (2 * w))
  rw [exp_log (mul_ne_zero two_ne_zero hw)] at h4
  rw [tricomiU, div_eq_mul_inv, mul_inv, add_comm 1 α]
  linear_combination (h2 - h1 + h3 - h4) / 2

end Complex

namespace RiemannHilbert

open Complex

/-! ### The parametrix -/

/-- **The matrix `H_R(ζ; α, 0)` of the chapter**, in terms of `K_{α ± 1/2}(± iζ/2)`. -/
noncomputable def chBesselR (α ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ζ ^ (1 / 2 : ℂ) / (2 * (Real.sqrt π : ℝ))) • !![
    exp (I * π / 4) * (besselKC (α + 1 / 2) (I * ζ / 2) + besselKC (α - 1 / 2) (I * ζ / 2)),
    exp (-(I * π / 4)) *
      (besselKC (α - 1 / 2) (-(I * ζ / 2)) - besselKC (α + 1 / 2) (-(I * ζ / 2)));
    exp (I * π / 4) * (besselKC (α - 1 / 2) (I * ζ / 2) - besselKC (α + 1 / 2) (I * ζ / 2)),
    exp (-(I * π / 4)) *
      (besselKC (α + 1 / 2) (-(I * ζ / 2)) + besselKC (α - 1 / 2) (-(I * ζ / 2)))]

/-- **The matrix `H_L(ζ; α, 0) = σ₁ H_R(-ζ; α, 0) σ₁` of the chapter.** -/
noncomputable def chBesselL (α ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0] * chBesselR α (-ζ) * !![0, 1; 1, 0]

/-- The matrix `H_R` for real `α`, with the function `besselK`. -/
noncomputable def chBesselReal (α : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ζ ^ (1 / 2 : ℂ) / (2 * (Real.sqrt π : ℝ))) • !![
    exp (I * π / 4) * (besselK (α + 1 / 2) (I * ζ / 2) + besselK (α - 1 / 2) (I * ζ / 2)),
    exp (-(I * π / 4)) *
      (besselK (α - 1 / 2) (-(I * ζ / 2)) - besselK (α + 1 / 2) (-(I * ζ / 2)));
    exp (I * π / 4) * (besselK (α - 1 / 2) (I * ζ / 2) - besselK (α + 1 / 2) (I * ζ / 2)),
    exp (-(I * π / 4)) *
      (besselK (α + 1 / 2) (-(I * ζ / 2)) + besselK (α - 1 / 2) (-(I * ζ / 2)))]

variable {α ζ : ℂ}

/-- For `β = 0` the hypotheses of the chapter reduce to `Re α > -1/2`. -/
theorem chParam_zero (hα : -(1 / 2) < α.re) : CHParam α 0 := by
  have key : ∀ n : ℕ, 1 + α ≠ -n := fun n h ↦ by
    have h1 := congrArg re h
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [add_re, one_re, neg_re, natCast_re] at h1
    linarith
  exact ⟨hα, by simpa using key, by simpa using key⟩

private theorem chC_zero (h : CHParam α 0) : chC₁₂ α 0 = -α ∧ chC₂₁ α 0 = -α := by
  have h1 := mul_inv_cancel₀ (Gamma_ne_zero h.add_ne)
  rw [add_zero] at h1
  have h2 := inv_Gamma_eq α
  rw [add_comm α 1] at h2
  constructor
  · rw [chC₁₂, sub_zero, add_zero]; linear_combination -Gamma (1 + α) * h2 - α * h1
  · rw [chC₂₁, sub_zero, add_zero]; linear_combination -Gamma (1 + α) * h2 - α * h1

/-- The two entries of a column, with `Λ = log (2w)`. -/
private theorem column (α : ℂ) {w : ℂ} (hw : w ≠ 0) :
    exp (α * log (2 * w)) * tricomi α (1 + 2 * α) (log (2 * w)) * exp (-w) =
      exp (log (2 * w) / 2) / (2 * (Real.sqrt π : ℝ)) *
        (besselKC (α + 1 / 2) w + besselKC (α - 1 / 2) w) ∧
    -α * (exp (α * log (2 * w)) * tricomi (α + 1) (1 + 2 * α) (log (2 * w))) * exp (-w) =
      exp (log (2 * w) / 2) / (2 * (Real.sqrt π : ℝ)) *
        (besselKC (α - 1 / 2) w - besselKC (α + 1 / 2) w) := by
  have h1 := tricomiU_eq_besselKC_add α hw
  have h2 := tricomiU_eq_besselKC_sub α hw
  rw [tricomiU] at h1 h2
  rw [add_comm 1 α] at h2
  have e : exp (α * log (2 * w)) * exp (-w) * exp w * (2 * w) ^ (1 / 2 - α) =
      exp (log (2 * w) / 2) := by
    rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero hw), ← exp_add, ← exp_add, ← exp_add]
    congr 1; ring
  constructor
  · rw [h1, ← e]; ring
  · linear_combination exp (α * log (2 * w)) * exp (-w) * h2 + (2 * (Real.sqrt π : ℝ) : ℂ)⁻¹ *
      (besselKC (α - 1 / 2) w - besselKC (α + 1 / 2) w) * e

/-- All entries, if `A` and `B` are the logarithms of `iζ` and `-iζ`. -/
private theorem entries (h : CHParam α 0) (h0 : ζ ≠ 0) {A B : ℂ} (hA : A = log (I * ζ))
    (hB : B = log (-(I * ζ))) :
    endpointColA 0 α (-chC₂₁ α 0) A 0 * exp (-(I * ζ / 2)) =
      exp (A / 2) / (2 * (Real.sqrt π : ℝ)) *
        (besselKC (α + 1 / 2) (I * ζ / 2) + besselKC (α - 1 / 2) (I * ζ / 2)) ∧
    endpointColA 0 α (-chC₂₁ α 0) A 1 * exp (-(I * ζ / 2)) =
      exp (A / 2) / (2 * (Real.sqrt π : ℝ)) *
        (besselKC (α - 1 / 2) (I * ζ / 2) - besselKC (α + 1 / 2) (I * ζ / 2)) ∧
    endpointColB 0 α (-chC₁₂ α 0) B 0 * exp (I * ζ / 2) =
      exp (B / 2) / (2 * (Real.sqrt π : ℝ)) *
        (besselKC (α - 1 / 2) (-(I * ζ / 2)) - besselKC (α + 1 / 2) (-(I * ζ / 2))) ∧
    endpointColB 0 α (-chC₁₂ α 0) B 1 * exp (I * ζ / 2) =
      exp (B / 2) / (2 * (Real.sqrt π : ℝ)) *
        (besselKC (α + 1 / 2) (-(I * ζ / 2)) + besselKC (α - 1 / 2) (-(I * ζ / 2))) := by
  have hw : I * ζ / 2 ≠ 0 := div_ne_zero (mul_ne_zero I_ne_zero h0) two_ne_zero
  obtain ⟨a1, a2⟩ := column α hw
  obtain ⟨b1, b2⟩ := column α (neg_ne_zero.2 hw)
  rw [show 2 * (I * ζ / 2) = I * ζ by ring, ← hA] at a1 a2
  rw [show 2 * -(I * ζ / 2) = -(I * ζ) by ring, ← hB, neg_neg] at b1 b2
  obtain ⟨c1, c2⟩ := chC_zero h
  rw [← a1, ← a2, ← b1, ← b2, c1, c2]
  simp [endpointColA, endpointColB, endpointF, endpointG]

private theorem scale {A : ℂ} (L K : ℂ) (s : ℂ) (hA : A = L + s) :
    exp (A / 2) / (2 * (Real.sqrt π : ℝ)) * K =
      exp (L / 2) / (2 * (Real.sqrt π : ℝ)) * (exp (s / 2) * K) := by
  rw [hA, add_div, exp_add]; ring

private theorem sqrt_eq (h0 : ζ ≠ 0) : ζ ^ (1 / 2 : ℂ) = exp (log ζ / 2) := by
  rw [cpow_def_of_ne_zero h0]; congr 1; ring

/-- **`β = 0`, right half-plane** (the sectors `Ω₁, Ω₂, Ω₇, Ω₈`): `chPsi α 0` is the Bessel matrix
`H_R` times the constant matrix of the sector. -/
theorem chPsi_zero_eq_right (h : CHParam α 0) (hζ : 0 < ζ.re) :
    chPsi α 0 ζ = chBesselR α ζ * chConst α 0 (chSector ζ) := by
  have h0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hζ))
  have hA := (log_I_mul h0 h2.le).symm
  have hB := (log_neg_I_mul h0 h1).symm
  rw [neg_mul] at hB
  obtain ⟨e1, e2, e3, e4⟩ := entries h h0 hA hB
  rw [chPsi, endpointSol, ite_eq_right h1.le.not_gt, ite_eq_left h2, endpointExp_neg_eq]
  congr 1
  have s1 : π * I / 2 / 2 = I * π / 4 := by ring
  have s2 : -(π * I / 2) / 2 = -(I * π / 4) := by ring
  rw [scale (log ζ) _ (π * I / 2) rfl, s1] at e1 e2
  rw [scale (log ζ) _ (-(π * I / 2)) (sub_eq_add_neg _ _), s2] at e3 e4
  rw [← sqrt_eq h0] at e1 e2 e3 e4
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [endpointMid, chBesselR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add] <;>
    assumption

private theorem log_neg_I_mul' (h0 : ζ ≠ 0) (h : arg ζ < -(π / 2)) :
    log (-I * ζ) = log ζ + 3 * π * I / 2 := by
  have h1 := log_exp_mul h0 (γ := 3 * π / 2)
    ⟨by linarith [neg_pi_lt_arg ζ, Real.pi_pos], by linarith⟩
  have h2 : exp ((3 * π / 2 : ℝ) * I) = -I := by
    rw [show ((3 * π / 2 : ℝ) : ℂ) * I = π * I + π / 2 * I by push_cast; ring,
      exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I, neg_one_mul]
  rw [h2] at h1; rw [h1]; push_cast; ring

/-- **`β = 0`, left half-plane** (the sectors `Ω₃, Ω₄, Ω₅, Ω₆`): `chPsi α 0` is the Bessel matrix
`H_L` times the constant matrix of the sector. -/
theorem chPsi_zero_eq_left (h : CHParam α 0) (hζ : ζ.re < 0) :
    chPsi α 0 ζ = chBesselL α ζ * chConst α 0 (chSector ζ) := by
  have h0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have h0' : -ζ ≠ 0 := neg_ne_zero.2 h0
  have hπ := Real.pi_pos
  have hζ' : 0 < (-ζ).re := by simpa using hζ
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hζ'))
  have hB := (log_I_mul h0' h2.le).symm
  have hA := (log_neg_I_mul h0' h1).symm
  rw [mul_neg] at hB
  rw [neg_mul_neg] at hA
  obtain ⟨e1, e2, e3, e4⟩ := entries h h0 hA hB
  have key : endpointSol 0 α (-chC₁₂ α 0) (-chC₂₁ α 0) ζ = .of fun i ↦
      ![endpointColA 0 α (-chC₂₁ α 0) (log (-ζ) - π * I / 2) i,
        endpointColB 0 α (-chC₁₂ α 0) (log (-ζ) + π * I / 2) i] := by
    have habs : π / 2 < |arg ζ| := by
      by_contra! hc
      have := abs_arg_le_pi_div_two_iff.1 hc
      linarith
    rw [endpointSol]
    rcases lt_abs.1 habs with hc | hc
    · have m1 := log_I_mul' h0 hc
      have m2 := log_neg_I_mul h0 (by linarith : -(π / 2) < arg ζ)
      rw [neg_mul] at m2
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), endpointUp, hA, hB, m1, m2]
      simp
    · have m1 := log_I_mul h0 (by linarith : arg ζ ≤ π / 2)
      have m2 := log_neg_I_mul' h0 (by linarith : arg ζ < -(π / 2))
      rw [neg_mul] at m2
      rw [ite_eq_left (by linarith), endpointLow, hA, hB, m1, m2]
      simp
  rw [chPsi, key, endpointExp_neg_eq]
  congr 1
  have s1 : π * I / 2 / 2 = I * π / 4 := by ring
  have s2 : -(π * I / 2) / 2 = -(I * π / 4) := by ring
  rw [scale (log (-ζ)) _ (-(π * I / 2)) (sub_eq_add_neg _ _), s2] at e1 e2
  rw [scale (log (-ζ)) _ (π * I / 2) rfl, s1] at e3 e4
  rw [← sqrt_eq h0'] at e1 e2 e3 e4
  have n1 : I * -ζ / 2 = -(I * ζ / 2) := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [chBesselL, chBesselR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add, zero_mul,
      one_mul, mul_one, n1, neg_neg] <;>
    assumption

/-- **`β = 0`, the first sector** `0 < arg ζ < π/4`, for complex `α` with `Re α > -1/2`. -/
theorem chPsi_zero_sector_one (hα : -(1 / 2) < α.re) (hζ : arg ζ ∈ Ioo 0 (π / 4)) :
    chPsi α 0 ζ = chBesselR α ζ * chE α := by
  have h0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hπ := Real.pi_pos
  have hre : 0 < ζ.re := (abs_arg_lt_pi_div_two_iff.1
    (abs_lt.2 ⟨by linarith [hζ.1], by linarith [hζ.2]⟩)).resolve_right h0
  rw [chPsi_zero_eq_right (chParam_zero hα) hre, chSector_eq 4 hζ]
  change _ * chE (α + 0) = _
  rw [add_zero]

/-- The matrices for `besselK` and for `besselKC` agree for `|arg ζ| ≤ π/4`. -/
theorem chBesselR_ofReal (α : ℝ) (h0 : ζ ≠ 0) (hζ : |arg ζ| ≤ π / 4) :
    chBesselR α ζ = chBesselReal α ζ := by
  have hre : |ζ.im| ≤ ζ.re := by
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hζ
    rw [Real.cos_abs, Real.cos_pi_div_four, cos_arg h0, le_div_iff₀ (norm_pos_iff.2 h0)] at hc
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h3 : 0 ≤ √2 / 2 * ‖ζ‖ := by positivity
    have h4 := Complex.sq_norm ζ
    rw [normSq_apply] at h4
    refine abs_le_of_sq_le_sq ?_ (h3.trans hc)
    nlinarith [mul_self_le_mul_self h3 hc]
  have hpos : 0 < ζ.re := (abs_arg_lt_pi_div_two_iff.1
    (hζ.trans_lt (by linarith [Real.pi_pos]))).resolve_right h0
  have hn : ‖I * ζ / 2‖ = ‖ζ‖ / 2 := by simp
  have hsq := Complex.sq_norm ζ
  rw [normSq_apply] at hsq
  have hp := norm_nonneg ζ
  have him : 4 * |ζ.im| < 3 * ‖ζ‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, sq_abs]
    nlinarith [mul_self_le_mul_self (abs_nonneg ζ.im) hre, abs_mul_abs_self ζ.im, mul_pos hpos hpos]
  obtain ⟨i1, i2⟩ := abs_le.1 (le_refl |ζ.im|)
  have w1 : I * ζ / 2 ∈ besselSector := by
    change -(3 / 4) * ‖I * ζ / 2‖ < (I * ζ / 2).re
    rw [hn, show (I * ζ / 2).re = -ζ.im / 2 by simp]
    linarith
  have w2 : -(I * ζ / 2) ∈ besselSector := by
    change -(3 / 4) * ‖-(I * ζ / 2)‖ < (-(I * ζ / 2)).re
    rw [norm_neg, hn, show (-(I * ζ / 2)).re = ζ.im / 2 by simp; ring]
    linarith
  have a1 : (α : ℂ) + 1 / 2 = ((α + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have a2 : (α : ℂ) - 1 / 2 = ((α - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [chBesselR, chBesselReal, a1, a2]
  simp only [besselKC_ofReal _ w1, besselKC_ofReal _ w2]

/-- **`β = 0`, the first sector, real `α > -1/2`**: the formula with the function `besselK`. -/
theorem chPsi_zero_sector_one_real {α : ℝ} (hα : -(1 / 2) < α) (hζ : arg ζ ∈ Ioo 0 (π / 4)) :
    chPsi α 0 ζ = chBesselReal α ζ * chE α := by
  have h0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  rw [chPsi_zero_sector_one (by simpa using hα) hζ,
    chBesselR_ofReal α h0 (by rw [abs_of_pos hζ.1]; exact hζ.2.le)]

end RiemannHilbert
