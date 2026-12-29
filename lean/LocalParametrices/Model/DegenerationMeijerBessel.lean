module

public import LocalParametrices.Model.GeneralMeijerSolution
public import LocalParametrices.Model.Bessel
public import LocalParametrices.SpecialFunctions.Hankel

/-!
# Chapter 16, `r = 1`: the Meijer G-functions and the parametrix are Bessel functions

The functions `meijerG b J` of `ℓ = log z` are those of `SpecialFunctions/MeijerG.lean`: the
Mellin-Barnes integrals with the factor `1 / (2πi)`. Here there are two parameters `b₀`, `b₁`.

* `meijerG_univ_eq_besselK`: `G^{2,0}_{0,2}(z) = 2 z^((b₀+b₁)/2) K_{b₀-b₁}(2 √z)`.
* `meijerG_zero_eq_besselJ`: `G^{1,0}_{0,2}(z) = z^((b₀+b₁)/2) J_{b₀-b₁}(2 √z)`.
* `meijerG_univ_eq_besselK_pos`, `meijerG_zero_eq_besselJ_pos`: the same for `z > 0`.
* `meijerPsi_eq_besselPsi_upper`, `meijerPsi_eq_besselPsi_lower`: for `r = 1` and `φ = π/3` the
  explicit solution `meijerPsi` is the Bessel parametrix `besselPsi (b₀ - b₁)` of chapter 2 at `-ζ`,
  times explicit constant matrices. The right factor depends on the half-plane, because the cyclic
  jump of the first problem is on `ζ < 0`, and the Bessel problem has its cut on `-ζ < 0`.
* `meijerPsi_alpha_zero`: the case `b = (α, 0)`.

There is no condition on the real parameters `b₀`, `b₁`.
-/

@[expose] public section

open Complex Filter Topology Set Bornology
open scoped Real

namespace RiemannHilbert

/-! ### The function `G^{2,0}_{0,2}` -/

private theorem exp_half_log {z : ℝ} (hz : 0 < z) : exp ((Real.log z : ℂ) / 2) = (√z : ℝ) := by
  rw [show (Real.log z : ℂ) / 2 = ((Real.log z / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp,
    ← Real.log_sqrt hz.le, Real.exp_log (Real.sqrt_pos.2 hz)]

private theorem eulerProd_two (b : Fin 2 → ℝ) (ℓ : ℂ) :
    HasDerivAt (eulerOp (b 0) (meijerG b Finset.univ))
      (b 1 * eulerOp (b 0) (meijerG b Finset.univ) ℓ + exp ℓ * meijerG b Finset.univ ℓ) ℓ := by
  have hG := differentiable_meijerG b Finset.univ
  have h1 := eulerProd_meijerG b Finset.univ ℓ
  have h2 : (paramList b Finset.univ).Perm [b 0, b 1] := by
    rw [← Multiset.coe_eq_coe, coe_paramList]
    rfl
  rw [eulerProd_perm h2 hG] at h1
  simp only [eulerProd_cons, eulerProd_nil, Finset.card_univ, Fintype.card_fin] at h1
  refine (differentiable_eulerOp (b 0) hG ℓ).hasDerivAt.congr_deriv ?_
  rw [eulerOp] at h1
  linear_combination h1

/-- `(w/2)^(-(b₀+b₁)) G(z)` with `z = (w/2)²`. -/
private noncomputable def redF (b : Fin 2 → ℝ) (w : ℂ) : ℂ :=
  exp (-((b 0 + b 1) * log (w / 2))) * meijerG b Finset.univ (2 * log (w / 2))

private noncomputable def redG (b : Fin 2 → ℝ) (w : ℂ) : ℂ :=
  2 / w * (exp (-((b 0 + b 1) * log (w / 2))) *
    eulerOp (b 0) (meijerG b Finset.univ) (2 * log (w / 2)))

private theorem besselSystem_red (b : Fin 2 → ℝ) :
    BesselSystem ((b 0 - b 1 : ℝ) : ℂ) slitPlane (redF b) (redG b) := by
  intro w hw
  have h0 := slitPlane_ne_zero hw
  have hs : w / 2 ∈ slitPlane := by simpa [mem_slitPlane_iff] using hw
  have hl : HasDerivAt (fun w : ℂ ↦ log (w / 2)) w⁻¹ w := by
    refine (((hasDerivAt_id w).div_const 2).clog hs).congr_deriv ?_
    simp only [id]; field_simp
  have he : HasDerivAt (fun w : ℂ ↦ exp (-((b 0 + b 1) * log (w / 2))))
      (exp (-((b 0 + b 1) * log (w / 2))) * -((b 0 + b 1) * w⁻¹)) w :=
    (hl.const_mul ((b 0 : ℂ) + b 1)).fun_neg.cexp
  have hl2 := hl.const_mul 2
  have hG := (differentiable_meijerG b Finset.univ (2 * log (w / 2))).hasDerivAt.comp w hl2
  have hE := (eulerProd_two b (2 * log (w / 2))).comp w hl2
  have hz : exp (2 * log (w / 2)) = (w / 2) ^ 2 := by
    rw [two_mul, exp_add, exp_log (half_ne_zero h0)]; ring
  rw [hz] at hE
  have hd : HasDerivAt (fun w : ℂ ↦ 2 / w) (-2 / w ^ 2) w := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv h0).const_mul 2
  constructor
  · refine (he.mul hG).congr_deriv ?_
    simp only [redF, redG, eulerOp, Function.comp_apply]
    push_cast
    field_simp
    ring
  · refine (hd.mul (he.mul hE)).congr_deriv ?_
    simp only [redF, redG, Function.comp_apply, Pi.mul_apply]
    push_cast
    field_simp
    ring

private theorem tendsto_red (b : Fin 2 → ℝ) :
    Tendsto (fun t : ℝ ↦ (2 * (2 * t : ℂ)) ^ (1 / 2 : ℂ) * exp (2 * t) * redF b (2 * t)) atTop
      (𝓝 (2 * (Real.sqrt π : ℝ))) := by
  have h := (tendsto_meijerG_univ b 0).const_mul 2
  have hc : (meijerConst (Fintype.card (Fin 2)) : ℂ) = (Real.sqrt π : ℝ) := by
    rw [ofReal_inj, meijerConst, Fintype.card_fin]
    norm_num
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have e1 : (2 * (2 * t : ℂ)) ^ (1 / 2 : ℂ) = 2 * exp (log t / 2) := by
    have h4 : log (4 : ℂ) = 2 * log 2 := by
      have h5 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have h6 := congrArg ofReal h5
      rw [ofReal_mul, ofReal_log (by norm_num), ofReal_log (by norm_num), ofReal_ofNat,
        ofReal_ofNat] at h6
      exact h6
    have h6 : log (((4 : ℝ) : ℂ) * t) = log 4 + log t := by
      rw [log_ofReal_mul (by norm_num) ht0, ofReal_log (by norm_num)]; norm_num
    have h7 : (2 * (2 * t : ℂ)) = ((4 : ℝ) : ℂ) * t := by push_cast; ring
    rw [h7, cpow_def_of_ne_zero (mul_ne_zero (by norm_num) ht0), h6, h4,
      show (2 * log 2 + log (t : ℂ)) * (1 / 2) = log 2 + log t / 2 by ring, exp_add,
      exp_log two_ne_zero]
  rw [redF, e1, show (2 * t : ℂ) / 2 = t by ring, ← ofReal_log ht.le]
  simp only [iteratedDeriv_zero, pow_zero, div_one, Fintype.card_fin, meijerGamma,
    Fin.sum_univ_two]
  push_cast
  have e2 : exp (2 * t - (b 0 + b 1 - (2 - 1) / 2) * (Real.log t : ℂ)) =
      exp ((Real.log t : ℂ) / 2) * exp (2 * t) * exp (-((b 0 + b 1) * (Real.log t : ℂ))) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [e2]; ring

private theorem redF_eq {b : Fin 2 → ℝ} (hb : b 1 ≤ b 0) {w : ℂ} (hw : w ∈ besselSector) :
    redF b w = 2 * besselK (b 0 - b 1) w := by
  set ν := b 0 - b 1 with hνdef
  have hν : 0 ≤ ν := sub_nonneg.2 hb
  have hm : besselSector ⊆ slitPlane := fun _ ↦ mem_slitPlane_of_mem_besselSector
  have hsys := (besselSystem_red b).mono hm
  obtain ⟨A, B, hAB⟩ : ∃ A B : ℂ, ∀ z ∈ besselSector,
      redF b z = A * besselI ν z + B * besselK ν z := by
    refine ⟨-(w * (redF b w * -besselK (ν + 1) w - redG b w * besselK ν w)),
      w * (redF b w * besselI (ν + 1) w - redG b w * besselI ν w), fun z hz ↦ ?_⟩
    have h := hsys.eq_add (k := besselK ν) (k' := fun w ↦ -besselK (ν + 1) w)
      (besselI_mul_besselK_wronskian hν hz)
    rw [hsys.wronskian_const (besselSystem_K hν) isOpen_besselSector isPreconnected_besselSector
        (fun _ ↦ ne_zero_of_mem_besselSector) hz hw,
      hsys.wronskian_const ((besselSystem_I (ν : ℂ)).mono hm) isOpen_besselSector
        isPreconnected_besselSector (fun _ ↦ ne_zero_of_mem_besselSector) hz hw] at h
    exact h
  have hsp := sqrt_pi_ne_zero
  have hsec : ∀ t : ℝ, 0 < t → (2 * t : ℂ) ∈ besselSector := fun t ht ↦
    mem_besselSector_of_re_pos (by simpa using ht)
  have hinf : Tendsto (fun t : ℝ ↦ (2 * t : ℂ)) atTop (cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    refine (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [abs_of_pos ht]
  -- the behaviour of `K` and `I`
  have tK : Tendsto (fun t : ℝ ↦ (2 * (2 * t : ℂ)) ^ (1 / 2 : ℂ) * exp (2 * t) *
      besselK ν (2 * t)) atTop (𝓝 (Real.sqrt π : ℝ)) := by
    have h := ((tendsto_besselK_normalized hν hinf (by
      rw [eventually_map]
      filter_upwards [eventually_gt_atTop 0] with t ht using hsec t ht)).comp
        tendsto_map).mul_const ((Real.sqrt π : ℝ) : ℂ)
    rw [one_mul] at h
    refine h.congr fun t ↦ ?_
    simp only [Function.comp_apply]
    field_simp
  have tI : Tendsto (fun t : ℝ ↦ besselIHat ν (2 * t)) atTop (𝓝 1) := by
    obtain ⟨C, R, hC, hR, h⟩ := exists_besselI_asymptotics hν
    have hn := tendsto_norm_cobounded_atTop.comp hinf
    have t0 : Tendsto (fun t : ℝ ↦ (2 * t : ℂ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv₀_cobounded.comp hinf
    have t1 : Tendsto (fun t : ℝ ↦ C / ‖(2 * t : ℂ)‖ ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hn)
    have t2 : Tendsto (fun t : ℝ ↦ besselIHat ν (2 * t) - (1 - besselCoeff ν / (2 * t))) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm' ?_ t1
      filter_upwards [hn.eventually_ge_atTop R, eventually_gt_atTop 0] with t h1 ht
      refine h _ h1 ?_
      have h2 : ‖(2 * t : ℂ)‖ = 2 * t := by simp [abs_of_pos ht]
      have h3 : (2 * t : ℂ).re = 2 * t := by simp
      rw [h2, h3]; linarith
    have t3 := t2.add ((t0.const_mul (besselCoeff ν)).const_sub 1)
    rw [mul_zero, sub_zero, zero_add] at t3
    exact t3.congr fun t ↦ by ring
  have t2 := tendsto_red b
  -- the exponentially small factor
  have te : Tendsto (fun t : ℝ ↦ exp (-(4 * t : ℂ))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).congr fun t ↦ ?_
    rw [norm_exp]; simp
  have hA : A = 0 := by
    have l1 := te.mul t2
    have l2 := ((tI.const_mul (A * ((Real.sqrt π : ℝ) : ℂ)⁻¹))).add ((te.mul tK).const_mul B)
    have l3 := tendsto_nhds_unique (l1.congr' ?_) l2
    · rw [zero_mul, zero_mul, mul_zero, add_zero, mul_one] at l3
      exact (mul_eq_zero.1 l3.symm).resolve_right (inv_ne_zero hsp)
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [hAB _ (hsec t ht), besselIHat]
      have e : exp (-(4 * t : ℂ)) * exp (2 * t) = exp (-(2 * t)) := by
        rw [← exp_add]; congr 1; ring
      linear_combination A * besselI ν (2 * t) * (2 * (2 * t : ℂ)) ^ (1 / 2 : ℂ) *
        (e - exp (-(2 * t)) * mul_inv_cancel₀ hsp)
  have hB : B = 2 := by
    have l3 := tendsto_nhds_unique (t2.congr' ?_) (tK.const_mul B)
    · exact (mul_right_cancel₀ hsp l3).symm
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [hAB _ (hsec t ht), hA]; ring
  rw [hAB w hw, hA, hB]; ring

private theorem meijerG_swap (b : Fin 2 → ℝ) :
    meijerG ![b 1, b 0] Finset.univ = meijerG b Finset.univ := by
  funext ℓ
  have h1 : meijerKernel ![b 1, b 0] Finset.univ = meijerKernel b Finset.univ := by
    funext s; simp [meijerKernel, mul_comm]
  have h2 : meijerBase ![b 1, b 0] = meijerBase b := by simp [meijerBase, add_comm]
  rw [meijerG, meijerG, h1, h2]

private theorem two_exp_mem {ℓ : ℂ} (hℓ : |ℓ.im| ≤ 3 * π / 2) :
    2 * exp (ℓ / 2) ∈ besselSector := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.1 hℓ
  have him : (ℓ / 2).im = ℓ.im / 2 := by simp
  have hc : -(3 / 4) < Real.cos (ℓ.im / 2) := by
    have h3 : Real.cos (3 * π / 4) ≤ Real.cos |ℓ.im / 2| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
        (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [Real.cos_abs, show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four] at h3
    have h4 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  change -(3 / 4) * ‖2 * exp (ℓ / 2)‖ < (2 * exp (ℓ / 2)).re
  have h5 : (2 * exp (ℓ / 2)).re = 2 * (Real.exp (ℓ / 2).re * Real.cos (ℓ.im / 2)) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul, exp_re]
    push_cast; rw [← him]
  rw [h5, norm_mul, norm_exp, norm_ofNat]
  nlinarith [Real.exp_pos (ℓ / 2).re]

/-- **`G^{2,0}_{0,2}(-; b₀, b₁ | z) = 2 z^((b₀+b₁)/2) K_{b₀-b₁}(2 √z)`**, with `z = exp ℓ`, for all
real parameters and `|arg z| ≤ 3π/2`, on the universal cover. -/
theorem meijerG_univ_eq_besselK (b : Fin 2 → ℝ) {ℓ : ℂ} (hℓ : |ℓ.im| ≤ 3 * π / 2) :
    meijerG b Finset.univ ℓ =
      2 * exp ((b 0 + b 1) / 2 * ℓ) * besselK (b 0 - b 1) (2 * exp (ℓ / 2)) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.1 hℓ
  have him : (ℓ / 2).im = ℓ.im / 2 := by simp
  have hw := two_exp_mem hℓ
  have hl : log (2 * exp (ℓ / 2) / 2) = ℓ / 2 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, log_exp (by rw [him]; linarith) (by rw [him]; linarith)]
  have key : redF b (2 * exp (ℓ / 2)) = 2 * besselK (b 0 - b 1) (2 * exp (ℓ / 2)) := by
    rcases le_total (b 1) (b 0) with h | h
    · exact redF_eq h hw
    · have h3 := redF_eq (b := ![b 1, b 0]) (by simpa using h) hw
      rw [redF, meijerG_swap] at h3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h3
      rw [← neg_sub, besselK_neg] at h3
      rw [redF, ← h3, add_comm (b 0 : ℂ)]
  rw [redF, hl, mul_div_cancel₀ _ two_ne_zero] at key
  have e : exp ((b 0 + b 1) / 2 * ℓ) * exp (-((b 0 + b 1) * (ℓ / 2))) = 1 := by
    rw [← exp_add, ← exp_zero]; congr 1; ring
  linear_combination exp ((b 0 + b 1) / 2 * ℓ) * key - meijerG b Finset.univ ℓ * e

/-- The same for `z > 0`. -/
theorem meijerG_univ_eq_besselK_pos (b : Fin 2 → ℝ) {z : ℝ} (hz : 0 < z) :
    meijerG b Finset.univ (Real.log z) =
      2 * (z : ℂ) ^ ((b 0 + b 1) / 2 : ℂ) * besselK (b 0 - b 1) (2 * √z) := by
  rw [meijerG_univ_eq_besselK b (by rw [ofReal_im, abs_zero]; positivity), exp_half_log hz,
    cpow_def_of_ne_zero (ofReal_ne_zero.2 hz.ne'), ofReal_log hz.le, mul_comm (log (z : ℂ))]

/-! ### The function `G^{1,0}_{0,2}` -/

private theorem meijerG_zero_aux (b : Fin 2 → ℝ) {ℓ : ℂ} (hℓ : |ℓ.im| ≤ π / 2) :
    meijerG b {0} ℓ = exp ((b 0 + b 1) / 2 * ℓ) * besselJ (b 0 - b 1) (2 * exp (ℓ / 2)) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.1 hℓ
  have h := meijerG_eq_sum b {0} ℓ
  have hc : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
  have k0 : expEsymm b {1} 0 = 1 := by simp [expEsymm]
  have k1 : expEsymm b {1} 1 = exp (-(2 * π * I * b 1)) := by
    simp [expEsymm, Multiset.esymm, Multiset.powersetCard_one]
  rw [hc, Finset.card_singleton, Finset.sum_singleton, Finset.sum_range_succ,
    Finset.sum_range_one, k0, k1, meijerG_univ_eq_besselK, meijerG_univ_eq_besselK] at h
  · have hre : 0 < (2 * exp (ℓ / 2)).re := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul, exp_re]
      have := Real.cos_pos_of_mem_Ioo (x := (ℓ / 2).im)
        ⟨by simp; linarith, by simp; linarith⟩
      exact mul_pos two_pos (mul_pos (Real.exp_pos _) this)
    have e1 : 2 * exp ((ℓ - I * π * ((1 : ℕ) - 2 * (0 : ℕ))) / 2) = -(I * (2 * exp (ℓ / 2))) := by
      rw [show (ℓ - I * π * ((1 : ℕ) - 2 * (0 : ℕ))) / 2 = ℓ / 2 - π / 2 * I by push_cast; ring,
        exp_sub, exp_pi_div_two_mul_I, div_I]; ring
    have e2 : 2 * exp ((ℓ - I * π * ((1 : ℕ) - 2 * (1 : ℕ))) / 2) = I * (2 * exp (ℓ / 2)) := by
      rw [show (ℓ - I * π * ((1 : ℕ) - 2 * (1 : ℕ))) / 2 = ℓ / 2 + π / 2 * I by push_cast; ring,
        exp_add, exp_pi_div_two_mul_I]; ring
    have m1 : -(I * (2 * exp (ℓ / 2))) ∈ besselSector := by
      rw [← e1]
      refine two_exp_mem ?_
      rw [show (ℓ - I * π * ((1 : ℕ) - 2 * (0 : ℕ))).im = ℓ.im - π by simp]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have m2 : I * (2 * exp (ℓ / 2)) ∈ besselSector := by
      rw [← e2]
      refine two_exp_mem ?_
      simp only [sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      norm_num
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [e1, e2, besselK_neg_I_mul _ hre m1, besselK_I_mul _ hre m2] at h
    have x1 : exp (I * π * b 1) * exp ((b 0 + b 1) / 2 * (ℓ - I * π * ((1 : ℕ) - 2 * (0 : ℕ)))) *
        exp (π / 2 * (b 0 - b 1 : ℝ) * I) = exp ((b 0 + b 1) / 2 * ℓ) := by
      rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
    have x2 : exp (I * π * b 1) * exp (-(2 * π * I * b 1)) *
        exp ((b 0 + b 1) / 2 * (ℓ - I * π * ((1 : ℕ) - 2 * (1 : ℕ)))) *
        exp (-(π / 2 * (b 0 - b 1 : ℝ) * I)) = exp ((b 0 + b 1) / 2 * ℓ) := by
      rw [← exp_add, ← exp_add, ← exp_add]; congr 1; push_cast; ring
    have hpi : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
    refine mul_left_cancel₀ hpi ?_
    rw [besselJ_eq_hankel, ← ofReal_sub]
    generalize hankelH1 _ _ = H₁ at *
    generalize hankelH2 _ _ = H₂ at *
    linear_combination h + π * I * H₁ * x1 + π * I * H₂ * x2
  · norm_num
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp only [Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero, mul_one, sub_im, mul_im, I_re,
      ofReal_im, I_im, ofReal_re, one_mul, zero_add]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **`G^{1,0}_{0,2}(-; b₀, b₁ | z) = z^((b₀+b₁)/2) J_{b₀-b₁}(2 √z)`**, with `z = exp ℓ`, for all
real parameters and `|arg z| < 2π`, on the universal cover. -/
theorem meijerG_zero_eq_besselJ (b : Fin 2 → ℝ) {ℓ : ℂ} (hℓ : |ℓ.im| < 2 * π) :
    meijerG b {0} ℓ = exp ((b 0 + b 1) / 2 * ℓ) * besselJ (b 0 - b 1) (2 * exp (ℓ / 2)) := by
  have hπ := Real.pi_pos
  set S : Set ℂ := im ⁻¹' Ioo (-(2 * π)) (2 * π) with hS
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_im
  have hSc : IsPreconnected S :=
    ((convex_Ioo _ _).is_linear_preimage imLm.isLinear).isPreconnected
  have a1 : AnalyticOnNhd ℂ (meijerG b {0}) S :=
    (differentiable_meijerG b {0}).differentiableOn.analyticOnNhd hSo
  have a2 : AnalyticOnNhd ℂ (fun ℓ ↦ exp ((b 0 + b 1) / 2 * ℓ) *
      besselJ (b 0 - b 1) (2 * exp (ℓ / 2))) S := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hSo
    have hs : 2 * exp (z / 2) ∈ slitPlane := by
      have h1 : (2 : ℂ) * exp (z / 2) = ((2 : ℝ) : ℂ) * exp (z / 2) := by norm_num
      have him : (z / 2).im = z.im / 2 := by simp
      rw [mem_slitPlane_iff_arg, h1, arg_ofReal_mul two_pos, arg_exp,
        (toIocMod_eq_self _).2 ⟨by rw [him]; linarith [hz.1], by rw [him]; linarith [hz.2]⟩, him]
      exact ⟨by linarith [hz.2], mul_ne_zero (by norm_num) (exp_ne_zero _)⟩
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ 2 * exp (z / 2)) z := by fun_prop
    have h3 : DifferentiableAt ℂ (fun z ↦ besselJ (b 0 - b 1) (2 * exp (z / 2))) z :=
      DifferentiableAt.comp (g := besselJ (b 0 - b 1)) (f := fun z : ℂ ↦ 2 * exp (z / 2)) z
        (analyticAt_besselJ _ hs).differentiableAt h2
    exact (DifferentiableAt.mul (by fun_prop) h3).differentiableWithinAt
  refine a1.eqOn_of_preconnected_of_eventuallyEq a2 hSc (z₀ := 0) ⟨by rw [zero_im]; linarith,
    by rw [zero_im]; linarith⟩ ?_ (abs_lt.1 hℓ)
  have h3 : im ⁻¹' Ioo (-(π / 2)) (π / 2) ∈ 𝓝 (0 : ℂ) :=
    (isOpen_Ioo.preimage continuous_im).mem_nhds
      ⟨by rw [zero_im]; linarith, by rw [zero_im]; linarith⟩
  filter_upwards [h3] with z hz using meijerG_zero_aux b (abs_le.2 ⟨hz.1.le, hz.2.le⟩)

/-- The same for `z > 0`. -/
theorem meijerG_zero_eq_besselJ_pos (b : Fin 2 → ℝ) {z : ℝ} (hz : 0 < z) :
    meijerG b {0} (Real.log z) =
      (z : ℂ) ^ ((b 0 + b 1) / 2 : ℂ) * besselJ (b 0 - b 1) (2 * √z) := by
  rw [meijerG_zero_eq_besselJ b (by rw [ofReal_im, abs_zero]; positivity), exp_half_log hz,
    cpow_def_of_ne_zero (ofReal_ne_zero.2 hz.ne'), ofReal_log hz.le, mul_comm (log (z : ℂ))]

/-! ### The explicit solution for `r = 1` -/

private theorem frame_col (b : Fin (1 + 1) → ℝ) (f : Fin (1 + 1) → ℂ → ℂ) (k : Fin (1 + 1))
    {F : ℂ → ℂ} {c ε ℓ : ℂ}
    (h : f k =ᶠ[𝓝 ℓ] fun ℓ ↦ c * exp ((b 0 + b 1) / 2 * ℓ) * F (ε * exp (ℓ / 2)))
    (hF : DifferentiableAt ℂ F (ε * exp (ℓ / 2))) :
    meijerFrame b f ℓ 0 k = (√(2 * π) : ℂ)⁻¹ * (c * F (ε * exp (ℓ / 2))) ∧
    meijerFrame b f ℓ 1 k = (√(2 * π) : ℂ)⁻¹ * I * (c * ((b 0 + b 1) / 2 * F (ε * exp (ℓ / 2)) +
      1 / 2 * (ε * exp (ℓ / 2) * deriv F (ε * exp (ℓ / 2))))) := by
  have hσ : (meijerSigma b : ℂ) = -((b 0 + b 1) / 2) := by
    rw [meijerSigma, Fin.sum_univ_two]; push_cast; ring
  have e : exp (meijerSigma b * ℓ) * exp ((b 0 + b 1) / 2 * ℓ) = 1 := by
    rw [hσ, ← exp_add, ← exp_zero]; congr 1; ring
  have d1 : HasDerivAt (fun ℓ : ℂ ↦ ε * exp (ℓ / 2)) (ε * (exp (ℓ / 2) * (1 / 2))) ℓ :=
    ((hasDerivAt_id ℓ).div_const 2).cexp.const_mul ε
  have d2 : HasDerivAt (fun ℓ : ℂ ↦ c * exp ((b 0 + b 1) / 2 * ℓ))
      (c * (exp ((b 0 + b 1) / 2 * ℓ) * ((b 0 + b 1) / 2 * 1))) ℓ :=
    ((hasDerivAt_id ℓ).const_mul ((b 0 + b 1) / 2 : ℂ)).cexp.const_mul c
  have d3 := (d2.mul (HasDerivAt.comp (h₂ := F) (h := fun ℓ : ℂ ↦ ε * exp (ℓ / 2)) ℓ
    hF.hasDerivAt d1)).congr_of_eventuallyEq h
  constructor
  · simp only [meijerFrame, Matrix.of_apply, Fin.val_zero, pow_zero, iteratedDeriv_zero, pow_one,
      h.self_of_nhds]
    linear_combination (√(2 * π) : ℂ)⁻¹ * c * F (ε * exp (ℓ / 2)) * e
  · simp only [meijerFrame, Matrix.of_apply, Fin.val_one, pow_one, iteratedDeriv_one, d3.deriv,
      Function.comp_apply]
    linear_combination (√(2 * π) : ℂ)⁻¹ * I * (c * ((b 0 + b 1) / 2 * F (ε * exp (ℓ / 2)) +
      1 / 2 * (ε * exp (ℓ / 2) * deriv F (ε * exp (ℓ / 2))))) * e

private theorem shift_eq (b : Fin (1 + 1) → ℝ) :
    (meijerShift b : ℂ) = (b 0 + b 1) / 2 - 1 / 4 := by
  rw [meijerShift, meijerGamma, Fin.sum_univ_two]; simp; ring

private theorem sheet_zero (b : Fin (1 + 1) → ℝ) {ℓ : ℂ} (h1 : -(π / 2) < ℓ.im)
    (h2 : ℓ.im < 5 * π / 2) : meijerSheet b 0 ℓ = 2 * exp (-(π * I / 4)) *
      exp ((b 0 + b 1) / 2 * ℓ) * besselK (b 0 - b 1) (-(2 * I) * exp (ℓ / 2)) := by
  have him : (ℓ + I * π * (2 * (0 : ℕ) - (1 : ℕ))).im = ℓ.im - π := by simp; ring
  have e1 : 2 * exp ((ℓ + I * π * (2 * (0 : ℕ) - (1 : ℕ))) / 2) = -(2 * I) * exp (ℓ / 2) := by
    rw [show (ℓ + I * π * (2 * (0 : ℕ) - (1 : ℕ))) / 2 = ℓ / 2 - π / 2 * I by push_cast; ring,
      exp_sub, exp_pi_div_two_mul_I, div_I]; ring
  rw [meijerSheet, meijerG_univ_eq_besselK b (by
    rw [him]; exact abs_le.2 ⟨by linarith, by linarith⟩), e1, shift_eq]
  have e2 : exp (-(I * π * (2 * (0 : ℕ) - (1 : ℕ)) * ((b 0 + b 1) / 2 - 1 / 4))) *
      exp ((b 0 + b 1) / 2 * (ℓ + I * π * (2 * (0 : ℕ) - (1 : ℕ)))) =
      exp (-(π * I / 4)) * exp ((b 0 + b 1) / 2 * ℓ) := by
    rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
  linear_combination 2 * besselK (b 0 - b 1) (-(2 * I) * exp (ℓ / 2)) * e2

private theorem sheet_one (b : Fin (1 + 1) → ℝ) {ℓ : ℂ} (h1 : -(5 * π / 2) < ℓ.im)
    (h2 : ℓ.im < π / 2) : meijerSheet b 1 ℓ = 2 * exp (π * I / 4) *
      exp ((b 0 + b 1) / 2 * ℓ) * besselK (b 0 - b 1) (2 * I * exp (ℓ / 2)) := by
  have him : (ℓ + I * π * (2 * (1 : ℕ) - (1 : ℕ))).im = ℓ.im + π := by simp; ring
  have e1 : 2 * exp ((ℓ + I * π * (2 * (1 : ℕ) - (1 : ℕ))) / 2) = 2 * I * exp (ℓ / 2) := by
    rw [show (ℓ + I * π * (2 * (1 : ℕ) - (1 : ℕ))) / 2 = ℓ / 2 + π / 2 * I by push_cast; ring,
      exp_add, exp_pi_div_two_mul_I]; ring
  rw [meijerSheet, meijerG_univ_eq_besselK b (by
    rw [him]; exact abs_le.2 ⟨by linarith, by linarith⟩), e1, shift_eq]
  have e2 : exp (-(I * π * (2 * (1 : ℕ) - (1 : ℕ)) * ((b 0 + b 1) / 2 - 1 / 4))) *
      exp ((b 0 + b 1) / 2 * (ℓ + I * π * (2 * (1 : ℕ) - (1 : ℕ)))) =
      exp (π * I / 4) * exp ((b 0 + b 1) / 2 * ℓ) := by
    rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
  linear_combination 2 * besselK (b 0 - b 1) (2 * I * exp (ℓ / 2)) * e2

private theorem rho_facts (b : Fin (1 + 1) → ℝ) :
    meijerRho b 0 1 = exp (π * I / 4) * exp (-(π / 2 * (b 0 - b 1) * I)) ∧
    meijerRho b 1 1 = -(exp (-(π * I / 4)) * exp (π / 2 * (b 0 - b 1) * I)) := by
  have h : tailSet 1 1 = {1} := by decide
  have k0 : expEsymm b {1} 0 = 1 := by simp [expEsymm]
  have k1 : expEsymm b {1} 1 = exp (-(2 * π * I * b 1)) := by
    simp [expEsymm, Multiset.esymm, Multiset.powersetCard_one]
  constructor
  · rw [meijerRho, h, k0, shift_eq, Finset.sum_singleton, pow_zero, one_mul, mul_one, ← exp_add,
      ← exp_add]
    congr 1; push_cast; ring
  · rw [meijerRho, h, k1, shift_eq, Finset.sum_singleton, pow_one, neg_one_mul, neg_mul, neg_mul,
      ← exp_add, ← exp_add, ← exp_add]
    congr 2; push_cast; ring

private theorem two_exp_re {ℓ : ℂ} (h : |ℓ.im| < π) : 0 < (2 * exp (ℓ / 2)).re := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul, exp_re]
  exact mul_pos two_pos (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by push_cast; simp; linarith, by push_cast; simp; linarith⟩))

private theorem G0_upper (b : Fin (1 + 1) → ℝ) {ℓ : ℂ} (h : |ℓ.im| < π) :
    meijerG0 b ℓ * (meijerRho b 1 1)⁻¹ = -(2 * π * I * exp (π * I / 4)) *
      exp ((b 0 + b 1) / 2 * ℓ) * besselI (b 0 - b 1 : ℝ) (-(2 * I) * exp (ℓ / 2)) := by
  have hI := besselI_neg_I_mul ((b 0 - b 1 : ℝ) : ℂ) (two_exp_re h)
  rw [show -(I * (2 * exp (ℓ / 2))) = -(2 * I) * exp (ℓ / 2) by ring] at hI
  rw [hI, meijerG0, meijerG_zero_eq_besselJ b (by linarith [Real.pi_pos]), (rho_facts b).2,
    inv_neg, mul_inv, ← exp_neg, ← exp_neg, neg_neg, pow_one]
  push_cast
  ring

private theorem G0_lower (b : Fin (1 + 1) → ℝ) {ℓ : ℂ} (h : |ℓ.im| < π) :
    meijerG0 b ℓ * (meijerRho b 0 1)⁻¹ = 2 * π * I * exp (-(π * I / 4)) *
      exp ((b 0 + b 1) / 2 * ℓ) * besselI (b 0 - b 1 : ℝ) (2 * I * exp (ℓ / 2)) := by
  have hI := besselI_I_mul ((b 0 - b 1 : ℝ) : ℂ) (two_exp_re h)
  rw [show I * (2 * exp (ℓ / 2)) = 2 * I * exp (ℓ / 2) by ring] at hI
  rw [hI, meijerG0, meijerG_zero_eq_besselJ b (by linarith [Real.pi_pos]), (rho_facts b).1,
    mul_inv, ← exp_neg, ← exp_neg, neg_neg, pow_one]
  push_cast
  ring

private theorem meijerQ_one_one (b : Fin (1 + 1) → ℝ) :
    meijerQ b 1 1 = (4 * (b 0 - b 1) ^ 2 + 3) / 16 - (b 0 + b 1) / 2 := by
  have p : (∏ j, (Polynomial.X - Polynomial.C (b j : ℂ))) = Polynomial.X ^ 2 -
      Polynomial.C (b 0 + b 1 : ℂ) * Polynomial.X + Polynomial.C (b 0 * b 1 : ℂ) := by
    rw [Fin.prod_univ_two, Polynomial.C_add, Polynomial.C_mul]; ring
  have c0 : meijerCoeff b 0 = b 0 * b 1 := by
    rw [meijerCoeff, p]; simp [Polynomial.coeff_X]
  have c1 : meijerCoeff b 1 = -(b 0 + b 1) := by
    rw [meijerCoeff, p]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, -map_add]
  have g : (meijerGamma b : ℂ) = b 0 + b 1 - 1 / 2 := by
    rw [meijerGamma, Fin.sum_univ_two]; simp; ring
  have h : cyclicQ 1 (meijerGamma b) (meijerCoeff b) 1 0 =
      (4 * (b 0 - b 1) ^ 2 - 1) / 16 := by
    rw [cyclicQ]
    simp only [cyclicQ_zero, Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, g]
    norm_num
    ring
  rw [meijerQ, cyclicQ_succ_succ 0 0, h, cyclicQ_zero, g]
  push_cast
  ring

private theorem meijerC_inv (b : Fin (1 + 1) → ℝ) : (meijerC b 0)⁻¹ =
    !![1, 0; I * ((4 * (b 0 - b 1) ^ 2 + 3) / 16 - (b 0 + b 1) / 2), 1] := by
  have hC : meijerC b 0 = !![1, 0; -I * meijerQ b 1 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [meijerC, meijerQ]
  rw [hC, ← meijerQ_one_one]
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The left factor `[[1, 0], [i (4ν² + 3) / 16, 1]] diag (-i √(2π), -i / √(2π))`. -/
noncomputable def meijerBesselLeft (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; I * (4 * ν ^ 2 + 3) / 16, 1] *
    !![-(I * (√(2 * π) : ℂ)), 0; 0, -(I * (√(2 * π) : ℂ)⁻¹)]

/-- The right factor in the upper half-plane. -/
noncomputable def meijerBesselUp : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, exp (π * I / 4); exp (-(π * I / 4)), 0]

/-- The right factor in the lower half-plane. -/
noncomputable def meijerBesselLow : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-exp (-(π * I / 4)), 0; 0, exp (π * I / 4)]

private theorem sq_facts : (√(2 * π) : ℂ)⁻¹ * (2 * π) = √(2 * π) ∧
    (√(2 * π) : ℂ)⁻¹ * 2 = √(2 * π) * (π : ℂ)⁻¹ := by
  have h : 0 < 2 * π := by positivity
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : (√(2 * π) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 h).ne'
  have hs2 : (√(2 * π) : ℂ) * (√(2 * π) : ℂ) = 2 * π := by
    rw [← ofReal_mul, Real.mul_self_sqrt h.le]; push_cast; ring
  have hs3 : (√(2 * π) : ℂ)⁻¹ * (2 * π) = √(2 * π) := by rw [← hs2, inv_mul_cancel_left₀ hs]
  exact ⟨hs3, by linear_combination (π : ℂ)⁻¹ * hs3 -
    (√(2 * π) : ℂ)⁻¹ * 2 * mul_inv_cancel₀ hpi⟩

/-- Assembly: the columns of the Wronskian matrix are `k₀ (F₀, w F₀')` and `k₁ (F₁, w F₁')`. -/
private theorem assemble (b : Fin (1 + 1) → ℝ) {W B C : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ}
    (h : ∀ k, W 0 k = -(I * (√(2 * π) : ℂ)) * (B * C) 0 k ∧
      W 1 k = -(I * (√(2 * π) : ℂ)⁻¹) * (B * C) 1 k +
        I * ((b 0 + b 1) / 2) * W 0 k) :
    (meijerC b 0)⁻¹ * W = meijerBesselLeft (b 0 - b 1) * B * C := by
  rw [meijerC_inv, meijerBesselLeft, Matrix.mul_assoc _ B C]
  generalize B * C = D at *
  ext i k
  obtain ⟨h0, h1⟩ := h k
  match i with
  | 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h0]; ring
  | 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h1, h0]; push_cast; ring

private theorem eventually_im {ℓ : ℂ} {x y : ℝ} (h : ℓ.im ∈ Ioo x y) :
    ∀ᶠ ℓ' in 𝓝 ℓ, ℓ'.im ∈ Ioo x y :=
  (isOpen_Ioo.preimage continuous_im).mem_nhds h

/-- Unfolding of the products of the Bessel matrices with the right factors. -/
local macro "bessel_entries" : tactic => `(tactic|
  simp only [besselMatOne, besselMatTwo, besselMatThree, meijerBesselUp, meijerBesselLow,
    besselKTheta, besselITheta, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one])

/-- **`r = 1`, upper half-plane**: the general Meijer-G parametrix with `φ = π/3` is the Bessel
parametrix of order `b₀ - b₁` at `-ζ`, up to constant matrices on the left and on the right. -/
theorem meijerPsi_eq_besselPsi_upper (b : Fin (1 + 1) → ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    meijerPsi (π / 3) b ζ =
      meijerBesselLeft (b 0 - b 1) * besselPsi (b 0 - b 1) (-ζ) * meijerBesselUp := by
  have hπ := Real.pi_pos
  obtain ⟨hs3, hs4⟩ := sq_facts
  have h0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have ha0 : 0 < arg ζ := by
    refine lt_of_le_of_ne (arg_nonneg_iff.2 hζ.le) fun h ↦ hζ.ne' (arg_eq_zero_iff.1 h.symm).2
  have ha1 : arg ζ < π := lt_of_le_of_ne (arg_le_pi ζ) fun h ↦ hζ.ne' (arg_eq_pi_iff.1 h).2
  have harg : arg (-ζ) = arg ζ - π := arg_neg_eq_arg_sub_pi_of_im_pos hζ
  have hw : 2 * (-ζ) ^ (1 / 2 : ℂ) = -(2 * I) * exp (log ζ / 2) := by
    rw [cpow_def_of_ne_zero (neg_ne_zero.2 h0), ← log_neg_of_pos h0 ha0,
      show (log (-ζ) + π * I) / 2 = log (-ζ) * (1 / 2) + π / 2 * I by ring, exp_add,
      exp_pi_div_two_mul_I]
    linear_combination (2 * exp (log (-ζ) * (1 / 2))) * I_sq
  have him : (log ζ).im = arg ζ := log_im ζ
  rw [meijerPsi, besselPsi, harg, ite_eq_right (by linarith : ¬ arg ζ < -(π / 3)), hw]
  generalize log ζ = ℓ at *
  have hre : 0 < (-(2 * I) * exp (ℓ / 2)).re := by
    have h1 : (-(2 * I) * exp (ℓ / 2)).re = 2 * (Real.exp (ℓ / 2).re * Real.sin (ℓ / 2).im) := by
      simp [exp_im]
    rw [h1]
    exact mul_pos two_pos (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
      (by simp; linarith) (by simp; linarith)))
  have c0 := fun (s : Fin 3) (h : meijerCol b s 0 = meijerSheet b 0) ↦
    frame_col b (meijerCol b s) 0 (F := besselK (b 0 - b 1)) (ε := -(2 * I))
    (c := 2 * exp (-(π * I / 4))) (ℓ := ℓ)
    (by
      rw [h]
      filter_upwards [eventually_im (x := -(π / 2)) (y := 5 * π / 2)
        ⟨by linarith, by linarith⟩] with z hz using sheet_zero b hz.1 hz.2)
    (hasDerivAt_besselK _ (mem_besselSector_of_re_pos hre)).differentiableAt
  by_cases h : arg ζ < π / 3
  · have hsec : 2 * I * exp (ℓ / 2) ∈ besselSector := by
      have := two_exp_mem (ℓ := ℓ + π * I) (by
        simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
        exact abs_le.2 ⟨by linarith, by linarith⟩)
      rw [add_div, exp_add, show π * I / 2 = π / 2 * I by ring, exp_pi_div_two_mul_I] at this
      convert this using 1; ring
    have c1 := frame_col b (meijerCol b 1) 1 (F := besselK (b 0 - b 1)) (ε := 2 * I)
      (c := 2 * exp (π * I / 4)) (ℓ := ℓ)
      (by
        filter_upwards [eventually_im (x := -(5 * π / 2)) (y := π / 2)
          ⟨by linarith, by linarith⟩] with z hz using sheet_one b hz.1 hz.2)
      (hasDerivAt_besselK _ hsec).differentiableAt
    rw [ite_eq_left h, ite_eq_left (by linarith)]
    refine assemble b fun k ↦ ?_
    rw [meijerW]
    have n : -(-(2 * I) * exp (ℓ / 2)) = 2 * I * exp (ℓ / 2) := by ring
    match k with
    | 0 =>
      rw [(c0 1 rfl).1, (c0 1 rfl).2]
      bessel_entries
      constructor
      · generalize besselK (b 0 - b 1) (-(2 * I) * exp (ℓ / 2)) = K
        linear_combination exp (-(π * I / 4)) * K * hs4 +
          √(2 * π) * (π : ℂ)⁻¹ * exp (-(π * I / 4)) * K * I_sq
      · ring
    | 1 =>
      rw [c1.1, c1.2]
      bessel_entries
      rw [n]
      constructor
      · generalize besselK (b 0 - b 1) (2 * I * exp (ℓ / 2)) = K
        linear_combination exp (π * I / 4) * K * hs4 +
          √(2 * π) * (π : ℂ)⁻¹ * exp (π * I / 4) * K * I_sq
      · ring
  · have c1 := frame_col b (meijerCol b 2) 1 (F := besselI (b 0 - b 1 : ℝ)) (ε := -(2 * I))
      (c := -(2 * π * I * exp (π * I / 4))) (ℓ := ℓ)
      (by
        filter_upwards [eventually_im (x := -π) (y := π)
          ⟨by linarith, by linarith⟩] with z hz using G0_upper b (abs_lt.2 hz))
      (hasDerivAt_besselI _ (mem_slitPlane_of_mem_besselSector
        (mem_besselSector_of_re_pos hre))).differentiableAt
    rw [ite_eq_right h, ite_eq_right (by linarith), ite_eq_left (by linarith)]
    refine assemble b fun k ↦ ?_
    rw [meijerW]
    match k with
    | 0 =>
      rw [(c0 2 rfl).1, (c0 2 rfl).2]
      bessel_entries
      constructor
      · generalize besselK (b 0 - b 1) (-(2 * I) * exp (ℓ / 2)) = K
        linear_combination exp (-(π * I / 4)) * K * hs4 +
          √(2 * π) * (π : ℂ)⁻¹ * exp (-(π * I / 4)) * K * I_sq
      · ring
    | 1 =>
      rw [c1.1, c1.2]
      bessel_entries
      constructor
      · generalize besselI (b 0 - b 1 : ℝ) (-(2 * I) * exp (ℓ / 2)) = K
        linear_combination -(I * exp (π * I / 4) * K) * hs3
      · ring

/-- **`r = 1`, lower half-plane**: the general Meijer-G parametrix with `φ = π/3` is the Bessel
parametrix of order `b₀ - b₁` at `-ζ`, up to constant matrices on the left and on the right. -/
theorem meijerPsi_eq_besselPsi_lower (b : Fin (1 + 1) → ℝ) {ζ : ℂ} (hζ : ζ.im < 0) :
    meijerPsi (π / 3) b ζ =
      meijerBesselLeft (b 0 - b 1) * besselPsi (b 0 - b 1) (-ζ) * meijerBesselLow := by
  have hπ := Real.pi_pos
  obtain ⟨hs3, hs4⟩ := sq_facts
  have h0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have ha0 : arg ζ < 0 := arg_neg_iff.2 hζ
  have ha1 : -π < arg ζ := neg_pi_lt_arg ζ
  have harg : arg (-ζ) = arg ζ + π := arg_neg_eq_arg_add_pi_of_im_neg hζ
  have hw : 2 * (-ζ) ^ (1 / 2 : ℂ) = 2 * I * exp (log ζ / 2) := by
    rw [cpow_def_of_ne_zero (neg_ne_zero.2 h0), ← log_neg_of_neg ha0,
      show (log (-ζ) - π * I) / 2 = log (-ζ) * (1 / 2) - π / 2 * I by ring, exp_sub,
      exp_pi_div_two_mul_I, div_I]
    linear_combination (2 * exp (log (-ζ) * (1 / 2))) * I_sq
  have him : (log ζ).im = arg ζ := log_im ζ
  rw [meijerPsi, besselPsi, harg, ite_eq_right (by linarith : ¬ arg ζ + π < -(2 * π / 3)), hw]
  generalize log ζ = ℓ at *
  have hre : 0 < (2 * I * exp (ℓ / 2)).re := by
    have h1 : (2 * I * exp (ℓ / 2)).re = 2 * (Real.exp (ℓ / 2).re * -Real.sin (ℓ / 2).im) := by
      simp [exp_im]
    rw [h1]
    exact mul_pos two_pos (mul_pos (Real.exp_pos _) (neg_pos.2 (Real.sin_neg_of_neg_of_neg_pi_lt
      (by simp; linarith) (by simp; linarith))))
  have c1 := fun (s : Fin 3) (h : meijerCol b s 1 = meijerSheet b 1) ↦
    frame_col b (meijerCol b s) 1 (F := besselK (b 0 - b 1)) (ε := 2 * I)
    (c := 2 * exp (π * I / 4)) (ℓ := ℓ)
    (by
      rw [h]
      filter_upwards [eventually_im (x := -(5 * π / 2)) (y := π / 2)
        ⟨by linarith, by linarith⟩] with z hz using sheet_one b hz.1 hz.2)
    (hasDerivAt_besselK _ (mem_besselSector_of_re_pos hre)).differentiableAt
  by_cases h : arg ζ < -(π / 3)
  · have c0 := frame_col b (meijerCol b 0) 0 (F := besselI (b 0 - b 1 : ℝ)) (ε := 2 * I)
      (c := 2 * π * I * exp (-(π * I / 4))) (ℓ := ℓ)
      (by
        filter_upwards [eventually_im (x := -π) (y := π)
          ⟨by linarith, by linarith⟩] with z hz using G0_lower b (abs_lt.2 hz))
      (hasDerivAt_besselI _ (mem_slitPlane_of_mem_besselSector
        (mem_besselSector_of_re_pos hre))).differentiableAt
    rw [ite_eq_left h, ite_eq_left (by linarith)]
    refine assemble b fun k ↦ ?_
    rw [meijerW]
    match k with
    | 0 =>
      rw [c0.1, c0.2]
      bessel_entries
      constructor
      · generalize besselI (b 0 - b 1 : ℝ) (2 * I * exp (ℓ / 2)) = K
        linear_combination (I * exp (-(π * I / 4)) * K) * hs3
      · ring
    | 1 =>
      rw [(c1 0 rfl).1, (c1 0 rfl).2]
      bessel_entries
      constructor
      · generalize besselK (b 0 - b 1) (2 * I * exp (ℓ / 2)) = K
        linear_combination exp (π * I / 4) * K * hs4 +
          √(2 * π) * (π : ℂ)⁻¹ * exp (π * I / 4) * K * I_sq
      · ring
  · have hsec : -(2 * I) * exp (ℓ / 2) ∈ besselSector := by
      have := two_exp_mem (ℓ := ℓ - π * I) (by
        simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
        exact abs_le.2 ⟨by linarith, by linarith⟩)
      rw [sub_div, exp_sub, show π * I / 2 = π / 2 * I by ring, exp_pi_div_two_mul_I,
        div_I] at this
      convert this using 1; ring
    have c0 := frame_col b (meijerCol b 1) 0 (F := besselK (b 0 - b 1)) (ε := -(2 * I))
      (c := 2 * exp (-(π * I / 4))) (ℓ := ℓ)
      (by
        filter_upwards [eventually_im (x := -(π / 2)) (y := 5 * π / 2)
          ⟨by linarith, by linarith⟩] with z hz using sheet_zero b hz.1 hz.2)
      (hasDerivAt_besselK _ hsec).differentiableAt
    rw [ite_eq_right h, ite_eq_left (by linarith), ite_eq_right (by linarith)]
    refine assemble b fun k ↦ ?_
    rw [meijerW]
    have n : -(2 * I * exp (ℓ / 2)) = -(2 * I) * exp (ℓ / 2) := by ring
    match k with
    | 0 =>
      rw [c0.1, c0.2]
      bessel_entries
      rw [n]
      constructor
      · generalize besselK (b 0 - b 1) (-(2 * I) * exp (ℓ / 2)) = K
        linear_combination exp (-(π * I / 4)) * K * hs4 +
          √(2 * π) * (π : ℂ)⁻¹ * exp (-(π * I / 4)) * K * I_sq
      · ring
    | 1 =>
      rw [(c1 1 rfl).1, (c1 1 rfl).2]
      bessel_entries
      constructor
      · generalize besselK (b 0 - b 1) (2 * I * exp (ℓ / 2)) = K
        linear_combination exp (π * I / 4) * K * hs4 +
          √(2 * π) * (π : ℂ)⁻¹ * exp (π * I / 4) * K * I_sq
      · ring

/-- **The case `b = (α, 0)`**: the Bessel parametrix of order `α`. -/
theorem meijerPsi_alpha_zero (α : ℝ) {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    meijerPsi (r := 1) (π / 3) ![α, 0] ζ = meijerBesselLeft α * besselPsi α (-ζ) *
      if 0 < ζ.im then meijerBesselUp else meijerBesselLow := by
  split_ifs with h
  · simpa using meijerPsi_eq_besselPsi_upper ![α, 0] h
  · simpa using meijerPsi_eq_besselPsi_lower ![α, 0] (lt_of_le_of_ne (not_lt.1 h) hζ)

end RiemannHilbert
