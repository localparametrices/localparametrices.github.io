module

public import LocalParametrices.SpecialFunctions.BesselI

/-!
# Modified Bessel functions: values of the Wronskian and connection formulas

* `besselI_mul_besselK_wronskian`: `w (I_ν K_{ν+1} + I_{ν+1} K_ν) = 1` [DLMF 10.28.2].
* `besselK_neg_arg`: `K_ν (-w) = e^{iπν} K_ν w + iπ I_ν w` in the upper half-plane
  [DLMF 10.34.4].
* `besselI_neg_sub`: `I_{-ν} - I_ν = (2/π) sin(πν) K_ν` [DLMF 10.27.4].
* `exists_besselK_asymptotics`: two-term asymptotics of `K_ν` [DLMF 10.40.2].
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Bornology
open scoped Real

namespace Complex

/-! ### Two-term asymptotics of `K` -/

/-- The coefficient `(4ν² - 1) / 8`. -/
noncomputable def besselCoeff (ν : ℝ) : ℂ := (4 * ν ^ 2 - 1) / 8

theorem exists_besselK_asymptotics {ν : ℝ} (hν : 0 ≤ ν) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ besselSector,
    1 ≤ ‖w‖ → ‖(2 * w) ^ (1 / 2 : ℂ) * exp w * besselK ν w / (Real.sqrt π : ℝ) -
      (1 + besselCoeff ν / w)‖ ≤ C / ‖w‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_besselLaplace_asymptotics (a := ν - 1 / 2) (by linarith) (ν - 1 / 2)
  have hG : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨C / Real.Gamma (ν + 1 / 2), by positivity, fun w hw hw1 ↦ ?_⟩
  have h0 := ne_zero_of_mem_besselSector hw
  have h2 : (2 * w) ≠ 0 := mul_ne_zero two_ne_zero h0
  have h := hC w hw hw1
  have hG0 : (Real.Gamma (ν + 1 / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 hG.ne'
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have g1 : Real.Gamma (ν - 1 / 2 + 2) = (ν + 1 / 2) * Real.Gamma (ν + 1 / 2) := by
    rw [show ν - 1 / 2 + 2 = (ν + 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
  rw [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, g1] at h
  have p1 : (2 * w) ^ (1 / 2 : ℂ) * (2 * w) ^ (-ν : ℂ) = (2 * w) ^ (-((ν - 1 / 2 : ℝ) : ℂ)) := by
    rw [← cpow_add _ _ h2]; congr 1; push_cast; ring
  have he : exp w * exp (-w) = 1 := by rw [← exp_add]; simp
  have e : (2 * w) ^ (1 / 2 : ℂ) * exp w * besselK ν w / (Real.sqrt π : ℝ) -
      (1 + besselCoeff ν / w) = ((2 * w) ^ (-((ν - 1 / 2 : ℝ) : ℂ)) *
        besselLaplace (ν - 1 / 2) (ν - 1 / 2) w - ((Real.Gamma (ν + 1 / 2) : ℂ) +
        ((ν - 1 / 2 : ℝ) : ℂ) * ((ν + 1 / 2) * Real.Gamma (ν + 1 / 2) : ℝ) / (2 * w))) /
        Real.Gamma (ν + 1 / 2) := by
    rw [besselK_of_nonneg hν, ← p1, besselCoeff, ofReal_div, ofReal_mul]
    generalize besselLaplace (ν - 1 / 2) (ν - 1 / 2) w = Z
    generalize (Real.Gamma (ν + 1 / 2) : ℂ) = G at *
    generalize (2 * w) ^ (1 / 2 : ℂ) = X at *
    generalize (2 * w) ^ (-ν : ℂ) = Y at *
    push_cast
    field_simp
    linear_combination (64 * X * Y * Z * w) * he
  rw [e, norm_div, norm_real, Real.norm_of_nonneg hG.le, div_right_comm C]
  exact div_le_div_of_nonneg_right h hG.le

theorem tendsto_besselK_normalized {ν : ℝ} (hν : 0 ≤ ν) {l : Filter ℂ} (hl : l ≤ cobounded ℂ)
    (hS : ∀ᶠ w in l, w ∈ besselSector) :
    Tendsto (fun w ↦ (2 * w) ^ (1 / 2 : ℂ) * exp w * besselK ν w / (Real.sqrt π : ℝ)) l (𝓝 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_besselK_asymptotics hν
  have hn : Tendsto (fun w : ℂ ↦ ‖w‖) l atTop := tendsto_norm_cobounded_atTop.mono_left hl
  have h1 : Tendsto (fun w ↦ (2 * w) ^ (1 / 2 : ℂ) * exp w * besselK ν w / (Real.sqrt π : ℝ) -
      (1 + besselCoeff ν / w)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := C)).div_atTop ((tendsto_pow_atTop two_ne_zero).comp hn))
    filter_upwards [hS, hn.eventually_ge_atTop 1] with w h1 h2 using hC w h1 h2
  have h2 : Tendsto (fun w : ℂ ↦ 1 + besselCoeff ν / w) l (𝓝 1) := by
    have h3 : Tendsto (fun w : ℂ ↦ w⁻¹) l (𝓝 0) := (tendsto_inv₀_cobounded).mono_left hl
    simpa [div_eq_mul_inv] using (h3.const_mul (besselCoeff ν)).const_add 1
  simpa using h1.add h2

/-! ### Behaviour of products at zero -/

theorem tendsto_besselI_factor_zero (a : ℂ) {l : Filter ℂ} (hl : l ≤ 𝓝 0) :
    Tendsto (fun w ↦ regularizedHGFun 0 {a + 1} ((w / 2) ^ 2)) l (𝓝 (Gamma (a + 1))⁻¹) := by
  have h1 : ContinuousAt (regularizedHGFun 0 {a + 1}) ((0 / 2) ^ 2) :=
    (analyticAt_regularizedHGFun_zero _).continuousAt
  have h2 : ContinuousAt (fun w : ℂ ↦ (w / 2) ^ 2) 0 := by fun_prop
  have h3 := (ContinuousAt.comp (g := regularizedHGFun 0 {a + 1}) (f := fun w : ℂ ↦ (w / 2) ^ 2)
    (x := 0) h1 h2).tendsto.mono_left hl
  simpa [Function.comp_def, regularizedHGFun_zero_singleton_zero, -regularizedHGFun_zero] using h3

private theorem half_mul_two_cpow (ν : ℝ) {w : ℂ} (h : w ≠ 0) :
    (w / 2) ^ (ν : ℂ) * (2 * w) ^ (-ν : ℂ) = ((2 : ℝ) ^ (-(2 * ν)) : ℝ) := by
  have e1 : w / 2 = ((1 / 2 : ℝ) : ℂ) * w := by push_cast; ring
  have e2 : 2 * w = ((2 : ℝ) : ℂ) * w := by push_cast; ring
  rw [e1, e2, ofReal_mul_cpow (by norm_num), ofReal_mul_cpow (by norm_num)]
  have h3 : w ^ (ν : ℂ) * w ^ (-ν : ℂ) = 1 := by rw [← cpow_add _ _ h]; simp
  have h4 : ((1 / 2 : ℝ) : ℂ) ^ (ν : ℂ) = ((2 : ℝ) ^ (-ν) : ℝ) := by
    rw [← ofReal_cpow (by norm_num), one_div, Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num)]
  have h5 : ((2 : ℝ) : ℂ) ^ (-ν : ℂ) = ((2 : ℝ) ^ (-ν) : ℝ) := by
    rw [ofReal_cpow (by norm_num)]; push_cast; rfl
  have h6 : (2 : ℝ) ^ (-(2 * ν)) = 2 ^ (-ν) * 2 ^ (-ν) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [h4, h5, h6]; push_cast
  linear_combination (((2 : ℝ) ^ (-ν) : ℝ) : ℂ) * (((2 : ℝ) ^ (-ν) : ℝ) : ℂ) * h3

private theorem duplication (ν : ℝ) (hν : 0 ≤ ν) :
    (2 : ℝ) ^ (-(2 * ν)) * (Real.sqrt π / Real.Gamma (ν + 1 + 1 / 2)) / 2 *
      (Real.Gamma (ν + 1))⁻¹ * Real.Gamma (2 * ν + 2) = 1 := by
  have h := Real.Gamma_mul_Gamma_add_half (ν + 1)
  have g1 : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have g2 : Real.Gamma (ν + 1 + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have e : (2 : ℝ) ^ (1 - 2 * (ν + 1)) = 2 ^ (-(2 * ν)) / 2 := by
    rw [← Real.rpow_sub_one (by norm_num)]; congr 1; ring
  rw [e, show 2 * (ν + 1) = 2 * ν + 2 by ring] at h
  have e2 : (2 : ℝ) ^ (-(2 * ν)) * (Real.sqrt π / Real.Gamma (ν + 1 + 1 / 2)) / 2 *
      (Real.Gamma (ν + 1))⁻¹ * Real.Gamma (2 * ν + 2) =
      (Real.Gamma (2 * ν + 2) * (2 ^ (-(2 * ν)) / 2) * Real.sqrt π) /
        (Real.Gamma (ν + 1) * Real.Gamma (ν + 1 + 1 / 2)) := by field_simp
  rw [e2, ← h, div_self (mul_ne_zero g1 g2)]

/-- `w I_ν(w) K_{ν+1}(±w)` and `w I_{ν+1}(w) K_ν(±w)` near zero, stripped of phases. Here
`T = (2w)^(-ν)` and `E` is the exponential factor. -/
private theorem tendsto_products {ν : ℝ} (hν : 0 ≤ ν) {l : Filter ℂ} (hl : l ≤ 𝓝[≠] 0)
    {φ : ℂ → ℂ} (hφ : Tendsto φ l (𝓝[besselSector] 0)) (hφ2 : ∀ᶠ w in l, φ w ^ 2 = w ^ 2) :
    Tendsto (fun w ↦ w * besselI ν w * ((Real.sqrt π / Real.Gamma (ν + 1 + 1 / 2) : ℝ) *
      ((2 * w) ^ (-ν : ℂ) / (2 * w)) * exp (-φ w) * besselLaplace (ν + 1 / 2) (ν + 1 / 2) (φ w)))
      l (𝓝 1) ∧
    Tendsto (fun w ↦ w * besselI (ν + 1) w * ((Real.sqrt π / Real.Gamma (ν + 1 / 2) : ℝ) *
      (2 * w) ^ (-ν : ℂ) * exp (-φ w) * besselLaplace (ν - 1 / 2) (ν - 1 / 2) (φ w)))
      l (𝓝 0) := by
  have hl0 : l ≤ 𝓝 0 := hl.trans nhdsWithin_le_nhds
  have hne : ∀ᶠ w in l, w ≠ 0 := hl self_mem_nhdsWithin
  have hexp : Tendsto (fun w ↦ exp (-φ w)) l (𝓝 1) := by
    have h1 := ((continuous_exp.comp continuous_neg).tendsto (0 : ℂ)).comp
      (hφ.mono_right nhdsWithin_le_nhds)
    simpa [Function.comp_def] using h1
  constructor
  · have h1 := (tendsto_besselLaplace_zero (a := ν + 1 / 2) (b := ν + 1 / 2) (by linarith)
      (by linarith)).comp hφ
    have h2 := ((((tendsto_besselI_factor_zero ν hl0).const_mul
      (((2 : ℝ) ^ (-(2 * ν)) * (Real.sqrt π / Real.Gamma (ν + 1 + 1 / 2)) / 2 : ℝ) : ℂ)).mul
        hexp).mul h1)
    have e : (((2 : ℝ) ^ (-(2 * ν)) * (Real.sqrt π / Real.Gamma (ν + 1 + 1 / 2)) / 2 : ℝ) : ℂ) *
        (Gamma ((ν : ℂ) + 1))⁻¹ * 1 * (Real.Gamma (ν + 1 / 2 + (ν + 1 / 2) + 1) : ℝ) = 1 := by
      have h3 := duplication ν hν
      rw [show ν + 1 / 2 + (ν + 1 / 2) + 1 = 2 * ν + 2 by ring, mul_one,
        show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
      exact_mod_cast h3
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [hne] with w hw
    have h3 := half_mul_two_cpow ν hw
    simp only [Function.comp, besselI]
    generalize regularizedHGFun 0 {(ν : ℂ) + 1} ((w / 2) ^ 2) = F
    generalize besselLaplace (ν + 1 / 2) (ν + 1 / 2) (φ w) = Z
    rw [ofReal_div, ofReal_mul, ← h3]
    generalize (w / 2) ^ (ν : ℂ) = X
    generalize (2 * w) ^ (-ν : ℂ) = Y
    push_cast
    field_simp
  · have h1 := (tendsto_sq_mul_besselLaplace_zero (a := ν - 1 / 2) (b := ν - 1 / 2) (by linarith)
      (by linarith)).comp hφ
    have h2 := ((((tendsto_besselI_factor_zero (ν + 1) hl0).const_mul
      (((2 : ℝ) ^ (-(2 * ν)) * (Real.sqrt π / Real.Gamma (ν + 1 / 2)) / 2 : ℝ) : ℂ)).mul
        hexp).mul h1)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hne, hφ2] with w hw hw2
    have h3 := half_mul_two_cpow ν hw
    have h4 : (w / 2) ^ ((ν : ℂ) + 1) = (w / 2) ^ (ν : ℂ) * (w / 2) := by
      rw [cpow_add _ _ (half_ne_zero hw), cpow_one]
    simp only [Function.comp, besselI, h4, hw2]
    generalize regularizedHGFun 0 {(ν : ℂ) + 1 + 1} ((w / 2) ^ 2) = F
    generalize besselLaplace (ν - 1 / 2) (ν - 1 / 2) (φ w) = Z
    rw [ofReal_div, ofReal_mul, ← h3]
    generalize (w / 2) ^ (ν : ℂ) = X
    generalize (2 * w) ^ (-ν : ℂ) = Y
    push_cast
    ring

theorem besselK_succ {ν : ℝ} (hν : 0 ≤ ν) {w : ℂ} (h : w ≠ 0) : besselK (ν + 1) w =
    (Real.sqrt π / Real.Gamma (ν + 1 + 1 / 2) : ℝ) * ((2 * w) ^ (-ν : ℂ) / (2 * w)) * exp (-w) *
      besselLaplace (ν + 1 / 2) (ν + 1 / 2) w := by
  have p1 : (2 * w) ^ (-(ν + 1 : ℝ) : ℂ) = (2 * w) ^ (-ν : ℂ) / (2 * w) := by
    push_cast
    rw [show (-(ν + 1) : ℂ) = -ν - 1 by ring, cpow_sub _ _ (mul_ne_zero two_ne_zero h), cpow_one]
  rw [besselK_of_nonneg (by linarith), p1, show ν + 1 - 1 / 2 = ν + 1 / 2 by ring]

/-! ### The Wronskian -/

theorem isPreconnected_besselSector : IsPreconnected besselSector := by
  have h1 : (1 : ℂ) ∈ besselSector := mem_besselSector_of_re_pos (by simp)
  have : StarConvex ℝ (1 : ℂ) besselSector := by
    intro w hw a b ha hb hab
    rcases hb.eq_or_lt with rfl | hb
    · have : a = 1 := by linarith
      simpa [this] using h1
    change -(3 / 4) * ‖w‖ < w.re at hw
    change -(3 / 4) * ‖a • (1 : ℂ) + b • w‖ < (a • (1 : ℂ) + b • w).re
    have e1 : (a • (1 : ℂ) + b • w).re = a + b * w.re := by simp
    have e2 : (a • (1 : ℂ) + b • w).im = b * w.im := by simp
    have e3 := sq_norm_sub_sq_re (a • (1 : ℂ) + b • w)
    have e4 := sq_norm_sub_sq_re w
    rw [e1, e2] at e3
    rw [e1]
    set N := ‖a • (1 : ℂ) + b • w‖
    have hN : 0 ≤ N := norm_nonneg _
    by_contra! hle
    have h5 : 0 ≤ -(a + b * w.re) := by nlinarith
    have h6 : (3 / 4 * N) ^ 2 ≤ (-(a + b * w.re)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    have h7 : (-(a + b * w.re)) ^ 2 ≤ (b * -w.re) ^ 2 := by
      apply pow_le_pow_left₀ h5; linarith
    have h8 : 0 ≤ -w.re := by nlinarith
    have h9 : (-w.re) ^ 2 < (3 / 4 * ‖w‖) ^ 2 := by
      apply pow_lt_pow_left₀ (by linarith) h8 (by norm_num)
    have h10 : 0 < b ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left h9 h10]
  exact this.isPathConnected h1 |>.isConnected.isPreconnected

theorem neBot_besselSector_zero : (𝓝[besselSector] (0 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto h (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    using mem_besselSector_of_re_pos (by simpa using hr))

/-- **Wronskian** [DLMF 10.28.2]: `w (K_ν I_{ν+1} + K_{ν+1} I_ν) = 1`. -/
theorem besselI_mul_besselK_wronskian {ν : ℝ} (hν : 0 ≤ ν) {w : ℂ} (hw : w ∈ besselSector) :
    w * (besselK ν w * besselI (ν + 1) w - -besselK (ν + 1) w * besselI ν w) = 1 := by
  have hc := fun z (hz : z ∈ besselSector) ↦ (besselSystem_K hν).wronskian_const
    ((besselSystem_I (ν : ℂ)).mono fun _ ↦ mem_slitPlane_of_mem_besselSector)
    isOpen_besselSector isPreconnected_besselSector (fun _ ↦ ne_zero_of_mem_besselSector) hz hw
  have := neBot_besselSector_zero
  have hle : 𝓝[besselSector] (0 : ℂ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun _ h ↦ ne_zero_of_mem_besselSector h
  obtain ⟨t1, t2⟩ := tendsto_products hν hle tendsto_id (.of_forall fun _ ↦ rfl)
  have t3 := t1.add t2
  rw [add_zero] at t3
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) t3
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← hc z hz, besselK_succ hν (ne_zero_of_mem_besselSector hz), besselK_of_nonneg hν]
  simp only [id]; ring

/-! ### The connection formula in the upper half-plane -/

/-- The sector around the positive imaginary axis where both `w` and `-w` lie in
`besselSector`. -/
def besselUpper : Set ℂ := {w | Real.sqrt 7 * w.re < 3 * w.im ∧ -(Real.sqrt 7 * w.re) < 3 * w.im}

theorem mem_besselUpper {w : ℂ} (h : w ∈ besselUpper) :
    0 < w.im ∧ w ∈ besselSector ∧ -w ∈ besselSector := by
  obtain ⟨h1, h2⟩ := h
  have h3 : 0 < w.im := by linarith
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h4 : 7 * w.re ^ 2 < 9 * w.im ^ 2 := by nlinarith
  have e := sq_norm_sub_sq_re w
  have h5 : |w.re| < 3 / 4 * ‖w‖ := by
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    nlinarith
  refine ⟨h3, ?_, ?_⟩
  · change -(3 / 4) * ‖w‖ < w.re
    linarith [(abs_lt.1 h5).1]
  · change -(3 / 4) * ‖-w‖ < (-w).re
    rw [norm_neg, neg_re]; linarith [(abs_lt.1 h5).2]

theorem isOpen_besselUpper : IsOpen besselUpper :=
  (isOpen_lt (continuous_const.mul continuous_re) (continuous_const.mul continuous_im)).inter
    (isOpen_lt (continuous_const.mul continuous_re).neg (continuous_const.mul continuous_im))

theorem isPreconnected_besselUpper : IsPreconnected besselUpper := by
  refine Convex.isPreconnected ?_
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨y1, y2⟩ := hy
  constructor <;> simp only [add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul] <;>
  · rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_lt_mul_of_pos_left x1 ha, mul_lt_mul_of_pos_left x2 ha,
        mul_le_mul_of_nonneg_left y1.le hb, mul_le_mul_of_nonneg_left y2.le hb]

theorem mul_I_mem_besselUpper {y : ℝ} (hy : 0 < y) : (y : ℂ) * I ∈ besselUpper := by
  constructor <;> simp [hy]

theorem besselSystem_K_neg {ν : ℝ} (hν : 0 ≤ ν) :
    BesselSystem ν besselUpper (fun w ↦ besselK ν (-w)) (fun w ↦ besselK (ν + 1) (-w)) := by
  intro w hw
  obtain ⟨h1, h2⟩ := besselSystem_K hν (-w) (mem_besselUpper hw).2.2
  have h0 := ne_zero_of_mem_besselSector (mem_besselUpper hw).2.1
  have h3 : HasDerivAt (fun w : ℂ ↦ -w) (-1) w := hasDerivAt_neg w
  constructor
  · refine (h1.comp w h3).congr_deriv ?_
    field_simp; ring
  · have h4 := (h2.comp w h3).neg
    simp only [Function.comp_def] at h4
    refine (h4.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)).congr_deriv ?_
    · simp
    · field_simp

private theorem neg_two_mul_cpow {w : ℂ} (h : 0 < w.im) (ν : ℝ) :
    (2 * -w) ^ (-ν : ℂ) = exp (π * ν * I) * (2 * w) ^ (-ν : ℂ) := by
  rw [show 2 * -w = -(2 * w) by ring, neg_cpow_of_im_pos (by simpa using h)]
  congr 2; ring

private theorem connection_coeff_K {ν : ℝ} (hν : 0 ≤ ν) {w : ℂ} (hw : w ∈ besselUpper) :
    w * (besselK ν (-w) * besselI (ν + 1) w - besselK (ν + 1) (-w) * besselI ν w) =
      exp (π * ν * I) := by
  have hc := fun z (hz : z ∈ besselUpper) ↦ (besselSystem_K_neg hν).wronskian_const
    ((besselSystem_I (ν : ℂ)).mono fun _ h ↦
      mem_slitPlane_of_mem_besselSector (mem_besselUpper h).2.1)
    isOpen_besselUpper isPreconnected_besselUpper
    (fun _ h ↦ ne_zero_of_mem_besselSector (mem_besselUpper h).2.1) hz hw
  have hnb : (𝓝[besselUpper] (0 : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have h : Tendsto (fun r : ℝ ↦ (r : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ ↦ (r : ℂ) * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto h (by
      filter_upwards [self_mem_nhdsWithin] with r hr using mul_I_mem_besselUpper hr)
  have hle : 𝓝[besselUpper] (0 : ℂ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun _ h ↦ ne_zero_of_mem_besselSector (mem_besselUpper h).2.1
  have hφ : Tendsto (fun w : ℂ ↦ -w) (𝓝[besselUpper] 0) (𝓝[besselSector] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using (mem_besselUpper hz).2.2
  obtain ⟨t1, t2⟩ := tendsto_products hν hle hφ (.of_forall fun _ ↦ by simp)
  have t3 := (t1.add t2).const_mul (exp (π * ν * I))
  rw [add_zero, mul_one] at t3
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) t3
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨h1, h2, h3⟩ := mem_besselUpper hz
  have h0 := ne_zero_of_mem_besselSector h2
  rw [← hc z hz, besselK_succ hν (ne_zero_of_mem_besselSector h3), besselK_of_nonneg hν,
    neg_two_mul_cpow h1]
  field_simp
  ring

private theorem connection_coeff_I {ν : ℝ} (hν : 0 ≤ ν) {w : ℂ} (hw : w ∈ besselUpper) :
    w * (besselK ν (-w) * -besselK (ν + 1) w - besselK (ν + 1) (-w) * besselK ν w) = -(π * I) := by
  have hc := fun z (hz : z ∈ besselUpper) ↦ (besselSystem_K_neg hν).wronskian_const
    ((besselSystem_K hν).mono fun _ h ↦ (mem_besselUpper h).2.1)
    isOpen_besselUpper isPreconnected_besselUpper
    (fun _ h ↦ ne_zero_of_mem_besselSector (mem_besselUpper h).2.1) hz hw
  have hv : Tendsto (fun y : ℝ ↦ (y : ℂ) * I) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun y ↦ ?_) tendsto_id
    simpa using le_abs_self y
  have hv' : Tendsto (fun y : ℝ ↦ -((y : ℂ) * I)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun y ↦ ?_) tendsto_id
    simpa using le_abs_self y
  have hS : ∀ᶠ w in map (fun y : ℝ ↦ (y : ℂ) * I) atTop, w ∈ besselSector := by
    rw [eventually_map]
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      using (mem_besselUpper (mul_I_mem_besselUpper hy)).2.1
  have hS' : ∀ᶠ w in map (fun y : ℝ ↦ -((y : ℂ) * I)) atTop, w ∈ besselSector := by
    rw [eventually_map]
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      using (mem_besselUpper (mul_I_mem_besselUpper hy)).2.2
  have a1 := tendsto_map'_iff.1 (tendsto_besselK_normalized hν hv hS)
  have a2 := tendsto_map'_iff.1 (tendsto_besselK_normalized (ν := ν + 1) (by linarith) hv hS)
  have b1 := tendsto_map'_iff.1 (tendsto_besselK_normalized hν hv' hS')
  have b2 := tendsto_map'_iff.1 (tendsto_besselK_normalized (ν := ν + 1) (by linarith) hv' hS')
  have t := ((b1.mul a2).add (b2.mul a1)).const_mul (-(π * I) / 2 : ℂ)
  rw [show (-(π * I) / 2 : ℂ) * (1 * 1 + 1 * 1) = -(π * I) by ring] at t
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) t
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy' := mul_I_mem_besselUpper hy
  rw [← hc _ hy']
  obtain ⟨h1, h2, -⟩ := mem_besselUpper hy'
  simp only [Function.comp]
  generalize (y : ℂ) * I = z at *
  have h0 := ne_zero_of_mem_besselSector h2
  have hz2 : (2 * z) ≠ 0 := mul_ne_zero two_ne_zero h0
  have e1 : (2 * -z) ^ (1 / 2 : ℂ) = -I * (2 * z) ^ (1 / 2 : ℂ) := by
    rw [show 2 * -z = -(2 * z) by ring, neg_cpow_of_im_pos (by simpa using h1)]
    congr 1
    rw [show -((π : ℂ) * (1 / 2) * I) = -(π / 2 * I) by ring, exp_neg, exp_pi_div_two_mul_I, inv_I]
  have e2 : (2 * z) ^ (1 / 2 : ℂ) * (2 * z) ^ (1 / 2 : ℂ) = 2 * z := by
    rw [← cpow_add _ _ hz2]; norm_num
  have e3 : exp z * exp (-z) = 1 := by rw [← exp_add]; simp
  have e4 : (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [e1]
  have e5 : ∀ A B : ℂ, -I * (2 * z) ^ (1 / 2 : ℂ) * exp (-z) * A / (Real.sqrt π : ℝ) *
      ((2 * z) ^ (1 / 2 : ℂ) * exp z * B / (Real.sqrt π : ℝ)) = -I * (2 * z) * (A * B) / π := by
    intro A B
    rw [div_mul_div_comm, e4]
    congr 1
    linear_combination (-I * A * B * exp z * exp (-z)) * e2 + (-I * A * B * (2 * z)) * e3
  rw [e5, e5]
  field_simp
  linear_combination (-(besselK ν (-z) * besselK (ν + 1) z + besselK (ν + 1) (-z) * besselK ν z)) *
    I_sq

/-- **Connection formula** [DLMF 10.34.4], for order `ν ≥ 0`. -/
theorem besselK_neg_arg_of_nonneg {ν : ℝ} (hν : 0 ≤ ν) {w : ℂ} (hw : w ∈ besselUpper) :
    besselK ν (-w) = exp (π * ν * I) * besselK ν w + π * I * besselI ν w := by
  have h := (besselSystem_K_neg hν).eq_add (k := besselK ν) (k' := fun w ↦ -besselK (ν + 1) w)
    (besselI_mul_besselK_wronskian hν (mem_besselUpper hw).2.1)
  rw [connection_coeff_K hν hw, connection_coeff_I hν hw] at h
  rw [h]; ring

end Complex
