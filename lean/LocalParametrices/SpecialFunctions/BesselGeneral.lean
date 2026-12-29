module

public import LocalParametrices.SpecialFunctions.BesselAsymptotics
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Modified Bessel functions of real order `α > -1`

For `α ≥ 0` everything is contained in the previous files. For `-1 < α < 0` we use
`I_α = I_{|α|} + (2/π) sin (π|α|) K_α` [DLMF 10.27.4], which also gives:

* the connection formulas for `K_α (-w)` in both half-planes, with their derivative versions;
* two-term asymptotics of `I_α`, `K_α`, `w I_α'`, `w K_α'` at infinity;
* bounds for these functions at `0`.
-/

@[expose] public section

open Complex Filter Topology Set Bornology Asymptotics
open scoped Real

namespace Complex

/-! ### Reduction to nonnegative order -/

theorem besselI_neg_arg (a : ℂ) {w : ℂ} (h : 0 < w.im) :
    besselI a (-w) = exp (-(π * a * I)) * besselI a w := by
  have h1 : (-w / 2) ^ a = exp (-(π * a * I)) * (w / 2) ^ a := by
    rw [neg_div, neg_cpow_of_im_pos (by simpa using h)]
  rw [besselI, besselI, h1, show (-w / 2) ^ 2 = (w / 2) ^ 2 by ring, mul_assoc]

theorem exists_mem_besselUpper_besselI_ne_zero {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ v ∈ besselUpper, besselI ν v ≠ 0 := by
  have h : Tendsto (fun r : ℝ ↦ (r : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ ↦ (r : ℂ) * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := (tendsto_besselI_factor_zero (ν : ℂ) le_rfl).comp h
  have h2 : (Gamma ((ν : ℂ) + 1))⁻¹ ≠ 0 :=
    inv_ne_zero (Gamma_ne_zero_of_re_pos (by simp; linarith))
  obtain ⟨r, h3, hr⟩ := ((h1.eventually_ne h2).and self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  refine ⟨_, mul_I_mem_besselUpper hr, mul_ne_zero ?_ h3⟩
  have h0 : (r : ℂ) * I / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') I_ne_zero) two_ne_zero
  simp [cpow_eq_zero_iff, h0]

private theorem wronskian_I_I {ν : ℝ} {w : ℂ} (hw : w ∈ besselSector) :
    w * (besselI (-ν) w * besselI (ν + 1) w - besselI (-ν - 1) w * besselI ν w) =
      2 / π * sin (π * ν) := by
  have hm : besselSector ⊆ slitPlane := fun _ ↦ mem_slitPlane_of_mem_besselSector
  have hc := fun z (hz : z ∈ besselSector) ↦ ((besselSystem_I_neg (ν : ℂ)).mono hm).wronskian_const
    ((besselSystem_I (ν : ℂ)).mono hm)
    isOpen_besselSector isPreconnected_besselSector (fun _ ↦ ne_zero_of_mem_besselSector) hz hw
  have := neBot_besselSector_zero
  have hl : 𝓝[besselSector] (0 : ℂ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hw2 : Tendsto (fun w : ℂ ↦ w * (w / 2)) (𝓝[besselSector] 0) (𝓝 0) := by
    have : Continuous fun w : ℂ ↦ w * (w / 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left hl
  have t := ((hw2.mul (tendsto_besselI_factor_zero (-ν : ℂ) hl)).mul
    (tendsto_besselI_factor_zero (ν + 1 : ℂ) hl)).sub
    (((tendsto_besselI_factor_zero (-ν - 1 : ℂ) hl).const_mul 2).mul
      (tendsto_besselI_factor_zero (ν : ℂ) hl))
  have hG : 0 * (Gamma (-(ν : ℂ) + 1))⁻¹ * (Gamma ((ν : ℂ) + 1 + 1))⁻¹ -
      2 * (Gamma (-(ν : ℂ) - 1 + 1))⁻¹ * (Gamma ((ν : ℂ) + 1))⁻¹ = 2 / π * sin (π * ν) := by
    have h := Gamma_mul_Gamma_one_sub (-(ν : ℂ))
    rw [show 1 - -(ν : ℂ) = ν + 1 by ring] at h
    rw [show -(ν : ℂ) - 1 + 1 = -ν by ring, mul_assoc 2, ← mul_inv, h, mul_neg, sin_neg]
    rw [div_neg, inv_neg, inv_div]; ring
  rw [hG] at t
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) t
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← hc z hz]
  have h0 := half_ne_zero (ne_zero_of_mem_besselSector hz)
  have p0 : (z / 2) ^ (-ν : ℂ) * (z / 2) ^ (ν : ℂ) = 1 := by rw [← cpow_add _ _ h0]; simp
  have p1 : (z / 2) ^ (ν + 1 : ℂ) = (z / 2) ^ (ν : ℂ) * (z / 2) := by
    rw [cpow_add _ _ h0, cpow_one]
  have p2 : (z / 2) ^ (-ν - 1 : ℂ) = (z / 2) ^ (-ν : ℂ) / (z / 2) := by
    rw [cpow_sub _ _ h0, cpow_one]
  have hz0 := ne_zero_of_mem_besselSector hz
  simp only [besselI, p1, p2]
  generalize regularizedHGFun 0 {-(ν : ℂ) + 1} ((z / 2) ^ 2) = F₁
  generalize regularizedHGFun 0 {(ν : ℂ) + 1 + 1} ((z / 2) ^ 2) = F₂
  generalize regularizedHGFun 0 {-(ν : ℂ) - 1 + 1} ((z / 2) ^ 2) = F₃
  generalize regularizedHGFun 0 {(ν : ℂ) + 1} ((z / 2) ^ 2) = F₄
  generalize (z / 2) ^ (ν : ℂ) = X at *
  generalize (z / 2) ^ (-ν : ℂ) = Y at *
  field_simp
  linear_combination (z ^ 2 * F₁ * F₂ - 4 * F₃ * F₄) * p0

/-- [DLMF 10.27.4], for `0 < ν < 1`. -/
theorem besselI_neg_order {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) {w : ℂ} (hw : w ∈ besselSector) :
    besselI (-ν) w = besselI ν w + 2 / π * sin (π * ν) * besselK ν w := by
  have hm : besselSector ⊆ slitPlane := fun _ ↦ mem_slitPlane_of_mem_besselSector
  have hsys := (besselSystem_I_neg (ν : ℂ)).mono hm
  obtain ⟨A, hA⟩ : ∃ A : ℂ, ∀ w ∈ besselSector,
      besselI (-ν) w = A * besselI ν w + 2 / π * sin (π * ν) * besselK ν w := by
    refine ⟨-(w * (besselI (-ν) w * -besselK (ν + 1) w - besselI (-ν - 1) w * besselK ν w)),
      fun z hz ↦ ?_⟩
    have h := hsys.eq_add (k := besselK ν) (k' := fun w ↦ -besselK (ν + 1) w)
      (besselI_mul_besselK_wronskian h0.le hz)
    rw [wronskian_I_I hz, hsys.wronskian_const (besselSystem_K h0.le) isOpen_besselSector
      isPreconnected_besselSector (fun _ ↦ ne_zero_of_mem_besselSector) hz hw] at h
    exact h
  obtain ⟨v, hv, hv0⟩ := exists_mem_besselUpper_besselI_ne_zero h0.le
  obtain ⟨m1, m2, m3⟩ := mem_besselUpper hv
  have e1 := hA v m2
  have e2 := hA (-v) m3
  rw [besselI_neg_arg _ m1, besselI_neg_arg _ m1, besselK_neg_arg_of_nonneg h0.le hv, e1] at e2
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : 2 * I * sin (π * ν) = exp (π * ν * I) - exp (-(π * ν * I)) := by
    have := two_sin (π * ν : ℂ)
    rw [neg_mul] at this
    linear_combination I * this + (exp (-(π * ν * I)) - exp (π * ν * I)) * I_sq
  have hs0 : sin (π * ν : ℂ) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin, ofReal_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  rw [show -((π : ℂ) * -ν * I) = π * ν * I by ring] at e2
  have e3 : (A - 1) * (2 * I * sin (π * ν) * besselI ν v) = 0 := by
    field_simp at e2
    have e4 : (π : ℂ) * ((A - 1) * (2 * I * sin (π * ν) * besselI ν v)) = 0 := by
      linear_combination e2 + (π * A * besselI ν v) * hs
    exact (mul_eq_zero.1 e4).resolve_left hpi
  have hA1 : A = 1 := by
    have := (mul_eq_zero.1 e3).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hs0) hv0)
    linear_combination this
  rw [hA w hw, hA1, one_mul]

theorem exists_besselI_eq {α : ℝ} (hα : -1 < α) : ∃ c : ℂ,
    (∀ w ∈ besselSector, besselI α w = besselI (|α| : ℝ) w + c * besselK α w) ∧
    exp (π * (|α| : ℝ) * I) - π * I * c = exp (π * α * I) := by
  rcases le_or_gt 0 α with h | h
  · exact ⟨0, fun w _ ↦ by rw [abs_of_nonneg h]; simp, by rw [abs_of_nonneg h]; simp⟩
  · refine ⟨2 / π * sin (π * (-α : ℝ)), fun w hw ↦ ?_, ?_⟩
    · have h1 := besselI_neg_order (ν := -α) (by linarith) (by linarith) hw
      rw [besselK_neg] at h1
      rw [abs_of_neg h, ← h1]; simp
    · have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      have hs := two_sin (π * (-α : ℝ) : ℂ)
      rw [abs_of_neg h]
      have e : exp (-(π * (-α : ℝ) : ℂ) * I) = exp (π * α * I) := by congr 1; push_cast; ring
      rw [e] at hs
      generalize exp (π * α * I) = X at hs ⊢
      generalize exp (π * (-α : ℝ) * I) = Y at hs ⊢
      generalize sin (π * (-α : ℝ)) = S at hs ⊢
      field_simp
      linear_combination -I * hs - (X - Y) * I_sq

/-! ### Connection formulas -/

/-- **Connection formula** [DLMF 10.34.4] around the positive imaginary axis. -/
theorem besselK_neg_arg_upper {α : ℝ} (hα : -1 < α) {w : ℂ} (hw : w ∈ besselUpper) :
    besselK α (-w) = exp (π * α * I) * besselK α w + π * I * besselI α w := by
  obtain ⟨c, h1, h2⟩ := exists_besselI_eq hα
  have h := besselK_neg_arg_of_nonneg (abs_nonneg α) hw
  rw [besselK_abs] at h
  rw [h, h1 w (mem_besselUpper hw).2.1, ← h2]; ring

/-- **Connection formula** around the negative imaginary axis. -/
theorem besselK_neg_arg_lower {α : ℝ} (hα : -1 < α) {w : ℂ} (hw : -w ∈ besselUpper) :
    besselK α (-w) = exp (-(π * α * I)) * besselK α w - π * I * besselI α w := by
  have h := besselK_neg_arg_upper hα hw
  have h1 := besselI_neg_arg (α : ℂ) (mem_besselUpper hw).1
  rw [neg_neg] at h h1
  rw [h1, h]
  linear_combination (-besselK α (-w)) * exp_mul_exp_neg (π * α * I)

/-! ### Euler derivatives -/

/-- `w I_α'(w)`. -/
noncomputable def besselITheta (α : ℝ) (w : ℂ) : ℂ := w * deriv (besselI α) w

/-- `w K_α'(w)`. -/
noncomputable def besselKTheta (α : ℝ) (w : ℂ) : ℂ := w * deriv (besselK α) w

theorem differentiableOn_besselI (α : ℝ) : DifferentiableOn ℂ (besselI α) slitPlane :=
  fun _ hw ↦ (hasDerivAt_besselI (α : ℂ) hw).differentiableAt.differentiableWithinAt

theorem hasDerivAt_besselK (α : ℝ) {w : ℂ} (hw : w ∈ besselSector) :
    HasDerivAt (besselK α) ((|α| : ℝ) / w * besselK α w - besselK (|α| + 1) w) w := by
  have h := (besselSystem_K (abs_nonneg α) w hw).1
  rw [besselK_abs] at h
  exact h

theorem differentiableOn_besselK (α : ℝ) : DifferentiableOn ℂ (besselK α) besselSector :=
  fun _ hw ↦ (hasDerivAt_besselK α hw).differentiableAt.differentiableWithinAt

theorem differentiableOn_besselITheta (α : ℝ) :
    DifferentiableOn ℂ (besselITheta α) slitPlane :=
  differentiableOn_id.mul ((differentiableOn_besselI α).deriv isOpen_slitPlane)

theorem differentiableOn_besselKTheta (α : ℝ) :
    DifferentiableOn ℂ (besselKTheta α) besselSector :=
  differentiableOn_id.mul ((differentiableOn_besselK α).deriv isOpen_besselSector)

theorem besselITheta_eq (α : ℝ) {w : ℂ} (hw : w ∈ slitPlane) :
    besselITheta α w = α * besselI α w + w * besselI (α + 1) w := by
  have h0 := slitPlane_ne_zero hw
  rw [besselITheta, (hasDerivAt_besselI (α : ℂ) hw).deriv]; field_simp

theorem besselKTheta_eq (α : ℝ) {w : ℂ} (hw : w ∈ besselSector) :
    besselKTheta α w = (|α| : ℝ) * besselK α w - w * besselK (|α| + 1) w := by
  have h0 := ne_zero_of_mem_besselSector hw
  rw [besselKTheta, (hasDerivAt_besselK α hw).deriv]; field_simp

theorem besselITheta_eq_add {α : ℝ} {c : ℂ}
    (h : ∀ w ∈ besselSector, besselI α w = besselI (|α| : ℝ) w + c * besselK α w) {w : ℂ}
    (hw : w ∈ besselSector) :
    besselITheta α w = besselITheta |α| w + c * besselKTheta α w := by
  have h1 : besselI α =ᶠ[𝓝 w] fun w ↦ besselI (|α| : ℝ) w + c * besselK α w := by
    filter_upwards [isOpen_besselSector.mem_nhds hw] with z hz using h z hz
  have h2 := ((hasDerivAt_besselI ((|α| : ℝ) : ℂ) (mem_slitPlane_of_mem_besselSector hw)).add
    ((hasDerivAt_besselK α hw).const_mul c))
  have h3 := (h2.congr_of_eventuallyEq h1).deriv
  rw [besselITheta, h3, besselITheta, besselKTheta, (hasDerivAt_besselK α hw).deriv,
    (hasDerivAt_besselI ((|α| : ℝ) : ℂ) (mem_slitPlane_of_mem_besselSector hw)).deriv]
  ring

private theorem theta_connection {α : ℝ} {s : Set ℂ} (hs : IsOpen s)
    (hs1 : ∀ w ∈ s, w ∈ besselSector ∧ -w ∈ besselSector) {a b : ℂ}
    (h : ∀ w ∈ s, besselK α (-w) = a * besselK α w + b * besselI α w) {w : ℂ} (hw : w ∈ s) :
    besselKTheta α (-w) = a * besselKTheta α w + b * besselITheta α w := by
  obtain ⟨m1, m2⟩ := hs1 w hw
  have d1 := ((differentiableOn_besselK α).differentiableAt
    (isOpen_besselSector.mem_nhds m1)).hasDerivAt
  have d2 := ((differentiableOn_besselK α).differentiableAt
    (isOpen_besselSector.mem_nhds m2)).hasDerivAt
  have d3 := ((differentiableOn_besselI α).differentiableAt
    (isOpen_slitPlane.mem_nhds (mem_slitPlane_of_mem_besselSector m1))).hasDerivAt
  have e1 := d2.comp w (hasDerivAt_neg w)
  have e2 := (d1.const_mul a).add (d3.const_mul b)
  have e3 : (besselK α ∘ fun w ↦ -w) =ᶠ[𝓝 w] fun w ↦ a * besselK α w + b * besselI α w := by
    filter_upwards [hs.mem_nhds hw] with z hz using h z hz
  have e4 := (e2.congr_of_eventuallyEq e3).unique e1
  rw [besselKTheta, besselKTheta, besselITheta]
  linear_combination -w * e4

theorem besselKTheta_neg_arg_upper {α : ℝ} (hα : -1 < α) {w : ℂ} (hw : w ∈ besselUpper) :
    besselKTheta α (-w) = exp (π * α * I) * besselKTheta α w + π * I * besselITheta α w :=
  theta_connection isOpen_besselUpper (fun _ h ↦ (mem_besselUpper h).2)
    (fun _ h ↦ besselK_neg_arg_upper hα h) hw

theorem besselKTheta_neg_arg_lower {α : ℝ} (hα : -1 < α) {w : ℂ} (hw : -w ∈ besselUpper) :
    besselKTheta α (-w) = exp (-(π * α * I)) * besselKTheta α w - π * I * besselITheta α w := by
  have h := theta_connection (α := α) (s := {w | -w ∈ besselUpper}) (a := exp (-(π * α * I)))
    (b := -(π * I)) (isOpen_besselUpper.preimage continuous_neg)
    (fun w h ↦ by simpa [and_comm] using (mem_besselUpper h).2)
    (fun w h ↦ by rw [besselK_neg_arg_lower hα h]; ring) hw
  rw [h]; ring

/-! ### Asymptotics at infinity -/

theorem besselCoeff_abs (α : ℝ) : besselCoeff |α| = besselCoeff α := by
  rw [besselCoeff, besselCoeff, ← ofReal_pow, sq_abs, ofReal_pow]

theorem besselCoeff_add_one (ν : ℝ) : besselCoeff (ν + 1) = besselCoeff ν + 1 / 2 + ν := by
  simp only [besselCoeff]; push_cast; ring

theorem besselKHat_abs (α : ℝ) : besselKHat |α| = besselKHat α := by
  funext w; rw [besselKHat, besselKHat, besselK_abs]

private theorem combine {a a₁ ν x y w : ℂ} {C C₁ : ℝ} (hw : 1 ≤ ‖w‖) (h1 : a₁ = a + 1 / 2 + ν)
    (s : ℂ) (hs : s ^ 2 = 1)
    (hx : ‖x - (1 + s * a / w)‖ ≤ C / ‖w‖ ^ 2) (hy : ‖y - (1 + s * a₁ / w)‖ ≤ C₁ / ‖w‖ ^ 2) :
    ‖y - s * ν / w * x - (1 + s * (a + 1 / 2) / w)‖ ≤
      (C₁ + ‖ν‖ * (‖a‖ + C)) / ‖w‖ ^ 2 := by
  have hpos : 0 < ‖w‖ := by linarith
  have h0 := norm_pos_iff.1 hpos
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans hx
    by_contra! h
    exact absurd this (not_le.2 (div_neg_of_neg_of_pos h (by positivity)))
  have hsn : ‖s‖ = 1 := by
    have : ‖s‖ ^ 2 = 1 := by rw [← norm_pow, hs, norm_one]
    nlinarith [norm_nonneg s]
  have e : y - s * ν / w * x - (1 + s * (a + 1 / 2) / w) = (y - (1 + s * a₁ / w)) -
      (ν * a / w ^ 2 + s * ν / w * (x - (1 + s * a / w))) := by
    rw [h1]; field_simp; linear_combination (-2 * ν * a) * hs
  have h2 : ‖ν * a / w ^ 2‖ = ‖ν‖ * ‖a‖ / ‖w‖ ^ 2 := by rw [norm_div, norm_mul, norm_pow]
  have h3 : ‖s * ν / w * (x - (1 + s * a / w))‖ ≤ ‖ν‖ * C / ‖w‖ ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, hsn, one_mul]
    calc _ ≤ ‖ν‖ * (C / ‖w‖ ^ 2) := by
          gcongr; exact div_le_self (norm_nonneg _) hw
      _ = _ := by ring
  rw [e]
  calc _ ≤ C₁ / ‖w‖ ^ 2 + (‖ν‖ * ‖a‖ / ‖w‖ ^ 2 + ‖ν‖ * C / ‖w‖ ^ 2) :=
        (norm_sub_le _ _).trans (add_le_add hy ((norm_add_le _ _).trans (add_le_add h2.le h3)))
    _ = _ := by ring

/-- Two-term asymptotics of `K_α` and `w K_α'`. -/
theorem exists_besselK_asymptotics' (α : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ besselSector, 1 ≤ ‖w‖ →
    ‖(2 * w) ^ (1 / 2 : ℂ) * exp w * besselK α w / (Real.sqrt π : ℝ) -
      (1 + besselCoeff α / w)‖ ≤ C / ‖w‖ ^ 2 ∧
    ‖-((2 * w) ^ (1 / 2 : ℂ) * exp w * besselKTheta α w / (Real.sqrt π : ℝ)) / w -
      (1 + (besselCoeff α + 1 / 2) / w)‖ ≤ C / ‖w‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_besselK_asymptotics (abs_nonneg α)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_besselK_asymptotics (ν := |α| + 1) (by positivity)
  rw [besselK_abs, besselCoeff_abs] at hC
  refine ⟨C + (C₁ + ‖((|α| : ℝ) : ℂ)‖ * (‖besselCoeff α‖ + C)), by positivity,
    fun w hw h1 ↦ ⟨(hC w hw h1).trans ?_, ?_⟩⟩
  · gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h0 := ne_zero_of_mem_besselSector hw
    have h := combine (s := 1) (ν := (|α| : ℝ)) (a := besselCoeff α)
      (a₁ := besselCoeff (|α| + 1)) h1
      (by rw [besselCoeff_add_one, besselCoeff_abs]) (by norm_num)
      (by simpa only [one_mul] using hC w hw h1) (by simpa only [one_mul] using hC₁ w hw h1)
    have e : -((2 * w) ^ (1 / 2 : ℂ) * exp w * besselKTheta α w / (Real.sqrt π : ℝ)) / w =
        (2 * w) ^ (1 / 2 : ℂ) * exp w * besselK (|α| + 1) w / (Real.sqrt π : ℝ) -
        1 * (|α| : ℝ) / w * ((2 * w) ^ (1 / 2 : ℂ) * exp w * besselK α w / (Real.sqrt π : ℝ)) := by
      rw [besselKTheta_eq α hw]
      have := sqrt_pi_ne_zero
      field_simp
      ring
    rw [e]
    simp only [one_mul] at h ⊢
    refine h.trans ?_
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hC0) (by positivity)

private theorem exp_small {w : ℂ} (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2 * w.re) :
    ‖exp (-(2 * w))‖ ≤ 2 / ‖w‖ ^ 2 := by
  have hpos : 0 < ‖w‖ := by linarith
  have h3 := Real.quadratic_le_exp_of_nonneg hpos.le
  have h4 : ‖exp (-(2 * w))‖ ≤ (Real.exp ‖w‖)⁻¹ := by
    rw [norm_exp, ← Real.exp_neg]; apply Real.exp_le_exp.2; simp; linarith
  refine h4.trans ?_
  rw [show 2 / ‖w‖ ^ 2 = (‖w‖ ^ 2 / 2)⁻¹ by rw [inv_div]]
  exact inv_anti₀ (by positivity) (by linarith)

/-- Two-term asymptotics of `I_α` and `w I_α'`. -/
theorem exists_besselI_asymptotics' {α : ℝ} (hα : -1 < α) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ w : ℂ,
    R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re →
    ‖(2 * w) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℝ) * exp (-w) * besselI α w -
      (1 - besselCoeff α / w)‖ ≤ C / ‖w‖ ^ 2 ∧
    ‖(2 * w) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℝ) * exp (-w) * besselITheta α w / w -
      (1 - (besselCoeff α + 1 / 2) / w)‖ ≤ C / ‖w‖ ^ 2 := by
  obtain ⟨c, hc, -⟩ := exists_besselI_eq hα
  obtain ⟨C, R, hC0, hR, hC⟩ := exists_besselI_asymptotics (abs_nonneg α)
  obtain ⟨C₁, R₁, hC₁0, hR₁, hC₁⟩ := exists_besselI_asymptotics (ν := |α| + 1) (by positivity)
  obtain ⟨D, hD0, hD⟩ := exists_besselK_asymptotics' α
  rw [besselCoeff_abs] at hC
  set a := besselCoeff α
  set E := π * ‖c‖ * (2 * (1 + (‖a‖ + 1 / 2) + D)) with hE
  have hE0 : 0 ≤ E := by have := Real.pi_pos; positivity
  set C₂ := C₁ + ‖((|α| : ℝ) : ℂ)‖ * (‖a‖ + C)
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C + C₂ + E, max R R₁, by positivity, hR.trans (le_max_left _ _), fun w h1 h2 ↦ ?_⟩
  have hw1 : 1 ≤ ‖w‖ := hR.trans ((le_max_left _ _).trans h1)
  have hpos : 0 < ‖w‖ := by linarith
  have h0 := norm_pos_iff.1 hpos
  have hw : w ∈ besselSector := mem_besselSector_of_re_pos (by linarith)
  have b1 := hC w ((le_max_left _ _).trans h1) h2
  have b2 := hC₁ w ((le_max_right _ _).trans h1) h2
  obtain ⟨b3, b4⟩ := hD w hw hw1
  have hsp := sqrt_pi_ne_zero
  have hexp : exp (-w) = exp (-(2 * w)) * exp w := by rw [← exp_add]; ring_nf
  -- the correction term
  have small : ∀ (X b : ℂ), ‖b‖ ≤ ‖a‖ + 1 / 2 → ‖X - (1 + b / w)‖ ≤ D / ‖w‖ ^ 2 → ∀ s : ℂ,
      ‖s‖ = 1 → ‖s * (π * c * exp (-(2 * w)) * X)‖ ≤ E / ‖w‖ ^ 2 := by
    intro X b hb hX s hs
    have h3 : ‖X‖ ≤ 1 + (‖a‖ + 1 / 2) + D := by
      have h4 : D / ‖w‖ ^ 2 ≤ D := div_le_self hD0 (one_le_pow₀ hw1)
      have h5 : ‖1 + b / w‖ ≤ 1 + (‖a‖ + 1 / 2) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_div]
        gcongr
        exact (div_le_self (norm_nonneg _) hw1).trans hb
      calc ‖X‖ = ‖(1 + b / w) + (X - (1 + b / w))‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add h5 (hX.trans h4))
    rw [norm_mul, hs, one_mul, norm_mul, norm_mul, norm_mul, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have := exp_small hw1 h2
    calc _ ≤ π * ‖c‖ * (2 / ‖w‖ ^ 2) * (1 + (‖a‖ + 1 / 2) + D) := by gcongr
      _ = _ := by rw [hE]; ring
  constructor
  · have e : (2 * w) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℝ) * exp (-w) * besselI α w - (1 - a / w) =
        (besselIHat |α| w - (1 - a / w)) + 1 * (π * c * exp (-(2 * w)) *
          ((2 * w) ^ (1 / 2 : ℂ) * exp w * besselK α w / (Real.sqrt π : ℝ))) := by
      rw [hc w hw, besselIHat, hexp, ← sqrt_pi_mul_self]
      field_simp
      ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add b1
      (small _ a (by linarith) b3 1 norm_one)).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have h := combine (s := -1) (ν := (|α| : ℝ)) (a := a) (a₁ := besselCoeff (|α| + 1))
      (x := besselIHat |α| w) hw1
      (by rw [besselCoeff_add_one, besselCoeff_abs]) (by norm_num)
      (by convert b1 using 3; ring) (by convert b2 using 3; ring)
    have e : (2 * w) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℝ) * exp (-w) * besselITheta α w / w -
        (1 - (a + 1 / 2) / w) =
        (besselIHat (|α| + 1) w - -1 * (|α| : ℝ) / w * besselIHat |α| w -
          (1 + -1 * (a + 1 / 2) / w)) + -1 * (π * c * exp (-(2 * w)) *
          (-((2 * w) ^ (1 / 2 : ℂ) * exp w * besselKTheta α w / (Real.sqrt π : ℝ)) / w)) := by
      rw [besselITheta_eq_add hc hw, besselITheta_eq _ (mem_slitPlane_of_mem_besselSector hw),
        besselIHat, besselIHat, hexp, ← sqrt_pi_mul_self]
      push_cast
      field_simp
      ring
    rw [e]
    have hb : ‖a + 1 / 2‖ ≤ ‖a‖ + 1 / 2 := (norm_add_le _ _).trans (by norm_num)
    refine (norm_add_le _ _).trans ((add_le_add h (small _ (a + 1 / 2) hb b4 (-1)
      (by simp))).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ### Bounds at zero -/

private theorem isBigO_cpow_zero (k : ℂ) (a : ℝ) {l : Filter ℂ} :
    (fun w : ℂ ↦ (k * w) ^ (a : ℂ)) =O[l] fun w ↦ ‖w‖ ^ a := by
  refine IsBigO.of_bound (‖k‖ ^ a) (.of_forall fun w ↦ ?_)
  rw [norm_cpow_real, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    Real.norm_of_nonneg (by positivity)]

theorem isBigO_besselI_zero (α : ℝ) :
    besselI α =O[𝓝[slitPlane] 0] (fun w ↦ ‖w‖ ^ α) ∧
    besselITheta α =O[𝓝[slitPlane] 0] fun w ↦ ‖w‖ ^ α := by
  have hl : 𝓝[slitPlane] (0 : ℂ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have h1 : (fun w : ℂ ↦ (w / 2) ^ (α : ℂ)) =O[𝓝[slitPlane] 0] fun w ↦ ‖w‖ ^ α := by
    have := isBigO_cpow_zero (1 / 2) α (l := 𝓝[slitPlane] 0)
    simpa only [one_div, div_eq_inv_mul, mul_one] using this
  have h2 := (tendsto_besselI_factor_zero (α : ℂ) hl).isBigO_one ℝ
  have h3 := (tendsto_besselI_factor_zero (α + 1 : ℂ) hl).isBigO_one ℝ
  have hI : besselI α =O[𝓝[slitPlane] 0] (fun w ↦ ‖w‖ ^ α) := by
    have h := h1.mul h2
    simp only [mul_one] at h
    exact h
  refine ⟨hI, ?_⟩
  have h4 : (fun w : ℂ ↦ w * (w / 2)) =O[𝓝[slitPlane] 0] fun _ ↦ (1 : ℝ) := by
    have : Continuous fun w : ℂ ↦ w * (w / 2) := by fun_prop
    exact ((this.tendsto 0).mono_left hl).isBigO_one ℝ
  have h5 := ((h4.mul h1).mul h3)
  simp only [mul_one, one_mul] at h5
  refine ((hI.const_mul_left (α : ℂ)).add h5).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with w hw
  have h0 := half_ne_zero (slitPlane_ne_zero hw)
  rw [besselITheta_eq α hw, besselI, besselI, cpow_add _ _ h0, cpow_one]
  ring

private theorem isBigO_mul_besselK_succ {ν : ℝ} (hν : 0 ≤ ν) :
    (fun w ↦ w * besselK (ν + 1) w) =O[𝓝[besselSector] 0] fun w ↦ ‖w‖ ^ (-ν) := by
  have h1 := isBigO_cpow_zero 2 (-ν) (l := 𝓝[besselSector] 0)
  have h2 := (tendsto_besselLaplace_zero (a := ν + 1 / 2) (b := ν + 1 / 2) (by linarith)
    (by linarith)).isBigO_one ℝ
  have h3 : (fun w : ℂ ↦ exp (-w)) =O[𝓝[besselSector] 0] fun _ ↦ (1 : ℝ) := by
    have : Continuous fun w : ℂ ↦ exp (-w) := by fun_prop
    exact ((this.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have h4 := ((h1.mul h3).mul h2).const_mul_left
    ((Real.sqrt π / Real.Gamma (ν + 1 + 1 / 2) : ℝ) / 2 : ℂ)
  simp only [mul_one] at h4
  refine h4.congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with w hw
  have h0 := ne_zero_of_mem_besselSector hw
  rw [besselK_succ hν h0]
  push_cast
  field_simp

theorem norm_besselLaplace_le {a b : ℝ} (hb : b ≤ 0) (hab : -1 < a + b) {w : ℂ}
    (hw : 0 < w.re) : ‖besselLaplace a b w‖ ≤ Real.Gamma (a + b + 1) := by
  rw [Real.Gamma_eq_integral (by linarith), besselLaplace]
  refine MeasureTheory.norm_integral_le_of_norm_le
    (Real.GammaIntegral_convergent (by linarith)) ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun p hp ↦ ?_)
  have hp : 0 < p := hp
  have h1 : p ≤ ‖2 * w + p‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp only [add_re, mul_re, ofReal_re]; simp; linarith
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_cpow_real]
  have h2 := Real.rpow_le_rpow_of_nonpos hp h1 hb
  calc _ ≤ Real.exp (-p) * p ^ a * p ^ b := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hp, add_sub_cancel_right]

/-- The open right half-plane. -/
def rightHalf : Set ℂ := {w | 0 < w.re}

theorem rightHalf_subset : rightHalf ⊆ besselSector := fun _ h ↦ mem_besselSector_of_re_pos h

theorem isBigO_besselK_zero {α : ℝ} (hα : α ≠ 0) :
    besselK α =O[𝓝[rightHalf] 0] (fun w ↦ ‖w‖ ^ (-|α|)) ∧
    besselKTheta α =O[𝓝[rightHalf] 0] fun w ↦ ‖w‖ ^ (-|α|) := by
  have hν : 0 < |α| := abs_pos.2 hα
  have hle : 𝓝[rightHalf] (0 : ℂ) ≤ 𝓝[besselSector] 0 := nhdsWithin_mono _ rightHalf_subset
  have h3 : (fun w : ℂ ↦ exp (-w)) =O[𝓝[rightHalf] 0] fun _ ↦ (1 : ℝ) := by
    have : Continuous fun w : ℂ ↦ exp (-w) := by fun_prop
    exact ((this.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hK : besselK α =O[𝓝[rightHalf] 0] (fun w ↦ ‖w‖ ^ (-|α|)) := by
    have h1 := isBigO_cpow_zero 2 (-|α|) (l := 𝓝[rightHalf] 0)
    have h2 : besselLaplace (|α| - 1 / 2) (|α| - 1 / 2) =O[𝓝[rightHalf] 0]
        fun _ ↦ (1 : ℝ) := by
      rcases le_or_gt (|α| - 1 / 2) 0 with h | h
      · refine IsBigO.of_bound (Real.Gamma (|α| - 1 / 2 + (|α| - 1 / 2) + 1)) ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        rw [norm_one, mul_one]
        exact norm_besselLaplace_le h (by linarith) hw
      · exact ((tendsto_besselLaplace_zero (by linarith) h).mono_left hle).isBigO_one ℝ
    have h4 := ((h1.mul h3).mul h2).const_mul_left
      ((Real.sqrt π / Real.Gamma (|α| + 1 / 2) : ℝ) : ℂ)
    simp only [mul_one] at h4
    refine h4.congr' (.of_forall fun w ↦ ?_) .rfl
    simp only [besselK]; push_cast; ring
  refine ⟨hK, ?_⟩
  refine ((hK.const_mul_left ((|α| : ℝ) : ℂ)).sub
    ((isBigO_mul_besselK_succ hν.le).mono hle)).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [besselKTheta_eq α (rightHalf_subset hw)]

theorem isBigO_besselKTheta_zero_zero :
    besselKTheta 0 =O[𝓝[rightHalf] 0] fun _ ↦ (1 : ℝ) := by
  have h := (isBigO_mul_besselK_succ (ν := 0) le_rfl).mono
    (nhdsWithin_mono (0 : ℂ) rightHalf_subset)
  simp only [neg_zero, Real.rpow_zero] at h
  refine h.neg_left.congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [besselKTheta_eq 0 (rightHalf_subset hw)]; simp

/-- `K_0` has at most a logarithmic singularity: integrate `w K_0' = O(1)` along rays. -/
theorem isBigO_besselK_zero_zero :
    besselK 0 =O[𝓝[rightHalf] 0] fun w ↦ Real.log ‖w‖ := by
  obtain ⟨C, hC⟩ := isBigO_besselKTheta_zero_zero.bound
  obtain ⟨ε, hε, hC⟩ := Metric.mem_nhdsWithin_iff.1 hC
  set r := ε / 2 with hr
  have hr0 : 0 < r := by positivity
  have hsec : ∀ v : ℂ, 0 ≤ v.re → 0 < ‖v‖ → v ∈ besselSector := by
    intro v h1 h2
    change -(3 / 4) * ‖v‖ < v.re
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ v : ℂ, ‖v‖ = r → 0 ≤ v.re → ‖besselK 0 v‖ ≤ M := by
    have hc : IsCompact {v : ℂ | ‖v‖ = r ∧ 0 ≤ v.re} := by
      refine (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
        ((isClosed_eq continuous_norm continuous_const).inter
          (isClosed_le continuous_const continuous_re)) fun w hw ↦ ?_
      rw [mem_closedBall_zero_iff]; exact hw.1.le
    obtain ⟨M, h⟩ := hc.exists_bound_of_continuousOn (f := besselK 0) fun v hv ↦
      ((hasDerivAt_besselK 0 (hsec v hv.2
        (by rw [hv.1]; exact hr0))).continuousAt).continuousWithinAt
    exact ⟨M, fun v h1 h2 ↦ h v ⟨h1, h2⟩⟩
  have key : ∀ w : ℂ, 0 < w.re → ‖w‖ < r → ‖besselK 0 w‖ ≤ M + C * (Real.log r - Real.log ‖w‖) := by
    intro w hw hwr
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 (by rintro rfl; simp at hw)
    set x := Real.log r - Real.log ‖w‖
    have hx : 0 ≤ x := sub_nonneg.2 (Real.log_le_log hpos hwr.le)
    have hex : Real.exp x = r / ‖w‖ := by
      rw [Real.exp_sub, Real.exp_log hr0, Real.exp_log hpos]
    set p : ℝ → ℂ := fun t ↦ ((Real.exp t : ℝ) : ℂ) * w
    have hp0 : ∀ t, 0 < (p t).re := fun t ↦ by
      rw [re_ofReal_mul]; exact mul_pos (Real.exp_pos t) hw
    have hpn : ∀ t, ‖p t‖ = Real.exp t * ‖w‖ := fun t ↦ by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]
    have hd : ∀ t : ℝ, HasDerivAt (fun t ↦ besselK 0 (p t)) (besselKTheta 0 (p t)) t := by
      intro t
      have h1 : HasDerivAt p (((Real.exp t : ℝ) : ℂ) * w) t :=
        ((Real.hasDerivAt_exp t).ofReal_comp).mul_const w
      have h2 := ((differentiableOn_besselK 0).differentiableAt
        (isOpen_besselSector.mem_nhds (rightHalf_subset (hp0 t)))).hasDerivAt
      refine (h2.comp_of_eq t h1 rfl).congr_deriv ?_
      rw [besselKTheta]; ring
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := x)
      (fun t _ ↦ (hd t).hasDerivWithinAt) (C := C) (fun t ht ↦ ?_) x (right_mem_Icc.2 hx)
    · have hx1 : ‖besselK 0 (p x)‖ ≤ M := by
        refine hM _ ?_ (hp0 x).le
        rw [hpn, hex]; field_simp
      have h0 : p 0 = w := by simp [p]
      rw [h0, sub_zero] at h
      have := norm_sub_le (besselK 0 (p x)) (besselK 0 (p x) - besselK 0 w)
      rw [sub_sub_cancel] at this
      linarith
    · have h3 : p t ∈ Metric.ball (0 : ℂ) ε ∩ rightHalf := by
        refine ⟨?_, hp0 t⟩
        rw [mem_ball_zero_iff, hpn]
        calc _ ≤ Real.exp x * ‖w‖ := by gcongr; exact ht.2.le
          _ = r := by rw [hex]; field_simp
          _ < ε := by linarith
      simpa using hC h3
  have hlog : Tendsto (fun w : ℂ ↦ Real.log ‖w‖) (𝓝[rightHalf] 0) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact norm_pos_iff.2 (ne_zero_of_mem_besselSector (rightHalf_subset hw))
  have hconst : (fun _ : ℂ ↦ M + C * Real.log r) =O[𝓝[rightHalf] 0] fun w ↦ Real.log ‖w‖ :=
    (isLittleO_const_left.2 (.inr (tendsto_abs_atBot_atTop.comp hlog))).isBigO
  have hsum := hconst.sub
    ((isBigO_refl (fun w : ℂ ↦ Real.log ‖w‖) (𝓝[rightHalf] 0)).const_mul_left C)
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) hsum
  have hball : ∀ᶠ w in 𝓝[rightHalf] (0 : ℂ), ‖w‖ < r :=
    by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr0)] with w hw
    simpa using hw
  filter_upwards [self_mem_nhdsWithin, hball] with w hw hwr
  rw [one_mul]
  refine (key w hw hwr).trans ((le_of_eq (by ring)).trans (le_abs_self _))

end Complex
