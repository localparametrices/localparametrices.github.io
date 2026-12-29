module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Laplace transforms of powers and Gaussians

`gaussLaplace c s w = ∫ t in (0, ∞), t^(s-1) exp (-c t² / 2 - w t)`, for `re s > 0`. The integral
converges for every `w` if `re c > 0`, and for `re w > 0` if `re c = 0`.

* `hasDerivAt_gaussLaplace`: the derivative in `w`.
* `gaussLaplace_by_parts`: the recurrence in `s`.
* `gaussLaplace_zero_left`: for `c = 0` it is `w^(-s) Γ(s)`, for complex `w` with `re w > 0`.
* `gaussLaplace_zero_right`: the value at `w = 0`.
* `exists_gaussLaplace_asymptotics`: two terms of the expansion for large `w`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace Complex

/-- The integral `∫ t in (0, ∞), t^(s-1) exp (-c t² / 2 - w t)`. -/
noncomputable def gaussLaplace (c s w : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-(c * t ^ 2 / 2) - w * t)

/-- The condition for convergence at infinity. -/
def GaussLaplaceConv (c w : ℂ) : Prop := 0 < c.re ∨ 0 ≤ c.re ∧ 0 < w.re

variable {c s w : ℂ}

private theorem exists_exponent_bound (h : GaussLaplaceConv c w) : ∃ K δ : ℝ, 0 < δ ∧
    ∀ w' : ℂ, ‖w' - w‖ < δ → ∀ t : ℝ, 0 ≤ t →
      (-(c * t ^ 2 / 2) - w' * t).re ≤ K - δ * t := by
  have hre : ∀ (w' : ℂ) (t : ℝ),
      (-(c * t ^ 2 / 2) - w' * t).re = -(c.re * t ^ 2 / 2) - w'.re * t := by
    intro w' t
    have : (-(c * t ^ 2 / 2) - w' * t) = -(((t ^ 2 / 2 : ℝ) : ℂ) * c) - (t : ℂ) * w' := by
      push_cast; ring
    rw [this, sub_re, neg_re, re_ofReal_mul, re_ofReal_mul]; ring
  have hw' : ∀ (w' : ℂ) (δ : ℝ), ‖w' - w‖ < δ → w.re - δ ≤ w'.re := by
    intro w' δ hδ
    have := (abs_re_le_norm (w' - w)).trans hδ.le
    rw [sub_re, abs_le] at this
    linarith [this.1]
  rcases h with h | ⟨h1, h2⟩
  · refine ⟨(1 - (w.re - 1)) ^ 2 / (2 * c.re), 1, one_pos, fun w' hw t ht ↦ ?_⟩
    rw [hre]
    have h3 := mul_le_mul_of_nonneg_right (hw' w' 1 hw) ht
    have h4 : (1 - (w.re - 1)) ^ 2 / (2 * c.re) - (1 - (w.re - 1)) * t + c.re * t ^ 2 / 2 =
        (1 - (w.re - 1) - c.re * t) ^ 2 / (2 * c.re) := by field_simp; ring
    have h5 : 0 ≤ (1 - (w.re - 1) - c.re * t) ^ 2 / (2 * c.re) := by positivity
    linarith
  · refine ⟨0, w.re / 2, by linarith, fun w' hw t ht ↦ ?_⟩
    rw [hre]
    have h3 := mul_le_mul_of_nonneg_right (hw' w' _ hw) ht
    have h4 : 0 ≤ c.re * t ^ 2 / 2 := by positivity
    linarith

theorem norm_ofReal_cpow {t : ℝ} (ht : 0 < t) (s : ℂ) : ‖(t : ℂ) ^ s‖ = t ^ s.re :=
  norm_cpow_eq_rpow_re_of_pos ht s

private theorem continuousOn_integrand (c s w : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ s * exp (-(c * t ^ 2 / 2) - w * t)) (Ioi 0) := by
  refine ContinuousOn.mul (fun t ht ↦ ContinuousAt.continuousWithinAt ?_) (by fun_prop)
  exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))

private theorem integrableOn_exp {σ δ : ℝ} (hσ : -1 < σ) (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t ^ σ * Real.exp (-δ * t)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hσ one_pos hδ

theorem integrableOn_gaussLaplace (h : GaussLaplaceConv c w) (hs : -1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s * exp (-(c * t ^ 2 / 2) - w * t)) (Ioi 0) := by
  obtain ⟨K, δ, hδ, hK⟩ := exists_exponent_bound h
  refine ((integrableOn_exp hs hδ).const_mul (Real.exp K)).mono'
    ((continuousOn_integrand c s w).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [norm_mul, norm_ofReal_cpow ht', norm_exp]
  have h1 := Real.exp_le_exp.2 (hK w (by simpa using hδ) t ht'.le)
  rw [show K - δ * t = K + -δ * t by ring, Real.exp_add] at h1
  calc _ ≤ t ^ s.re * (Real.exp K * Real.exp (-δ * t)) := by gcongr
    _ = _ := by ring

/-- The derivative in `w` raises the exponent by one. -/
theorem hasDerivAt_gaussLaplace (h : GaussLaplaceConv c w) (hs : 0 < s.re) :
    HasDerivAt (gaussLaplace c s) (-gaussLaplace c (s + 1) w) w := by
  obtain ⟨K, δ, hδ, hK⟩ := exists_exponent_bound h
  have hs1 : -1 < (s - 1).re := by simpa using hs
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (w : ℂ) (t : ℝ) ↦ (t : ℂ) ^ (s - 1) * exp (-(c * t ^ 2 / 2) - w * t))
    (F' := fun w t ↦ -((t : ℂ) ^ s * exp (-(c * t ^ 2 / 2) - w * t)))
    (bound := fun t ↦ Real.exp K * (t ^ s.re * Real.exp (-δ * t)))
    (Metric.ball_mem_nhds w hδ) (.of_forall fun z ↦
      (continuousOn_integrand c (s - 1) z).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_gaussLaplace h hs1)
    ((continuousOn_integrand c s w).aestronglyMeasurable measurableSet_Ioi).neg ?_
    ((integrableOn_exp (by linarith) hδ).const_mul _) ?_).2
  · refine key.congr_deriv ?_
    rw [integral_neg, gaussLaplace, add_sub_cancel_right]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht' : 0 < t := ht
    rw [norm_neg, norm_mul, norm_ofReal_cpow ht', norm_exp]
    have h1 := Real.exp_le_exp.2 (hK z (by simpa [dist_eq_norm] using hz) t ht'.le)
    rw [show K - δ * t = K + -δ * t by ring, Real.exp_add] at h1
    calc _ ≤ t ^ s.re * (Real.exp K * Real.exp (-δ * t)) := by gcongr
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have h1 : HasDerivAt (fun z : ℂ ↦ -(c * t ^ 2 / 2) - z * t) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).mul_const (t : ℂ)).const_sub (-(c * t ^ 2 / 2))
    refine (h1.cexp.const_mul ((t : ℂ) ^ (s - 1))).congr_deriv ?_
    have h2 : (t : ℂ) ^ s = (t : ℂ) ^ (s - 1) * t := by
      rw [cpow_sub _ _ ht', cpow_one, div_mul_cancel₀ _ ht']
    rw [h2]; ring

/-- Integration by parts. -/
theorem gaussLaplace_by_parts (h : GaussLaplaceConv c w) (hs : 0 < s.re) :
    c * gaussLaplace c (s + 2) w = s * gaussLaplace c s w - w * gaussLaplace c (s + 1) w := by
  have hs1 : -1 < (s - 1).re := by simpa using hs
  have i0 := integrableOn_gaussLaplace h hs1
  have i1 := integrableOn_gaussLaplace h (show -1 < s.re by linarith)
  have i2 := integrableOn_gaussLaplace h (show -1 < (s + 1).re by simp; linarith)
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt
      (fun t : ℝ ↦ (t : ℂ) ^ s * exp (-(c * t ^ 2 / 2) - w * t))
      (s * ((t : ℂ) ^ (s - 1) * exp (-(c * t ^ 2 / 2) - w * t)) -
        w * ((t : ℂ) ^ s * exp (-(c * t ^ 2 / 2) - w * t)) -
        c * ((t : ℂ) ^ (s + 1) * exp (-(c * t ^ 2 / 2) - w * t))) t := by
    intro t ht
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have h1 : HasDerivAt (fun z : ℂ ↦ -(c * z ^ 2 / 2) - w * z) (-(c * t) - w) (t : ℂ) := by
      refine ((((hasDerivAt_pow 2 (t : ℂ)).const_mul c).div_const 2).fun_neg.sub
        ((hasDerivAt_id (t : ℂ)).const_mul w)).congr_deriv ?_
      push_cast; ring
    have h2 := ((hasStrictDerivAt_cpow_const (c := s)
      (ofReal_mem_slitPlane.2 ht)).hasDerivAt.mul h1.cexp).comp_ofReal
    refine h2.congr_deriv ?_
    rw [cpow_add _ _ ht', cpow_one]; ring
  have hcont : ContinuousWithinAt
      (fun t : ℝ ↦ (t : ℂ) ^ s * exp (-(c * t ^ 2 / 2) - w * t)) (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ (by fun_prop))
    exact continuousAt_ofReal_cpow_const _ _ (Or.inl hs)
  have i01 := IntegrableOn.fun_sub (i0.const_mul s) (i1.const_mul w)
  have hint := IntegrableOn.fun_sub i01 (i2.const_mul c)
  have h3 := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hint
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hint i1)
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [integral_sub i01 (i2.const_mul c),
    integral_sub (i0.const_mul s) (i1.const_mul w), integral_const_mul, integral_const_mul,
    integral_const_mul] at h3
  simp only [ofReal_zero, zero_cpow hs0, zero_mul, sub_zero] at h3
  have e2 : gaussLaplace c (s + 2) w =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s + 1) * exp (-(c * t ^ 2 / 2) - w * t) := by
    rw [gaussLaplace, show s + 2 - 1 = s + 1 by ring]
  have e1 : gaussLaplace c (s + 1) w =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ s * exp (-(c * t ^ 2 / 2) - w * t) := by
    rw [gaussLaplace, add_sub_cancel_right]
  rw [e2, e1, gaussLaplace]
  linear_combination -h3

/-! ### Special values -/

/-- Euler's integral for the Gamma function, with a complex scale. -/
theorem gaussLaplace_zero_left (hw : 0 < w.re) (hs : 0 < s.re) :
    gaussLaplace 0 s w = w ^ (-s) * Gamma s := by
  have hconv : ∀ {z : ℂ}, 0 < z.re → GaussLaplaceConv 0 z := fun h ↦ Or.inr ⟨le_rfl, h⟩
  have hne : ∀ {z : ℂ}, 0 < z.re → z ≠ 0 := by rintro z h rfl; simp at h
  have hd : ∀ z ∈ {z : ℂ | 0 < z.re},
      HasDerivWithinAt (fun z ↦ z ^ s * gaussLaplace 0 s z) 0 {z : ℂ | 0 < z.re} z := by
    intro z hz
    have hz' : 0 < z.re := hz
    have h1 := (hasStrictDerivAt_cpow_const (c := s) (Or.inl hz' : z ∈ slitPlane)).hasDerivAt.mul
      (hasDerivAt_gaussLaplace (hconv hz') hs)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    have h2 := gaussLaplace_by_parts (hconv hz') hs
    rw [cpow_sub _ _ (hne hz'), cpow_one]
    have := hne hz'
    field_simp
    linear_combination -z ^ s * h2
  have h1 := (convex_halfSpace_re_gt 0).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (by simp) (x := 1) (y := w) (by simp) hw
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, one_cpow, one_mul] at h1
  have h2 : gaussLaplace 0 s 1 = Gamma s := by
    rw [Gamma_eq_integral hs, GammaIntegral, gaussLaplace]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [mul_comm]
  rw [h2] at h1
  rw [← h1, ← mul_assoc, ← cpow_add _ _ (hne hw), neg_add_cancel, cpow_zero, one_mul]

/-- The complete Gaussian integral. -/
theorem gaussLaplace_zero_right (hc : 0 < c.re) (hs : 0 < s.re) :
    gaussLaplace c s 0 = 1 / 2 * (c / 2) ^ (-(s / 2)) * Gamma (s / 2) := by
  have h2 : (0 : ℝ) < (s / 2).re := by simpa using hs
  have hc2 : (0 : ℝ) < (c / 2).re := by simpa using hc
  have h := integral_comp_rpow_Ioi_of_pos
    (g := fun x : ℝ ↦ (x : ℂ) ^ (s / 2 - 1) * exp (-(c / 2 * x))) (p := 2) two_pos
  have e : gaussLaplace 0 (s / 2) (c / 2) =
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s / 2 - 1) * exp (-(c / 2 * x)) := by
    rw [gaussLaplace]; congr! 4; ring
  rw [← e, gaussLaplace_zero_left hc2 h2] at h
  rw [mul_assoc, ← h, gaussLaplace, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht' : 0 < t := ht
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht'.ne'
  have e2 : ((t ^ (2 : ℝ) : ℝ) : ℂ) ^ (s / 2 - 1) = (t : ℂ) ^ (s - 2) := by
    rw [← cpow_mul_ofReal_nonneg ht'.le]; congr 1; push_cast; ring
  have e3 : ((t ^ (2 : ℝ) : ℝ) : ℂ) = (t : ℂ) ^ 2 := by rw [Real.rpow_two]; push_cast; rfl
  have e4 : (t : ℂ) ^ (s - 1) = (t : ℂ) ^ (s - 2) * t := by
    rw [show s - 1 = s - 2 + 1 by ring, cpow_add _ _ h0, cpow_one]
  have e5 : (t : ℝ) ^ ((2 : ℝ) - 1) = t := by norm_num
  simp only [e2, e4, e5, real_smul, zero_mul, sub_zero]
  rw [e3]
  push_cast
  rw [show c * (t : ℂ) ^ 2 / 2 = c / 2 * (t : ℂ) ^ 2 by ring]
  ring

/-! ### Large `w` -/

theorem norm_exp_sub_one_sub_id_le_of_re_nonpos {x : ℂ} (hx : x.re ≤ 0) :
    ‖exp x - 1 - x‖ ≤ 3 * ‖x‖ ^ 2 := by
  rcases le_total ‖x‖ 1 with h | h
  · exact (norm_exp_sub_one_sub_id_le h).trans (by nlinarith [sq_nonneg ‖x‖])
  · have h1 : ‖exp x‖ ≤ 1 := by rw [norm_exp]; exact Real.exp_le_one_iff.2 hx
    have h2 : ‖exp x - 1 - x‖ ≤ ‖exp x‖ + ‖(1 : ℂ)‖ + ‖x‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    rw [norm_one] at h2
    nlinarith

/-- Two terms of the expansion for large `w`, uniformly for `‖w‖ ≤ 2 re w` and bounded `c`. -/
theorem exists_gaussLaplace_asymptotics (hs : 0 < s.re) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c w : ℂ,
    0 ≤ c.re → ‖c‖ ≤ 1 → w ≠ 0 → ‖w‖ ≤ 2 * w.re →
    ‖gaussLaplace c s w - (w ^ (-s) * Gamma s - c / 2 * (w ^ (-(s + 2)) * Gamma (s + 2)))‖ ≤
      C * ‖w‖ ^ (-(s.re + 4)) := by
  refine ⟨2 ^ (s.re + 4) * Real.Gamma (s.re + 4),
    mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le, fun c w hc hc1 h0 hw ↦ ?_⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
  have hwr : 0 < w.re := by linarith
  have hconv : ∀ {c : ℂ}, 0 ≤ c.re → GaussLaplaceConv c w := fun h ↦ Or.inr ⟨h, hwr⟩
  have hs1 : -1 < (s - 1).re := by simpa using hs
  have hs2 : -1 < (s + 1).re := by simp; linarith
  have i0 := integrableOn_gaussLaplace (hconv hc) hs1
  have i1 := integrableOn_gaussLaplace (c := 0) (hconv le_rfl) hs1
  have i2 := (integrableOn_gaussLaplace (c := 0) (hconv le_rfl) hs2).const_mul (c / 2)
  rw [← gaussLaplace_zero_left hwr hs, ← gaussLaplace_zero_left (s := s + 2) hwr
    (by simp; linarith)]
  have e : gaussLaplace c s w - (gaussLaplace 0 s w - c / 2 * gaussLaplace 0 (s + 2) w) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-(w * t)) *
        (exp (-(c * t ^ 2 / 2)) - 1 - -(c * t ^ 2 / 2)) := by
    simp only [gaussLaplace]
    rw [← integral_const_mul, show s + 2 - 1 = s + 1 by ring, ← integral_sub i1 i2,
      ← integral_sub i0 (i1.fun_sub i2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have e4 : (t : ℂ) ^ (s + 1) = (t : ℂ) ^ (s - 1) * t ^ 2 := by
      rw [← cpow_natCast, ← cpow_add _ _ ht0]; congr 1; push_cast; ring
    simp only [e4, sub_eq_add_neg, exp_add, zero_mul, zero_div, neg_zero, exp_zero]
    ring
  have hreal := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s.re + 4) (by linarith) hwr
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (s.re + 4 - 1) * Real.exp (-(w.re * t))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp (σ := s.re + 4 - 1) (by linarith) hwr
  rw [e]
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have h1 : (-(c * t ^ 2 / 2)).re ≤ 0 := by
      rw [show -(c * t ^ 2 / 2) = -(((t ^ 2 / 2 : ℝ) : ℂ) * c) by push_cast; ring, neg_re,
        re_ofReal_mul]
      have : 0 ≤ t ^ 2 / 2 * c.re := by positivity
      linarith
    have h2 : ‖-(c * (t : ℂ) ^ 2 / 2)‖ ≤ t ^ 2 / 2 := by
      rw [norm_neg, norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht'.le, norm_ofNat]
      nlinarith [sq_nonneg t]
    have h3 : ‖exp (-(w * t))‖ = Real.exp (-(w.re * t)) := by
      rw [norm_exp, neg_re, re_mul_ofReal]
    have h4 : t ^ (s.re + 4 - 1) = t ^ (s.re - 1) * t ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht']; congr 1; push_cast; ring
    have h5 : 3 * ‖-(c * (t : ℂ) ^ 2 / 2)‖ ^ 2 ≤ t ^ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (t ^ 2)]
    rw [norm_mul, norm_mul, norm_ofReal_cpow ht', h3, h4, sub_re, one_re]
    calc _ ≤ t ^ (s.re - 1) * Real.exp (-(w.re * t)) * t ^ 4 := by
          gcongr; exact (norm_exp_sub_one_sub_id_le_of_re_nonpos h1).trans h5
      _ = _ := by ring
  · rw [hreal, one_div, Real.inv_rpow hwr.le, ← Real.rpow_neg hwr.le, mul_assoc,
      mul_comm (Real.Gamma _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.Gamma_pos_of_pos (by linarith)).le
    have h1 : (‖w‖ / 2) ^ (-(s.re + 4)) = 2 ^ (s.re + 4) * ‖w‖ ^ (-(s.re + 4)) := by
      rw [Real.div_rpow hn.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

end Complex
