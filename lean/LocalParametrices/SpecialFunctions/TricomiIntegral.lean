module

public import LocalParametrices.SpecialFunctions.BesselK
public import LocalParametrices.SpecialFunctions.GaussLaplace
public import LocalParametrices.SpecialFunctions.HolomorphicIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The integral behind Tricomi's function

`tricomiIntegral c a s x = ∫ p in (0, ∞), exp (-c p) p^(a-1) (1 + p / x)^s`, for `re c > 0`,
`re a > 0` and `x` in the sector `besselSector`, which contains `|arg x| ≤ 3π/4`. For `x = 1` it is
the integral in [DLMF 13.4.4]. The parameter `c` allows to rotate the path of integration.

* `hasDerivAt_tricomiIntegral`, `tricomiIntegral_by_parts`, `tricomiIntegral_add_one`: the relations
  which give Kummer's equation.
* `differentiableAt_tricomiIntegral_right`, `differentiable_tricomiIntegral_exponent`: the integral
  is holomorphic in `x` and in `s`.
* `exists_tricomiIntegral_asymptotics`: two terms for large `x`, uniformly in the sector.
* `tendsto_tricomiIntegral_zero`, `tendsto_cpow_mul_tricomiIntegral_zero`: the behaviour as `c → 0`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace Complex

/-! ### Powers of `1 + x` -/

theorem norm_cpow_le_of_ne_zero {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ‖z ^ s‖ ≤ ‖z‖ ^ s.re * Real.exp (π * |s.im|) := by
  rw [norm_cpow_of_ne_zero hz, div_eq_mul_inv, ← Real.exp_neg]
  gcongr
  calc -(arg z * s.im) ≤ |arg z * s.im| := neg_le_abs _
    _ = |arg z| * |s.im| := abs_mul _ _
    _ ≤ _ := by gcongr; exact abs_arg_le_pi z

/-- The constant in the estimate of `(1 + x)^s`. -/
noncomputable def powBound (s : ℂ) : ℝ := Real.exp (π * |s.im|) * 2 ^ (|s.re| + 1)

theorem powBound_nonneg (s : ℂ) : 0 ≤ powBound s := by unfold powBound; positivity

theorem one_le_powBound (s : ℂ) : 1 ≤ powBound s :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
    (Real.one_le_rpow (by norm_num) (by positivity))

theorem norm_one_add_cpow_le' (s : ℂ) {x : ℂ} (h : x ∈ besselSector) :
    ‖(1 + x) ^ s‖ ≤ powBound s * (1 + ‖x‖) ^ |s.re| := by
  have h0 := slitPlane_ne_zero (one_add_mem h).1
  have h1 := norm_one_add_cpow_le s.re h
  rw [norm_cpow_real] at h1
  calc _ ≤ _ := norm_cpow_le_of_ne_zero h0 s
    _ ≤ 2 ^ (|s.re| + 1) * (1 + ‖x‖) ^ |s.re| * Real.exp (π * |s.im|) := by gcongr
    _ = _ := by rw [powBound]; ring

private theorem hasDerivAt_segment (b : ℂ) {x : ℂ} (h : x ∈ besselSector) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t : ℝ ↦ (1 + t * x) ^ b) (b * (1 + t * x) ^ (b - 1) * x) t := by
  have h1 : (1 + (t : ℂ) * x) ∈ slitPlane := by
    rcases ht.eq_or_lt with rfl | ht
    · simp
    · exact (one_add_mem (smul_mem_besselSector h ht)).1
  have h2 : HasDerivAt (fun z : ℂ ↦ 1 + z * x) x (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const x).const_add 1
  exact (h2.cpow_const h1).comp_ofReal

private theorem norm_segment_le (b : ℂ) {x : ℂ} (h : x ∈ besselSector) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖(1 + t * x) ^ b‖ ≤ powBound b * (1 + ‖x‖) ^ |b.re| := by
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  rcases ht.1.eq_or_lt with rfl | h0
  · have h7 : 1 ≤ (1 + ‖x‖) ^ |b.re| := Real.one_le_rpow (by linarith) (abs_nonneg _)
    simpa using one_le_mul_of_one_le_of_one_le (one_le_powBound b) h7
  · refine (norm_one_add_cpow_le' b (smul_mem_besselSector h h0)).trans ?_
    have := powBound_nonneg b
    gcongr
    rw [norm_mul, norm_real, Real.norm_of_nonneg h0.le]
    nlinarith [ht.2]

/-- Second order Taylor estimate for `(1 + x)^b` with complex `b`, uniform in the sector. -/
theorem exists_one_add_cpow_taylor' (b : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ besselSector,
    ‖(1 + x) ^ b - 1 - b * x‖ ≤ C * ‖x‖ ^ 2 * (1 + ‖x‖) ^ |(b - 2).re| := by
  set D : ℝ := powBound (b - 2)
  have hD : 0 ≤ D := powBound_nonneg _
  refine ⟨‖b‖ * (‖b - 1‖ * D), by positivity, fun x hx ↦ ?_⟩
  set M := (1 + ‖x‖) ^ |(b - 2).re|
  have hM : 0 ≤ M := by positivity
  have hx0 := norm_nonneg x
  have step1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖(1 + s * x) ^ (b - 1) - 1‖ ≤ ‖b - 1‖ * D * M * ‖x‖ := by
    intro s hs
    have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖(b - 1) * (1 + t * x) ^ (b - 1 - 1) * x‖ ≤
        ‖b - 1‖ * D * M * ‖x‖ := by
      intro t ht
      rw [norm_mul, norm_mul, show b - 1 - 1 = b - 2 by ring,
        show ‖b - 1‖ * D * M * ‖x‖ = ‖b - 1‖ * (D * M) * ‖x‖ by ring]
      gcongr
      exact norm_segment_le _ hx (Ico_subset_Icc_self ht)
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht ↦ (hasDerivAt_segment (b - 1) hx ht.1).hasDerivWithinAt) hb s hs
    simp only [ofReal_zero, zero_mul, add_zero, one_cpow, sub_zero] at h
    refine h.trans ?_
    have : 0 ≤ ‖b - 1‖ * D * M * ‖x‖ := by positivity
    nlinarith [hs.2]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t : ℝ ↦ (1 + t * x) ^ b - 1 - b * (t * x))
      (b * ((1 + t * x) ^ (b - 1) - 1) * x) (Icc 0 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ b * (t * x)) (b * (1 * x)) t :=
      ((ofRealCLM.hasDerivAt (x := t)).mul_const x).const_mul _
    exact (((hasDerivAt_segment _ hx ht.1).sub_const 1).sub
      h1).hasDerivWithinAt.congr_deriv (by ring)
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖b * ((1 + t * x) ^ (b - 1) - 1) * x‖ ≤
      ‖b‖ * (‖b - 1‖ * D * M * ‖x‖) * ‖x‖ := by
    intro t ht
    rw [norm_mul, norm_mul]
    gcongr
    exact step1 t (Ico_subset_Icc_self ht)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simp only [ofReal_zero, zero_mul, add_zero, one_cpow, sub_self, mul_zero, sub_zero, ofReal_one,
    one_mul] at h
  exact h.trans (le_of_eq (by ring))

/-! ### The integral -/

/-- The integral `∫ p in (0, ∞), exp (-c p) p^(a-1) (1 + p / x)^s`. -/
noncomputable def tricomiIntegral (c a s x : ℂ) : ℂ :=
  ∫ p in Ioi (0 : ℝ), exp (-(c * p)) * (p : ℂ) ^ (a - 1) * (1 + p / x) ^ s

variable {c a s x : ℂ}

theorem ofReal_div_mem_besselSector (hx : x ∈ besselSector) {p : ℝ} (hp : 0 < p) :
    (p : ℂ) / x ∈ besselSector := by
  rw [div_eq_mul_inv]; exact smul_mem_besselSector (inv_mem_besselSector hx) hp

theorem one_mem_besselSector : (1 : ℂ) ∈ besselSector := mem_besselSector_of_re_pos (by simp)

theorem exists_one_add_rpow_le_exp (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → (1 + p) ^ B ≤ C * Real.exp (δ * p) := by
  obtain ⟨n, hn⟩ := exists_nat_ge B
  refine ⟨n.factorial / δ ^ n * Real.exp δ, by positivity, fun p hp ↦ ?_⟩
  have h1 : (1 + p) ^ B ≤ (1 + p) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hn
  have h2 := Real.pow_div_factorial_le_exp (δ * (1 + p)) (by positivity) n
  rw [mul_pow, mul_add, mul_one, Real.exp_add, div_le_iff₀ (by positivity)] at h2
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem integrableOn_rpow_mul_exp {A B δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    IntegrableOn (fun p : ℝ ↦ p ^ (A - 1) * (1 + p) ^ B * Real.exp (-(δ * p))) (Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_one_add_rpow_le_exp B (half_pos hδ)
  have h1 : IntegrableOn (fun p : ℝ ↦ p ^ (A - 1) * Real.exp (-(δ / 2) * p)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := A - 1) (b := δ / 2)
      (by linarith) one_pos (half_pos hδ)
  refine (h1.const_mul C).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ContinuousAt.continuousWithinAt ?_)
      measurableSet_Ioi
    have hp' : 0 < p := hp
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl hp'.ne')).mul
      ((by fun_prop : ContinuousAt (fun p : ℝ ↦ 1 + p) p).rpow_const
        (Or.inl (by positivity)))).mul (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have hp' : 0 < p := hp
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 : Real.exp (δ / 2 * p) * Real.exp (-(δ * p)) = Real.exp (-(δ / 2) * p) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ p ^ (A - 1) * (C * Real.exp (δ / 2 * p)) * Real.exp (-(δ * p)) := by
          gcongr; exact hC p hp'.le
      _ = _ := by rw [← h2]; ring

theorem norm_tricomi_integrand_le (hx : x ∈ besselSector) {δ r B : ℝ} (hc : δ ≤ c.re)
    (hr : 0 < r) (hrx : r ≤ ‖x‖) (hB : |s.re| ≤ B) {p : ℝ} (hp : 0 < p) :
    ‖exp (-(c * p)) * (p : ℂ) ^ (a - 1) * (1 + p / x) ^ s‖ ≤ powBound s * (1 + r⁻¹) ^ B *
      (p ^ (a.re - 1) * (1 + p) ^ B * Real.exp (-(δ * p))) := by
  have h1 := norm_one_add_cpow_le' s (ofReal_div_mem_besselSector hx hp)
  have h2 : 1 + ‖(p : ℂ) / x‖ ≤ (1 + r⁻¹) * (1 + p) := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hp.le]
    have h3 : p / ‖x‖ ≤ p * r⁻¹ := by rw [div_eq_mul_inv]; gcongr
    have h4 : 0 < r⁻¹ := by positivity
    nlinarith
  have h3 : (1 + ‖(p : ℂ) / x‖) ^ |s.re| ≤ ((1 + r⁻¹) * (1 + p)) ^ B :=
    (Real.rpow_le_rpow (by positivity) h2 (abs_nonneg _)).trans
      (Real.rpow_le_rpow_of_exponent_le (by have : 0 < r⁻¹ := by positivity
                                            nlinarith) hB)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h3
  have h4 : ‖exp (-(c * p))‖ ≤ Real.exp (-(δ * p)) := by
    rw [norm_exp, neg_re, re_mul_ofReal]; gcongr
  have h5 := powBound_nonneg s
  rw [norm_mul, norm_mul, norm_ofReal_cpow hp, sub_re, one_re]
  calc _ ≤ Real.exp (-(δ * p)) * p ^ (a.re - 1) * (powBound s * ((1 + r⁻¹) ^ B * (1 + p) ^ B)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

theorem continuousOn_tricomi_integrand (c a s : ℂ) (hx : x ∈ besselSector) :
    ContinuousOn (fun p : ℝ ↦ exp (-(c * p)) * (p : ℂ) ^ (a - 1) * (1 + p / x) ^ s) (Ioi 0) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (ContinuousAt.mul (by fun_prop) ?_) ?_)
  · exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hp))
  · exact ContinuousAt.cpow (by fun_prop) (by fun_prop)
      (one_add_mem (ofReal_div_mem_besselSector hx hp)).1

theorem integrableOn_tricomi (hc : 0 < c.re) (ha : 0 < a.re) (s : ℂ) (hx : x ∈ besselSector) :
    IntegrableOn (fun p : ℝ ↦ exp (-(c * p)) * (p : ℂ) ^ (a - 1) * (1 + p / x) ^ s) (Ioi 0) := by
  refine ((integrableOn_rpow_mul_exp (B := |s.re|) ha hc).const_mul
    (powBound s * (1 + ‖x‖⁻¹) ^ |s.re|)).mono'
    ((continuousOn_tricomi_integrand c a s hx).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  exact norm_tricomi_integrand_le hx le_rfl (norm_pos_iff.2 (ne_zero_of_mem_besselSector hx))
    le_rfl le_rfl hp

/-- The derivative in `c` raises `a` by one. -/
theorem hasDerivAt_tricomiIntegral (hc : 0 < c.re) (ha : 0 < a.re) (s : ℂ) (hx : x ∈ besselSector) :
    HasDerivAt (fun c ↦ tricomiIntegral c a s x) (-tricomiIntegral c (a + 1) s x) c := by
  have ha1 : 0 < (a + 1).re := by simp; linarith
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (c : ℂ) (p : ℝ) ↦ exp (-(c * p)) * (p : ℂ) ^ (a - 1) * (1 + p / x) ^ s)
    (F' := fun c p ↦ -(exp (-(c * p)) * (p : ℂ) ^ (a + 1 - 1) * (1 + p / x) ^ s))
    (bound := fun p ↦ powBound s * (1 + ‖x‖⁻¹) ^ |s.re| *
      (p ^ ((a + 1).re - 1) * (1 + p) ^ |s.re| * Real.exp (-(c.re / 2 * p))))
    (Metric.ball_mem_nhds c (half_pos hc)) (.of_forall fun z ↦
      (continuousOn_tricomi_integrand z a s hx).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_tricomi hc ha s hx)
    ((continuousOn_tricomi_integrand c (a + 1) s hx).aestronglyMeasurable measurableSet_Ioi).neg
    ?_ ((integrableOn_rpow_mul_exp ha1 (half_pos hc)).const_mul _) ?_).2
  · exact key.congr_deriv (integral_neg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp z hz
    rw [norm_neg]
    refine norm_tricomi_integrand_le hx ?_ (norm_pos_iff.2 (ne_zero_of_mem_besselSector hx))
      le_rfl le_rfl hp
    have h1 := (abs_re_le_norm (z - c)).trans (mem_ball_iff_norm.1 hz).le
    rw [sub_re, abs_le] at h1
    linarith [h1.1]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp z _
    have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hp)
    have h1 : HasDerivAt (fun z : ℂ ↦ -(z * p)) (-(p : ℂ)) z := by
      simpa using ((hasDerivAt_id z).mul_const (p : ℂ)).fun_neg
    refine ((h1.cexp.mul_const ((p : ℂ) ^ (a - 1))).mul_const _).congr_deriv ?_
    rw [show a + 1 - 1 = a - 1 + 1 by ring, cpow_add _ _ hp0, cpow_one]; ring

/-- `1 + p / x` times the integrand. -/
theorem tricomiIntegral_add_one (hc : 0 < c.re) (ha : 0 < a.re) (s : ℂ) (hx : x ∈ besselSector) :
    tricomiIntegral c a (s + 1) x =
      tricomiIntegral c a s x + x⁻¹ * tricomiIntegral c (a + 1) s x := by
  have ha1 : 0 < (a + 1).re := by simp; linarith
  simp only [tricomiIntegral]
  rw [← integral_const_mul, ← integral_add (integrableOn_tricomi hc ha s hx)
    ((integrableOn_tricomi hc ha1 s hx).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ ?_
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hp)
  have h1 := slitPlane_ne_zero (one_add_mem (ofReal_div_mem_besselSector hx hp)).1
  rw [show a + 1 - 1 = a - 1 + 1 by ring, cpow_add _ _ hp0, cpow_add _ _ h1, cpow_one, cpow_one]
  ring

/-- Integration by parts. -/
theorem tricomiIntegral_by_parts (hc : 0 < c.re) (ha : 0 < a.re) (s : ℂ) (hx : x ∈ besselSector) :
    c * tricomiIntegral c (a + 1) (s + 1) x = a * tricomiIntegral c a (s + 1) x +
      (s + 1) * x⁻¹ * tricomiIntegral c (a + 1) s x := by
  have ha1 : 0 < (a + 1).re := by simp; linarith
  have i1 := (integrableOn_tricomi hc ha1 (s + 1) hx).const_mul c
  have i2 := (integrableOn_tricomi hc ha (s + 1) hx).const_mul a
  have i3 := (integrableOn_tricomi hc ha1 s hx).const_mul ((s + 1) * x⁻¹)
  have i23 := IntegrableOn.fun_add i2 i3
  have hint := IntegrableOn.fun_sub i23 i1
  have hd : ∀ p ∈ Ioi (0 : ℝ), HasDerivAt
      (fun p : ℝ ↦ exp (-(c * p)) * (p : ℂ) ^ (a + 1 - 1) * (1 + p / x) ^ (s + 1))
      (a * (exp (-(c * p)) * (p : ℂ) ^ (a - 1) * (1 + p / x) ^ (s + 1)) +
        (s + 1) * x⁻¹ * (exp (-(c * p)) * (p : ℂ) ^ (a + 1 - 1) * (1 + p / x) ^ s) -
        c * (exp (-(c * p)) * (p : ℂ) ^ (a + 1 - 1) * (1 + p / x) ^ (s + 1))) p := by
    intro p hp
    have h1 : HasDerivAt (fun z : ℂ ↦ -(c * z)) (-c) (p : ℂ) := by
      simpa using ((hasDerivAt_id (p : ℂ)).const_mul c).fun_neg
    have h2 : HasDerivAt (fun z : ℂ ↦ 1 + z / x) x⁻¹ (p : ℂ) := by
      simpa using ((hasDerivAt_id (p : ℂ)).div_const x).const_add 1
    have h3 := ((h1.cexp.mul (hasStrictDerivAt_cpow_const (c := a)
      (ofReal_mem_slitPlane.2 hp)).hasDerivAt).mul (h2.cpow_const (c := s + 1)
        (one_add_mem (ofReal_div_mem_besselSector hx hp)).1)).comp_ofReal
    rw [add_sub_cancel_right]
    refine h3.congr_deriv ?_
    simp only [Pi.mul_apply, add_sub_cancel_right]
    ring
  have hcont : ContinuousWithinAt
      (fun p : ℝ ↦ exp (-(c * p)) * (p : ℂ) ^ (a + 1 - 1) * (1 + p / x) ^ (s + 1)) (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (ContinuousAt.mul (by fun_prop) ?_) ?_)
    · exact continuousAt_ofReal_cpow_const _ _ (Or.inl (by simpa using ha))
    · exact ContinuousAt.cpow (by fun_prop) (by fun_prop) (by simp)
  have h3 := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hint
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hint
      (integrableOn_tricomi hc ha1 (s + 1) hx))
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  rw [integral_sub i23 i1, integral_add i2 i3, integral_const_mul, integral_const_mul,
    integral_const_mul] at h3
  simp only [ofReal_zero, add_sub_cancel_right, zero_cpow ha0, mul_zero, zero_mul, sub_zero] at h3
  simp only [tricomiIntegral, add_sub_cancel_right]
  linear_combination -h3

/-- For real `x` the parameter `x` can be removed by scaling. -/
theorem tricomiIntegral_ofReal (c a s : ℂ) {r : ℝ} (hr : 0 < r) :
    tricomiIntegral c a s r = (r : ℂ) ^ a * tricomiIntegral (c * r) a s 1 := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have h := integral_comp_mul_left_Ioi'
    (fun p : ℝ ↦ exp (-(c * p)) * (p : ℂ) ^ (a - 1) * (1 + p / r) ^ s) 0 hr
  rw [mul_zero] at h
  rw [tricomiIntegral, ← h, tricomiIntegral, real_smul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ ?_
  have hp' : 0 < p := hp
  have e1 : ((r * p : ℝ) : ℂ) ^ (a - 1) = (r : ℂ) ^ (a - 1) * (p : ℂ) ^ (a - 1) := by
    push_cast; exact ofReal_mul_cpow hr.le _ _
  have e2 : (r : ℂ) ^ a = (r : ℂ) ^ (a - 1) * r := by
    rw [cpow_sub _ _ hr0, cpow_one, div_mul_cancel₀ _ hr0]
  have e3 : ((r * p : ℝ) : ℂ) / r = p := by push_cast; field_simp
  simp only [e1, e2, e3, div_one]
  push_cast
  rw [← mul_assoc c]
  ring

/-! ### Holomorphic dependence -/

theorem differentiableAt_tricomiIntegral_right (hc : 0 < c.re) (ha : 0 < a.re) (s : ℂ)
    (hx : x ∈ besselSector) : DifferentiableAt ℂ (tricomiIntegral c a s) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_besselSector hx)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_besselSector.mem_nhds hx)
    ((isOpen_lt continuous_const continuous_norm).mem_nhds (show ‖x‖ / 2 < ‖x‖ by linarith)))
  rw [show ε = 2 * (ε / 2) by ring] at hball
  refine differentiableAt_integral_of_bound (half_pos hε)
    (bound := fun p ↦ powBound s * (1 + (‖x‖ / 2)⁻¹) ^ |s.re| *
      (p ^ (a.re - 1) * (1 + p) ^ |s.re| * Real.exp (-(c.re * p))))
    (fun z hz ↦ (continuousOn_tricomi_integrand c a s (hball hz).1).aestronglyMeasurable
      measurableSet_Ioi) ?_ ?_ ((integrableOn_rpow_mul_exp ha hc).const_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp z hz
    have h0 := ne_zero_of_mem_besselSector (hball hz).1
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.const_mul ?_ _)
    exact DifferentiableAt.cpow_const (by fun_prop (disch := exact h0))
      (one_add_mem (ofReal_div_mem_besselSector (hball hz).1 hp)).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp z hz
    exact norm_tricomi_integrand_le (hball hz).1 le_rfl (by positivity) (hball hz).2.le le_rfl hp

theorem differentiable_tricomiIntegral_exponent (hc : 0 < c.re) (ha : 0 < a.re)
    (hx : x ∈ besselSector) : Differentiable ℂ fun s ↦ tricomiIntegral c a s x := by
  intro s
  have hre : ∀ z ∈ Metric.ball s (2 * 1), |z.re| ≤ |s.re| + 2 ∧ |z.im| ≤ |s.im| + 2 := by
    intro z hz
    have h1 : ‖z - s‖ < 2 := by simpa using mem_ball_iff_norm.1 hz
    have h2 := (abs_re_le_norm (z - s)).trans h1.le
    have h3 := (abs_im_le_norm (z - s)).trans h1.le
    rw [sub_re] at h2; rw [sub_im] at h3
    constructor
    · linarith [abs_sub_abs_le_abs_sub z.re s.re]
    · linarith [abs_sub_abs_le_abs_sub z.im s.im]
  set K : ℝ := Real.exp (π * (|s.im| + 2)) * 2 ^ (|s.re| + 2 + 1)
  refine differentiableAt_integral_of_bound one_pos
    (bound := fun p ↦ K * (1 + ‖x‖⁻¹) ^ (|s.re| + 2) *
      (p ^ (a.re - 1) * (1 + p) ^ (|s.re| + 2) * Real.exp (-(c.re * p))))
    (fun z hz ↦ (continuousOn_tricomi_integrand c a z hx).aestronglyMeasurable
      measurableSet_Ioi) ?_ ?_ ((integrableOn_rpow_mul_exp ha hc).const_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp z hz
    have h1 := slitPlane_ne_zero
      (one_add_mem (ofReal_div_mem_besselSector hx hp)).1
    exact ((hasStrictDerivAt_const_cpow (Or.inl h1)).hasDerivAt.differentiableAt.const_mul
      _).differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp z hz
    have hp' : 0 < p := hp
    refine (norm_tricomi_integrand_le hx le_rfl (norm_pos_iff.2 (ne_zero_of_mem_besselSector hx))
      le_rfl
      (hre z hz).1 hp).trans ?_
    have : powBound z ≤ K := by
      unfold powBound
      obtain ⟨h2, h3⟩ := hre z hz
      simp only [K]
      gcongr
      norm_num
    gcongr

/-! ### Large `x` -/

/-- Two terms of the expansion for large `x`, uniformly in the sector. -/
theorem exists_tricomiIntegral_asymptotics (hc : 0 < c.re) (ha : 0 < a.re) (s : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ besselSector, 1 ≤ ‖x‖ → ‖tricomiIntegral c a s x -
      (c ^ (-a) * Gamma a + s * x⁻¹ * (c ^ (-(a + 1)) * Gamma (a + 1)))‖ ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_one_add_cpow_taylor' s
  have ha1 : 0 < (a + 1).re := by simp; linarith
  set N := |(s - 2).re|
  have hi := integrableOn_rpow_mul_exp (A := a.re + 2) (B := N) (by linarith) hc
  set A := ∫ p in Ioi (0 : ℝ), p ^ (a.re + 2 - 1) * (1 + p) ^ N * Real.exp (-(c.re * p))
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun p hp ↦ by
    have : 0 < p := hp
    positivity
  refine ⟨C * A, by positivity, fun x hx hx1 ↦ ?_⟩
  have hx0 := ne_zero_of_mem_besselSector hx
  have hG : ∀ a : ℂ, 0 < a.re →
      IntegrableOn (fun p : ℝ ↦ exp (-(c * p)) * (p : ℂ) ^ (a - 1)) (Ioi 0) ∧
      ∫ p in Ioi (0 : ℝ), exp (-(c * p)) * (p : ℂ) ^ (a - 1) = c ^ (-a) * Gamma a := by
    intro a ha
    constructor
    · simpa using integrableOn_tricomi hc ha 0 hx
    · rw [← gaussLaplace_zero_left hc ha, gaussLaplace]
      refine setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ ?_
      simp [mul_comm]
  obtain ⟨g1, g2⟩ := hG a ha
  obtain ⟨g3, g4⟩ := hG (a + 1) ha1
  have i0 := integrableOn_tricomi hc ha s hx
  have i2 := g3.const_mul (s * x⁻¹)
  have e : tricomiIntegral c a s x -
      (c ^ (-a) * Gamma a + s * x⁻¹ * (c ^ (-(a + 1)) * Gamma (a + 1))) =
      ∫ p in Ioi (0 : ℝ), exp (-(c * p)) * (p : ℂ) ^ (a - 1) *
        ((1 + p / x) ^ s - 1 - s * (p / x)) := by
    rw [← g2, ← g4, ← integral_const_mul, ← integral_add g1 i2, tricomiIntegral,
      ← integral_sub i0 (g1.fun_add i2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ ?_
    have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hp)
    rw [show a + 1 - 1 = a - 1 + 1 by ring, cpow_add _ _ hp0, cpow_one]
    ring
  rw [e, div_eq_mul_inv, mul_right_comm, ← integral_const_mul (C * (‖x‖ ^ 2)⁻¹)]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  have hp : 0 < p := hp
  have h1 := hC _ (ofReal_div_mem_besselSector hx hp)
  have hnx : ‖(p : ℂ) / x‖ = p / ‖x‖ := by rw [norm_div, norm_real, Real.norm_of_nonneg hp.le]
  have hle : p / ‖x‖ ≤ p := div_le_self hp.le hx1
  rw [hnx] at h1
  have h4 : ‖exp (-(c * p))‖ = Real.exp (-(c.re * p)) := by rw [norm_exp, neg_re, re_mul_ofReal]
  have h7 : p ^ (a.re + 2 - 1) = p ^ (a.re - 1) * p ^ 2 := by
    rw [show a.re + 2 - 1 = a.re - 1 + 2 by ring, Real.rpow_add hp]; norm_cast
  rw [norm_mul, norm_mul, norm_ofReal_cpow hp, h4, sub_re, one_re]
  calc _ ≤ Real.exp (-(c.re * p)) * p ^ (a.re - 1) * (C * (p / ‖x‖) ^ 2 * (1 + p) ^ N) := by
        gcongr
        refine h1.trans ?_
        gcongr
    _ = _ := by rw [h7, div_pow, div_eq_mul_inv]; ring

/-! ### Small `c` -/

private theorem beta_change (ha : 0 < a.re) (hs : (a + s).re < 0) :
    IntegrableOn (fun p : ℝ ↦ (p : ℂ) ^ (a - 1) * (1 + p) ^ s) (Ioi 0) ∧
    ∫ p in Ioi (0 : ℝ), (p : ℂ) ^ (a - 1) * (1 + p) ^ s =
      Gamma a * Gamma (-(a + s)) / Gamma (-s) := by
  have hv : 0 < (-(a + s)).re := by rw [neg_re]; linarith
  set f : ℝ → ℝ := fun u ↦ u / (1 - u)
  set f' : ℝ → ℝ := fun u ↦ ((1 - u) ^ 2)⁻¹
  have himg : f '' Ioo 0 1 = Ioi 0 := by
    ext p
    constructor
    · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
      exact div_pos h0 (by linarith)
    · intro hp
      have hp : 0 < p := hp
      refine ⟨p / (1 + p), ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩, ?_⟩
      simp only [f]
      have : 1 + p ≠ 0 := by positivity
      have h2 : 1 - p / (1 + p) = 1 / (1 + p) := by field_simp; ring
      rw [h2]; field_simp
  have hf' : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' u) (Ioo 0 1) u := by
    intro u hu
    have h0 : 1 - u ≠ 0 := by linarith [hu.2]
    refine (((hasDerivAt_id u).div ((hasDerivAt_id u).const_sub 1) h0).congr_deriv
      ?_).hasDerivWithinAt
    simp only [id, f']; field_simp; ring
  have hmono : MonotoneOn f (Ioo 0 1) := by
    intro u hu v hv huv
    simp only [f]
    rw [div_le_div_iff₀ (by linarith [hu.2]) (by linarith [hv.2])]
    nlinarith
  have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1, f' u • ((f u : ℂ) ^ (a - 1) * (1 + f u) ^ s) =
      (u : ℂ) ^ (a - 1) * (1 - u) ^ (-(a + s) - 1) := by
    intro u hu
    have h1 : 0 < 1 - u := by linarith [hu.2]
    have h1c : ((1 - u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
    have e1 : (f u : ℂ) ^ (a - 1) = (u : ℂ) ^ (a - 1) * ((1 - u : ℝ) : ℂ) ^ (-(a - 1)) := by
      have : (f u : ℂ) = (u : ℂ) * (((1 - u)⁻¹ : ℝ) : ℂ) := by
        rw [← ofReal_mul]; rfl
      rw [this, ofReal_mul_cpow hu.1.le, ofReal_inv, inv_cpow, cpow_neg]
      rw [arg_ofReal_of_nonneg h1.le]; exact Real.pi_pos.ne
    have e2 : (1 + (f u : ℂ)) ^ s = ((1 - u : ℝ) : ℂ) ^ (-s) := by
      have : 1 + (f u : ℂ) = ((1 - u : ℝ) : ℂ)⁻¹ := by
        have h : 1 + f u = (1 - u)⁻¹ := by simp only [f]; field_simp; ring
        rw [← ofReal_inv, ← h]; push_cast; rfl
      rw [this, inv_cpow, cpow_neg]
      rw [arg_ofReal_of_nonneg h1.le]; exact Real.pi_pos.ne
    have e3 : (f' u : ℂ) = ((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) := by
      rw [cpow_neg, cpow_ofNat]; simp only [f']; push_cast; rfl
    rw [e1, e2, real_smul, e3, show (1 - (u : ℂ)) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
      show -(a + s) - 1 = -2 + (-(a - 1) + -s) by ring, cpow_add _ _ h1c, cpow_add _ _ h1c]
    ring
  have hB := betaIntegral_convergent ha hv
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hB
  constructor
  · rw [← himg, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      hf' hmono]
    exact hB.congr_fun (fun u hu ↦ (hcongr u hu).symm) measurableSet_Ioo
  · rw [← himg, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hf' hmono,
      setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have h := Gamma_mul_Gamma_eq_betaIntegral ha hv
    rw [show a + -(a + s) = -s by ring] at h
    have hG : Gamma (-s) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simp only [neg_re, add_re] at hv ⊢; linarith)
    rw [eq_div_iff hG, h, mul_comm]; rfl

/-- The limit `c → 0` when the integral converges for `c = 0`. -/
theorem tendsto_tricomiIntegral_zero (ha : 0 < a.re) (hs : (a + s).re < 0) :
    Tendsto (fun r : ℝ ↦ tricomiIntegral r a s 1) (𝓝[>] 0)
      (𝓝 (Gamma a * Gamma (-(a + s)) / Gamma (-s))) := by
  obtain ⟨h1, h2⟩ := beta_change ha hs
  rw [← h2]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun r ↦
    (continuousOn_tricomi_integrand r a s one_mem_besselSector).aestronglyMeasurable
      measurableSet_Ioi) ?_ h1.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have hr : 0 < r := hr
    have hp : 0 < p := hp
    rw [mul_assoc, norm_mul, div_one]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_exp, ← ofReal_mul, ← ofReal_neg, ofReal_re, Real.exp_le_one_iff]
    have := mul_pos hr hp
    linarith
  · filter_upwards with p
    have h3 : Continuous fun r : ℝ ↦
        exp (-((r : ℂ) * p)) * (p : ℂ) ^ (a - 1) * (1 + (p : ℂ) / 1) ^ s := by fun_prop
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h4

/-- The limit `c → 0` when the integral diverges for `c = 0`. -/
theorem tendsto_cpow_mul_tricomiIntegral_zero (hs : s.re < 0) (has : 0 < (a + s).re) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (a + s) * tricomiIntegral r a s 1) (𝓝[>] 0)
      (𝓝 (Gamma (a + s))) := by
  have h1 := GammaIntegral_convergent has
  rw [Gamma_eq_integral has, GammaIntegral]
  have key : ∀ r : ℝ, 0 < r → (r : ℂ) ^ (a + s) * tricomiIntegral r a s 1 =
      ∫ p in Ioi (0 : ℝ), exp (-p) * (p : ℂ) ^ (a - 1) * ((r + p : ℝ) : ℂ) ^ s := by
    intro r hr
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have h2 := tricomiIntegral_ofReal 1 a s hr
    rw [one_mul] at h2
    rw [cpow_add _ _ hr0, mul_right_comm, ← h2, mul_comm, tricomiIntegral, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ ?_
    have hp : 0 < p := hp
    have e1 : ((r + p : ℝ) : ℂ) ^ s = (r : ℂ) ^ s * (1 + (p : ℂ) / r) ^ s := by
      have : 1 + (p : ℂ) / r = ((1 + p / r : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← ofReal_mul_cpow hr.le, ← ofReal_mul]
      congr 2; field_simp
    simp only [e1, one_mul]; ring
  refine Tendsto.congr' (f₁ := fun r : ℝ ↦
    ∫ p in Ioi (0 : ℝ), exp (-p) * (p : ℂ) ^ (a - 1) * ((r + p : ℝ) : ℂ) ^ s) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr using (key r hr).symm
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ h1.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ContinuousAt.continuousWithinAt
      (ContinuousAt.mul (ContinuousAt.mul (by fun_prop) ?_) ?_)) measurableSet_Ioi
    · exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hp))
    · have hp : 0 < p := hp
      exact ContinuousAt.cpow (by fun_prop) (by fun_prop) (ofReal_mem_slitPlane.2 (by positivity))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have hr : 0 < r := hr
    have hp : 0 < p := hp
    rw [norm_mul, norm_mul, norm_mul, norm_ofReal_cpow hp, norm_ofReal_cpow hp,
      norm_ofReal_cpow (by positivity), mul_assoc]
    have h3 : (r + p) ^ s.re ≤ p ^ s.re :=
      Real.rpow_le_rpow_of_nonpos hp (by linarith) hs.le
    have h4 : p ^ (a + s - 1).re = p ^ (a - 1).re * p ^ s.re := by
      rw [← Real.rpow_add hp]; congr 1; simp; ring
    have h5 : ‖exp (-(p : ℂ))‖ = ‖((Real.exp (-p) : ℝ) : ℂ)‖ := by push_cast; rfl
    rw [h4, h5]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have hp : 0 < p := hp
    have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
    have h3 : ContinuousAt (fun r : ℝ ↦ exp (-(p : ℂ)) * (p : ℂ) ^ (a - 1) * ((r + p : ℝ) : ℂ) ^ s)
        0 := by
      refine ContinuousAt.mul (by fun_prop) (ContinuousAt.cpow (by fun_prop) (by fun_prop) ?_)
      rw [zero_add]; exact ofReal_mem_slitPlane.2 hp
    have h4 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert! h4 using 2
    rw [zero_add, mul_assoc, ← cpow_add _ _ hp0, show a - 1 + s = a + s - 1 by ring]
    push_cast; rfl

end Complex
