module

public import LocalParametrices.SpecialFunctions.HardEdgePearceyIntegral

/-!
# The hard-edge Pearcey integral for positive arguments

* `hepP_ofReal`, `hepP_log`: for `ζ > 0` the function `hepP` is the integral over the real axis in
  the variable `v = log s`, and over the positive axis in the variable `s`.
* `tendsto_hepP`: the leading term as `ζ → +∞`, by Laplace's method.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace RiemannHilbert

theorem setIntegral_Ioi_add (f : ℝ → ℂ) (c : ℝ) :
    ∫ x in Ioi (0 : ℝ), f (x + c) = ∫ x in Ioi c, f x := by
  have h := (measurePreserving_add_right volume c).setIntegral_preimage_emb
    (measurableEmbedding_addRight c) f (Ioi c)
  rw [← h]; congr 2; ext x; simp

theorem setIntegral_Ioi_sub (f : ℝ → ℂ) (c : ℝ) :
    ∫ x in Ioi (0 : ℝ), f (c - x) = ∫ x in Iic c, f x := by
  have h := (Measure.measurePreserving_sub_left volume c).setIntegral_preimage_emb
    (MeasurableEquiv.subLeft c).measurableEmbedding f (Iio c)
  rw [integral_Iic_eq_integral_Iio, ← h]; congr 2; ext x; simp

theorem integrableOn_Iic_of_sub {f : ℝ → ℂ} {c : ℝ}
    (h : IntegrableOn (fun x ↦ f (c - x)) (Ioi 0)) : IntegrableOn f (Iic c) := by
  have h1 := (Measure.measurePreserving_sub_left volume c).integrableOn_comp_preimage
    (MeasurableEquiv.subLeft c).measurableEmbedding (f := f) (s := Iio c)
  rw [integrableOn_Iic_iff_integrableOn_Iio, ← h1]
  have h2 : (fun x ↦ c - x) ⁻¹' Iio c = Ioi 0 := by ext x; simp
  rw [h2]; exact h

/-- On the positive axis the three pieces form the real axis. -/
theorem hepP_ofReal (β σ ℓ : ℝ) :
    Integrable (fun x : ℝ ↦ hepF β σ (exp ℓ) x) ∧
      hepP β σ ℓ = ∫ x : ℝ, hepF β σ (exp ℓ) x := by
  set f : ℝ → ℂ := fun x ↦ hepF β σ (exp ℓ) x
  have h1 := integrableOn_hepL β σ ℓ
  have h2 := integrableOn_hepR β σ (exp ℓ) (a := 0) rfl (by simp)
  have i1 : IntegrableOn f (Iic ℓ) := integrableOn_Iic_of_sub (by simpa [f] using h1)
  have i2 : IntegrableOn f (Ioi 0) := by simpa [f] using h2
  have hc : Continuous f := (continuous_hepF β σ _).comp continuous_ofReal
  have i3 : IntegrableOn f (Iic 0) := by
    rcases le_total 0 ℓ with h | h
    · exact i1.mono_set (Iic_subset_Iic.2 h)
    · rw [← Iic_union_Icc_eq_Iic h]
      exact i1.union hc.integrableOn_Icc
  have i4 : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact i3.union i2
  refine ⟨i4, ?_⟩
  obtain ⟨g, hg⟩ := exists_primitive (differentiable_hepF β σ (exp ℓ))
  have e1 : hepL β σ ℓ = ∫ x in Iic ℓ, f x := by
    rw [← setIntegral_Ioi_sub, hepL]; simp [f]
  have e2 : hepR β σ (exp ℓ) 0 = ∫ x in Ioi (0 : ℝ), f x := by rw [hepR]; simp [f]
  have e3 : hepM β σ (exp ℓ) ℓ 0 = ∫ x in ℓ..0, f x := by
    rw [hepM_eq_sub hg, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ g x)
      (fun x _ ↦ (hg x).comp_ofReal) (hc.intervalIntegrable _ _), ofReal_zero]
  rw [hepP, e1, e2, e3, ← intervalIntegral.integral_Iic_sub_Iic i1 i3,
    ← intervalIntegral.integral_Iic_add_Ioi i3 i2]
  ring

/-- The integral over the positive axis in the variable `s`. -/
theorem hepP_log (β σ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) : hepP β σ (log ζ) =
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (β - 1 : ℂ) * exp (-s ^ 2 / 2 + σ * s - ζ / s) := by
  rw [← ofReal_log hζ.le, (hepP_ofReal β σ _).2, ← integral_comp_exp]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only
  have h0 : exp (x : ℂ) ≠ 0 := exp_ne_zero _
  have h1 : exp (x : ℂ) ^ (β : ℂ) = exp (β * x) := by
    rw [cpow_def_of_ne_zero h0, ← ofReal_exp, ← ofReal_log (Real.exp_pos x).le, Real.log_exp,
      mul_comm]
  rw [← ofReal_exp, Real.exp_log hζ, real_smul, ofReal_exp, cpow_sub _ _ h0, cpow_one, h1, hepF]
  have h2 : exp (β * x - exp (2 * x) / 2 + σ * exp x - ζ * exp (-(x : ℂ))) =
      exp (β * x) * exp (-exp x ^ 2 / 2 + σ * exp x - ζ / exp x) := by
    rw [← exp_add, ← exp_natCast_mul, exp_neg (x : ℂ)]; congr 1; push_cast; ring
  rw [h2]
  field_simp

/-! ### Laplace's method -/

/-- The phase, normalized to vanish at the critical point. -/
noncomputable def hepPhase (v : ℝ) : ℝ := Real.exp (2 * v) / 2 + Real.exp (-v) - 3 / 2

theorem hepPhase_eq (v : ℝ) : hepPhase v =
    (Real.exp v - 1) ^ 2 / 2 + (Real.exp v - 1) ^ 2 / Real.exp v := by
  have h := Real.exp_pos v
  rw [hepPhase, Real.exp_neg, two_mul, Real.exp_add]
  field_simp; ring

theorem sq_le_two_mul_hepPhase (v : ℝ) : (Real.exp v - 1) ^ 2 ≤ 2 * hepPhase v := by
  have h : 0 ≤ (Real.exp v - 1) ^ 2 / Real.exp v := by positivity
  rw [hepPhase_eq]; linarith

theorem sq_le_two_mul_hepPhase' (v : ℝ) : v ^ 2 ≤ 2 * hepPhase v := by
  rw [hepPhase]
  rcases le_total 0 v with h | h
  · have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 2 * v)
    have h2 := Real.add_one_le_exp (-v)
    nlinarith
  · have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ -v)
    have h2 := Real.add_one_le_exp (2 * v)
    nlinarith

theorem abs_hepPhase_sub_le {v : ℝ} (hv : |v| ≤ 1 / 2) :
    |hepPhase v - 3 / 2 * v ^ 2| ≤ 2 * |v| ^ 3 := by
  have h1 := Real.exp_bound (x := 2 * v) (by rw [abs_mul, abs_two]; linarith) (n := 3) (by simp)
  have h2 := Real.exp_bound (x := -v) (by rw [abs_neg]; linarith) (n := 3) (by simp)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_mul, abs_two,
    abs_neg] at h1 h2
  norm_num at h1 h2
  have h3 : 0 ≤ |v| ^ 3 := by positivity
  rw [abs_le] at h1 h2 ⊢
  rw [hepPhase]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- The integrand after the substitution `s = t exp (y / t)`. -/
noncomputable def hepG (β σ t y : ℝ) : ℝ :=
  Real.exp (β * (y / t) - t ^ 2 * hepPhase (y / t) + σ * (t * (Real.exp (y / t) - 1)))

theorem hepG_le (β σ : ℝ) {t : ℝ} (ht : 1 ≤ t) (y : ℝ) :
    hepG β σ t y ≤ Real.exp (2 * β ^ 2 + σ ^ 2) * Real.exp (-(1 / 8) * y ^ 2) := by
  have h0 : 0 < t := by linarith
  rw [hepG, ← Real.exp_add, Real.exp_le_exp]
  set v := y / t
  have hy : y = t * v := by simp only [v]; field_simp
  have h1 := mul_le_mul_of_nonneg_left (sq_le_two_mul_hepPhase v) (sq_nonneg t)
  have h2 := mul_le_mul_of_nonneg_left (sq_le_two_mul_hepPhase' v) (sq_nonneg t)
  have h3 : σ * (t * (Real.exp v - 1)) ≤ σ ^ 2 + t ^ 2 * (Real.exp v - 1) ^ 2 / 4 := by
    nlinarith [sq_nonneg (σ - t * (Real.exp v - 1) / 2)]
  have h4 : β * v ≤ 2 * β ^ 2 + t ^ 2 * v ^ 2 / 8 := by
    have : v ^ 2 ≤ t ^ 2 * v ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ht)
    nlinarith [sq_nonneg (4 * β - v)]
  rw [hy, mul_pow]
  linarith

theorem tendsto_hepG (β σ y : ℝ) : Tendsto (fun t ↦ hepG β σ t y) atTop
    (𝓝 (Real.exp (-(3 / 2) * y ^ 2 + σ * y))) := by
  have h0 : Tendsto (fun t : ℝ ↦ y / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hsm : ∀ᶠ t : ℝ in atTop, |y / t| ≤ 1 / 2 := by
    have := h0.abs; rw [abs_zero] at this
    exact this.eventually_le_const (by norm_num)
  have h1 : Tendsto (fun t : ℝ ↦ t ^ 2 * hepPhase (y / t)) atTop (𝓝 (3 / 2 * y ^ 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (g := fun t ↦ 2 * |y| ^ 3 / t) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [hsm, eventually_gt_atTop 0] with t ht ht0
    have h2 := mul_le_mul_of_nonneg_left (abs_hepPhase_sub_le ht) (sq_nonneg t)
    rw [Real.norm_eq_abs, show t ^ 2 * hepPhase (y / t) - 3 / 2 * y ^ 2 =
      t ^ 2 * (hepPhase (y / t) - 3 / 2 * (y / t) ^ 2) by field_simp, abs_mul,
      abs_of_nonneg (sq_nonneg t)]
    refine h2.trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos ht0]; field_simp
  have h3 : Tendsto (fun t : ℝ ↦ t * (Real.exp (y / t) - 1)) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (g := fun t ↦ y ^ 2 / t) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [hsm, eventually_gt_atTop 0] with t ht ht0
    have h2 := mul_le_mul_of_nonneg_left
      (Real.abs_exp_sub_one_sub_id_le (ht.trans (by norm_num))) ht0.le
    rw [Real.norm_eq_abs, show t * (Real.exp (y / t) - 1) - y =
      t * (Real.exp (y / t) - 1 - y / t) by field_simp, abs_mul, abs_of_pos ht0]
    refine h2.trans (le_of_eq ?_)
    field_simp
  have h4 := ((h0.const_mul β).sub h1).add (h3.const_mul σ)
  rw [mul_zero, zero_sub] at h4
  rw [show -(3 / 2) * y ^ 2 + σ * y = -(3 / 2 * y ^ 2) + σ * y by ring]
  exact (Real.continuous_exp.tendsto _).comp h4

theorem integral_gaussian_shift (σ : ℝ) : ∫ y : ℝ, Real.exp (-(3 / 2) * y ^ 2 + σ * y) =
    √(2 * π / 3) * Real.exp (σ ^ 2 / 6) := by
  have h1 : ∀ y : ℝ, Real.exp (-(3 / 2) * y ^ 2 + σ * y) =
      Real.exp (-(3 / 2) * (y - σ / 3) ^ 2) * Real.exp (σ ^ 2 / 6) := fun y ↦ by
    rw [← Real.exp_add]; congr 1; ring
  simp only [h1]
  rw [integral_mul_const, integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-(3 / 2) * y ^ 2)),
    integral_gaussian]
  congr 2; ring

theorem tendsto_integral_hepG (β σ : ℝ) : Tendsto (fun t ↦ ∫ y : ℝ, hepG β σ t y) atTop
    (𝓝 (√(2 * π / 3) * Real.exp (σ ^ 2 / 6))) := by
  rw [← integral_gaussian_shift]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ Real.exp (2 * β ^ 2 + σ ^ 2) * Real.exp (-(1 / 8) * y ^ 2)) ?_ ?_
    ((integrable_exp_neg_mul_sq (by norm_num)).const_mul _) (.of_forall fun y ↦ tendsto_hepG β σ y)
  · refine .of_forall fun t ↦ Continuous.aestronglyMeasurable ?_
    unfold hepG hepPhase; fun_prop
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine .of_forall fun y ↦ ?_
    rw [Real.norm_of_nonneg (show 0 ≤ hepG β σ t y from (Real.exp_pos _).le)]
    exact hepG_le β σ ht y

theorem hepP_eq_integral_hepG (β σ : ℝ) {t : ℝ} (ht : 0 < t) :
    hepP β σ ((3 * Real.log t : ℝ) : ℂ) =
      ((t ^ (β - 1) * Real.exp (-(3 / 2) * t ^ 2 + σ * t) * ∫ y : ℝ, hepG β σ t y : ℝ) : ℂ) := by
  have h1 : ∀ x : ℝ, hepF β σ (exp ((3 * Real.log t : ℝ) : ℂ)) x = ((Real.exp (β * x -
      Real.exp (2 * x) / 2 + σ * Real.exp x - t ^ 3 * Real.exp (-x)) : ℝ) : ℂ) := fun x ↦ by
    have e : Real.exp (3 * Real.log t) = t ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.exp_natCast_mul, Real.exp_log ht]
    rw [hepF, ← ofReal_exp (3 * Real.log t), e]; push_cast; rfl
  rw [(hepP_ofReal β σ _).2]
  simp only [h1]
  rw [integral_complex_ofReal, ofReal_inj]
  set f : ℝ → ℝ := fun x ↦
    Real.exp (β * x - Real.exp (2 * x) / 2 + σ * Real.exp x - t ^ 3 * Real.exp (-x))
  have h2 : ∫ x, f x = t⁻¹ * ∫ y, f (Real.log t + y / t) := by
    rw [Measure.integral_comp_div (fun y ↦ f (Real.log t + y)) t,
      integral_add_left_eq_self f, abs_of_pos ht, smul_eq_mul, inv_mul_cancel_left₀ ht.ne']
  rw [h2, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have h3 : t ^ (β - 1) = t⁻¹ * Real.exp (β * Real.log t) := by
    rw [Real.rpow_sub_one ht.ne', Real.rpow_def_of_pos ht, mul_comm β]; ring
  simp only [f, hepG]
  rw [h3, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  rw [hepPhase, mul_add 2, Real.exp_add, Real.exp_add (Real.log t), neg_add, Real.exp_add (-_),
    Real.exp_neg (Real.log t), two_mul (Real.log t), Real.exp_add, Real.exp_log ht]
  field_simp
  ring

/-- **The leading term for large positive arguments.** -/
theorem tendsto_hepP (β σ : ℝ) : Tendsto (fun t : ℝ ↦ hepP β σ ((3 * Real.log t : ℝ) : ℂ) *
    ((t ^ (1 - β) * Real.exp (3 / 2 * t ^ 2 - σ * t) : ℝ) : ℂ)) atTop
    (𝓝 ((√(2 * π / 3) * Real.exp (σ ^ 2 / 6) : ℝ) : ℂ)) := by
  refine ((continuous_ofReal.tendsto _).comp (tendsto_integral_hepG β σ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [hepP_eq_integral_hepG β σ ht, Function.comp, ← ofReal_mul, ofReal_inj]
  have h1 : t ^ (β - 1) * t ^ (1 - β) = 1 := by
    rw [← Real.rpow_add ht]; simp
  have h2 : Real.exp (-(3 / 2) * t ^ 2 + σ * t) * Real.exp (3 / 2 * t ^ 2 - σ * t) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  calc ∫ y, hepG β σ t y = (t ^ (β - 1) * t ^ (1 - β)) * (Real.exp (-(3 / 2) * t ^ 2 + σ * t) *
        Real.exp (3 / 2 * t ^ 2 - σ * t)) * ∫ y, hepG β σ t y := by rw [h1, h2]; ring
    _ = _ := by ring

end RiemannHilbert
