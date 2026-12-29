module

public import LocalParametrices.SpecialFunctions.RayIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The hard-edge Pearcey integrals

In the variable `v = log s` the integrand `s ^ (β - 1) exp (-s² / 2 + σ s - ζ / s) ds` is
`hepF β σ ζ v dv`, an entire function of `v`. The contour from `0` to `+∞` starts in the direction
`arg s = arg ζ`. We take it as the half-line from `-∞` to `ℓ = log ζ`, the segment from `ℓ` to `0`
and the positive half-line. This defines `hepP β σ ℓ`, an entire function of `ℓ`.

* `hasDerivAt_hepP`: `d/dℓ P_β = -exp ℓ P_{β - 1}`, that is `d/dζ P_β = -P_{β - 1}`.
* `hepP_recurrence`: integration by parts.
* `hepV`: the integrals from `-∞` to `+∞` through the upper (`a = π i`) and the lower (`a = -π i`)
  half plane, entire functions of `ζ`.
* `hepP_sub_shift`, `hepP_add_two_pi`: the connection formulas.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ComplexConjugate Real

namespace RiemannHilbert

/-! ### The integrand -/

/-- The integrand in the variable `v = log s`. -/
noncomputable def hepF (β σ : ℝ) (ζ v : ℂ) : ℂ :=
  exp (β * v - exp (2 * v) / 2 + σ * exp v - ζ * exp (-v))

theorem hepF_add (β c σ : ℝ) (ζ v : ℂ) : hepF (β + c) σ ζ v = exp (c * v) * hepF β σ ζ v := by
  rw [hepF, hepF, ← exp_add]; congr 1; push_cast; ring

theorem hepF_one (β σ : ℝ) (ζ v : ℂ) : hepF (β + 1) σ ζ v = exp v * hepF β σ ζ v := by
  rw [hepF_add]; simp

theorem hepF_two (β σ : ℝ) (ζ v : ℂ) : hepF (β + 2) σ ζ v = exp (2 * v) * hepF β σ ζ v := by
  rw [hepF_add]; simp

theorem hepF_neg_one (β σ : ℝ) (ζ v : ℂ) :
    hepF (β - 1) σ ζ v = exp (-v) * hepF β σ ζ v := by
  rw [sub_eq_add_neg, hepF_add]; simp

/-- The derivative of the integrand, as a combination of integrands. -/
noncomputable def hepF' (β σ : ℝ) (ζ v : ℂ) : ℂ :=
  β * hepF β σ ζ v - hepF (β + 2) σ ζ v + σ * hepF (β + 1) σ ζ v + ζ * hepF (β - 1) σ ζ v

theorem hasDerivAt_hepF (β σ : ℝ) (ζ v : ℂ) : HasDerivAt (hepF β σ ζ) (hepF' β σ ζ v) v := by
  have h1 : HasDerivAt (fun v : ℂ ↦ β * v - exp (2 * v) / 2 + σ * exp v - ζ * exp (-v))
      (β - exp (2 * v) + σ * exp v + ζ * exp (-v)) v := by
    have a1 := (hasDerivAt_id v).const_mul (β : ℂ)
    have a2 := (((hasDerivAt_id v).const_mul (2 : ℂ)).cexp).div_const 2
    have a3 := (hasDerivAt_exp v).const_mul (σ : ℂ)
    have a4 := ((hasDerivAt_id v).fun_neg.cexp).const_mul ζ
    refine (((a1.sub a2).add a3).sub a4).congr_deriv ?_
    simp only [id]; ring
  refine h1.cexp.congr_deriv ?_
  rw [hepF', hepF_one, hepF_two, hepF_neg_one, hepF]; ring

theorem hasDerivAt_hepF_param (β σ : ℝ) (ζ v : ℂ) :
    HasDerivAt (fun ζ ↦ hepF β σ ζ v) (-hepF (β - 1) σ ζ v) ζ := by
  have h1 := (((hasDerivAt_id ζ).mul_const (exp (-v))).const_sub
    (β * v - exp (2 * v) / 2 + σ * exp v)).cexp
  refine h1.congr_deriv ?_
  rw [hepF_neg_one, hepF]; simp only [id]; ring

theorem continuous_hepF_uncurry (β σ : ℝ) : Continuous fun p : ℂ × ℂ ↦ hepF β σ p.1 p.2 := by
  unfold hepF; fun_prop

theorem continuous_hepF (β σ : ℝ) (ζ : ℂ) : Continuous (hepF β σ ζ) := by
  unfold hepF; fun_prop

theorem differentiable_hepF (β σ : ℝ) (ζ : ℂ) : Differentiable ℂ (hepF β σ ζ) :=
  fun v ↦ (hasDerivAt_hepF β σ ζ v).differentiableAt

/-! ### Bounds on the half-lines -/

theorem exists_hepF_right_le (β σ A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ a : ℂ, ‖ζ‖ ≤ A → ‖a‖ ≤ A →
    a.re = 0 → exp (2 * a) = 1 → ∀ x : ℝ, 0 ≤ x → ‖hepF β σ ζ (x + a)‖ ≤ C * Real.exp (-x) := by
  set b := |β| + 1 + |σ|
  refine ⟨Real.exp (b ^ 2 / 2 + |β| * A + A), (Real.exp_pos _).le, fun ζ a hζ ha ha0 ha2 x hx ↦ ?_⟩
  rw [hepF, norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have hb : 0 ≤ |β| := abs_nonneg β
  have h1 : ((β : ℂ) * (x + a)).re ≤ |β| * x := by
    rw [re_ofReal_mul, add_re, ofReal_re, ha0, add_zero]
    exact mul_le_mul_of_nonneg_right (le_abs_self β) hx
  have h2 : (exp (2 * ((x : ℂ) + a)) / 2).re = Real.exp x ^ 2 / 2 := by
    rw [mul_add, exp_add, ha2, mul_one, show (2 : ℂ) * x = ((2 * x : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp, show ((Real.exp (2 * x) : ℝ) : ℂ) / 2 = ((Real.exp (2 * x) / 2 : ℝ) : ℂ) by
        push_cast; ring, ofReal_re, ← Real.exp_natCast_mul]
    norm_num
  have h3 : ((σ : ℂ) * exp (x + a)).re ≤ |σ| * Real.exp x := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_real, norm_exp, add_re, ofReal_re, ha0, add_zero, Real.norm_eq_abs]
  have h4 : -(ζ * exp (-(x + a))).re ≤ A := by
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ?_)
    rw [norm_mul, norm_exp, neg_re, add_re, ofReal_re, ha0, add_zero]
    calc _ ≤ ‖ζ‖ * 1 := by
          gcongr; exact Real.exp_le_one_iff.2 (by linarith)
      _ ≤ A := by linarith
  have h5 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h6 : (|β| + 1) * x ≤ (|β| + 1) * Real.exp x := by gcongr; linarith
  have h7 : 0 ≤ |β| * A := mul_nonneg hb ((norm_nonneg _).trans hζ)
  rw [sub_re, add_re, sub_re, h2]
  nlinarith [sq_nonneg (Real.exp x - b)]

theorem exists_hepF_left_le (β σ B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℂ, ℓ.re ≤ B → ∀ y : ℝ, 0 ≤ y →
    ‖hepF β σ (exp ℓ) (ℓ - y)‖ ≤ C * Real.exp (β * ℓ.re) * Real.exp (-y) := by
  set b := |β| + 1
  refine ⟨Real.exp (b ^ 2 / 2 + Real.exp B ^ 2 / 2 + |σ| * Real.exp B), (Real.exp_pos _).le,
    fun ℓ hℓ y hy ↦ ?_⟩
  rw [hepF, norm_exp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h0 : ‖exp (ℓ - y)‖ ≤ Real.exp B := by
    rw [norm_exp, Real.exp_le_exp, sub_re, ofReal_re]; linarith
  have h1 : ((β : ℂ) * (ℓ - y)).re ≤ β * ℓ.re + |β| * y := by
    rw [re_ofReal_mul, sub_re, ofReal_re, mul_sub]
    have := mul_le_mul_of_nonneg_right (neg_le_abs β) hy
    linarith
  have h2 : -(exp (2 * (ℓ - y)) / 2).re ≤ Real.exp B ^ 2 / 2 := by
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ?_)
    rw [show exp (2 * (ℓ - y)) = exp (ℓ - y) ^ 2 by rw [← exp_natCast_mul]; norm_num, norm_div,
      norm_pow, norm_ofNat]
    gcongr
  have h3 : ((σ : ℂ) * exp (ℓ - y)).re ≤ |σ| * Real.exp B := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    gcongr
  have h4 : (exp ℓ * exp (-(ℓ - y))).re = Real.exp y := by
    rw [← exp_add, show ℓ + -(ℓ - y) = y by ring, ← ofReal_exp, ofReal_re]
  have h5 := Real.quadratic_le_exp_of_nonneg hy
  rw [sub_re, add_re, sub_re, h4]
  nlinarith [sq_nonneg (y - b)]

theorem hep_integrable_bound (C : ℝ) :
    IntegrableOn (fun x : ℝ ↦ C * Real.exp (-x)) (Ioi 0) :=
  (_root_.integrableOn_exp_neg_Ioi (0 : ℝ)).const_mul C

/-- An integral over a compact interval depending on a complex parameter. -/
theorem hasDerivAt_unitIntegral {h h' : ℂ → ℝ → ℂ} (hc : Continuous fun p : ℂ × ℝ ↦ h p.1 p.2)
    (hc' : Continuous fun p : ℂ × ℝ ↦ h' p.1 p.2)
    (hd : ∀ z x, HasDerivAt (fun z ↦ h z x) (h' z x) z) (z : ℂ) :
    HasDerivAt (fun z ↦ ∫ x in (0 : ℝ)..1, h z x) (∫ x in (0 : ℝ)..1, h' z x) z := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc (a := (0 : ℝ))
    (b := 1))).exists_bound_of_continuousOn hc'.continuousOn
  have c1 : ∀ z, Continuous (h z) := fun z ↦ hc.comp (Continuous.prodMk_right z)
  have c2 : ∀ z, Continuous (h' z) := fun z ↦ hc'.comp (Continuous.prodMk_right z)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds z one_pos) (.of_forall fun z ↦ (c1 z).aestronglyMeasurable)
    ((c1 z).intervalIntegrable _ _) (c2 z).aestronglyMeasurable ?_ (by simp) ?_).2
  · refine .of_forall fun x hx w hw ↦ hC (w, x) ⟨Metric.ball_subset_closedBall hw, ?_⟩
    rw [uIoc_of_le zero_le_one] at hx
    exact ⟨hx.1.le, hx.2⟩
  · exact .of_forall fun x _ w _ ↦ hd w x

theorem integral_comb3 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, f x - g x + h x ∂μ = ∫ x, f x ∂μ - ∫ x, g x ∂μ + ∫ x, h x ∂μ := by
  have h1 : Integrable (fun x ↦ f x - g x) μ := hf.sub hg
  rw [integral_add h1 hh, integral_sub hf hg]

theorem integral_comb4 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h k : X → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hk : Integrable k μ) :
    ∫ x, f x - g x + h x + k x ∂μ = ∫ x, f x ∂μ - ∫ x, g x ∂μ + ∫ x, h x ∂μ + ∫ x, k x ∂μ := by
  have h1 : Integrable (fun x ↦ f x - g x + h x) μ := (hf.sub hg).add hh
  rw [integral_add h1 hk, integral_comb3 hf hg hh]

/-! ### The three pieces of the contour -/

/-- The integral over the half-line from `-∞` to `ℓ`. -/
noncomputable def hepL (β σ : ℝ) (ℓ : ℂ) : ℂ := ∫ y in Ioi (0 : ℝ), hepF β σ (exp ℓ) (ℓ - y)

/-- The integral over the half-line from `a` to `a + ∞`. -/
noncomputable def hepR (β σ : ℝ) (ζ a : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), hepF β σ ζ (x + a)

/-- The integral over the segment from `b` to `a`. -/
noncomputable def hepM (β σ : ℝ) (ζ b a : ℂ) : ℂ := starPrimitive b (hepF β σ ζ) a

theorem integrableOn_hepL (β σ : ℝ) (ℓ : ℂ) :
    IntegrableOn (fun y : ℝ ↦ hepF β σ (exp ℓ) (ℓ - y)) (Ioi 0) := by
  obtain ⟨C, -, hC⟩ := exists_hepF_left_le β σ ℓ.re
  refine (hep_integrable_bound (C * Real.exp (β * ℓ.re))).mono'
    ((continuous_hepF β σ _).comp (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact hC ℓ le_rfl y (le_of_lt hy)

theorem integrableOn_hepR (β σ : ℝ) (ζ : ℂ) {a : ℂ} (ha : a.re = 0) (ha2 : exp (2 * a) = 1) :
    IntegrableOn (fun x : ℝ ↦ hepF β σ ζ (x + a)) (Ioi 0) := by
  obtain ⟨C, -, hC⟩ := exists_hepF_right_le β σ (max ‖ζ‖ ‖a‖)
  refine (hep_integrable_bound C).mono'
    ((continuous_hepF β σ _).comp (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact hC ζ a (le_max_left _ _) (le_max_right _ _) ha ha2 x (le_of_lt hx)

theorem hepM_eq_sub {β σ : ℝ} {ζ : ℂ} {g : ℂ → ℂ} (hg : ∀ v, HasDerivAt g (hepF β σ ζ v) v)
    (b a : ℂ) : hepM β σ ζ b a = g a - g b := by
  have h1 : ∀ v ∈ (univ : Set ℂ), HasDerivWithinAt (fun v ↦ hepM β σ ζ b v - g v) 0 univ v :=
    fun v _ ↦ by
      have := (hasDerivAt_starPrimitive isOpen_univ (starConvex_univ b)
        (differentiable_hepF β σ ζ).differentiableOn (mem_univ v)).sub (hg v)
      rw [sub_self] at this
      exact this.hasDerivWithinAt
  have h2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h1 (by simp)
    (mem_univ b) (mem_univ a)
  rw [zero_mul, norm_le_zero_iff, hepM, hepM, starPrimitive_self] at h2
  rw [hepM]; linear_combination h2

/-- Integration by parts over the left half-line. -/
theorem hepL_parts (β σ : ℝ) (ℓ : ℂ) : β * hepL β σ ℓ - hepL (β + 2) σ ℓ + σ * hepL (β + 1) σ ℓ +
    exp ℓ * hepL (β - 1) σ ℓ = hepF β σ (exp ℓ) ℓ := by
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun y : ℝ ↦ hepF β σ (exp ℓ) (ℓ - y))
      (-hepF' β σ (exp ℓ) (ℓ - y)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ ℓ - (y : ℂ)) (-1) y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).const_sub ℓ
    refine ((hasDerivAt_hepF β σ (exp ℓ) (ℓ - y)).scomp y h1).congr_deriv ?_
    simp
  have i0 := (integrableOn_hepL β σ ℓ).const_mul (β : ℂ)
  have i1 := integrableOn_hepL (β + 2) σ ℓ
  have i2 := (integrableOn_hepL (β + 1) σ ℓ).const_mul (σ : ℂ)
  have i3 := (integrableOn_hepL (β - 1) σ ℓ).const_mul (exp ℓ)
  have ht : Tendsto (fun y : ℝ ↦ hepF β σ (exp ℓ) (ℓ - y)) atTop (𝓝 0) := by
    obtain ⟨C, -, hC⟩ := exists_hepF_left_le β σ ℓ.re
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun y hy ↦ hC ℓ le_rfl y hy) ?_
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C * Real.exp (β * ℓ.re))
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
    ((continuous_hepF β σ (exp ℓ)).comp (by fun_prop : Continuous fun y : ℝ ↦ ℓ - (y : ℂ))
      |>.continuousAt.continuousWithinAt) hd (((i0.sub i1).add i2).add i3).neg ht
  rw [integral_neg] at h2
  simp only [hepF', Function.comp, ofReal_zero, sub_zero, zero_sub] at h2
  rw [integral_comb4 i0 i1 i2 i3, integral_const_mul, integral_const_mul, integral_const_mul] at h2
  exact neg_injective h2

/-- Integration by parts over the right half-line. -/
theorem hepR_parts (β σ : ℝ) (ζ : ℂ) {a : ℂ} (ha : a.re = 0) (ha2 : exp (2 * a) = 1) :
    β * hepR β σ ζ a - hepR (β + 2) σ ζ a + σ * hepR (β + 1) σ ζ a + ζ * hepR (β - 1) σ ζ a =
      -hepF β σ ζ a := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ hepF β σ ζ (x + a))
      (hepF' β σ ζ (x + a)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + a) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).add_const a
    refine ((hasDerivAt_hepF β σ ζ (x + a)).scomp x h1).congr_deriv ?_
    simp
  have i0 := (integrableOn_hepR β σ ζ ha ha2).const_mul (β : ℂ)
  have i1 := integrableOn_hepR (β + 2) σ ζ ha ha2
  have i2 := (integrableOn_hepR (β + 1) σ ζ ha ha2).const_mul (σ : ℂ)
  have i3 := (integrableOn_hepR (β - 1) σ ζ ha ha2).const_mul ζ
  have ht : Tendsto (fun x : ℝ ↦ hepF β σ ζ (x + a)) atTop (𝓝 0) := by
    obtain ⟨C, -, hC⟩ := exists_hepF_right_le β σ (max ‖ζ‖ ‖a‖)
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun x hx ↦
      hC ζ a (le_max_left _ _) (le_max_right _ _) ha ha2 x hx) ?_
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
    ((continuous_hepF β σ ζ).comp (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + a)
      |>.continuousAt.continuousWithinAt) hd (((i0.sub i1).add i2).add i3) ht
  simp only [hepF', Function.comp, ofReal_zero, zero_add, zero_sub] at h2
  rw [integral_comb4 i0 i1 i2 i3, integral_const_mul, integral_const_mul, integral_const_mul] at h2
  exact h2

theorem hepM_parts (β σ : ℝ) (ζ b a : ℂ) :
    β * hepM β σ ζ b a - hepM (β + 2) σ ζ b a + σ * hepM (β + 1) σ ζ b a +
      ζ * hepM (β - 1) σ ζ b a = hepF β σ ζ a - hepF β σ ζ b := by
  obtain ⟨g0, h0⟩ := exists_primitive (differentiable_hepF β σ ζ)
  obtain ⟨g1, h1⟩ := exists_primitive (differentiable_hepF (β + 2) σ ζ)
  obtain ⟨g2, h2⟩ := exists_primitive (differentiable_hepF (β + 1) σ ζ)
  obtain ⟨g3, h3⟩ := exists_primitive (differentiable_hepF (β - 1) σ ζ)
  have h4 : ∀ v ∈ (univ : Set ℂ), HasDerivWithinAt (fun v ↦ β * g0 v - g1 v + σ * g2 v + ζ * g3 v -
      hepF β σ ζ v) 0 univ v := fun v _ ↦ by
    refine ((((((h0 v).const_mul (β : ℂ)).sub (h1 v)).add ((h2 v).const_mul (σ : ℂ))).add
      ((h3 v).const_mul ζ)).sub (hasDerivAt_hepF β σ ζ v)).congr_deriv ?_ |>.hasDerivWithinAt
    rw [hepF']; ring
  have h5 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h4 (by simp)
    (mem_univ b) (mem_univ a)
  rw [zero_mul, norm_le_zero_iff] at h5
  rw [hepM_eq_sub h0, hepM_eq_sub h1, hepM_eq_sub h2, hepM_eq_sub h3]
  linear_combination h5

theorem hasDerivAt_hepL (β σ : ℝ) (ℓ : ℂ) :
    HasDerivAt (hepL β σ) (hepF β σ (exp ℓ) ℓ - exp ℓ * hepL (β - 1) σ ℓ) ℓ := by
  obtain ⟨C0, h0, hC0⟩ := exists_hepF_left_le β σ (ℓ.re + 1)
  obtain ⟨C1, h1, hC1⟩ := exists_hepF_left_le (β + 2) σ (ℓ.re + 1)
  obtain ⟨C2, h2, hC2⟩ := exists_hepF_left_le (β + 1) σ (ℓ.re + 1)
  set K : ℝ → ℝ := fun γ ↦ Real.exp (|γ| * (|ℓ.re| + 1))
  have hK : ∀ γ : ℝ, ∀ z ∈ Metric.ball ℓ 1, Real.exp (γ * z.re) ≤ K γ := fun γ z hz ↦ by
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    gcongr
    have h3 : |z.re - ℓ.re| < 1 := by
      rw [← sub_re]; exact (abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hz)
    have h4 := abs_add_le (z.re - ℓ.re) ℓ.re
    rw [sub_add_cancel] at h4
    linarith
  have hre : ∀ z ∈ Metric.ball ℓ 1, z.re ≤ ℓ.re + 1 := fun z hz ↦ by
    have h3 : |z.re - ℓ.re| < 1 := by
      rw [← sub_re]; exact (abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hz)
    linarith [(abs_lt.1 h3).2]
  have i0 := (integrableOn_hepL β σ ℓ).const_mul (β : ℂ)
  have i1 := integrableOn_hepL (β + 2) σ ℓ
  have i2 := (integrableOn_hepL (β + 1) σ ℓ).const_mul (σ : ℂ)
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun ℓ (y : ℝ) ↦ hepF β σ (exp ℓ) (ℓ - y))
    (F' := fun ℓ (y : ℝ) ↦ β * hepF β σ (exp ℓ) (ℓ - y) - hepF (β + 2) σ (exp ℓ) (ℓ - y) +
      σ * hepF (β + 1) σ (exp ℓ) (ℓ - y))
    (bound := fun y ↦ (|β| * (C0 * K β) + C1 * K (β + 2) + |σ| * (C2 * K (β + 1))) *
      Real.exp (-y)) (Metric.ball_mem_nhds ℓ one_pos)
    (.of_forall fun z ↦ (integrableOn_hepL β σ z).aestronglyMeasurable)
    (integrableOn_hepL β σ ℓ) ((i0.sub i1).add i2).aestronglyMeasurable ?_
    (hep_integrable_bound _) ?_).2
  · refine main.congr_deriv ?_
    rw [integral_comb3 i0 i1 i2, integral_const_mul, integral_const_mul]
    have h3 := hepL_parts β σ ℓ
    simp only [hepL] at h3 ⊢
    linear_combination h3
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy z hz
    have hy' : 0 ≤ y := le_of_lt hy
    have a0 := hC0 z (hre z hz) y hy'
    have a1 := hC1 z (hre z hz) y hy'
    have a2 := hC2 z (hre z hz) y hy'
    calc _ ≤ |β| * ‖hepF β σ (exp z) (z - y)‖ + ‖hepF (β + 2) σ (exp z) (z - y)‖ +
          |σ| * ‖hepF (β + 1) σ (exp z) (z - y)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul (σ : ℂ), norm_real, Real.norm_eq_abs]
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul (β : ℂ), norm_real, Real.norm_eq_abs]
      _ ≤ |β| * (C0 * K β * Real.exp (-y)) + C1 * K (β + 2) * Real.exp (-y) +
          |σ| * (C2 * K (β + 1) * Real.exp (-y)) := by
          have b0 := hK β z hz
          have b1 := hK (β + 2) z hz
          have b2 := hK (β + 1) z hz
          gcongr
          · exact a0.trans (by gcongr)
          · exact a1.trans (by gcongr)
          · exact a2.trans (by gcongr)
      _ = _ := by ring
  · refine .of_forall fun y z _ ↦ ?_
    have h3 : ∀ γ : ℝ, ∀ z : ℂ, hepF γ σ (exp z) (z - y) =
        exp (γ * (z - y) - exp (2 * (z - y)) / 2 + σ * exp (z - y) - exp y) := fun γ z ↦ by
      rw [hepF, ← exp_add]; congr 3; ring
    simp only [h3]
    have b0 : HasDerivAt (fun z : ℂ ↦ z - (y : ℂ)) 1 z := (hasDerivAt_id z).sub_const _
    have b1 := b0.const_mul (β : ℂ)
    have b2 := ((b0.const_mul (2 : ℂ)).cexp).div_const 2
    have b3 := b0.cexp.const_mul (σ : ℂ)
    refine (((b1.sub b2).add b3).sub_const (exp y)).cexp.congr_deriv ?_
    have e1 : exp (((β + 2 : ℝ) : ℂ) * (z - y) - exp (2 * (z - y)) / 2 + σ * exp (z - y) - exp y) =
        exp (2 * (z - y)) *
          exp (β * (z - y) - exp (2 * (z - y)) / 2 + σ * exp (z - y) - exp y) := by
      rw [← exp_add]; congr 1; push_cast; ring
    have e2 : exp (((β + 1 : ℝ) : ℂ) * (z - y) - exp (2 * (z - y)) / 2 + σ * exp (z - y) - exp y) =
        exp (z - y) *
          exp (β * (z - y) - exp (2 * (z - y)) / 2 + σ * exp (z - y) - exp y) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [e1, e2]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

theorem hasDerivAt_hepR (β σ : ℝ) (ζ : ℂ) {a : ℂ} (ha : a.re = 0) (ha2 : exp (2 * a) = 1) :
    HasDerivAt (fun ζ ↦ hepR β σ ζ a) (-hepR (β - 1) σ ζ a) ζ := by
  obtain ⟨C, -, hC⟩ := exists_hepF_right_le (β - 1) σ (max (‖ζ‖ + 1) ‖a‖)
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun ζ (x : ℝ) ↦ hepF β σ ζ (x + a)) (F' := fun ζ (x : ℝ) ↦ -hepF (β - 1) σ ζ (x + a))
    (bound := fun x ↦ C * Real.exp (-x)) (Metric.ball_mem_nhds ζ one_pos)
    (.of_forall fun z ↦ (integrableOn_hepR β σ z ha ha2).aestronglyMeasurable)
    (integrableOn_hepR β σ ζ ha ha2) (integrableOn_hepR _ σ ζ ha ha2).aestronglyMeasurable.neg ?_
    (hep_integrable_bound _) ?_).2
  · refine main.congr_deriv ?_
    rw [integral_neg]; rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    rw [norm_neg]
    refine hC z a (le_trans ?_ (le_max_left _ _)) (le_max_right _ _) ha ha2 x (le_of_lt hx)
    have h3 : ‖z - ζ‖ < 1 := by simpa [dist_eq_norm] using hz
    have h4 := norm_add_le (z - ζ) ζ
    rw [sub_add_cancel] at h4
    linarith
  · exact .of_forall fun x z _ ↦ hasDerivAt_hepF_param β σ z (x + a)

theorem hasDerivAt_hepM (β σ : ℝ) (ℓ a : ℂ) : HasDerivAt (fun ℓ ↦ hepM β σ (exp ℓ) ℓ a)
    (-hepF β σ (exp ℓ) ℓ - exp ℓ * hepM (β - 1) σ (exp ℓ) ℓ a) ℓ := by
  have h1 := hasDerivAt_unitIntegral
    (h := fun ℓ x ↦ (a - ℓ) * hepF β σ (exp ℓ) (ℓ + x * (a - ℓ)))
    (h' := fun ℓ x ↦ (-hepF β σ (exp ℓ) (ℓ + x * (a - ℓ)) +
      (a - ℓ) * (1 - x) * hepF' β σ (exp ℓ) (ℓ + x * (a - ℓ))) -
      exp ℓ * ((a - ℓ) * hepF (β - 1) σ (exp ℓ) (ℓ + x * (a - ℓ)))) ?_ ?_ ?_ ℓ
  · refine h1.congr_deriv ?_
    have c0 : Continuous fun x : ℝ ↦ -hepF β σ (exp ℓ) (ℓ + x * (a - ℓ)) +
        (a - ℓ) * (1 - x) * hepF' β σ (exp ℓ) (ℓ + x * (a - ℓ)) := by
      unfold hepF' hepF; fun_prop
    have c1 : Continuous fun x : ℝ ↦
        exp ℓ * ((a - ℓ) * hepF (β - 1) σ (exp ℓ) (ℓ + x * (a - ℓ))) := by
      unfold hepF; fun_prop
    rw [intervalIntegral.integral_sub (c0.intervalIntegrable _ _) (c1.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun x : ℝ ↦ (1 - (x : ℂ)) * hepF β σ (exp ℓ) (ℓ + x * (a - ℓ)))
      (f' := fun x : ℝ ↦ -hepF β σ (exp ℓ) (ℓ + x * (a - ℓ)) +
        (a - ℓ) * (1 - x) * hepF' β σ (exp ℓ) (ℓ + x * (a - ℓ))) (fun x _ ↦ ?_)
      (c0.intervalIntegrable _ _)
    · rw [h2]
      simp [hepM, starPrimitive]
    · have b1 : HasDerivAt (fun x : ℝ ↦ 1 - (x : ℂ)) (-1) x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).const_sub (1 : ℂ)
      have b2 : HasDerivAt (fun x : ℝ ↦ ℓ + (x : ℂ) * (a - ℓ)) (a - ℓ) x := by
        simpa using (((hasDerivAt_id x).ofReal_comp).mul_const (a - ℓ)).const_add ℓ
      refine (b1.mul ((hasDerivAt_hepF β σ (exp ℓ) _).scomp x b2)).congr_deriv ?_
      simp only [smul_eq_mul, Function.comp]; ring
  · unfold hepF; fun_prop
  · unfold hepF' hepF; fun_prop
  · intro z x
    have b1 : HasDerivAt (fun z ↦ a - z) (-1) z := by simpa using (hasDerivAt_id z).const_sub a
    have b2 : HasDerivAt (fun z ↦ z + x * (a - z)) (1 + x * (-1)) z :=
      (hasDerivAt_id z).add (b1.const_mul (x : ℂ))
    have b3 := ((((b2.const_mul (β : ℂ)).sub (((b2.const_mul (2 : ℂ)).cexp).div_const 2)).add
      (b2.cexp.const_mul (σ : ℂ))).sub ((hasDerivAt_exp z).mul (b2.fun_neg.cexp))).cexp
    refine (b1.mul b3).congr_deriv ?_
    rw [hepF', hepF_one, hepF_two, hepF_neg_one]
    simp only [hepF, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring

/-! ### The recessive solution -/

/-- The integral `p₀` over the contour from `0` to `+∞`, as a function of `ℓ = log ζ`. -/
noncomputable def hepP (β σ : ℝ) (ℓ : ℂ) : ℂ :=
  hepL β σ ℓ + hepM β σ (exp ℓ) ℓ 0 + hepR β σ (exp ℓ) 0

/-- `d/dℓ P_β = -exp ℓ P_{β - 1}`. -/
theorem hasDerivAt_hepP (β σ : ℝ) (ℓ : ℂ) :
    HasDerivAt (hepP β σ) (-exp ℓ * hepP (β - 1) σ ℓ) ℓ := by
  have h3 := (hasDerivAt_hepR β σ (exp ℓ) (a := 0) rfl (by simp)).comp ℓ (hasDerivAt_exp ℓ)
  refine (((hasDerivAt_hepL β σ ℓ).add (hasDerivAt_hepM β σ ℓ 0)).add h3).congr_deriv ?_
  rw [hepP]; ring

theorem differentiable_hepP (β σ : ℝ) : Differentiable ℂ (hepP β σ) :=
  fun ℓ ↦ (hasDerivAt_hepP β σ ℓ).differentiableAt

/-- **Integration by parts.** -/
theorem hepP_recurrence (β σ : ℝ) (ℓ : ℂ) : β * hepP β σ ℓ - hepP (β + 2) σ ℓ +
    σ * hepP (β + 1) σ ℓ + exp ℓ * hepP (β - 1) σ ℓ = 0 := by
  have h1 := hepL_parts β σ ℓ
  have h2 := hepM_parts β σ (exp ℓ) ℓ 0
  have h3 := hepR_parts β σ (exp ℓ) (a := 0) rfl (by simp)
  simp only [hepP]
  linear_combination h1 + h2 + h3

/-! ### The entire solutions and the connection formulas -/

/-- The integral over the contour which comes from infinity along the line `im v = im a`, goes
through `a` and `0` and then to `+∞`. For `a = π i` and `a = -π i` these are the integrals `p_u`
and `p_l` from `-∞` to `+∞` through the upper and through the lower half plane. -/
noncomputable def hepV (β σ : ℝ) (a ζ : ℂ) : ℂ :=
  hepR β σ ζ 0 - hepM β σ ζ 0 a - hepR β σ ζ a

theorem hasDerivAt_hepV (β σ : ℝ) {a : ℂ} (ha : a.re = 0) (ha2 : exp (2 * a) = 1) (ζ : ℂ) :
    HasDerivAt (hepV β σ a) (-hepV (β - 1) σ a ζ) ζ := by
  have h1 := hasDerivAt_hepR β σ ζ (a := 0) rfl (by simp)
  have h2 := hasDerivAt_hepR β σ ζ ha ha2
  have h3 := hasDerivAt_unitIntegral
    (h := fun ζ x ↦ (a - 0) * hepF β σ ζ (0 + x * (a - 0)))
    (h' := fun ζ x ↦ -((a - 0) * hepF (β - 1) σ ζ (0 + x * (a - 0))))
    (by unfold hepF; fun_prop) (by unfold hepF; fun_prop)
    (fun z x ↦ ((hasDerivAt_hepF_param β σ z _).const_mul (a - 0)).congr_deriv (by ring)) ζ
  rw [intervalIntegral.integral_neg] at h3
  refine ((h1.sub h3).sub h2).congr_deriv ?_
  simp only [hepV, hepM, starPrimitive, smul_eq_mul]
  ring

theorem differentiable_hepV (β σ : ℝ) {a : ℂ} (ha : a.re = 0) (ha2 : exp (2 * a) = 1) :
    Differentiable ℂ (hepV β σ a) := fun ζ ↦ (hasDerivAt_hepV β σ ha ha2 ζ).differentiableAt

theorem hepF_shift (β σ : ℝ) {a : ℂ} (ha : exp a = -1) (ζ v : ℂ) :
    hepF β (-σ) (-ζ) (v - a) = exp (-(a * β)) * hepF β σ ζ v := by
  have h1 : exp (v - a) = -exp v := by rw [exp_sub, ha, div_neg, div_one]
  have h2 : exp (-(v - a)) = -exp (-v) := by rw [neg_sub, sub_eq_add_neg, exp_add, ha]; ring
  have h3 : exp (2 * (v - a)) = exp (2 * v) := by
    rw [mul_sub, exp_sub, two_mul a, exp_add, ha]; simp
  rw [hepF, hepF, h1, h2, h3, ← exp_add]
  congr 1; push_cast; ring

/-- The integral over the contour from `0` to infinity along the line `im v = im a`. -/
theorem exp_mul_hepP_shift (β σ : ℝ) {a : ℂ} (ha : exp a = -1) (ℓ : ℂ) :
    exp (a * β) * hepP β (-σ) (ℓ - a) =
      hepL β σ ℓ + hepM β σ (exp ℓ) ℓ a + hepR β σ (exp ℓ) a := by
  have h1 : exp (ℓ - a) = -exp ℓ := by rw [exp_sub, ha, div_neg, div_one]
  have h2 : exp (a * β) * exp (-(a * β)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hL : hepL β (-σ) (ℓ - a) = exp (-(a * β)) * hepL β σ ℓ := by
    rw [hepL, hepL, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [h1]
    rw [← hepF_shift β σ ha]; congr 1; ring
  have hR : hepR β (-σ) (-exp ℓ) 0 = exp (-(a * β)) * hepR β σ (exp ℓ) a := by
    rw [hepR, hepR, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only
    rw [← hepF_shift β σ ha]; congr 1; ring
  have hM : hepM β (-σ) (-exp ℓ) (ℓ - a) 0 = exp (-(a * β)) * hepM β σ (exp ℓ) ℓ a := by
    simp only [hepM, starPrimitive]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [smul_eq_mul]
    rw [mul_left_comm, ← hepF_shift β σ ha]
    have e1 : (0 - (ℓ - a) : ℂ) = a - ℓ := by ring
    have e2 : ℓ - a + x * (0 - (ℓ - a)) = ℓ + x * (a - ℓ) - a := by ring
    rw [e2, e1]
  rw [hepP, h1, hL, hM, hR]
  linear_combination (hepL β σ ℓ + hepM β σ (exp ℓ) ℓ a + hepR β σ (exp ℓ) a) * h2

/-- **The connection formula.** -/
theorem hepP_sub_shift (β σ : ℝ) {a : ℂ} (ha : exp a = -1) (ℓ : ℂ) :
    hepP β σ ℓ - exp (a * β) * hepP β (-σ) (ℓ - a) = hepV β σ a (exp ℓ) := by
  obtain ⟨g, hg⟩ := exists_primitive (differentiable_hepF β σ (exp ℓ))
  rw [exp_mul_hepP_shift β σ ha, hepP, hepV, hepM_eq_sub hg, hepM_eq_sub hg, hepM_eq_sub hg]
  ring

/-- The analytic continuation around the origin. -/
theorem hepP_add_two_pi (β σ : ℝ) (ℓ : ℂ) : hepP β σ (ℓ + 2 * π * I) =
    hepV β σ (π * I) (exp ℓ) +
      exp (2 * π * I * β) * (hepP β σ ℓ - hepV β σ (-(π * I)) (exp ℓ)) := by
  have h1 := hepP_sub_shift β σ exp_pi_mul_I (ℓ + 2 * π * I)
  have h2 := hepP_sub_shift β σ (a := -(π * I)) (by rw [exp_neg, exp_pi_mul_I]; norm_num) ℓ
  have h3 : ℓ + 2 * π * I - π * I = ℓ - -(π * I) := by ring
  have h4 : exp (2 * π * I * β) * exp (-(π * I) * β) = exp (π * I * β) := by
    rw [← exp_add]; congr 1; ring
  rw [exp_add, exp_two_pi_mul_I, mul_one, h3] at h1
  rw [← h2, ← h1]
  linear_combination -hepP β (-σ) (ℓ - -(π * I)) * h4

theorem hepV_recurrence (β σ : ℝ) {a : ℂ} (ha : a.re = 0) (ha2 : exp (2 * a) = 1) (ζ : ℂ) :
    β * hepV β σ a ζ - hepV (β + 2) σ a ζ + σ * hepV (β + 1) σ a ζ + ζ * hepV (β - 1) σ a ζ =
      0 := by
  have h1 := hepR_parts β σ ζ (a := 0) rfl (by simp)
  have h2 := hepR_parts β σ ζ ha ha2
  have h3 := hepM_parts β σ ζ 0 a
  simp only [hepV]
  linear_combination h1 - h2 - h3

/-! ### Complex conjugation -/

theorem conj_hepF (β σ : ℝ) (ζ v : ℂ) :
    conj (hepF β σ ζ v) = hepF β σ (conj ζ) (conj v) := by
  simp only [hepF, ← exp_conj, map_sub, map_add, map_mul, map_div₀, map_neg, conj_ofReal,
    map_ofNat]

theorem conj_hepL (β σ : ℝ) (ℓ : ℂ) : conj (hepL β σ ℓ) = hepL β σ (conj ℓ) := by
  rw [hepL, hepL, ← integral_conj]
  simp only [conj_hepF, map_sub, conj_ofReal, exp_conj]

theorem conj_hepR (β σ : ℝ) (ζ a : ℂ) : conj (hepR β σ ζ a) = hepR β σ (conj ζ) (conj a) := by
  rw [hepR, hepR, ← integral_conj]
  simp only [conj_hepF, map_add, conj_ofReal]

theorem conj_hepM (β σ : ℝ) (ζ b a : ℂ) :
    conj (hepM β σ ζ b a) = hepM β σ (conj ζ) (conj b) (conj a) := by
  simp only [hepM, starPrimitive]
  rw [← intervalIntegral.intervalIntegral_conj]
  simp only [smul_eq_mul, map_mul, conj_hepF, map_add, map_sub, conj_ofReal]

theorem conj_hepP (β σ : ℝ) (ℓ : ℂ) : conj (hepP β σ ℓ) = hepP β σ (conj ℓ) := by
  simp only [hepP, map_add, conj_hepL, conj_hepM, conj_hepR, map_zero, exp_conj]

theorem conj_hepV (β σ : ℝ) (a ζ : ℂ) :
    conj (hepV β σ a ζ) = hepV β σ (conj a) (conj ζ) := by
  simp only [hepV, map_sub, conj_hepM, conj_hepR, map_zero]

end RiemannHilbert
