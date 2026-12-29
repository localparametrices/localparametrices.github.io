module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Cauchy transforms on the real line

`cauchyTransform f ζ = (2πi)⁻¹ ∫ f(s) / (s - ζ) ds`, for a function `f : ℝ → ℂ` and `ζ` off the real
axis, which is oriented from left to right.

## Main results

* `cauchyTransform_expansion`: the exact expansion in powers of `ζ⁻¹`, with remainder.
* `hasDerivAt_cauchyTransform`: the derivative is the transform of `f'`.
* `exists_cauchyTransform_boundary`: if `f` is Lipschitz and `f(s) = O(1 / (1 + s²))`, the transform
  is bounded, extends continuously to the real axis from both sides, and the two boundary values
  satisfy the Sokhotski-Plemelj formula `C₊ - C₋ = f`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Complex

/-- The Cauchy transform of a function on the real line, oriented from left to right. -/
noncomputable def cauchyTransform (f : ℝ → ℂ) (ζ : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ s : ℝ, f s / (s - ζ)

variable {f g : ℝ → ℂ} {ζ : ℂ}

theorem abs_im_le_norm_sub (s : ℝ) (ζ : ℂ) : |ζ.im| ≤ ‖(s : ℂ) - ζ‖ := by
  have := abs_im_le_norm ((s : ℂ) - ζ)
  simpa using this

theorem ofReal_sub_ne_zero (h : ζ.im ≠ 0) (s : ℝ) : (s : ℂ) - ζ ≠ 0 :=
  norm_pos_iff.1 ((abs_pos.2 h).trans_le (abs_im_le_norm_sub s ζ))

theorem integrable_div_sub_pow (hf : Integrable f) (h : ζ.im ≠ 0) (n : ℕ) :
    Integrable fun s : ℝ ↦ f s / (s - ζ) ^ n := by
  simp only [div_eq_mul_inv]
  have hc : Continuous fun s : ℝ ↦ (((s : ℂ) - ζ) ^ n)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun s ↦ pow_ne_zero _ (ofReal_sub_ne_zero h s)
  refine hf.mul_bdd (c := (|ζ.im| ^ n)⁻¹) hc.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [norm_inv, norm_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (abs_im_le_norm_sub s ζ) n)

theorem integrable_div_sub (hf : Integrable f) (h : ζ.im ≠ 0) :
    Integrable fun s : ℝ ↦ f s / (s - ζ) := by
  simpa using integrable_div_sub_pow hf h 1

/-! ### Algebraic properties -/

theorem cauchyTransform_add (hf : Integrable f) (hg : Integrable g) (h : ζ.im ≠ 0) :
    cauchyTransform (fun s ↦ f s + g s) ζ = cauchyTransform f ζ + cauchyTransform g ζ := by
  simp only [cauchyTransform, add_div]
  rw [integral_add (integrable_div_sub hf h) (integrable_div_sub hg h), mul_add]

theorem cauchyTransform_const_mul (c : ℂ) (f : ℝ → ℂ) (ζ : ℂ) :
    cauchyTransform (fun s ↦ c * f s) ζ = c * cauchyTransform f ζ := by
  simp only [cauchyTransform, mul_div_assoc]
  rw [integral_const_mul]; ring

/-- Multiplication by the variable. -/
theorem cauchyTransform_mul_id (hf : Integrable f) (h : ζ.im ≠ 0) :
    cauchyTransform (fun s ↦ s * f s) ζ =
      ζ * cauchyTransform f ζ + (2 * π * I)⁻¹ * ∫ s, f s := by
  have e : ∀ s : ℝ, s * f s / (s - ζ) = ζ * (f s / (s - ζ)) + f s := fun s ↦ by
    have := ofReal_sub_ne_zero h s
    field_simp; ring
  simp only [cauchyTransform, e]
  rw [integral_add ((integrable_div_sub hf h).const_mul ζ) hf, integral_const_mul]; ring

/-- The expansion at infinity, with an exact remainder. -/
theorem cauchyTransform_expansion (hf : ∀ j : ℕ, Integrable fun s : ℝ ↦ (s : ℂ) ^ j * f s)
    (h : ζ.im ≠ 0) (M : ℕ) : cauchyTransform f ζ =
      -(2 * π * I)⁻¹ * ∑ j ∈ Finset.range M, (∫ s : ℝ, (s : ℂ) ^ j * f s) * (ζ ^ (j + 1))⁻¹ +
        (ζ ^ M)⁻¹ * cauchyTransform (fun s ↦ (s : ℂ) ^ M * f s) ζ := by
  have h0 : ζ ≠ 0 := by rintro rfl; simp at h
  induction M with
  | zero => simp
  | succ M ih =>
    have e := cauchyTransform_mul_id (hf M) h
    have e1 : (fun s : ℝ ↦ (s : ℂ) * ((s : ℂ) ^ M * f s)) =
        fun s : ℝ ↦ (s : ℂ) ^ (M + 1) * f s := by
      funext s; ring
    rw [e1] at e
    rw [ih, e, Finset.sum_range_succ]
    field_simp
    ring

/-! ### Differentiability -/

theorem hasDerivAt_integral_div_sub (hf : Integrable f) (h : ζ.im ≠ 0) :
    HasDerivAt (fun ζ : ℂ ↦ ∫ s : ℝ, f s / (s - ζ)) (∫ s : ℝ, f s / (s - ζ) ^ 2) ζ := by
  have hpos : 0 < |ζ.im| := abs_pos.2 h
  have him : ∀ z ∈ Metric.ball ζ (|ζ.im| / 2), |ζ.im| / 2 ≤ |z.im| := fun z hz ↦ by
    have h1 : |(z - ζ).im| < |ζ.im| / 2 :=
      (abs_im_le_norm _).trans_lt (by simpa [dist_eq_norm] using hz)
    have h2 := abs_sub_abs_le_abs_sub ζ.im z.im
    rw [abs_sub_comm] at h2
    rw [sub_im] at h1
    linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (z : ℂ) (s : ℝ) ↦ f s / (s - z)) (F' := fun z s ↦ f s / (s - z) ^ 2)
    (bound := fun s ↦ ‖f s‖ * ((|ζ.im| / 2) ^ 2)⁻¹)
    (Metric.ball_mem_nhds ζ (half_pos hpos)) ?_ (integrable_div_sub hf h)
    (integrable_div_sub_pow hf h 2).aestronglyMeasurable (.of_forall fun s z hz ↦ ?_)
    (hf.norm.mul_const _) (.of_forall fun s z hz ↦ ?_)).2
  · filter_upwards [Metric.ball_mem_nhds ζ (half_pos hpos)] with z hz
    have : z.im ≠ 0 := abs_pos.1 ((half_pos hpos).trans_le (him z hz))
    exact (integrable_div_sub hf this).aestronglyMeasurable
  · rw [norm_div, norm_pow, div_eq_mul_inv]
    gcongr
    exact (him z hz).trans (abs_im_le_norm_sub s z)
  · have : z.im ≠ 0 := abs_pos.1 ((half_pos hpos).trans_le (him z hz))
    have h0 := ofReal_sub_ne_zero this s
    have h1 : HasDerivAt (fun z : ℂ ↦ (s : ℂ) - z) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (s : ℂ)
    refine ((h1.inv h0).const_mul (f s)).congr_deriv ?_
    field_simp

theorem differentiableAt_cauchyTransform (hf : Integrable f) (h : ζ.im ≠ 0) :
    DifferentiableAt ℂ (cauchyTransform f) ζ :=
  (hasDerivAt_integral_div_sub hf h).differentiableAt.const_mul _

/-- The derivative of a Cauchy transform is the Cauchy transform of the derivative. -/
theorem hasDerivAt_cauchyTransform {f' : ℝ → ℂ} (hd : ∀ s, HasDerivAt f (f' s) s)
    (hf : Integrable f) (hf' : Integrable f') (h : ζ.im ≠ 0) :
    HasDerivAt (cauchyTransform f) (cauchyTransform f' ζ) ζ := by
  refine ((hasDerivAt_integral_div_sub hf h).const_mul (2 * π * I)⁻¹).congr_deriv ?_
  rw [cauchyTransform]
  congr 1
  have hv : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ ((s : ℂ) - ζ)⁻¹) (-(((s : ℂ) - ζ) ^ 2)⁻¹) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - ζ) 1 s := (hasDerivAt_id s).ofReal_comp.sub_const ζ
    refine (h1.inv (ofReal_sub_ne_zero h s)).congr_deriv ?_
    rw [neg_div, one_div]
  have i1 := integrable_div_sub_pow hf h 2
  have i2 := integrable_div_sub hf' h
  have i3 := integrable_div_sub hf h
  simp only [div_eq_mul_inv] at i1 i2 i3 ⊢
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (u' := f')
    (v := fun s : ℝ ↦ ((s : ℂ) - ζ)⁻¹) (v' := fun s : ℝ ↦ -(((s : ℂ) - ζ) ^ 2)⁻¹)
    (fun s _ ↦ hd s) (fun s _ ↦ hv s) (by simpa [Pi.mul_def] using i1.neg) i2 i3
  simp only [mul_neg, integral_neg] at this
  exact neg_injective this

/-! ### Symmetries -/

theorem cauchyTransform_neg (f : ℝ → ℂ) (ζ : ℂ) :
    cauchyTransform f (-ζ) = -cauchyTransform (fun s ↦ f (-s)) ζ := by
  rw [cauchyTransform, cauchyTransform, ← mul_neg, ← integral_neg,
    ← integral_neg_eq_self (fun s : ℝ ↦ f s / (s - -ζ))]
  congr 2
  funext s
  rw [← div_neg]; congr 1; push_cast; ring

theorem cauchyTransform_conj (f : ℝ → ℂ) (ζ : ℂ) :
    cauchyTransform f (starRingEnd ℂ ζ) =
      -starRingEnd ℂ (cauchyTransform (fun s ↦ starRingEnd ℂ (f s)) ζ) := by
  simp only [cauchyTransform, map_mul, ← integral_conj, map_div₀, map_sub, conj_ofReal, conj_conj,
    map_inv₀, conj_I, map_ofNat]
  rw [mul_neg, inv_neg, neg_mul, neg_neg]

/-! ### Boundary values -/

/-- `∫ exp (-y²u²) / (1 + u²) du`, which tends to `π` as `y → 0`. -/
noncomputable def poissonGauss (y : ℝ) : ℝ := ∫ u : ℝ, Real.exp (-(y * u) ^ 2) * (1 + u ^ 2)⁻¹

private theorem poissonGauss_bound (y u : ℝ) :
    ‖Real.exp (-(y * u) ^ 2) * (1 + u ^ 2)⁻¹‖ ≤ (1 + u ^ 2)⁻¹ := by
  have h : 0 < (1 + u ^ 2)⁻¹ := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left h.le (Real.exp_le_one_iff.2 (by linarith [sq_nonneg (y * u)]))

theorem continuous_poissonGauss : Continuous poissonGauss :=
  continuous_of_dominated (fun y ↦ Continuous.aestronglyMeasurable (by
      have : ∀ u : ℝ, 1 + u ^ 2 ≠ 0 := fun u ↦ by positivity
      fun_prop (disch := assumption)))
    (fun y ↦ .of_forall (poissonGauss_bound y)) integrable_inv_one_add_sq
    (.of_forall fun u ↦ by fun_prop)

theorem poissonGauss_zero : poissonGauss 0 = π := by
  simp [poissonGauss, integral_univ_inv_one_add_sq]

theorem abs_poissonGauss_le (y : ℝ) : |poissonGauss y| ≤ π := by
  rw [← integral_univ_inv_one_add_sq]
  exact norm_integral_le_of_norm_le integrable_inv_one_add_sq (.of_forall (poissonGauss_bound y))

theorem integrable_gauss : Integrable fun t : ℝ ↦ ((Real.exp (-t ^ 2) : ℝ) : ℂ) := by
  have := (integrable_exp_neg_mul_sq one_pos).ofReal (𝕜 := ℂ)
  simpa using this

private theorem integral_gauss_div {y : ℝ} (hy : y ≠ 0) :
    ∫ t : ℝ, ((Real.exp (-t ^ 2) : ℝ) : ℂ) / (t - y * I) = (|y| / y * poissonGauss y : ℝ) * I := by
  have h1 : (y * I : ℂ).im ≠ 0 := by simpa using hy
  have h2 : (-(y * I) : ℂ).im ≠ 0 := by simpa using hy
  set G := ∫ t : ℝ, ((Real.exp (-t ^ 2) : ℝ) : ℂ) / (t - y * I)
  have e1 : G = -∫ t : ℝ, ((Real.exp (-t ^ 2) : ℝ) : ℂ) / (t - -(y * I)) := by
    rw [← integral_neg]
    refine ((integral_neg_eq_self (fun t : ℝ ↦ ((Real.exp (-t ^ 2) : ℝ) : ℂ) / (t - y * I))
      volume).symm).trans (integral_congr_ae (.of_forall fun t ↦ ?_))
    simp only [neg_sq]
    rw [← div_neg]; congr 1; push_cast; ring
  have e2 : 2 * G = ∫ t : ℝ, 2 * I * ((Real.exp (-t ^ 2) * (y / (t ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
    rw [two_mul]
    nth_rw 2 [e1]
    rw [← sub_eq_add_neg, ← integral_sub (integrable_div_sub integrable_gauss h1)
      (integrable_div_sub integrable_gauss h2)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have a1 := ofReal_sub_ne_zero h1 t
    have a2 := ofReal_sub_ne_zero h2 t
    have a3 : (t : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
      have : t ^ 2 + y ^ 2 ≠ 0 := by positivity
      exact_mod_cast this
    simp only [ofReal_mul, ofReal_div, ofReal_add, ofReal_pow]
    rw [div_sub_div _ _ a1 a2, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (mul_ne_zero a1 a2) a3]
    linear_combination (2 * (Real.exp (-t ^ 2) : ℂ) * y ^ 3 * I) * I_sq
  have e3 : ∫ t : ℝ, Real.exp (-t ^ 2) * (y / (t ^ 2 + y ^ 2)) = |y| / y * poissonGauss y := by
    have h := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ Real.exp (-t ^ 2) * (y / (t ^ 2 + y ^ 2))) y
    have h3 : ∫ u : ℝ, Real.exp (-(y * u) ^ 2) * (y / ((y * u) ^ 2 + y ^ 2)) =
        y⁻¹ * poissonGauss y := by
      rw [poissonGauss, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      have : 1 + u ^ 2 ≠ 0 := by positivity
      have : (y * u) ^ 2 + y ^ 2 ≠ 0 := by positivity
      simp only
      field_simp
      ring
    rw [h3, abs_inv, smul_eq_mul] at h
    have : |y| ≠ 0 := abs_ne_zero.2 hy
    field_simp at h ⊢
    linear_combination -h
  rw [integral_const_mul, integral_complex_ofReal, e3] at e2
  linear_combination e2 / 2

/-- Lipschitz functions with quadratic decay, with one constant for both properties. -/
def IsCauchyDensity (f : ℝ → ℂ) (K : ℝ) : Prop :=
  (∀ s, ‖f s‖ ≤ K * (1 + s ^ 2)⁻¹) ∧ ∀ s t, ‖f s - f t‖ ≤ K * |s - t|

namespace IsCauchyDensity

variable {K : ℝ}

theorem nonneg (h : IsCauchyDensity f K) : 0 ≤ K := by
  have := (norm_nonneg _).trans (h.1 0)
  simpa using this

theorem norm_le (h : IsCauchyDensity f K) (s : ℝ) : ‖f s‖ ≤ K :=
  (h.1 s).trans (mul_le_of_le_one_right h.nonneg (inv_le_one_of_one_le₀ (by nlinarith)))

theorem continuous (h : IsCauchyDensity f K) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨K, h.nonneg⟩) fun s t ↦ by
    rw [dist_eq_norm, Real.dist_eq]; exact h.2 s t).continuous

theorem integrable (h : IsCauchyDensity f K) : Integrable f :=
  (integrable_inv_one_add_sq.const_mul K).mono' h.continuous.aestronglyMeasurable (.of_forall h.1)

/-- The numerator left after subtracting a Gaussian. -/
private noncomputable def num (f : ℝ → ℂ) (x t : ℝ) : ℂ := f (x + t) - f x * (Real.exp (-t ^ 2) : ℝ)

/-- The part of the Cauchy transform which is continuous across the axis. -/
private noncomputable def reg (f : ℝ → ℂ) (ζ : ℂ) : ℂ := ∫ t : ℝ, num f ζ.re t / (t - ζ.im * I)

private theorem num_le (h : IsCauchyDensity f K) (x t : ℝ) (y : ℝ) :
    ‖num f x t / (t - y * I)‖ ≤ 5 * K * (1 + t ^ 2)⁻¹ + K * (1 + (x + t) ^ 2)⁻¹ := by
  have hK := h.nonneg
  have hp : 0 < (1 + t ^ 2)⁻¹ := by positivity
  have hq : 0 < (1 + (x + t) ^ 2)⁻¹ := by positivity
  have hexp : Real.exp (-t ^ 2) ≤ (1 + t ^ 2)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (t ^ 2)])
  have hden : |t| ≤ ‖(t : ℂ) - y * I‖ := by
    have := abs_re_le_norm ((t : ℂ) - y * I)
    simpa using this
  rw [norm_div]
  rcases le_or_gt 1 |t| with ht | ht
  · have h1 : ‖num f x t‖ ≤ K * (1 + (x + t) ^ 2)⁻¹ + K * (1 + t ^ 2)⁻¹ := by
      refine (norm_sub_le _ _).trans (add_le_add (h.1 _) ?_)
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (h.norm_le x) hexp (Real.exp_pos _).le hK
    refine (div_le_self (norm_nonneg _) (ht.trans hden)).trans (h1.trans ?_)
    nlinarith [mul_nonneg hK hp.le]
  · rcases eq_or_ne t 0 with rfl | h0
    · have : num f x 0 = 0 := by simp [num]
      rw [this, norm_zero, zero_div]; positivity
    have h0' : 0 < |t| := abs_pos.2 h0
    have h1 : ‖num f x t‖ ≤ 2 * K * |t| := by
      have e : num f x t = (f (x + t) - f x) + f x * ((1 - Real.exp (-t ^ 2) : ℝ) : ℂ) := by
        rw [num]; push_cast; ring
      have h2 := h.2 (x + t) x
      rw [add_sub_cancel_left] at h2
      have h3 : 1 - Real.exp (-t ^ 2) ≤ |t| := by
        have h4 := Real.add_one_le_exp (-t ^ 2)
        have h5 : t ^ 2 ≤ |t| := by rw [← sq_abs]; nlinarith
        linarith
      have h6 : 0 ≤ 1 - Real.exp (-t ^ 2) := by
        have := Real.exp_le_one_iff.2 (show -t ^ 2 ≤ 0 by nlinarith [sq_nonneg t])
        linarith
      have h7 : ‖f x * ((1 - Real.exp (-t ^ 2) : ℝ) : ℂ)‖ ≤ K * |t| := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg h6]
        exact mul_le_mul (h.norm_le x) h3 h6 hK
      rw [e]
      linarith [norm_add_le (f (x + t) - f x) (f x * ((1 - Real.exp (-t ^ 2) : ℝ) : ℂ))]
    have h2 : ‖num f x t‖ / ‖(t : ℂ) - y * I‖ ≤ 2 * K := by
      rw [div_le_iff₀ (h0'.trans_le hden)]
      exact h1.trans (mul_le_mul_of_nonneg_left hden (by positivity))
    have h3 : 1 / 2 ≤ (1 + t ^ 2)⁻¹ := by
      rw [one_div]
      refine inv_anti₀ (by positivity) ?_
      have : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith
      linarith
    nlinarith [mul_nonneg hK hq.le, mul_le_mul_of_nonneg_left h3 hK]

private theorem integrable_shift (x : ℝ) : Integrable fun t : ℝ ↦ (1 + (x + t) ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.comp_add_left x

private theorem measurable_num (h : IsCauchyDensity f K) (x y : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ num f x t / (t - y * I)) := by
  have := h.continuous
  have h1 : Continuous (num f x) := by unfold num; fun_prop
  exact (h1.measurable.div (by fun_prop)).aestronglyMeasurable

private theorem norm_reg_le (h : IsCauchyDensity f K) (ζ : ℂ) : ‖reg f ζ‖ ≤ 6 * K * π := by
  have i := (integrable_inv_one_add_sq.const_mul (5 * K)).add
    ((integrable_shift ζ.re).const_mul K)
  refine (norm_integral_le_of_norm_le i (.of_forall fun t ↦ h.num_le _ t _)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_inv_one_add_sq.const_mul (5 * K))
    ((integrable_shift ζ.re).const_mul K), integral_const_mul, integral_const_mul,
    integral_add_left_eq_self (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) ζ.re, integral_univ_inv_one_add_sq]
  ring

private theorem continuous_reg (h : IsCauchyDensity f K) : Continuous (reg f) := by
  have hK := h.nonneg
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  refine continuousAt_of_dominated (.of_forall fun ζ ↦ h.measurable_num ζ.re ζ.im)
    (bound := fun t ↦ (5 * K + K * (2 * (1 + (|z.re| + 1) ^ 2))) * (1 + t ^ 2)⁻¹) ?_
    (integrable_inv_one_add_sq.const_mul _) ?_
  · filter_upwards [Metric.ball_mem_nhds z one_pos] with ζ hζ
    refine .of_forall fun t ↦ (h.num_le ζ.re t ζ.im).trans ?_
    have h1 : |ζ.re| ≤ |z.re| + 1 := by
      have h2 : |(ζ - z).re| < 1 := (abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hζ)
      have h3 := abs_sub_abs_le_abs_sub ζ.re z.re
      rw [sub_re] at h2
      linarith
    have h2 : ζ.re ^ 2 ≤ (|z.re| + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (1 + (ζ.re + t) ^ 2)⁻¹ ≤ 2 * (1 + (|z.re| + 1) ^ 2) * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : 1 + t ^ 2 ≤ 2 * (1 + ζ.re ^ 2) * (1 + (ζ.re + t) ^ 2) := by
        nlinarith [sq_nonneg (2 * ζ.re + t), mul_nonneg (sq_nonneg ζ.re) (sq_nonneg (ζ.re + t))]
      have h5 : 0 < 1 + (ζ.re + t) ^ 2 := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hK]
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
    have h0 : (t : ℂ) - z.im * I ≠ 0 := fun h0 ↦ ht (by simpa using congrArg re h0)
    have := h.continuous
    have h1 : Continuous fun ζ : ℂ ↦ num f ζ.re t := by unfold num; fun_prop
    exact h1.continuousAt.div (by fun_prop) h0

private theorem integral_eq (h : IsCauchyDensity f K) (hζ : ζ.im ≠ 0) :
    ∫ s : ℝ, f s / (s - ζ) =
      reg f ζ + f ζ.re * ((|ζ.im| / ζ.im * poissonGauss ζ.im : ℝ) * I) := by
  have h1 : (ζ.im * I : ℂ).im ≠ 0 := by simpa using hζ
  have i1 : Integrable fun t : ℝ ↦ num f ζ.re t / (t - ζ.im * I) :=
    integrable_div_sub ((h.integrable.comp_add_left ζ.re).sub (integrable_gauss.const_mul _)) h1
  rw [← integral_gauss_div hζ, reg, ← integral_const_mul,
    ← integral_add i1 ((integrable_div_sub integrable_gauss h1).const_mul _),
    ← integral_add_left_eq_self (fun s : ℝ ↦ f s / (s - ζ)) ζ.re]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have e : ((ζ.re + t : ℝ) : ℂ) - ζ = t - ζ.im * I := by
    apply Complex.ext <;> simp
  simp only [e, num]
  rw [← mul_div_assoc, ← add_div]; congr 1; ring

end IsCauchyDensity

/-- **Sokhotski-Plemelj formula.** The Cauchy transform of a Lipschitz function with quadratic decay
is bounded and has continuous extensions `U`, `L` from the two half-planes to the whole plane, and
`U - L = f` on the axis. -/
theorem exists_cauchyTransform_boundary {K : ℝ} (h : IsCauchyDensity f K) :
    ∃ U L : ℂ → ℂ, Continuous U ∧ Continuous L ∧
      (∀ ζ, 0 < ζ.im → cauchyTransform f ζ = U ζ) ∧ (∀ ζ, ζ.im < 0 → cauchyTransform f ζ = L ζ) ∧
      (∀ x : ℝ, U x - L x = f x) ∧ ∀ ζ, ‖U ζ‖ ≤ 4 * K ∧ ‖L ζ‖ ≤ 4 * K := by
  have hK := h.nonneg
  have hc := h.continuous
  have hr := h.continuous_reg
  have hg := continuous_poissonGauss
  have hπ := Real.pi_pos
  have key : ∀ (ε : ℝ), |ε| = 1 → ∀ ζ : ℂ, ‖(2 * π * I : ℂ)⁻¹ *
      (IsCauchyDensity.reg f ζ + f ζ.re * ((ε * poissonGauss ζ.im : ℝ) * I))‖ ≤ 4 * K := by
    intro ε hε ζ
    have h1 : ‖(f ζ.re * ((ε * poissonGauss ζ.im : ℝ) * I))‖ ≤ K * π := by
      rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, hε, one_mul]
      exact mul_le_mul (h.norm_le _) (abs_poissonGauss_le _) (abs_nonneg _) hK
    have h2 := (norm_add_le _ _).trans (add_le_add (h.norm_reg_le ζ) h1)
    rw [norm_mul, norm_inv]
    have h3 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos hπ]
    rw [h3, inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hK hπ.le]
  refine ⟨fun ζ ↦ (2 * π * I : ℂ)⁻¹ *
      (IsCauchyDensity.reg f ζ + f ζ.re * ((1 * poissonGauss ζ.im : ℝ) * I)),
    fun ζ ↦ (2 * π * I : ℂ)⁻¹ *
      (IsCauchyDensity.reg f ζ + f ζ.re * ((-1 * poissonGauss ζ.im : ℝ) * I)),
    by fun_prop, by fun_prop, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, fun x ↦ ?_, fun ζ ↦
      ⟨key 1 (by simp) ζ, key (-1) (by simp) ζ⟩⟩
  · rw [cauchyTransform, h.integral_eq hζ.ne', abs_of_pos hζ, div_self hζ.ne']
  · rw [cauchyTransform, h.integral_eq hζ.ne, abs_of_neg hζ, neg_div, div_self hζ.ne]
  · have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    have := I_ne_zero
    simp only [ofReal_re, ofReal_im, poissonGauss_zero]
    push_cast
    field_simp
    ring

end Complex
