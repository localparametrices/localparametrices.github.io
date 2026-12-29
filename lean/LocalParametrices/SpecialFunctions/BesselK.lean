module

public import LocalParametrices.SpecialFunctions.Powers
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Modified Bessel functions

`Complex.besselI a x = (x/2)^a F₀₁(a+1; (x/2)²)` [DLMF 10.25.2] is defined with Mathlib's
regularized hypergeometric function. `Complex.besselK ν w`, for real `ν`, is defined by the
Laplace-type integral
`√π (2w)^(-ν) e^(-w) / Γ(ν+1/2) ∫₀^∞ e^(-p) p^(ν-1/2) (2w+p)^(ν-1/2) dp` [DLMF 10.32.8], with `|ν|`
in place of `ν`. We work in the sector `besselSector`, which contains `|arg w| ≤ 2π/3`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Complex

/-! ### The sector -/

/-- The open sector `re w > -(3/4) ‖w‖`, slightly larger than `|arg w| ≤ 2π/3`. -/
def besselSector : Set ℂ := {w | -(3 / 4) * ‖w‖ < w.re}

theorem isOpen_besselSector : IsOpen besselSector :=
  isOpen_lt (continuous_const.mul continuous_norm) continuous_re

theorem ne_zero_of_mem_besselSector {w : ℂ} (h : w ∈ besselSector) : w ≠ 0 := by
  rintro rfl
  change -(3 / 4) * ‖(0 : ℂ)‖ < (0 : ℂ).re at h
  simp at h

theorem mem_besselSector_of_re_pos {w : ℂ} (h : 0 < w.re) : w ∈ besselSector := by
  change -(3 / 4) * ‖w‖ < w.re
  nlinarith [norm_nonneg w]

theorem norm_sq_two_mul_add (w : ℂ) (p : ℝ) :
    ‖2 * w + p‖ ^ 2 = 4 * ‖w‖ ^ 2 + 4 * p * w.re + p ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp; ring

theorem norm_le_norm_two_mul_add {w : ℂ} (h : w ∈ besselSector) {p : ℝ} (hp : 0 ≤ p) :
    ‖w‖ ≤ ‖2 * w + p‖ := by
  change -(3 / 4) * ‖w‖ < w.re at h
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_two_mul_add]
  nlinarith [mul_le_mul_of_nonneg_left h.le hp, sq_nonneg (p - 3 / 2 * ‖w‖)]

theorem two_mul_add_mem_slitPlane {w : ℂ} (h : w ∈ besselSector) {p : ℝ} (hp : 0 ≤ p) :
    2 * w + p ∈ slitPlane := by
  change -(3 / 4) * ‖w‖ < w.re at h
  by_cases him : w.im = 0
  · left
    have h1 : ‖w‖ = |w.re| := by
      rw [← re_add_im w, him]; simp
    have : 0 < w.re := by
      by_contra! hre
      rw [h1, abs_of_nonpos hre] at h; linarith
    simp; linarith
  · right; simpa using him

theorem mem_slitPlane_of_mem_besselSector {w : ℂ} (h : w ∈ besselSector) : w ∈ slitPlane := by
  have h1 := two_mul_add_mem_slitPlane h le_rfl
  rw [mem_slitPlane_iff] at h1 ⊢
  simpa using h1

/-! ### The Laplace-type integral -/

/-- The integral `∫₀^∞ e^(-p) p^a (2w+p)^b dp`. -/
noncomputable def besselLaplace (a b : ℝ) (w : ℂ) : ℂ :=
  ∫ p in Ioi (0 : ℝ), ((Real.exp (-p) * p ^ a : ℝ) : ℂ) * (2 * w + p) ^ (b : ℂ)

theorem exists_one_add_rpow_le (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → (1 + p) ^ B ≤ C * Real.exp (p / 2) := by
  obtain ⟨n, hn⟩ := exists_nat_ge B
  refine ⟨2 ^ n * n.factorial * Real.exp (1 / 2), by positivity, fun p hp ↦ ?_⟩
  have h1 : (1 + p) ^ B ≤ (1 + p) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hn
  have h2 := Real.pow_div_factorial_le_exp ((1 + p) / 2) (by linarith) n
  rw [div_pow, div_div, div_le_iff₀ (by positivity), show (1 + p) / 2 = 1 / 2 + p / 2 by ring,
    Real.exp_add] at h2
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := by ring

theorem rpow_le_of_mem_Icc {x m M : ℝ} (hm : 0 < m) (h1 : m ≤ x) (h2 : x ≤ M) (b : ℝ) :
    x ^ b ≤ m ^ (-|b|) + M ^ |b| := by
  have hx : 0 < x := hm.trans_le h1
  have hM : 0 < M := hx.trans_le h2
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    have := Real.rpow_le_rpow hx.le h2 hb
    have := Real.rpow_nonneg hm.le (-b)
    linarith
  · rw [abs_of_nonpos hb, neg_neg]
    have := Real.rpow_le_rpow_of_nonpos hm h1 hb
    have := Real.rpow_nonneg hM.le (-b)
    linarith

theorem exists_norm_besselLaplace_integrand_le (a b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ besselSector,
    ∀ p : ℝ, 0 < p → ‖((Real.exp (-p) * p ^ a : ℝ) : ℂ) * (2 * w + p) ^ (b : ℂ)‖ ≤
      C * (‖w‖ ^ (-|b|) + (1 + 2 * ‖w‖) ^ |b|) * (p ^ a * Real.exp (-(1 / 2) * p)) := by
  obtain ⟨C, hC0, hC⟩ := exists_one_add_rpow_le |b|
  refine ⟨max 1 C, by positivity, fun w hw p hp ↦ ?_⟩
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (ne_zero_of_mem_besselSector hw)
  have h1 := norm_le_norm_two_mul_add hw hp.le
  have h2 : ‖2 * w + p‖ ≤ (1 + 2 * ‖w‖) * (1 + p) := by
    calc _ ≤ ‖2 * w‖ + ‖(p : ℂ)‖ := norm_add_le _ _
      _ = 2 * ‖w‖ + p := by rw [norm_mul, norm_real, Real.norm_of_nonneg hp.le]; simp
      _ ≤ _ := by nlinarith
  have h3 := rpow_le_of_mem_Icc hw0 h1 h2 b
  rw [Real.mul_rpow (by positivity) (by positivity)] at h3
  have h4 := hC p hp.le
  have he : 1 ≤ Real.exp (p / 2) := Real.one_le_exp (by positivity)
  have hpa : 0 ≤ p ^ a := Real.rpow_nonneg hp.le a
  have hx : 0 ≤ ‖w‖ ^ (-|b|) := by positivity
  have hy : 0 ≤ (1 + 2 * ‖w‖) ^ |b| := by positivity
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_cpow_real]
  have h5 : ‖2 * w + p‖ ^ b ≤ max 1 C * (‖w‖ ^ (-|b|) + (1 + 2 * ‖w‖) ^ |b|) *
      Real.exp (p / 2) := by
    calc _ ≤ _ := h3
      _ ≤ ‖w‖ ^ (-|b|) * (max 1 C * Real.exp (p / 2)) +
          (1 + 2 * ‖w‖) ^ |b| * (max 1 C * Real.exp (p / 2)) := by
        gcongr
        · have : 1 ≤ max 1 C * Real.exp (p / 2) := by
            nlinarith [le_max_left 1 C]
          nlinarith
        · exact h4.trans (by gcongr; exact le_max_right _ _)
      _ = _ := by ring
  have h6 : Real.exp (-p) * Real.exp (p / 2) = Real.exp (-(1 / 2) * p) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ Real.exp (-p) * p ^ a * (max 1 C * (‖w‖ ^ (-|b|) + (1 + 2 * ‖w‖) ^ |b|) *
      Real.exp (p / 2)) := by gcongr
    _ = _ := by rw [← h6]; ring

theorem integrableOn_rpow_mul_exp_half {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun p : ℝ ↦ p ^ a * Real.exp (-(1 / 2) * p)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) ha one_pos (b := 1 / 2) (by norm_num)

theorem aestronglyMeasurable_besselLaplace (a b : ℝ) {w : ℂ} (hw : w ∈ besselSector) :
    AEStronglyMeasurable (fun p : ℝ ↦ ((Real.exp (-p) * p ^ a : ℝ) : ℂ) * (2 * w + p) ^ (b : ℂ))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ContinuousAt.continuousWithinAt ?_)
    measurableSet_Ioi
  have hp' : (p : ℝ) ≠ 0 := (show 0 < p from hp).ne'
  have h1 : ContinuousAt (fun p : ℝ ↦ (2 * w + p : ℂ) ^ (b : ℂ)) p :=
    ContinuousAt.cpow (by fun_prop) (by fun_prop) (two_mul_add_mem_slitPlane hw (le_of_lt hp))
  have h2 : ContinuousAt (fun p : ℝ ↦ p ^ a) p := Real.continuousAt_rpow_const _ _ (Or.inl hp')
  have h3 : ContinuousAt (fun p : ℝ ↦ ((Real.exp (-p) * p ^ a : ℝ) : ℂ)) p :=
    continuous_ofReal.continuousAt.comp
      ((by fun_prop : ContinuousAt (fun p ↦ Real.exp (-p)) p).mul h2)
  exact h3.mul h1

theorem integrableOn_besselLaplace {a : ℝ} (ha : -1 < a) (b : ℝ) {w : ℂ} (hw : w ∈ besselSector) :
    IntegrableOn (fun p : ℝ ↦ ((Real.exp (-p) * p ^ a : ℝ) : ℂ) * (2 * w + p) ^ (b : ℂ))
      (Ioi 0) := by
  obtain ⟨C, -, hC⟩ := exists_norm_besselLaplace_integrand_le a b
  exact ((integrableOn_rpow_mul_exp_half ha).const_mul _).mono'
    (aestronglyMeasurable_besselLaplace a b hw)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun p hp ↦ hC w hw p hp))

theorem hasDerivAt_besselLaplace {a : ℝ} (ha : -1 < a) (b : ℝ) {w : ℂ} (hw : w ∈ besselSector) :
    HasDerivAt (besselLaplace a b) (2 * b * besselLaplace a (b - 1) w) w := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselLaplace_integrand_le a (b - 1)
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (ne_zero_of_mem_besselSector hw)
  set s : Set ℂ := besselSector ∩ {z | ‖w‖ / 2 < ‖z‖ ∧ ‖z‖ < 2 * ‖w‖}
  have hs : s ∈ 𝓝 w := inter_mem (isOpen_besselSector.mem_nhds hw)
    (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds
      ⟨show ‖w‖ / 2 < ‖w‖ by linarith, show ‖w‖ < 2 * ‖w‖ by linarith⟩)
  set K : ℝ := ‖2 * (b : ℂ)‖ * (C * ((‖w‖ / 2) ^ (-|b - 1|) + (1 + 2 * (2 * ‖w‖)) ^ |b - 1|))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (w : ℂ) (p : ℝ) ↦ ((Real.exp (-p) * p ^ a : ℝ) : ℂ) * (2 * w + p) ^ (b : ℂ))
    (F' := fun (w : ℂ) (p : ℝ) ↦
      2 * (b : ℂ) * (((Real.exp (-p) * p ^ a : ℝ) : ℂ) * (2 * w + p) ^ ((b - 1 : ℝ) : ℂ)))
    (bound := fun p ↦ K * (p ^ a * Real.exp (-(1 / 2) * p))) hs
    (by filter_upwards [hs] with z hz using aestronglyMeasurable_besselLaplace a b hz.1)
    (integrableOn_besselLaplace ha b hw)
    ((aestronglyMeasurable_besselLaplace a (b - 1) hw).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun p hp z hz ↦ ?_))
    ((integrableOn_rpow_mul_exp_half ha).const_mul K)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun p hp z hz ↦ ?_))).2
  · rw [integral_const_mul] at h
    exact h
  · rw [norm_mul]
    have h1 := hC z hz.1 p hp
    obtain ⟨-, h2, h3⟩ := hz
    have hpa : 0 ≤ p ^ a := Real.rpow_nonneg (le_of_lt hp) a
    have h4 : ‖z‖ ^ (-|b - 1|) ≤ (‖w‖ / 2) ^ (-|b - 1|) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h2.le (by simp)
    have h5 : (1 + 2 * ‖z‖) ^ |b - 1| ≤ (1 + 2 * (2 * ‖w‖)) ^ |b - 1| := by gcongr
    calc _ ≤ ‖2 * (b : ℂ)‖ * (C * (‖z‖ ^ (-|b - 1|) + (1 + 2 * ‖z‖) ^ |b - 1|) *
          (p ^ a * Real.exp (-(1 / 2) * p))) := by gcongr
      _ ≤ ‖2 * (b : ℂ)‖ * (C * ((‖w‖ / 2) ^ (-|b - 1|) + (1 + 2 * (2 * ‖w‖)) ^ |b - 1|) *
          (p ^ a * Real.exp (-(1 / 2) * p))) := by gcongr
      _ = _ := by ring
  · have h1 : HasDerivAt (fun z : ℂ ↦ 2 * z + p) 2 z := by
      simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).add_const (p : ℂ)
    have h2 := (h1.cpow_const (c := (b : ℂ))
      (two_mul_add_mem_slitPlane hz.1 (le_of_lt hp))).const_mul ((Real.exp (-p) * p ^ a : ℝ) : ℂ)
    refine h2.congr_deriv ?_
    push_cast; ring

/-- The algebraic identity `p = (2w + p) - 2w` inside the integral. -/
theorem besselLaplace_add_one_left {a : ℝ} (ha : -1 < a) (b : ℝ) {w : ℂ} (hw : w ∈ besselSector) :
    besselLaplace (a + 1) b w = besselLaplace a (b + 1) w - 2 * w * besselLaplace a b w := by
  simp only [besselLaplace]
  rw [← integral_const_mul, ← integral_sub (integrableOn_besselLaplace ha (b + 1) hw)
    ((integrableOn_besselLaplace ha b hw).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ ?_
  have h0 : (2 * w + p : ℂ) ≠ 0 :=
    slitPlane_ne_zero (two_mul_add_mem_slitPlane hw (le_of_lt hp))
  have h1 : p ^ (a + 1) = p ^ a * p := Real.rpow_add_one (show 0 < p from hp).ne' a
  have h2 : (2 * w + p : ℂ) ^ ((b + 1 : ℝ) : ℂ) = (2 * w + p) ^ (b : ℂ) * (2 * w + p) := by
    push_cast; rw [cpow_add _ _ h0, cpow_one]
  simp only [h1, h2]
  push_cast; ring

/-- Integration by parts. -/
theorem besselLaplace_by_parts {a : ℝ} (ha : -1 < a) (b : ℝ) {w : ℂ} (hw : w ∈ besselSector) :
    besselLaplace (a + 1) b w =
      (a + 1) * besselLaplace a b w + b * besselLaplace (a + 1) (b - 1) w := by
  have ha1 : -1 < a + 1 := by linarith
  set f : ℝ → ℂ := fun p ↦ ((Real.exp (-p) * p ^ (a + 1) : ℝ) : ℂ) * (2 * w + p) ^ (b : ℂ)
  have hd : ∀ p ∈ Ioi (0 : ℝ), HasDerivAt f
      ((-(((Real.exp (-p) * p ^ (a + 1) : ℝ) : ℂ) * (2 * w + p) ^ (b : ℂ)) +
        (a + 1) * (((Real.exp (-p) * p ^ a : ℝ) : ℂ) * (2 * w + p) ^ (b : ℂ))) +
        b * (((Real.exp (-p) * p ^ (a + 1) : ℝ) : ℂ) * (2 * w + p) ^ ((b - 1 : ℝ) : ℂ))) p := by
    intro p hp
    have hp0 : p ≠ 0 := (show 0 < p from hp).ne'
    have h1 : HasDerivAt (fun p : ℝ ↦ Real.exp (-p) * p ^ (a + 1))
        (-Real.exp (-p) * p ^ (a + 1) + Real.exp (-p) * ((a + 1) * p ^ a)) p := by
      have e1 : HasDerivAt (fun p : ℝ ↦ Real.exp (-p)) (-Real.exp (-p)) p := by
        simpa using (hasDerivAt_neg p).exp
      have e2 := Real.hasDerivAt_rpow_const (x := p) (p := a + 1) (Or.inl hp0)
      rw [add_sub_cancel_right] at e2
      exact e1.mul e2
    have h2 : HasDerivAt (fun z : ℂ ↦ 2 * w + z) 1 (p : ℂ) := (hasDerivAt_id _).const_add (2 * w)
    have h3 := h2.cpow_const (c := (b : ℂ)) (two_mul_add_mem_slitPlane hw (le_of_lt hp))
    refine (h1.ofReal_comp.mul h3.comp_ofReal).congr_deriv ?_
    push_cast; ring
  have i1 := integrableOn_besselLaplace ha1 b hw
  have i2 := (integrableOn_besselLaplace ha b hw).const_mul ((a : ℂ) + 1)
  have i3 := (integrableOn_besselLaplace ha1 (b - 1) hw).const_mul (b : ℂ)
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    have h1 : ContinuousAt (fun p : ℝ ↦ p ^ (a + 1)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
    have h2 : ContinuousAt (fun p : ℝ ↦ (2 * w + p : ℂ) ^ (b : ℂ)) 0 :=
      ContinuousAt.cpow (by fun_prop) (by fun_prop) (two_mul_add_mem_slitPlane hw le_rfl)
    exact ((continuous_ofReal.continuousAt.comp
      ((by fun_prop :
      ContinuousAt (fun p ↦ Real.exp (-p)) 0).mul h1)).mul h2).continuousWithinAt
  have ht : Tendsto f atTop (𝓝 0) := by
    obtain ⟨C, -, hC⟩ := exists_norm_besselLaplace_integrand_le (a + 1) b
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + 1) (1 / 2) (by norm_num)
    have h2 := h1.const_mul (C * (‖w‖ ^ (-|b|) + (1 + 2 * ‖w‖) ^ |b|))
    rw [mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop 0] with p hp using hC w hw p hp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd ((i1.neg.add i2).add i3) ht
  have h0 : f 0 = 0 := by simp [f, Real.zero_rpow (by linarith : a + 1 ≠ 0)]
  have e := integral_add (i1.neg.add i2) i3
  have e2 := integral_add i1.neg i2
  simp only [Pi.add_apply, Pi.neg_apply] at e e2 h
  rw [e, e2, integral_neg, integral_const_mul, integral_const_mul, h0] at h
  simp only [besselLaplace]
  linear_combination -h

/-! ### Limits at zero -/

theorem tendsto_besselLaplace_zero {a b : ℝ} (ha : -1 < a) (hb : 0 < b) :
    Tendsto (besselLaplace a b) (𝓝[besselSector] 0) (𝓝 (Real.Gamma (a + b + 1) : ℝ)) := by
  have e : ((Real.Gamma (a + b + 1) : ℝ) : ℂ) =
      ∫ p in Ioi (0 : ℝ), ((Real.exp (-p) * p ^ a : ℝ) : ℂ) * (2 * 0 + p) ^ (b : ℂ) := by
    rw [Real.Gamma_eq_integral (by linarith), ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ ?_
    have hp : 0 < p := hp
    simp only [mul_zero, zero_add]
    rw [← ofReal_cpow hp.le, ← ofReal_mul, mul_assoc, ← Real.rpow_add hp, add_sub_cancel_right]
  rw [e]
  obtain ⟨C, hC0, hC⟩ := exists_one_add_rpow_le b
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p ↦ 3 ^ b * C * (p ^ a * Real.exp (-(1 / 2) * p))) ?_ ?_
    ((integrableOn_rpow_mul_exp_half ha).const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw using aestronglyMeasurable_besselLaplace a b hw
  · have h1 : ∀ᶠ w : ℂ in 𝓝[besselSector] 0, ‖w‖ < 1 := by
      have := (continuous_norm (E := ℂ)).tendsto 0
      rw [norm_zero] at this
      exact (this.eventually (Iio_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1] with w hw
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun p hp ↦ ?_)
    have hp : 0 < p := hp
    have hpa : 0 ≤ p ^ a := Real.rpow_nonneg hp.le a
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_cpow_real]
    have h2 : ‖2 * w + p‖ ≤ 3 * (1 + p) := by
      calc _ ≤ ‖2 * w‖ + ‖(p : ℂ)‖ := norm_add_le _ _
        _ = 2 * ‖w‖ + p := by rw [norm_mul, norm_real, Real.norm_of_nonneg hp.le]; simp
        _ ≤ _ := by linarith
    have h3 : ‖2 * w + p‖ ^ b ≤ 3 ^ b * (C * Real.exp (p / 2)) := by
      calc _ ≤ (3 * (1 + p)) ^ b := by gcongr
        _ = 3 ^ b * (1 + p) ^ b := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ _ := by gcongr; exact hC p hp.le
    have h6 : Real.exp (-p) * Real.exp (p / 2) = Real.exp (-(1 / 2) * p) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ Real.exp (-p) * p ^ a * (3 ^ b * (C * Real.exp (p / 2))) := by gcongr
      _ = _ := by rw [← h6]; ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun p hp ↦ ?_)
    have hp : 0 < p := hp
    have h1 : ContinuousAt (fun w : ℂ ↦ (2 * w + p) ^ (b : ℂ)) 0 := by
      refine ContinuousAt.cpow (by fun_prop) (by fun_prop) ?_
      simpa using hp
    exact (h1.tendsto.const_mul _).mono_left nhdsWithin_le_nhds

theorem tendsto_sq_mul_besselLaplace_zero {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    Tendsto (fun w ↦ w ^ 2 * besselLaplace a b w) (𝓝[besselSector] 0) (𝓝 0) := by
  have hsq : Tendsto (fun w : ℂ ↦ w ^ 2) (𝓝[besselSector] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  rcases lt_or_ge 0 b with h | h
  · simpa using hsq.mul (tendsto_besselLaplace_zero ha h)
  · obtain ⟨C, hC0, hC⟩ := exists_norm_besselLaplace_integrand_le a b
    set A := ∫ p in Ioi (0 : ℝ), p ^ a * Real.exp (-(1 / 2) * p)
    have h1 : ∀ w ∈ besselSector, ‖besselLaplace a b w‖ ≤
        C * (‖w‖ ^ (-|b|) + (1 + 2 * ‖w‖) ^ |b|) * A := by
      intro w hw
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le ((integrableOn_rpow_mul_exp_half ha).const_mul _)
        ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun p hp ↦ hC w hw p hp))
    have hn : Tendsto (fun w : ℂ ↦ ‖w‖) (𝓝[besselSector] 0) (𝓝 0) := by
      simpa using ((continuous_norm (E := ℂ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w : ℂ ↦ C * (‖w‖ ^ (2 - |b|) + ‖w‖ ^ 2 * (1 + 2 * ‖w‖) ^ |b|) * A)
        (𝓝[besselSector] 0) (𝓝 0) := by
      have e1 : Tendsto (fun w : ℂ ↦ ‖w‖ ^ (2 - |b|)) (𝓝[besselSector] 0) (𝓝 0) := by
        have h0 : 0 < 2 - |b| := by rw [abs_of_nonpos h]; linarith
        have := (Real.continuousAt_rpow_const 0 (2 - |b|) (Or.inr h0.le)).tendsto.comp hn
        rwa [Real.zero_rpow h0.ne'] at this
      have e2 : Tendsto (fun w : ℂ ↦ ‖w‖ ^ 2 * (1 + 2 * ‖w‖) ^ |b|) (𝓝[besselSector] 0) (𝓝 0) := by
        have h3 : Tendsto (fun w : ℂ ↦ 1 + 2 * ‖w‖) (𝓝[besselSector] 0) (𝓝 1) := by
          simpa using (hn.const_mul 2).const_add 1
        have h4 := (Real.continuousAt_rpow_const 1 |b| (Or.inl one_ne_zero)).tendsto.comp h3
        simpa using (hn.pow 2).mul h4
      simpa using ((e1.add e2).const_mul C).mul_const A
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (ne_zero_of_mem_besselSector hw)
    have e : ‖w‖ ^ (2 - |b|) = ‖w‖ ^ 2 * ‖w‖ ^ (-|b|) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hw0]; congr 1
    rw [norm_mul, norm_pow, e]
    calc _ ≤ ‖w‖ ^ 2 * (C * (‖w‖ ^ (-|b|) + (1 + 2 * ‖w‖) ^ |b|) * A) := by
          gcongr; exact h1 w hw
      _ = _ := by ring

/-! ### Two terms at infinity -/

theorem smul_mem_besselSector {w : ℂ} (h : w ∈ besselSector) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * w ∈ besselSector := by
  change -(3 / 4) * ‖w‖ < w.re at h
  change -(3 / 4) * ‖(r : ℂ) * w‖ < ((r : ℂ) * w).re
  rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le, re_ofReal_mul]
  nlinarith

theorem inv_mem_besselSector {w : ℂ} (h : w ∈ besselSector) : w⁻¹ ∈ besselSector := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 (ne_zero_of_mem_besselSector h)
  change -(3 / 4) * ‖w‖ < w.re at h
  change -(3 / 4) * ‖w⁻¹‖ < (w⁻¹).re
  rw [norm_inv, inv_re, normSq_eq_norm_sq, lt_div_iff₀ (by positivity)]
  field_simp
  linarith

theorem one_add_mem {x : ℂ} (h : x ∈ besselSector) : 1 + x ∈ slitPlane ∧ 1 / 2 ≤ ‖1 + x‖ := by
  have h1 := smul_mem_besselSector h (r := 1 / 2) (by norm_num)
  have e : 2 * (((1 / 2 : ℝ) : ℂ) * x) + ((1 : ℝ) : ℂ) = 1 + x := by push_cast; ring
  refine ⟨by rw [← e]; exact two_mul_add_mem_slitPlane h1 zero_le_one, ?_⟩
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← e, norm_sq_two_mul_add, norm_mul, norm_real, re_ofReal_mul]
  change -(3 / 4) * ‖x‖ < x.re at h
  norm_num
  nlinarith [sq_nonneg (‖x‖ - 3 / 4)]

theorem norm_one_add_cpow_le (b : ℝ) {x : ℂ} (h : x ∈ besselSector) :
    ‖(1 + x) ^ (b : ℂ)‖ ≤ 2 ^ (|b| + 1) * (1 + ‖x‖) ^ |b| := by
  obtain ⟨h1, h2⟩ := one_add_mem h
  have h3 : ‖1 + x‖ ≤ 1 + ‖x‖ := by simpa using norm_add_le 1 x
  have h4 := rpow_le_of_mem_Icc (by norm_num) h2 h3 b
  have h5 : (1 / 2 : ℝ) ^ (-|b|) = 2 ^ |b| := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  have h6 : (1 : ℝ) ≤ 2 ^ |b| := Real.one_le_rpow (by norm_num) (abs_nonneg b)
  have h7 : 1 ≤ (1 + ‖x‖) ^ |b| :=
    Real.one_le_rpow (by linarith [norm_nonneg x]) (abs_nonneg b)
  rw [norm_cpow_real, Real.rpow_add_one (by norm_num)]
  rw [h5] at h4
  nlinarith [mul_le_mul h6 h7 zero_le_one (by positivity)]

private theorem hasDerivAt_one_add_mul_cpow (b : ℂ) {x : ℂ} (h : x ∈ besselSector) {s : ℝ}
    (hs : 0 ≤ s) :
    HasDerivAt (fun s : ℝ ↦ (1 + s * x) ^ b) (b * (1 + s * x) ^ (b - 1) * x) s := by
  have h1 : (1 + (s : ℂ) * x) ∈ slitPlane := by
    rcases hs.eq_or_lt with rfl | hs
    · simp
    · exact (one_add_mem (smul_mem_besselSector h hs)).1
  have h2 : HasDerivAt (fun z : ℂ ↦ 1 + z * x) x (s : ℂ) := by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const x).const_add 1
  exact (h2.cpow_const h1).comp_ofReal

private theorem norm_one_add_mul_cpow_le (b : ℝ) {x : ℂ} (h : x ∈ besselSector) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖(1 + s * x) ^ (b : ℂ)‖ ≤ 2 ^ (|b| + 1) * (1 + ‖x‖) ^ |b| := by
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  rcases hs.1.eq_or_lt with rfl | h0
  · have h6 : (1 : ℝ) ≤ 2 ^ (|b| + 1) := Real.one_le_rpow (by norm_num) (by positivity)
    have h7 : 1 ≤ (1 + ‖x‖) ^ |b| := Real.one_le_rpow (by linarith) (abs_nonneg b)
    simpa using one_le_mul_of_one_le_of_one_le h6 h7
  · refine (norm_one_add_cpow_le b (smul_mem_besselSector h h0)).trans ?_
    gcongr
    rw [norm_mul, norm_real, Real.norm_of_nonneg h0.le]
    nlinarith [hs.2]

/-- Second order Taylor estimate for `(1 + x)^b`, uniform in the sector. -/
theorem exists_one_add_cpow_taylor (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ besselSector,
    ‖(1 + x) ^ (b : ℂ) - 1 - b * x‖ ≤ C * ‖x‖ ^ 2 * (1 + ‖x‖) ^ |b - 2| := by
  set D : ℝ := 2 ^ (|b - 2| + 1)
  refine ⟨|b| * (|b - 1| * D), by positivity, fun x hx ↦ ?_⟩
  set M := (1 + ‖x‖) ^ |b - 2|
  have hM : 0 ≤ M := by positivity
  have hx0 := norm_nonneg x
  -- first step: `(1 + s x)^(b-1) - 1`
  have step1 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(1 + s * x) ^ ((b : ℂ) - 1) - 1‖ ≤ |b - 1| * D * M * ‖x‖ := by
    intro s hs
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ (1 + t * x) ^ ((b : ℂ) - 1))
        (((b : ℂ) - 1) * (1 + t * x) ^ ((b : ℂ) - 1 - 1) * x) (Icc 0 1) t := fun t ht ↦
      (hasDerivAt_one_add_mul_cpow _ hx ht.1).hasDerivWithinAt
    have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖((b : ℂ) - 1) * (1 + t * x) ^ ((b : ℂ) - 1 - 1) * x‖ ≤
        |b - 1| * D * M * ‖x‖ := by
      intro t ht
      have e1 : (b : ℂ) - 1 - 1 = ((b - 2 : ℝ) : ℂ) := by push_cast; ring
      have e2 : ‖(b : ℂ) - 1‖ = |b - 1| := by
        rw [show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs]
      rw [norm_mul, norm_mul, e1, e2,
        show |b - 1| * D * M * ‖x‖ = |b - 1| * (D * M) * ‖x‖ by ring]
      gcongr
      exact norm_one_add_mul_cpow_le _ hx (Ico_subset_Icc_self ht)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb s hs
    simp only [ofReal_zero, zero_mul, add_zero, one_cpow, sub_zero] at h
    refine h.trans ?_
    have : 0 ≤ |b - 1| * D * M * ‖x‖ := by positivity
    nlinarith [hs.2]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t : ℝ ↦ (1 + t * x) ^ (b : ℂ) - 1 - b * (t * x))
      (b * ((1 + t * x) ^ ((b : ℂ) - 1) - 1) * x) (Icc 0 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ (b : ℂ) * (t * x)) (b * (1 * x)) t :=
      ((ofRealCLM.hasDerivAt (x := t)).mul_const x).const_mul _
    refine (((hasDerivAt_one_add_mul_cpow _ hx ht.1).sub_const 1).sub
      h1).hasDerivWithinAt.congr_deriv
      (by ring)
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖(b : ℂ) * ((1 + t * x) ^ ((b : ℂ) - 1) - 1) * x‖ ≤
      |b| * (|b - 1| * D * M * ‖x‖) * ‖x‖ := by
    intro t ht
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
    gcongr
    exact step1 t (Ico_subset_Icc_self ht)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simp only [ofReal_zero, zero_mul, add_zero, one_cpow, sub_self, mul_zero, sub_zero, ofReal_one,
    one_mul] at h
  refine h.trans (le_of_eq (by ring))

/-- `(2w + p)^b = (2w)^b (1 + p / (2w))^b` in the sector. -/
theorem two_mul_add_cpow {w : ℂ} (hw : w ∈ besselSector) {p : ℝ} (hp : 0 < p) (b : ℂ) :
    (2 * w + p) ^ b = (2 * w) ^ b * (1 + p / (2 * w)) ^ b := by
  have hw0 := ne_zero_of_mem_besselSector hw
  have h2w : (2 * w) ≠ 0 := mul_ne_zero two_ne_zero hw0
  have hS : 2 * w ∈ besselSector := by
    simpa using smul_mem_besselSector hw (r := 2) two_pos
  have hx : (p : ℂ) / (2 * w) ∈ besselSector := by
    rw [div_eq_mul_inv]; exact smul_mem_besselSector (inv_mem_besselSector hS) hp
  have h1 := slitPlane_ne_zero (one_add_mem hx).1
  have e : 2 * w + p = 2 * w * (1 + p / (2 * w)) := by field_simp
  have him : (1 + (p : ℂ) / (2 * w)).im = -(p * (2 * w).im / normSq (2 * w)) := by
    rw [add_im, one_im, zero_add, div_eq_mul_inv, im_ofReal_mul, inv_im]; ring
  have hN : 0 < normSq (2 * w) := normSq_pos.2 h2w
  have ha := neg_pi_lt_arg (2 * w)
  have hb := arg_lt_pi_iff.2 (mem_slitPlane_iff.1 (mem_slitPlane_of_mem_besselSector hS) |>.imp
    (fun h ↦ h.le) id)
  have hc := neg_pi_lt_arg (1 + (p : ℂ) / (2 * w))
  have hd := arg_le_pi (1 + (p : ℂ) / (2 * w))
  have harg : arg (2 * w) + arg (1 + p / (2 * w)) ∈ Ioc (-π) π := by
    rcases lt_trichotomy (2 * w).im 0 with h | h | h
    · have k1 : arg (2 * w) < 0 := arg_neg_iff.2 h
      have k2 : 0 ≤ arg (1 + (p : ℂ) / (2 * w)) := by
        rw [arg_nonneg_iff, him, neg_nonneg]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hN.le
      constructor <;> linarith
    · have h' : w.im = 0 := by simpa using h
      have k3 : 0 < w.re := by
        have := mem_slitPlane_iff.1 (mem_slitPlane_of_mem_besselSector hw)
        tauto
      have k1 : arg (2 * w) = 0 := arg_eq_zero_iff.2 ⟨by simp; linarith, h⟩
      rw [k1, zero_add]; exact ⟨hc, hd⟩
    · have k1 : 0 ≤ arg (2 * w) := arg_nonneg_iff.2 h.le
      have k2 : arg (1 + (p : ℂ) / (2 * w)) < 0 := by
        rw [arg_neg_iff, him, neg_lt_zero]
        positivity
      constructor <;> linarith
  rw [e, cpow_def_of_ne_zero (mul_ne_zero h2w h1), cpow_def_of_ne_zero h2w, cpow_def_of_ne_zero h1,
    log_mul h2w h1 harg, ← exp_add]
  congr 1; ring

/-- Two-term asymptotics of the Laplace-type integral, uniform in the sector. -/
theorem exists_besselLaplace_asymptotics {a : ℝ} (ha : -1 < a) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ w ∈ besselSector, 1 ≤ ‖w‖ → ‖(2 * w) ^ (-b : ℂ) * besselLaplace a b w -
      ((Real.Gamma (a + 1) : ℂ) + b * (Real.Gamma (a + 2) : ℂ) / (2 * w))‖ ≤ C / ‖w‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_one_add_cpow_taylor b
  obtain ⟨D, hD0, hD⟩ := exists_one_add_rpow_le |b - 2|
  have ha2 : -1 < a + 2 := by linarith
  set A := ∫ p in Ioi (0 : ℝ), p ^ (a + 2) * Real.exp (-(1 / 2) * p)
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun p hp ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hp) _) (Real.exp_pos _).le
  refine ⟨C * D * A, by positivity, fun w hw hw1 ↦ ?_⟩
  have hw0 := ne_zero_of_mem_besselSector hw
  have h2w : (2 * w) ≠ 0 := mul_ne_zero two_ne_zero hw0
  have hS : 2 * w ∈ besselSector := by
    simpa using smul_mem_besselSector hw (r := 2) two_pos
  -- Gamma integrals
  have hG : ∀ c : ℝ, -1 < c → IntegrableOn (fun p : ℝ ↦ ((Real.exp (-p) * p ^ c : ℝ) : ℂ)) (Ioi 0) ∧
      ∫ p in Ioi (0 : ℝ), ((Real.exp (-p) * p ^ c : ℝ) : ℂ) = Real.Gamma (c + 1) := by
    intro c hc
    have h1 := Real.GammaIntegral_convergent (s := c + 1) (by linarith)
    rw [add_sub_cancel_right] at h1
    refine ⟨h1.ofReal, ?_⟩
    rw [integral_complex_ofReal, Real.Gamma_eq_integral (by linarith), add_sub_cancel_right]
  obtain ⟨g1, g2⟩ := hG a ha
  obtain ⟨g3, g4⟩ := hG (a + 1) (by linarith)
  rw [show a + 1 + 1 = a + 2 by ring] at g4
  have i1 := (integrableOn_besselLaplace ha b hw).const_mul ((2 * w) ^ (-b : ℂ))
  have i2 := g3.const_mul ((b : ℂ) / (2 * w))
  have e : (2 * w) ^ (-b : ℂ) * besselLaplace a b w -
      ((Real.Gamma (a + 1) : ℂ) + b * (Real.Gamma (a + 2) : ℂ) / (2 * w)) =
      ∫ p in Ioi (0 : ℝ), ((Real.exp (-p) * p ^ a : ℝ) : ℂ) *
        ((1 + p / (2 * w)) ^ (b : ℂ) - 1 - b * (p / (2 * w))) := by
    have h1 := integral_add g1 i2
    have h2 := integral_sub i1 (g1.add i2)
    simp only [Pi.add_apply] at h1 h2
    rw [h1, integral_const_mul, integral_const_mul, g2, g4] at h2
    rw [besselLaplace, show (b : ℂ) * (Real.Gamma (a + 2) : ℂ) / (2 * w) =
      b / (2 * w) * Real.Gamma (a + 2) by ring, ← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ ?_
    have hp : 0 < p := hp
    have h3 : (2 * w) ^ (-b : ℂ) * (2 * w) ^ (b : ℂ) = 1 := by
      rw [← cpow_add _ _ h2w]; simp
    have h4 : p ^ (a + 1) = p ^ a * p := Real.rpow_add_one hp.ne' a
    simp only [two_mul_add_cpow hw hp, h4, ofReal_mul]
    linear_combination ((Real.exp (-p) : ℝ) * (p ^ a : ℝ) : ℂ) * (1 + p / (2 * w)) ^ (b : ℂ) * h3
  rw [e, div_eq_mul_inv, mul_right_comm, ← integral_const_mul (C * D * (‖w‖ ^ 2)⁻¹)]
  refine norm_integral_le_of_norm_le ((integrableOn_rpow_mul_exp_half ha2).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun p hp ↦ ?_))
  have hp : 0 < p := hp
  have hx : (p : ℂ) / (2 * w) ∈ besselSector := by
    rw [div_eq_mul_inv]; exact smul_mem_besselSector (inv_mem_besselSector hS) hp
  have hnx : ‖(p : ℂ) / (2 * w)‖ = p / (2 * ‖w‖) := by
    rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hp.le]; simp
  have hle : p / (2 * ‖w‖) ≤ p := div_le_self hp.le (by linarith)
  have hle2 : (p / (2 * ‖w‖)) ^ 2 ≤ p ^ 2 * (‖w‖ ^ 2)⁻¹ := by
    rw [div_pow, div_eq_mul_inv]
    gcongr
    linarith
  have h1 := hC _ hx
  rw [hnx] at h1
  have hpa : 0 ≤ p ^ a := Real.rpow_nonneg hp.le a
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  have h6 : Real.exp (-p) * Real.exp (p / 2) = Real.exp (-(1 / 2) * p) := by
    rw [← Real.exp_add]; congr 1; ring
  have h7 : p ^ (a + 2) = p ^ a * p ^ 2 := by
    rw [Real.rpow_add hp]; norm_cast
  calc _ ≤ Real.exp (-p) * p ^ a * (C * (p ^ 2 * (‖w‖ ^ 2)⁻¹) * (D * Real.exp (p / 2))) := by
        gcongr
        refine h1.trans ?_
        gcongr
        exact (Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)).trans (hD p hp.le)
    _ = _ := by rw [← h6, h7]; ring

end Complex
