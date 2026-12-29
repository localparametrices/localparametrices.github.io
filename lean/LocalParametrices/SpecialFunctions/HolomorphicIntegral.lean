module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Liouville

/-!
# Integrals depending holomorphically on a parameter

`differentiableAt_integral_of_bound`: if the integrand is holomorphic in the parameter and is
bounded by an integrable function, locally uniformly in the parameter, then the integral is
holomorphic. No bound on the derivative is needed, by Cauchy's estimate.
-/

@[expose] public section

open Filter Topology Set MeasureTheory Metric

namespace Complex

theorem differentiableAt_integral_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℂ → X → ℂ} {w : ℂ} {r : ℝ} (hr : 0 < r) {bound : X → ℝ}
    (hm : ∀ z ∈ ball w (2 * r), AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐ t ∂μ, DifferentiableOn ℂ (fun z ↦ F z t) (ball w (2 * r)))
    (hb : ∀ᵐ t ∂μ, ∀ z ∈ ball w (2 * r), ‖F z t‖ ≤ bound t) (hi : Integrable bound μ) :
    DifferentiableAt ℂ (fun z ↦ ∫ t, F z t ∂μ) w := by
  have hw : w ∈ ball w (2 * r) := mem_ball_self (by positivity)
  have hsub : ∀ z ∈ ball w r, closedBall z (r / 2) ⊆ ball w (2 * r) := fun z hz ↦
    closedBall_subset_ball' (by have := mem_ball.1 hz; linarith)
  have hderiv : ∀ᵐ t ∂μ, ∀ z ∈ ball w r,
      HasDerivAt (fun z ↦ F z t) (deriv (fun z ↦ F z t) z) z := by
    filter_upwards [hd] with t ht z hz
    exact (ht.differentiableAt (isOpen_ball.mem_nhds
      (hsub z hz (mem_closedBall_self (by positivity))))).hasDerivAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := fun z t ↦ deriv (fun z ↦ F z t) z) (bound := fun t ↦ bound t / (r / 2))
    (ball_mem_nhds w hr) ?_ ?_ ?_ ?_ (hi.div_const _) hderiv).2.differentiableAt
  · filter_upwards [ball_mem_nhds w (show 0 < 2 * r by positivity)] with z hz using hm z hz
  · exact hi.mono' (hm w hw) (hb.mono fun t ht ↦ ht w hw)
  · -- the derivative is a limit of difference quotients
    have hu : Tendsto (fun n : ℕ ↦ w + ((r / (n + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝[≠] w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ ?_⟩
      · have h1 := (tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 1)
        have h2 := ((continuous_ofReal.tendsto 0).comp h1).const_add w
        simpa using h2
      · have : r / (n + 1 : ℝ) ≠ 0 := by positivity
        rw [mem_compl_singleton_iff, ne_eq, add_eq_left, ofReal_eq_zero]
        exact this
    have hball : ∀ n : ℕ, w + ((r / (n + 1 : ℝ) : ℝ) : ℂ) ∈ ball w (2 * r) := fun n ↦ by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real,
        Real.norm_of_nonneg (by positivity)]
      have : r / (n + 1 : ℝ) ≤ r := div_le_self hr.le (by linarith [n.cast_nonneg (α := ℝ)])
      linarith
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) t ↦ slope (fun z ↦ F z t) w (w + ((r / (n + 1 : ℝ) : ℝ) : ℂ)))
      (fun n ↦ ?_) ?_
    · simp only [slope_def_field, div_eq_mul_inv]
      exact ((hm _ (hball n)).sub (hm w hw)).mul_const _
    · filter_upwards [hderiv] with t ht
      exact (hasDerivAt_iff_tendsto_slope.1 (ht w (mem_ball_self hr))).comp hu
  · filter_upwards [hd, hb] with t h1 h2 z hz
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun y hy ↦
      h2 y (hsub z hz (sphere_subset_closedBall hy))
    refine (h1.mono ?_).diffContOnCl
    rw [closure_ball _ (by positivity)]
    exact hsub z hz

end Complex
