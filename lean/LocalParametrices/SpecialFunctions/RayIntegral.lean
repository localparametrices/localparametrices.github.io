module

public import LocalParametrices.RiemannHilbert.StarEquation
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Integrals of entire functions along rays

`rayIntegral f a d` is the integral of `f` along the ray from `a` in the direction `d`. If `f`
decays exponentially in a convex set which contains two rays from some point on, the two integrals
differ by the integral between the base points. This is the contour deformation used in the method
of steepest descent.

* `rayIntegral_sub_rayIntegral`: the difference in terms of a primitive.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace RiemannHilbert

/-- The integral of `f` along the ray `{a + r d | 0 < r}`. -/
noncomputable def rayIntegral (f : ℂ → ℂ) (a d : ℂ) : ℂ := ∫ r in Ioi (0 : ℝ), f (a + r * d) * d

theorem exists_primitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ g : ℂ → ℂ, ∀ z, HasDerivAt g (f z) z :=
  ⟨starPrimitive 0 f, fun _ ↦ hasDerivAt_starPrimitive isOpen_univ (starConvex_univ 0)
    hf.differentiableOn (mem_univ _)⟩

/-- `f` decays exponentially in the set `K`, and the ray `a + r d` enters `K` with positive speed in
the direction `v`. -/
structure EntersAt (K : Set ℂ) (v a d : ℂ) : Prop where
  mem : ∀ᶠ r : ℝ in atTop, a + r * d ∈ K
  speed : 0 < (d * conj v).re

theorem hasDerivAt_ray {g f : ℂ → ℂ} (hg : ∀ z, HasDerivAt g (f z) z) (a d : ℂ) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ g (a + r * d)) (f (a + r * d) * d) r := by
  have h1 : HasDerivAt (fun r : ℝ ↦ a + r * d) d r := by
    simpa using ((hasDerivAt_id r).ofReal_comp.mul_const d).const_add a
  have h2 := (hg (a + r * d)).scomp r h1
  refine h2.congr_deriv ?_
  rw [smul_eq_mul, mul_comm]

theorem tendsto_primitive {g f : ℂ → ℂ} (hg : ∀ z, HasDerivAt g (f z) z) {a d : ℂ}
    (hi : IntegrableOn (fun r : ℝ ↦ f (a + r * d) * d) (Ioi 0)) :
    Tendsto (fun r : ℝ ↦ g (a + r * d)) atTop (𝓝 (g a + rayIntegral f a d)) := by
  have h1 := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun r _ ↦ hasDerivAt_ray hg a d r) hi
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (hasDerivAt_ray hg a d 0).continuousAt.continuousWithinAt
    (fun r _ ↦ hasDerivAt_ray hg a d r) hi h1
  have h3 : g a + rayIntegral f a d = limUnder atTop fun r : ℝ ↦ g (a + r * d) := by
    rw [rayIntegral, h2]; simp
  rw [h3]; exact h1

/-- Two rays which enter a convex set of exponential decay have the same end. -/
theorem tendsto_primitive_sub {g f : ℂ → ℂ} (hg : ∀ z, HasDerivAt g (f z) z) {K : Set ℂ}
    (hK : Convex ℝ K) {C : ℝ} (hC : ∀ s ∈ K, ‖f s‖ ≤ C * Real.exp (-‖s‖)) {v a b d d' : ℂ}
    (hv : ‖v‖ = 1) (h : EntersAt K v a d) (h' : EntersAt K v b d') :
    Tendsto (fun r : ℝ ↦ g (a + r * d) - g (b + r * d')) atTop (𝓝 0) := by
  set η := min (d * conj v).re (d' * conj v).re with hη
  have hη0 : 0 < η := lt_min h.speed h'.speed
  set A := ‖a‖ + ‖b‖ with hA
  have hC0 : 0 ≤ C := by
    obtain ⟨r, hr⟩ := h.mem.exists
    have := (norm_nonneg _).trans (hC _ hr)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hlin : ∀ s : ℂ, (s * conj v).re ≤ ‖s‖ := fun s ↦ by
    calc _ ≤ ‖s * conj v‖ := re_le_norm _
      _ = ‖s‖ := by rw [norm_mul, norm_conj, hv, mul_one]
  have hlow : ∀ s : ℂ, -‖s‖ ≤ (s * conj v).re := fun s ↦ by
    have := hlin (-s)
    rw [neg_mul, neg_re, norm_neg] at this; linarith
  have key : ∀ᶠ r : ℝ in atTop, ‖g (a + r * d) - g (b + r * d')‖ ≤
      C * Real.exp (-(η * r - A)) * (A + r * (‖d‖ + ‖d'‖)) := by
    filter_upwards [h.mem, h'.mem, eventually_ge_atTop 0] with r hr hr' hr0
    have e1 : ∀ s ∈ segment ℝ (b + r * d') (a + r * d), ‖f s‖ ≤ C * Real.exp (-(η * r - A)) := by
      intro s hs
      refine (hC s (hK.segment_subset hr' hr hs)).trans ?_
      gcongr
      refine le_trans ?_ (hlin s)
      obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hs
      have b1 : η * r - A ≤ ((a + r * d) * conj v).re := by
        rw [add_mul, add_re, mul_assoc, re_ofReal_mul]
        have := hlow a
        have := mul_le_mul_of_nonneg_right (min_le_left (d * conj v).re (d' * conj v).re) hr0
        have := norm_nonneg b
        rw [hA, hη]; linarith
      have b2 : η * r - A ≤ ((b + r * d') * conj v).re := by
        rw [add_mul, add_re, mul_assoc, re_ofReal_mul]
        have := hlow b
        have := mul_le_mul_of_nonneg_right (min_le_right (d * conj v).re (d' * conj v).re) hr0
        have := norm_nonneg a
        rw [hA, hη]; linarith
      have e2 : ((α • (b + r * d') + β • (a + r * d)) * conj v).re =
          α * ((b + r * d') * conj v).re + β * ((a + r * d) * conj v).re := by
        rw [add_mul, add_re, real_smul, real_smul, mul_assoc, mul_assoc, re_ofReal_mul,
          re_ofReal_mul]
      rw [e2]
      have := mul_le_mul_of_nonneg_left b1 hβ
      have := mul_le_mul_of_nonneg_left b2 hα
      have e3 : η * r - A = α * (η * r - A) + β * (η * r - A) := by rw [← add_mul, hαβ, one_mul]
      linarith
    have e4 := (convex_segment (𝕜 := ℝ) (b + r * d')
      (a + r * d)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := f)
      (fun s _ ↦ (hg s).hasDerivWithinAt) e1 (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    refine e4.trans ?_
    have hpos : 0 ≤ C * Real.exp (-(η * r - A)) := by positivity
    gcongr
    calc ‖a + r * d - (b + r * d')‖ = ‖a - b + r * (d - d')‖ := by congr 1; ring
      _ ≤ ‖a - b‖ + ‖(r : ℂ) * (d - d')‖ := norm_add_le _ _
      _ ≤ A + r * (‖d‖ + ‖d'‖) := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hr0]
        gcongr
        · exact norm_sub_le _ _
        · exact norm_sub_le _ _
  refine squeeze_zero_norm' key ?_
  have t1 : Tendsto (fun r : ℝ ↦ r * Real.exp (-(η * r))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hη0)
    have h2 := this.const_mul η⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun r ↦ ?_
    simp only [Function.comp, id, pow_one]
    field_simp
  have t0 : Tendsto (fun r : ℝ ↦ Real.exp (-(η * r))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη0)
  have t2 := (t0.const_mul (C * Real.exp A * A)).add
    (t1.const_mul (C * Real.exp A * (‖d‖ + ‖d'‖)))
  rw [mul_zero, mul_zero, add_zero] at t2
  refine t2.congr fun r ↦ ?_
  have e5 : Real.exp (-(η * r - A)) = Real.exp A * Real.exp (-(η * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e5]
  generalize Real.exp A = E
  generalize Real.exp (-(η * r)) = F
  ring

/-- **Deformation of a ray.** -/
theorem rayIntegral_sub_rayIntegral {g f : ℂ → ℂ} (hg : ∀ z, HasDerivAt g (f z) z) {K : Set ℂ}
    (hK : Convex ℝ K) {C : ℝ} (hC : ∀ s ∈ K, ‖f s‖ ≤ C * Real.exp (-‖s‖)) {v a b d d' : ℂ}
    (hv : ‖v‖ = 1) (h : EntersAt K v a d) (h' : EntersAt K v b d')
    (hi : IntegrableOn (fun r : ℝ ↦ f (a + r * d) * d) (Ioi 0))
    (hi' : IntegrableOn (fun r : ℝ ↦ f (b + r * d') * d') (Ioi 0)) :
    rayIntegral f a d - rayIntegral f b d' = g b - g a := by
  have h1 := (tendsto_primitive hg hi).sub (tendsto_primitive hg hi')
  have h2 := tendsto_nhds_unique h1 (tendsto_primitive_sub hg hK hC hv h h')
  linear_combination h2

end RiemannHilbert
