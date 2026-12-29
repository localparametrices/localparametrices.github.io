module

public import LocalParametrices.SpecialFunctions.QuarticLaplace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Integrals with a quartic exponent between two valleys

`quarticAxis m ρ b u` is the integral of `s ^ m * exp (-s ^ 4 / 4 - ρ s ^ 2 / 2 + b s)` from `0` to
infinity in the direction `u`, where `u ^ 4 = 1`. The difference of two such integrals is the
integral from one valley to another one, as in the Pearcey integrals. We put `b = c ^ 3`, so that
`c` is close to a saddle point, and expand the difference up to a relative error `O (c ^ (-8))`.

* `quarticAxis_sub_expansion`: the expansion if both valleys can be reached from the saddle point
  along rays of descent.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace RiemannHilbert

/-! ### The Gaussian moments -/

/-- The first coefficient of the integrated expansion. -/
noncomputable def quarticG1 (m ρ : ℂ) : ℂ :=
  -m * ρ / 3 - ρ ^ 3 / 54 + ρ / 6

/-- The second coefficient of the integrated expansion. -/
noncomputable def quarticG2 (m ρ : ℂ) : ℂ :=
  m ^ 2 * ρ ^ 2 / 18 + m ^ 2 / 6 + m * ρ ^ 4 / 162 - m * ρ ^ 2 / 9 - m / 2 + ρ ^ 6 / 5832 -
    ρ ^ 4 / 162 - ρ ^ 2 / 72 + 7 / 36

/-- The third coefficient of the integrated expansion. -/
noncomputable def quarticG3 (m ρ : ℂ) : ℂ :=
  -m ^ 2 * ρ ^ 5 / 972 + m ^ 2 * ρ ^ 3 / 162 + 7 * m ^ 2 * ρ / 36 - m * ρ ^ 7 / 17496 + m *
    ρ ^ 5 / 324 + 11 * m * ρ ^ 3 / 648 - 23 * m * ρ / 54 - ρ ^ 9 / 944784 + ρ ^ 7 / 11664 -
    ρ ^ 5 / 3888 - 125 * ρ ^ 3 / 3888 + 5 * ρ / 72

/-- A polynomial of degree at most eight. -/
def poly8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ w : ℂ) : ℂ :=
  a₀ + a₁ * w + a₂ * w ^ 2 + a₃ * w ^ 3 + a₄ * w ^ 4 + a₅ * w ^ 5 + a₆ * w ^ 6 + a₇ * w ^ 7 +
    a₈ * w ^ 8

/-- The primitive which reduces the first coefficient to a constant. -/
noncomputable def quarticQ1 (m ρ w : ℂ) : ℂ :=
  poly8 (-m / 3 - ρ ^ 2 / 54 + 2 / 9) (ρ / 18) (1 / 3) 0 0 0 0 0 0 w

/-- The primitive which reduces the second coefficient to a constant. -/
noncomputable def quarticQ2 (m ρ w : ℂ) : ℂ :=
  poly8 (m ^ 2 * ρ / 18 + m * ρ ^ 3 / 162 - 7 * m * ρ / 54 + ρ ^ 5 / 5832 - 13 * ρ ^ 3 / 1944 + ρ
    / 108) (-m ^ 2 / 6 - m * ρ ^ 2 / 54 + m / 2 - ρ ^ 4 / 1944 + 5 * ρ ^ 2 / 216 - 7 / 36) (m * ρ
    / 18 + ρ ^ 3 / 648 - ρ / 12) (m / 3 - ρ ^ 2 / 216 - 7 / 36) (-ρ / 9) (-1 / 6) 0 0 0 w

/-- The primitive which reduces the third coefficient to a constant. -/
noncomputable def quarticQ3 (m ρ w : ℂ) : ℂ :=
  poly8 (-m ^ 2 * ρ ^ 4 / 972 + m ^ 2 * ρ ^ 2 / 108 + 4 * m ^ 2 / 27 - m * ρ ^ 6 / 17496 + 19 * m
    * ρ ^ 4 / 5832 + m * ρ ^ 2 / 162 - 10 * m / 27 - ρ ^ 8 / 944784 + 7 * ρ ^ 6 / 78732 - 19 *
    ρ ^ 4 / 34992 - 167 * ρ ^ 2 / 5832 + 28 / 243) (m ^ 2 * ρ ^ 3 / 324 - 5 * m ^ 2 * ρ / 108 + m
    * ρ ^ 5 / 5832 - 7 * m * ρ ^ 3 / 648 + m * ρ / 18 + ρ ^ 7 / 314928 - 5 * ρ ^ 5 / 17496 + 41 *
    ρ ^ 3 / 11664 + 89 * ρ / 1944) (-m ^ 2 * ρ ^ 2 / 108 + 2 * m ^ 2 / 9 - m * ρ ^ 4 / 1944 + m *
    ρ ^ 2 / 27 - 5 * m / 9 - ρ ^ 6 / 104976 + 11 * ρ ^ 4 / 11664 - 13 * ρ ^ 2 / 648 + 14 / 81)
    (m ^ 2 * ρ / 36 + m * ρ ^ 3 / 648 - 7 * m * ρ / 54 + ρ ^ 5 / 34992 - 37 * ρ ^ 3 / 11664 + 67
    * ρ / 648) (m ^ 2 / 6 - m * ρ ^ 2 / 216 - 5 * m / 12 - ρ ^ 4 / 11664 + 7 * ρ ^ 2 / 648 + 7 /
    54) (-m * ρ / 9 + ρ ^ 3 / 3888 + 19 * ρ / 216) (-m / 6 + 13 * ρ ^ 2 / 648 + 7 / 108) (7 * ρ /
    108) (1 / 18) w

/-- The integrated expansion. -/
noncomputable def quarticG (m ρ δ : ℂ) : ℂ :=
  1 + δ * quarticG1 m ρ + δ ^ 2 * quarticG2 m ρ + δ ^ 3 * quarticG3 m ρ

/-- The primitive which reduces the expansion to `quarticG`. -/
noncomputable def quarticQ (m ρ δ w : ℂ) : ℂ :=
  δ * quarticQ1 m ρ w + δ ^ 2 * quarticQ2 m ρ w + δ ^ 3 * quarticQ3 m ρ w

theorem polyBdd_quarticQ (m ρ : ℂ) : PolyBdd (quarticQ m ρ) := by
  unfold quarticQ quarticQ1 quarticQ2 quarticQ3
  simp only [poly8]
  poly_bdd

theorem hasDerivAt_quarticGauss (ρ w : ℂ) :
    HasDerivAt (quarticGauss ρ) (quarticGauss ρ w * (-3 * w - ρ)) w := by
  have h1 : HasDerivAt (fun w : ℂ ↦ -(3 / 2) * w ^ 2 - ρ * w) (-3 * w - ρ) w := by
    refine (((hasDerivAt_pow 2 w).const_mul _).sub ((hasDerivAt_id w).const_mul ρ)).congr_deriv ?_
    norm_num; ring
  exact h1.cexp

theorem hasDerivAt_poly8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ w : ℂ) :
    HasDerivAt (poly8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (a₁ + 2 * a₂ * w + 3 * a₃ * w ^ 2 +
      4 * a₄ * w ^ 3 + 5 * a₅ * w ^ 4 + 6 * a₆ * w ^ 5 + 7 * a₇ * w ^ 6 + 8 * a₈ * w ^ 7) w := by
  have h := (((((((((hasDerivAt_const w a₀).add ((hasDerivAt_id w).const_mul a₁)).add
    ((hasDerivAt_pow 2 w).const_mul a₂)).add ((hasDerivAt_pow 3 w).const_mul a₃)).add
    ((hasDerivAt_pow 4 w).const_mul a₄)).add ((hasDerivAt_pow 5 w).const_mul a₅)).add
    ((hasDerivAt_pow 6 w).const_mul a₆)).add ((hasDerivAt_pow 7 w).const_mul a₇)).add
    ((hasDerivAt_pow 8 w).const_mul a₈))
  refine h.congr_deriv ?_
  norm_num
  ring

theorem hasDerivAt_quarticQ_mul (m : ℕ) (ρ δ w : ℂ) :
    HasDerivAt (fun w ↦ quarticQ m ρ δ w * quarticGauss ρ w)
      (quarticS m ρ δ w * quarticGauss ρ w - quarticG m ρ δ * quarticGauss ρ w) w := by
  have h1 : HasDerivAt (quarticQ m ρ δ) _ w :=
    (((hasDerivAt_poly8 _ _ _ _ _ _ _ _ _ w).const_mul δ).add
      ((hasDerivAt_poly8 _ _ _ _ _ _ _ _ _ w).const_mul (δ ^ 2))).add
      ((hasDerivAt_poly8 _ _ _ _ _ _ _ _ _ w).const_mul (δ ^ 3))
  refine (h1.mul (hasDerivAt_quarticGauss ρ w)).congr_deriv ?_
  simp only [quarticQ, quarticQ1, quarticQ2, quarticQ3, poly8, quarticS, quarticG, quarticG1,
    quarticG2, quarticG3, qe1, qe2, qe3]
  ring

/-! ### Rays of the Gaussian -/

theorem continuous_quarticGauss (ρ : ℂ) : Continuous (quarticGauss ρ) := by
  unfold quarticGauss; fun_prop

theorem integrableOn_polyBdd_ray {F : ℂ → ℂ → ℂ} (hF : PolyBdd F) {κ : ℝ} (hκ : 0 < κ) (ρ : ℂ)
    {δ e : ℂ} (hδ : ‖δ‖ ≤ 1) (he : ‖e‖ = 1) (h : κ ≤ (e ^ 2).re) (hc : Continuous (F δ)) :
    IntegrableOn (fun r : ℝ ↦ F δ (0 + r * e) * quarticGauss ρ (0 + r * e) * e) (Ioi 0) := by
  obtain ⟨C, hC⟩ := hF.exists_gauss_le hκ ρ
  refine integrableOn_of_le_exp_neg (C := C) ?_ fun r hr ↦ ?_
  · exact ((hc.comp (by fun_prop)).mul ((continuous_quarticGauss ρ).comp (by fun_prop))).mul_const _
  · rw [norm_mul, he, mul_one, zero_add]; exact hC δ e hδ he h r hr

theorem tendsto_polyBdd_ray {F : ℂ → ℂ → ℂ} (hF : PolyBdd F) {κ : ℝ} (hκ : 0 < κ) (ρ : ℂ)
    {δ e : ℂ} (hδ : ‖δ‖ ≤ 1) (he : ‖e‖ = 1) (h : κ ≤ (e ^ 2).re) :
    Tendsto (fun r : ℝ ↦ F δ (0 + r * e) * quarticGauss ρ (0 + r * e)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hF.exists_gauss_le hκ ρ
  refine squeeze_zero_norm' (a := fun r ↦ C * Real.exp (-r)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with r hr
    rw [zero_add]; exact hC δ e hδ he h r hr
  · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C

/-- The expansion integrated over a ray. -/
theorem rayIntegral_quarticS (m : ℕ) {κ : ℝ} (hκ : 0 < κ) (ρ : ℂ) {δ e : ℂ} (hδ : ‖δ‖ ≤ 1)
    (he : ‖e‖ = 1) (h : κ ≤ (e ^ 2).re) :
    rayIntegral (fun w ↦ quarticS m ρ δ w * quarticGauss ρ w) 0 e =
      quarticG m ρ δ * rayIntegral (quarticGauss ρ) 0 e - quarticQ m ρ δ 0 := by
  have i1 := integrableOn_polyBdd_ray (polyBdd_quarticS m ρ) hκ ρ hδ he h
    (by unfold quarticS qe1 qe2 qe3; fun_prop)
  have i2 := integrableOn_polyBdd_ray (PolyBdd.const (quarticG m ρ δ)) hκ ρ hδ he h
    continuous_const
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun r _ ↦ hasDerivAt_ray (hasDerivAt_quarticQ_mul m ρ δ) 0 e r)
    (by simp only [sub_mul]; exact i1.sub i2)
    (tendsto_polyBdd_ray (polyBdd_quarticQ m ρ) hκ ρ hδ he h)
  simp only [sub_mul] at h1
  rw [integral_sub i1 i2] at h1
  simp only [mul_assoc (quarticG m ρ δ)] at h1
  rw [integral_const_mul] at h1
  simp only [ofReal_zero, zero_mul, add_zero] at h1
  have h0 : quarticGauss ρ 0 = 1 := by simp [quarticGauss]
  rw [h0, mul_one, zero_sub] at h1
  unfold rayIntegral
  linear_combination h1

/-- The cone used to turn the rays of the Gaussian. -/
def gaussCone (κ : ℝ) (v : ℂ) : Set ℂ :=
  {w | √(1 + κ) * |w.im| ≤ √(1 - κ) * (w * conj v).re}

theorem convex_gaussCone (κ : ℝ) (v : ℂ) : Convex ℝ (gaussCone κ v) := by
  intro x hx y hy a b ha hb _
  simp only [gaussCone, mem_ofPred_eq] at *
  have h1 : |(a • x + b • y).im| ≤ a * |x.im| + b * |y.im| := by
    rw [add_im, real_smul, real_smul, im_ofReal_mul, im_ofReal_mul]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : ((a • x + b • y) * conj v).re = a * (x * conj v).re + b * (y * conj v).re := by
    rw [add_mul, add_re, real_smul, real_smul, mul_assoc, mul_assoc, re_ofReal_mul, re_ofReal_mul]
  rw [h2]
  have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (1 + κ))
  have := mul_le_mul_of_nonneg_left hx ha
  have := mul_le_mul_of_nonneg_left hy hb
  linarith

/-- The rays of the Gaussian in the two cones `± Re w > 0` can be turned to the real axis. -/
theorem rayIntegral_gauss_eq {κ : ℝ} (hκ : 0 < κ) (ρ : ℂ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : ℂ}
    (he : ‖e‖ = 1) (h : κ ≤ (e ^ 2).re) (hr : 0 < σ * e.re) :
    rayIntegral (quarticGauss ρ) 0 e = rayIntegral (quarticGauss ρ) 0 σ := by
  have hκ1 : κ ≤ 1 := h.trans ((re_le_norm _).trans_eq (by rw [norm_pow, he, one_pow]))
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn : ‖(σ : ℂ)‖ = 1 := by
    rw [norm_real, Real.norm_eq_abs]; rcases hσ with rfl | rfl <;> norm_num
  have hre : ∀ w : ℂ, (w * conj (σ : ℂ)).re = σ * w.re := fun w ↦ by
    rw [conj_ofReal, mul_comm, re_ofReal_mul]
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have hs : ∀ w : ℂ, (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := fun w ↦ by
    rw [sq, mul_re]; ring
  have a1 : (0 : ℝ) ≤ 1 + κ := by linarith
  have a2 : (0 : ℝ) ≤ 1 - κ := by linarith
  have iff1 : ∀ w : ℂ, w ∈ gaussCone κ σ → κ * ‖w‖ ^ 2 ≤ (w ^ 2).re := by
    intro w hw
    rw [gaussCone, mem_ofPred_eq, hre] at hw
    have := pow_le_pow_left₀ (by positivity) hw 2
    rw [mul_pow, mul_pow, Real.sq_sqrt a1, Real.sq_sqrt a2, sq_abs, mul_pow, hσ2] at this
    rw [hn, hs]; linarith
  obtain ⟨C, hC⟩ := (PolyBdd.const 1).exists_gauss_le hκ ρ
  have hdec : ∀ s ∈ gaussCone κ σ, ‖quarticGauss ρ s‖ ≤ (max C 1) * Real.exp (-‖s‖) := by
    intro s hs'
    rcases eq_or_ne s 0 with rfl | h0
    · simp [quarticGauss]
    · have n0 : (‖s‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      have h1 := hC 0 (s / ‖s‖) (by simp) (by rw [norm_div, norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 h0)]) ?_ ‖s‖ (norm_nonneg _)
      · rw [one_mul, mul_div_cancel₀ _ n0] at h1
        exact h1.trans (by gcongr; exact le_max_left _ _)
      · have h2 := iff1 s hs'
        have h3 : (s / ‖s‖) ^ 2 = (((‖s‖ ^ 2)⁻¹ : ℝ) : ℂ) * s ^ 2 := by push_cast; field_simp
        have h4 : 0 < ‖s‖ ^ 2 := by positivity
        rw [h3, re_ofReal_mul, inv_mul_eq_div, le_div_iff₀ h4]; exact h2
  have hmul : ∀ w ∈ gaussCone κ σ, ∀ r : ℝ, 0 ≤ r → 0 + (r : ℂ) * w ∈ gaussCone κ σ := by
    intro w hw r hr
    rw [gaussCone, mem_ofPred_eq, hre] at *
    rw [zero_add, re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_nonneg hr]
    have := mul_le_mul_of_nonneg_left hw hr
    linarith
  have m1 : e ∈ gaussCone κ σ := by
    rw [gaussCone, mem_ofPred_eq, hre]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt a1, Real.sq_sqrt a2, sq_abs, mul_pow, hσ2]
    have := hn e
    rw [he] at this
    rw [hs] at h
    nlinarith
  have m2 : (σ : ℂ) ∈ gaussCone κ σ := by
    rw [gaussCone, mem_ofPred_eq, hre, ofReal_im, ofReal_re, ← sq, hσ2]
    simp
  obtain ⟨g, hg⟩ := exists_primitive (f := quarticGauss ρ) (by unfold quarticGauss; fun_prop)
  have i1 : ∀ e : ℂ, ‖e‖ = 1 → κ ≤ (e ^ 2).re →
      IntegrableOn (fun r : ℝ ↦ quarticGauss ρ (0 + r * e) * e) (Ioi 0) := fun e he h ↦ by
    simpa only [one_mul] using integrableOn_polyBdd_ray (PolyBdd.const 1) hκ ρ (δ := 0) (by simp)
      he h continuous_const
  have := rayIntegral_sub_rayIntegral hg (convex_gaussCone κ σ) hdec (v := σ) (a := 0) (b := 0)
    (d := e) (d' := σ) hσn ⟨eventually_atTop.2 ⟨0, hmul e m1⟩, by rwa [hre]⟩
    ⟨eventually_atTop.2 ⟨0, hmul σ m2⟩, by rw [hre, ofReal_re, ← sq, hσ2]; exact one_pos⟩
    (i1 e he h) (i1 σ hσn (by rw [← ofReal_pow, hσ2]; simpa using hκ1))
  rw [sub_self] at this
  exact sub_eq_zero.1 this

/-- The Gaussian integral between two rays of descent. -/
theorem rayIntegral_gauss_sub {κ : ℝ} (hκ : 0 < κ) (ρ : ℂ) {e e' : ℂ}
    (he : ‖e‖ = 1) (h : κ ≤ (e ^ 2).re) (hr : 0 < e.re)
    (he' : ‖e'‖ = 1) (h' : κ ≤ (e' ^ 2).re) (hr' : e'.re < 0) :
    rayIntegral (quarticGauss ρ) 0 e - rayIntegral (quarticGauss ρ) 0 e' =
      √(2 * Real.pi / 3) * exp (ρ ^ 2 / 6) := by
  rw [rayIntegral_gauss_eq hκ ρ (Or.inl rfl) he h (by linarith),
    rayIntegral_gauss_eq hκ ρ (Or.inr rfl) he' h' (by linarith)]
  have hi : Integrable fun x : ℝ ↦ quarticGauss ρ x := by
    have := integrable_cexp_quadratic (b := 3 / 2) (by norm_num) (-ρ) 0
    refine this.congr (.of_forall fun x ↦ ?_)
    simp only [quarticGauss]; congr 1; ring
  have e1 : ∫ x : ℝ, quarticGauss ρ x = √(2 * Real.pi / 3) * exp (ρ ^ 2 / 6) := by
    have := integral_cexp_quadratic (b := -(3 / 2)) (by norm_num) (-ρ) 0
    calc _ = ∫ x : ℝ, exp (-(3 / 2) * x ^ 2 + -ρ * x + 0) := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          simp only [quarticGauss]; congr 1; ring
      _ = _ := by
          rw [this, Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
          congr 2
          · push_cast; field_simp
          · norm_num
          · ring
  have e2 := integral_comp_neg_Ioi 0 fun x : ℝ ↦ quarticGauss ρ x
  rw [neg_zero] at e2
  have e3 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hi.integrableOn hi.integrableOn
  rw [← e2, e1] at e3
  rw [← e3, rayIntegral, rayIntegral]
  simp only [zero_add, ofReal_one, mul_one, ofReal_neg, mul_neg, integral_neg]
  ring

end RiemannHilbert
