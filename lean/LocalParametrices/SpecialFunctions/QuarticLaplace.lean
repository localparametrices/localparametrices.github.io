module

public import LocalParametrices.SpecialFunctions.RayIntegral

/-!
# Laplace integrals with a quartic phase

The exponent `-s⁴/4 - ρ s²/2 + c³ s` has a saddle point near `s = c`. On the ray from `c` in the
direction `d` we put `s = c + w / c`. Then, with `δ = 1 / c²`, the exponent is
`3 c⁴ / 4 - ρ c² / 2 - 3 w² / 2 - ρ w + x`, `x = - δ (w³ + ρ w² / 2) - δ² w⁴ / 4`.
We expand `(1 + δ w) ^ m * exp x` in powers of `δ` up to `δ ^ 4`, uniformly in the direction of `c`.

* `norm_exp_sub_taylor_le`: `‖exp x - (1 + x + ⋯)‖ ≤ ‖x‖ ^ n * max 1 (exp (re x))`.
* `norm_sub_quarticS_le`: the pointwise expansion.
* `rayIntegral_quartic_expansion`: the expansion of the integral over a ray from the saddle point.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace RiemannHilbert

/-- Taylor's formula for the exponential function, with a remainder which does not grow for
`re x ≤ 0`. -/
theorem norm_exp_sub_taylor_le (n : ℕ) : ∀ x : ℂ,
    ‖exp x - ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℂ)‖ ≤
      ‖x‖ ^ n * max 1 (Real.exp x.re) := by
  induction n with
  | zero => intro x; simp [norm_exp]
  | succ n ih =>
    intro x
    set F : ℂ → ℂ := fun x ↦ exp x - ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℂ) with hF
    have hd : ∀ y, HasDerivAt F (exp y - ∑ k ∈ Finset.range n, y ^ k / (k.factorial : ℂ)) y := by
      intro y
      have h1 : HasDerivAt (fun x : ℂ ↦ ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℂ))
          (∑ k ∈ Finset.range (n + 1), (k : ℂ) * y ^ (k - 1) / (k.factorial : ℂ)) y :=
        HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k y).div_const _
      refine ((hasDerivAt_exp y).sub h1).congr_deriv ?_
      congr 1
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      have : (k : ℂ) + 1 ≠ 0 := k.cast_add_one_ne_zero
      have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      push_cast
      field_simp
    have hb : ∀ y ∈ segment ℝ 0 x, ‖exp y - ∑ k ∈ Finset.range n, y ^ k / (k.factorial : ℂ)‖ ≤
        ‖x‖ ^ n * max 1 (Real.exp x.re) := by
      rintro y ⟨a, b, ha, hb, hab, rfl⟩
      have hb1 : b ≤ 1 := by linarith
      rw [smul_zero, zero_add, real_smul]
      refine (ih _).trans ?_
      have h1 : ‖(b : ℂ) * x‖ ≤ ‖x‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) hb1
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 n) ?_ (by positivity) (by positivity)
      refine max_le (le_max_left _ _) ?_
      rw [re_ofReal_mul]
      rcases le_total 0 x.re with h | h
      · exact le_max_of_le_right (Real.exp_le_exp.2 (mul_le_of_le_one_left h hb1))
      · exact le_max_of_le_left (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hb h))
    have h2 := (convex_segment (𝕜 := ℝ) (0 : ℂ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (hd y).hasDerivWithinAt) hb (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have h3 : F 0 = 0 := by simp [hF, Finset.sum_range_succ']
    rw [h3, sub_zero, sub_zero] at h2
    calc _ ≤ _ := h2
      _ = _ := by ring

/-- Functions of `δ` and `w` which grow at most like a power of `w`, uniformly for `‖δ‖ ≤ 1`. -/
def PolyBdd (F : ℂ → ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ δ w : ℂ, ‖δ‖ ≤ 1 → ‖F δ w‖ ≤ C * (1 + ‖w‖) ^ N

namespace PolyBdd

variable {F G : ℂ → ℂ → ℂ}

theorem const (a : ℂ) : PolyBdd fun _ _ ↦ a := ⟨‖a‖, norm_nonneg _, 0, fun _ _ _ ↦ by simp⟩

theorem fst : PolyBdd fun δ _ ↦ δ := ⟨1, zero_le_one, 0, fun _ _ h ↦ by simpa using h⟩

theorem snd : PolyBdd fun _ w ↦ w := ⟨1, zero_le_one, 1, fun _ w _ ↦ by simp⟩

theorem add (hF : PolyBdd F) (hG : PolyBdd G) : PolyBdd fun δ w ↦ F δ w + G δ w := by
  obtain ⟨C, hC, N, h⟩ := hF
  obtain ⟨C', hC', N', h'⟩ := hG
  refine ⟨C + C', by positivity, N + N', fun δ w hδ ↦ (norm_add_le _ _).trans ?_⟩
  have h1 : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  rw [add_mul]
  refine add_le_add ((h δ w hδ).trans ?_) ((h' δ w hδ).trans ?_)
  · have := pow_le_pow_right₀ h1 (Nat.le_add_right N N'); gcongr
  · have := pow_le_pow_right₀ h1 (Nat.le_add_left N' N); gcongr

theorem mul (hF : PolyBdd F) (hG : PolyBdd G) : PolyBdd fun δ w ↦ F δ w * G δ w := by
  obtain ⟨C, hC, N, h⟩ := hF
  obtain ⟨C', hC', N', h'⟩ := hG
  refine ⟨C * C', by positivity, N + N', fun δ w hδ ↦ ?_⟩
  rw [norm_mul, pow_add]
  calc _ ≤ C * (1 + ‖w‖) ^ N * (C' * (1 + ‖w‖) ^ N') :=
        mul_le_mul (h δ w hδ) (h' δ w hδ) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem neg (hF : PolyBdd F) : PolyBdd fun δ w ↦ -F δ w := by
  obtain ⟨C, hC, N, h⟩ := hF
  exact ⟨C, hC, N, fun δ w hδ ↦ by rw [norm_neg]; exact h δ w hδ⟩

theorem sub (hF : PolyBdd F) (hG : PolyBdd G) : PolyBdd fun δ w ↦ F δ w - G δ w := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem pow (hF : PolyBdd F) (n : ℕ) : PolyBdd fun δ w ↦ F δ w ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hF

theorem div_const (hF : PolyBdd F) (a : ℂ) : PolyBdd fun δ w ↦ F δ w / a := by
  simpa only [div_eq_mul_inv] using hF.mul (const a⁻¹)

end PolyBdd

/-- Closes goals `PolyBdd F` for polynomials `F`. -/
macro "poly_bdd" : tactic => `(tactic| repeat' first
  | exact PolyBdd.const _ | exact PolyBdd.fst | exact PolyBdd.snd
  | apply PolyBdd.add | apply PolyBdd.sub | apply PolyBdd.mul | apply PolyBdd.neg
  | apply PolyBdd.pow | apply PolyBdd.div_const)

/-- The correction term of the phase. -/
noncomputable def quarticX (ρ δ w : ℂ) : ℂ := -(δ * (w ^ 3 + ρ * w ^ 2 / 2) + δ ^ 2 * (w ^ 4 / 4))

/-- The Gaussian factor. -/
noncomputable def quarticGauss (ρ w : ℂ) : ℂ := exp (-(3 / 2) * w ^ 2 - ρ * w)

/-- The first coefficients of `exp (quarticX ρ δ w)`. -/
noncomputable def qe1 (ρ w : ℂ) : ℂ := -(w ^ 3 + ρ * w ^ 2 / 2)

/-- The second coefficient. -/
noncomputable def qe2 (ρ w : ℂ) : ℂ := (w ^ 3 + ρ * w ^ 2 / 2) ^ 2 / 2 - w ^ 4 / 4

/-- The third coefficient. -/
noncomputable def qe3 (ρ w : ℂ) : ℂ :=
  (w ^ 3 + ρ * w ^ 2 / 2) * (w ^ 4 / 4) - (w ^ 3 + ρ * w ^ 2 / 2) ^ 3 / 6

/-- The expansion of `(1 + δ w) ^ m * exp (quarticX ρ δ w)` up to `δ ^ 3`, for `m ≤ 2`. -/
noncomputable def quarticS (m : ℕ) (ρ δ w : ℂ) : ℂ :=
  1 + δ * (qe1 ρ w + m * w) + δ ^ 2 * (qe2 ρ w + m * w * qe1 ρ w + m * (m - 1) / 2 * w ^ 2) +
    δ ^ 3 * (qe3 ρ w + m * w * qe2 ρ w + m * (m - 1) / 2 * w ^ 2 * qe1 ρ w)

theorem polyBdd_quarticS (m : ℕ) (ρ : ℂ) : PolyBdd (quarticS m ρ) := by
  unfold quarticS qe1 qe2 qe3
  poly_bdd

theorem exists_quarticS_remainder {m : ℕ} (hm : m ≤ 2) (ρ : ℂ) : ∃ R, PolyBdd R ∧ ∀ δ w,
    (1 + δ * w) ^ m * ∑ k ∈ Finset.range 4, quarticX ρ δ w ^ k / (k.factorial : ℂ) =
      quarticS m ρ δ w + δ ^ 4 * R δ w := by
  refine ⟨fun δ w ↦ (1 + δ * w) ^ m * ((w ^ 4 / 4) ^ 2 / 2 -
      (w ^ 3 + ρ * w ^ 2 / 2) ^ 2 * (w ^ 4 / 4) / 2 -
      δ * (w ^ 3 + ρ * w ^ 2 / 2) * (w ^ 4 / 4) ^ 2 / 2 - δ ^ 2 * (w ^ 4 / 4) ^ 3 / 6) +
      (m * w * qe3 ρ w + m * (m - 1) / 2 * w ^ 2 * (qe2 ρ w + δ * qe3 ρ w)), ?_, fun δ w ↦ ?_⟩
  · unfold qe2 qe3
    poly_bdd
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, quarticS, quarticX, qe1, qe2, qe3]
    norm_num [Nat.factorial]
    interval_cases m <;> norm_num <;> ring

/-- The pointwise error of the expansion. -/
theorem norm_sub_quarticS_le {m : ℕ} (hm : m ≤ 2) (ρ : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ δ w : ℂ,
    ‖δ‖ ≤ 1 → ‖(1 + δ * w) ^ m * exp (quarticX ρ δ w) - quarticS m ρ δ w‖ ≤
      ‖δ‖ ^ 4 * (C * (1 + ‖w‖) ^ N * max 1 (Real.exp (quarticX ρ δ w).re)) := by
  obtain ⟨R, ⟨C, hC, N, hR⟩, h⟩ := exists_quarticS_remainder hm ρ
  have hX : PolyBdd fun δ w ↦
      (1 + δ * w) ^ m * (-((w ^ 3 + ρ * w ^ 2 / 2) + δ * (w ^ 4 / 4))) ^ 4 := by poly_bdd
  obtain ⟨C', hC', N', hX⟩ := hX
  refine ⟨C' + C, by positivity, N' + N, fun δ w hδ ↦ ?_⟩
  have e1 : (1 + δ * w) ^ m * exp (quarticX ρ δ w) - quarticS m ρ δ w = (1 + δ * w) ^ m *
      (exp (quarticX ρ δ w) - ∑ k ∈ Finset.range 4, quarticX ρ δ w ^ k / (k.factorial : ℂ)) +
      δ ^ 4 * R δ w := by linear_combination h δ w
  have e2 : quarticX ρ δ w = δ * -((w ^ 3 + ρ * w ^ 2 / 2) + δ * (w ^ 4 / 4)) := by
    unfold quarticX; ring
  have h1 : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  have hM : 1 ≤ max 1 (Real.exp (quarticX ρ δ w).re) := le_max_left _ _
  set M := max 1 (Real.exp (quarticX ρ δ w).re)
  have b1 : ‖(1 + δ * w) ^ m * (exp (quarticX ρ δ w) -
      ∑ k ∈ Finset.range 4, quarticX ρ δ w ^ k / (k.factorial : ℂ))‖ ≤
      ‖δ‖ ^ 4 * (C' * (1 + ‖w‖) ^ N' * M) := by
    rw [norm_mul]
    calc _ ≤ ‖(1 + δ * w) ^ m‖ * (‖quarticX ρ δ w‖ ^ 4 * M) := by
          gcongr; exact norm_exp_sub_taylor_le 4 _
      _ = ‖δ‖ ^ 4 * (‖(1 + δ * w) ^ m *
          (-((w ^ 3 + ρ * w ^ 2 / 2) + δ * (w ^ 4 / 4))) ^ 4‖ * M) := by
          rw [e2, norm_mul, norm_mul, norm_pow (-_ : ℂ)]; ring
      _ ≤ _ := by gcongr; exact hX δ w hδ
  have b2 : ‖δ ^ 4 * R δ w‖ ≤ ‖δ‖ ^ 4 * (C * (1 + ‖w‖) ^ N * M) := by
    rw [norm_mul, norm_pow]
    gcongr
    exact (hR δ w hδ).trans (le_mul_of_one_le_right (by positivity) hM)
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
  rw [← mul_add, ← add_mul]
  have p1 := pow_le_pow_right₀ h1 (Nat.le_add_right N' N)
  have p2 := pow_le_pow_right₀ h1 (Nat.le_add_left N N')
  gcongr
  rw [add_mul]
  gcongr

/-! ### Integration over a ray -/

theorem exp_neg_sq_le {κ : ℝ} (hκ : 0 < κ) (ρ : ℂ) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ N * Real.exp (-(κ / 8 * r ^ 2) + ‖ρ‖ * r) ≤
      N.factorial * Real.exp (1 + 2 * (‖ρ‖ + 2) ^ 2 / κ) * Real.exp (-r) := by
  have h1 : (1 + r) ^ N ≤ N.factorial * Real.exp (1 + r) := by
    have := Real.pow_div_factorial_le_exp (1 + r) (by linarith) N
    rwa [div_le_iff₀' (by positivity)] at this
  have h2 : -(κ / 8 * r ^ 2) + ‖ρ‖ * r ≤ 2 * (‖ρ‖ + 2) ^ 2 / κ - 2 * r := by
    have : 0 ≤ κ / 8 * (r - 4 * (‖ρ‖ + 2) / κ) ^ 2 := by positivity
    have e : κ / 8 * (r - 4 * (‖ρ‖ + 2) / κ) ^ 2 =
        κ / 8 * r ^ 2 - (‖ρ‖ + 2) * r + 2 * (‖ρ‖ + 2) ^ 2 / κ := by field_simp; ring
    linarith
  calc _ ≤ N.factorial * Real.exp (1 + r) * Real.exp (2 * (‖ρ‖ + 2) ^ 2 / κ - 2 * r) := by gcongr
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

theorem norm_quarticGauss_le {κ : ℝ} (hκ : 0 < κ) (ρ : ℂ) {e : ℂ} (he : ‖e‖ = 1)
    (h : κ ≤ (e ^ 2).re) {r : ℝ} (hr : 0 ≤ r) :
    ‖quarticGauss ρ (r * e)‖ ≤ Real.exp (-(κ / 8 * r ^ 2) + ‖ρ‖ * r) := by
  rw [quarticGauss, norm_exp]
  refine Real.exp_le_exp.2 ?_
  have h1 : (-(3 / 2) * (r * e) ^ 2 - ρ * (r * e)).re = -(3 / 2) * r ^ 2 * (e ^ 2).re -
      (ρ * (r * e)).re := by
    rw [sub_re, show -(3 / 2) * (r * e) ^ 2 = ((-(3 / 2) * r ^ 2 : ℝ) : ℂ) * e ^ 2 by
      push_cast; ring, re_ofReal_mul]
  have h2 : -(ρ * (r * e)).re ≤ ‖ρ‖ * r := by
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans_eq ?_)
    rw [norm_mul, norm_mul, he, mul_one, norm_real, Real.norm_of_nonneg hr]
  have h3 : r ^ 2 * κ ≤ r ^ 2 * (e ^ 2).re := by gcongr
  have h4 : 0 ≤ r ^ 2 * κ := by positivity
  rw [h1]
  linarith

/-- A polynomially bounded function times the Gaussian factor decays exponentially. -/
theorem PolyBdd.exists_gauss_le {F : ℂ → ℂ → ℂ} (hF : PolyBdd F) {κ : ℝ} (hκ : 0 < κ) (ρ : ℂ) :
    ∃ C : ℝ, ∀ δ e : ℂ, ‖δ‖ ≤ 1 → ‖e‖ = 1 → κ ≤ (e ^ 2).re → ∀ r : ℝ, 0 ≤ r →
      ‖F δ (r * e) * quarticGauss ρ (r * e)‖ ≤ C * Real.exp (-r) := by
  obtain ⟨C, hC, N, h⟩ := hF
  refine ⟨C * (N.factorial * Real.exp (1 + 2 * (‖ρ‖ + 2) ^ 2 / κ)), fun δ e hδ he h1 r hr ↦ ?_⟩
  have h2 := h δ (r * e) hδ
  rw [norm_mul (r : ℂ), he, mul_one, norm_real, Real.norm_of_nonneg hr] at h2
  rw [norm_mul]
  calc _ ≤ C * (1 + r) ^ N * Real.exp (-(κ / 8 * r ^ 2) + ‖ρ‖ * r) := by
        gcongr; exact norm_quarticGauss_le hκ ρ he h1 hr
    _ = C * ((1 + r) ^ N * Real.exp (-(κ / 8 * r ^ 2) + ‖ρ‖ * r)) := by ring
    _ ≤ C * (N.factorial * Real.exp (1 + 2 * (‖ρ‖ + 2) ^ 2 / κ) * Real.exp (-r)) := by
        exact mul_le_mul_of_nonneg_left (exp_neg_sq_le hκ ρ N hr) hC
    _ = _ := by ring

theorem integrableOn_exp_neg_mul (C : ℝ) :
    IntegrableOn (fun r : ℝ ↦ C * Real.exp (-r)) (Ioi 0) :=
  (integrableOn_exp_neg_Ioi 0).const_mul C

theorem integrableOn_of_le_exp_neg {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ}
    (h : ∀ r, 0 ≤ r → ‖f r‖ ≤ C * Real.exp (-r)) : IntegrableOn f (Ioi 0) := by
  refine (integrableOn_exp_neg_mul C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using h r (le_of_lt hr)

theorem norm_integral_le_of_le_exp_neg {f : ℝ → ℂ} {C : ℝ}
    (h : ∀ r, 0 ≤ r → ‖f r‖ ≤ C * Real.exp (-r)) : ‖∫ r in Ioi (0 : ℝ), f r‖ ≤ C := by
  refine (norm_integral_le_of_norm_le (integrableOn_exp_neg_mul C) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using h r (le_of_lt hr)
  · rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-- The direction `e / c` is a direction of descent at the saddle point `c`. -/
structure SteepDir (κ : ℝ) (c e : ℂ) : Prop where
  norm_eq : ‖e‖ = 1
  gauss : κ ≤ (e ^ 2).re
  steep : ∀ r : ℝ, 0 ≤ r → κ ≤ (e ^ 2 * (6 + 4 * r * e / c ^ 2 + r ^ 2 * e ^ 2 / c ^ 4)).re

/-- The integrand `s ^ m * exp (-s ^ 4 / 4 - ρ s ^ 2 / 2 + b s)`. -/
noncomputable def quarticF (m : ℕ) (ρ b s : ℂ) : ℂ :=
  s ^ m * exp (-s ^ 4 / 4 - ρ * s ^ 2 / 2 + b * s)

theorem continuous_quarticF (m : ℕ) (ρ b : ℂ) : Continuous (quarticF m ρ b) := by
  unfold quarticF; fun_prop

theorem differentiable_quarticF (m : ℕ) (ρ b : ℂ) : Differentiable ℂ (quarticF m ρ b) := by
  unfold quarticF; fun_prop

/-- The leading factor at the saddle point `c`. -/
noncomputable def quarticLead (m : ℕ) (ρ c : ℂ) : ℂ :=
  c ^ m / c * exp (3 / 4 * c ^ 4 - ρ / 2 * c ^ 2)

theorem quarticF_saddle (m : ℕ) (ρ : ℂ) {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    quarticF m ρ (c ^ 3) (c + w / c) / c = quarticLead m ρ c *
      ((1 + (c ^ 2)⁻¹ * w) ^ m * exp (quarticX ρ (c ^ 2)⁻¹ w) * quarticGauss ρ w) := by
  have e1 : -(c + w / c) ^ 4 / 4 - ρ * (c + w / c) ^ 2 / 2 + c ^ 3 * (c + w / c) =
      (3 / 4 * c ^ 4 - ρ / 2 * c ^ 2) + (quarticX ρ (c ^ 2)⁻¹ w +
        (-(3 / 2) * w ^ 2 - ρ * w)) := by
    unfold quarticX; field_simp; ring
  have e2 : c + w / c = c * (1 + (c ^ 2)⁻¹ * w) := by field_simp
  rw [quarticF, e1, e2, mul_pow, quarticLead, quarticGauss, exp_add, exp_add]
  ring

theorem norm_exp_quarticX_mul_gauss_le {κ : ℝ} (hκ : 0 < κ) (ρ : ℂ) {c e : ℂ} (hc0 : c ≠ 0)
    (hc : ‖ρ‖ * ‖(c ^ 2)⁻¹‖ ≤ κ / 4) (h : SteepDir κ c e) {r : ℝ} (hr : 0 ≤ r) :
    max 1 (Real.exp (quarticX ρ (c ^ 2)⁻¹ (r * e)).re) * ‖quarticGauss ρ (r * e)‖ ≤
      Real.exp (-(κ / 8 * r ^ 2) + ‖ρ‖ * r) := by
  rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
  refine max_le (norm_quarticGauss_le hκ ρ h.norm_eq h.gauss hr) ?_
  rw [quarticGauss, norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [← add_re]
  have e1 : quarticX ρ (c ^ 2)⁻¹ (r * e) + (-(3 / 2) * (r * e) ^ 2 - ρ * (r * e)) =
      ((-(r ^ 2 / 4) : ℝ) : ℂ) * (e ^ 2 * (6 + 4 * r * e / c ^ 2 + r ^ 2 * e ^ 2 / c ^ 4)) -
      ρ * (r * e) - ((r ^ 2 / 2 : ℝ) : ℂ) * (ρ * (c ^ 2)⁻¹ * e ^ 2) := by
    unfold quarticX; push_cast; field_simp; ring
  rw [e1, sub_re, sub_re, re_ofReal_mul, re_ofReal_mul]
  have h2 : -(ρ * (r * e)).re ≤ ‖ρ‖ * r := by
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans_eq ?_)
    rw [norm_mul, norm_mul, h.norm_eq, mul_one, norm_real, Real.norm_of_nonneg hr]
  have h3 : -(ρ * (c ^ 2)⁻¹ * e ^ 2).re ≤ κ / 4 := by
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ?_)
    rwa [norm_mul, norm_mul, norm_pow, h.norm_eq, one_pow, mul_one]
  have h4 := mul_le_mul_of_nonneg_left (h.steep r hr) (by positivity : 0 ≤ r ^ 2 / 4)
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ r ^ 2 / 2)
  linarith

/-- **Expansion of the integral over a ray of descent from the saddle point.** -/
theorem rayIntegral_quartic_expansion {m : ℕ} (hm : m ≤ 2) (ρ : ℂ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ c e : ℂ, R ≤ ‖c‖ → SteepDir κ c e →
      IntegrableOn (fun r : ℝ ↦ quarticF m ρ (c ^ 3) (c + r * (e / c)) * (e / c)) (Ioi 0) ∧
      ‖rayIntegral (quarticF m ρ (c ^ 3)) c (e / c) - quarticLead m ρ c *
        rayIntegral (fun w ↦ quarticS m ρ (c ^ 2)⁻¹ w * quarticGauss ρ w) 0 e‖ ≤
        C * (‖quarticLead m ρ c‖ * ‖(c ^ 2)⁻¹‖ ^ 4) := by
  obtain ⟨C, hC, N, h⟩ := norm_sub_quarticS_le hm ρ
  obtain ⟨C₂, h₂⟩ := (polyBdd_quarticS m ρ).exists_gauss_le hκ ρ
  set C₁ := C * (N.factorial * Real.exp (1 + 2 * (‖ρ‖ + 2) ^ 2 / κ)) with hC₁
  refine ⟨C₁, max 1 (4 * ‖ρ‖ / κ), by positivity, le_max_left _ _, fun c e hc hd ↦ ?_⟩
  have hc1 : 1 ≤ ‖c‖ := (le_max_left _ _).trans hc
  have hc0 : c ≠ 0 := norm_pos_iff.1 (by linarith)
  have hδ : ‖(c ^ 2)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hc1)
  have hδ' : ‖ρ‖ * ‖(c ^ 2)⁻¹‖ ≤ κ / 4 := by
    have h1 : 4 * ‖ρ‖ ≤ ‖c‖ * κ := (div_le_iff₀ hκ).1 ((le_max_right _ _).trans hc)
    have h2 : ‖c‖ * κ ≤ ‖c‖ ^ 2 * κ := by
      gcongr; exact le_self_pow₀ hc1 two_ne_zero
    rw [norm_inv, norm_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  set δ := (c ^ 2)⁻¹ with hδe
  set L := quarticLead m ρ c
  have e1 : ∀ r : ℝ, quarticF m ρ (c ^ 3) (c + r * (e / c)) * (e / c) =
      L * ((1 + δ * (r * e)) ^ m * exp (quarticX ρ δ (r * e)) * quarticGauss ρ (r * e) * e) := by
    intro r
    have := quarticF_saddle m ρ hc0 (r * e)
    rw [show (r : ℂ) * (e / c) = r * e / c by ring]
    calc _ = quarticF m ρ (c ^ 3) (c + r * e / c) / c * e := by ring
      _ = _ := by rw [this]; ring
  have b1 : ∀ r : ℝ, 0 ≤ r → ‖quarticF m ρ (c ^ 3) (c + r * (e / c)) * (e / c) -
      L * (quarticS m ρ δ (r * e) * quarticGauss ρ (r * e) * e)‖ ≤
      (C₁ * (‖L‖ * ‖δ‖ ^ 4)) * Real.exp (-r) := by
    intro r hr
    have h1 := h δ (r * e) hδ
    rw [norm_mul (r : ℂ), hd.norm_eq, mul_one, norm_real, Real.norm_of_nonneg hr] at h1
    have h3 := norm_exp_quarticX_mul_gauss_le hκ ρ hc0 hδ' hd hr
    rw [e1, show L * ((1 + δ * (r * e)) ^ m * exp (quarticX ρ δ (r * e)) *
      quarticGauss ρ (r * e) * e) - L * (quarticS m ρ δ (r * e) * quarticGauss ρ (r * e) * e) =
      L * (((1 + δ * (r * e)) ^ m * exp (quarticX ρ δ (r * e)) - quarticS m ρ δ (r * e)) *
        quarticGauss ρ (r * e) * e) by ring, norm_mul, norm_mul, norm_mul, hd.norm_eq, mul_one]
    set M := max 1 (Real.exp (quarticX ρ δ (r * e)).re)
    calc _ ≤ ‖L‖ * (‖δ‖ ^ 4 * (C * (1 + r) ^ N * M) * ‖quarticGauss ρ (r * e)‖) := by gcongr
      _ = ‖L‖ * ‖δ‖ ^ 4 * (C * ((1 + r) ^ N * (M * ‖quarticGauss ρ (r * e)‖))) := by ring
      _ ≤ ‖L‖ * ‖δ‖ ^ 4 * (C * ((1 + r) ^ N * Real.exp (-(κ / 8 * r ^ 2) + ‖ρ‖ * r))) := by
        gcongr
      _ ≤ ‖L‖ * ‖δ‖ ^ 4 * (C * (N.factorial * Real.exp (1 + 2 * (‖ρ‖ + 2) ^ 2 / κ) *
          Real.exp (-r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_neg_sq_le hκ ρ N hr) hC)
          (by positivity)
      _ = _ := by rw [hC₁]; ring
  have c1 : Continuous fun r : ℝ ↦ quarticF m ρ (c ^ 3) (c + r * (e / c)) * (e / c) :=
    ((continuous_quarticF _ _ _).comp (by fun_prop)).mul_const _
  have c2 : Continuous fun r : ℝ ↦ L * (quarticS m ρ δ (r * e) * quarticGauss ρ (r * e) * e) := by
    unfold quarticS quarticGauss qe1 qe2 qe3; fun_prop
  have i2 : IntegrableOn (fun r : ℝ ↦ L * (quarticS m ρ δ (r * e) * quarticGauss ρ (r * e) * e))
      (Ioi 0) := by
    refine integrableOn_of_le_exp_neg (C := ‖L‖ * C₂) c2 fun r hr ↦ ?_
    rw [norm_mul, norm_mul _ e, hd.norm_eq, mul_one, mul_assoc]
    gcongr
    exact h₂ δ e hδ hd.norm_eq hd.gauss r hr
  have i3 := integrableOn_of_le_exp_neg (c1.sub c2) b1
  have i1 : IntegrableOn (fun r : ℝ ↦ quarticF m ρ (c ^ 3) (c + r * (e / c)) * (e / c))
      (Ioi 0) := by
    refine (i3.add i2).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    simp
  refine ⟨i1, ?_⟩
  have := norm_integral_le_of_le_exp_neg b1
  rw [integral_sub i1 i2, integral_const_mul] at this
  simpa only [rayIntegral, zero_add] using this

end RiemannHilbert
