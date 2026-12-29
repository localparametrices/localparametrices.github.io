module

public import LocalParametrices.SpecialFunctions.QuarticValleys
public import LocalParametrices.SpecialFunctions.Airy

/-!
# Uniform expansions of quartic integrals

`quarticAxis m ρ b u` is the integral of `s ^ m * exp (-s ^ 4 / 4 - ρ s ^ 2 / 2 + b s)` from `0` to
infinity in the direction `u`, where `u ^ 4 = 1`. We expand the differences of these integrals for
`b = c ^ 3`, `c → ∞`, up to a relative error `O(c ^ (-8))`.

* `quarticAxis_sub_expansion`: the contribution of the saddle point near `c`.
* `quarticAxis_line`: the integral from `-u` to `u`, for `c` close to the direction `u`.
* `quarticAxis_corner`: the integral from `I u` to `u`, uniformly for `c` in a sector which contains
  all directions between `15` and `75` degrees from `u`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace RiemannHilbert

/-- The integral from `0` to infinity in the direction `u`. -/
noncomputable def quarticAxis (m : ℕ) (ρ b u : ℂ) : ℂ := rayIntegral (quarticF m ρ b) 0 u

/-- The convex cone around the direction `u` in which the integrand decays. -/
def valleyCone (u : ℂ) : Set ℂ := {s | 5 * |(s * conj u).im| ≤ 2 * (s * conj u).re}

theorem convex_valleyCone (u : ℂ) : Convex ℝ (valleyCone u) := by
  intro x hx y hy a b ha hb _
  simp only [valleyCone, mem_ofPred_eq] at *
  have h1 : (a • x + b • y) * conj u = a * (x * conj u) + b * (y * conj u) := by
    rw [real_smul, real_smul]; ring
  rw [h1, add_im, add_re, im_ofReal_mul, im_ofReal_mul, re_ofReal_mul, re_ofReal_mul]
  have h2 := abs_add_le (a * (x * conj u).im) (b * (y * conj u).im)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h2
  have := mul_le_mul_of_nonneg_left hx ha
  have := mul_le_mul_of_nonneg_left hy hb
  linarith

theorem norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; ring

theorem re_pow_four (z : ℂ) : (z ^ 4).re = z.re ^ 4 - 6 * z.re ^ 2 * z.im ^ 2 + z.im ^ 4 := by
  rw [show z ^ 4 = (z * z) * (z * z) by ring]
  simp only [mul_re, mul_im]; ring

theorem re_pow_four_ge_of_mem {u : ℂ} (hu : u ^ 4 = 1) (hu1 : ‖u‖ = 1) {s : ℂ}
    (hs : s ∈ valleyCone u) : 1 / 50 * ‖s‖ ^ 4 ≤ (s ^ 4).re := by
  have h1 : s ^ 4 = (s * conj u) ^ 4 := by rw [mul_pow, ← map_pow, hu, map_one, mul_one]
  have h2 : ‖s‖ = ‖s * conj u‖ := by rw [norm_mul, norm_conj, hu1, mul_one]
  rw [h1, h2]
  rw [valleyCone, mem_ofPred_eq] at hs
  generalize s * conj u = z at hs
  have h3 : ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [← norm_sq_eq]; ring
  rw [re_pow_four, h3]
  have h4 : 25 * z.im ^ 2 ≤ 4 * z.re ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hs 2
    rw [mul_pow, sq_abs, mul_pow] at this; linarith
  nlinarith [sq_nonneg z.re, sq_nonneg z.im, mul_nonneg (sub_nonneg.2 h4) (sq_nonneg z.re),
    mul_nonneg (sub_nonneg.2 h4) (sq_nonneg z.im)]

/-- Exponential decay in the cone. -/
theorem exists_norm_quarticF_le_uniform (m : ℕ) (P B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ b : ℂ,
    ‖ρ‖ ≤ P → ‖b‖ ≤ B → ∀ u : ℂ, u ^ 4 = 1 → ‖u‖ = 1 →
      ∀ s ∈ valleyCone u, ‖quarticF m ρ b s‖ ≤ C * Real.exp (-‖s‖) := by
  set E := P + B + 2 with hE
  refine ⟨m.factorial * Real.exp (E + 50 * E ^ 2), by positivity,
    fun ρ b hρ hb u hu hu1 s hs ↦ ?_⟩
  set D := ‖ρ‖ + ‖b‖ + 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hDE : D ≤ E := by linarith
  have h1 := re_pow_four_ge_of_mem hu hu1 hs
  set t := ‖s‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have h2 : t ^ m ≤ m.factorial * Real.exp t := by
    have := Real.pow_div_factorial_le_exp t ht0 m
    rwa [div_le_iff₀' (by positivity)] at this
  have h3 : (-s ^ 4 / 4 - ρ * s ^ 2 / 2 + b * s).re ≤ -(1 / 200 * t ^ 4) + ‖ρ‖ * t ^ 2 +
      ‖b‖ * t := by
    have a1 : (-s ^ 4 / 4 - ρ * s ^ 2 / 2 + b * s).re = -(s ^ 4).re / 4 +
        (-(ρ * s ^ 2 / 2)).re + (b * s).re := by
      rw [add_re, sub_eq_add_neg, add_re, show -s ^ 4 / 4 = ((-1 / 4 : ℝ) : ℂ) * s ^ 4 by
        push_cast; ring, re_ofReal_mul]; ring
    have a2 : (-(ρ * s ^ 2 / 2)).re ≤ ‖ρ‖ * t ^ 2 := by
      refine (re_le_norm _).trans ?_
      rw [norm_neg, norm_div, norm_mul, norm_pow]
      have : 0 ≤ ‖ρ‖ * t ^ 2 := by positivity
      norm_num; linarith
    have a3 : (b * s).re ≤ ‖b‖ * t := (re_le_norm _).trans_eq (norm_mul _ _)
    rw [a1]; linarith
  have h4 : -(1 / 200 * t ^ 4) + ‖ρ‖ * t ^ 2 + ‖b‖ * t + 2 * t ≤ D + 50 * D ^ 2 := by
    have b1 : t ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg (t - 1)]
    have b2 : (‖b‖ + 2) * t ≤ (‖b‖ + 2) * (t ^ 2 + 1) := by gcongr
    have b3 : 0 ≤ 1 / 200 * (t ^ 2 - 100 * D) ^ 2 := by positivity
    have b4 : 0 ≤ ‖ρ‖ := norm_nonneg _
    have b5 : D * t ^ 2 = ‖ρ‖ * t ^ 2 + (‖b‖ + 2) * t ^ 2 := by rw [hD]; ring
    have b6 : D = ‖ρ‖ + ‖b‖ + 2 := hD
    nlinarith
  rw [quarticF, norm_mul, norm_pow, norm_exp]
  calc _ ≤ m.factorial * Real.exp t * Real.exp (E + 50 * E ^ 2 - 2 * t) := by
        have : D ^ 2 ≤ E ^ 2 := by gcongr
        gcongr; linarith
    _ = _ := by rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

theorem exists_norm_quarticF_le (m : ℕ) (ρ b : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, u ^ 4 = 1 → ‖u‖ = 1 →
    ∀ s ∈ valleyCone u, ‖quarticF m ρ b s‖ ≤ C * Real.exp (-‖s‖) := by
  obtain ⟨C, hC, h⟩ := exists_norm_quarticF_le_uniform m ‖ρ‖ ‖b‖
  exact ⟨C, hC, h ρ b le_rfl le_rfl⟩

/-- The direction `d` is close to `u`. -/
def NearAxis (u d : ℂ) : Prop := 0 < (d * conj u).re ∧ 3 * |(d * conj u).im| ≤ (d * conj u).re

theorem NearAxis.entersAt {u d : ℂ} (h : NearAxis u d) (a : ℂ) :
    EntersAt (valleyCone u) u a d := by
  refine ⟨?_, h.1⟩
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop
    ((5 * |(a * conj u).im| + 2 * |(a * conj u).re|) / (1 / 3 * (d * conj u).re))] with r hr hr2
  rw [div_le_iff₀ (by have := h.1; positivity)] at hr2
  rw [valleyCone, mem_ofPred_eq, add_mul, mul_assoc, add_re, add_im, re_ofReal_mul, im_ofReal_mul]
  have h1 := abs_add_le (a * conj u).im (r * (d * conj u).im)
  rw [abs_mul, abs_of_nonneg hr] at h1
  have h2 := neg_abs_le (a * conj u).re
  have h3 := mul_le_mul_of_nonneg_left h.2 hr
  linarith

theorem mul_mem_valleyCone {u : ℂ} (hu1 : ‖u‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    0 + (r : ℂ) * u ∈ valleyCone u := by
  have h1 : u * conj u = 1 := by rw [mul_conj, normSq_eq_norm_sq, hu1]; norm_num
  rw [valleyCone, mem_ofPred_eq, zero_add, mul_assoc, h1, mul_one, ofReal_im, ofReal_re]
  simpa using hr

theorem integrableOn_quarticAxis (m : ℕ) (ρ b : ℂ) {u : ℂ} (hu : u ^ 4 = 1) (hu1 : ‖u‖ = 1) :
    IntegrableOn (fun r : ℝ ↦ quarticF m ρ b (0 + r * u) * u) (Ioi 0) := by
  obtain ⟨C, -, hC⟩ := exists_norm_quarticF_le m ρ b
  refine integrableOn_of_le_exp_neg (C := C)
    (((continuous_quarticF _ _ _).comp (by fun_prop)).mul_const _) fun r hr ↦ ?_
  have h2 := hC u hu hu1 (0 + r * u) (mul_mem_valleyCone hu1 hr)
  rw [norm_mul, hu1, mul_one]
  refine h2.trans_eq ?_
  rw [zero_add, norm_mul, hu1, mul_one, norm_real, Real.norm_of_nonneg hr]

/-- The contribution of one saddle point. -/
noncomputable def quarticW (m : ℕ) (ρ c : ℂ) : ℂ :=
  quarticLead m ρ c * (√(2 * Real.pi / 3) * exp (ρ ^ 2 / 6) * quarticG m ρ (c ^ 2)⁻¹)

/-- The integral between two valleys which can be reached from the saddle point along rays of
descent. -/
theorem quarticAxis_sub_expansion {m : ℕ} (hm : m ≤ 2) (ρ : ℂ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ c e e' u u' : ℂ, R ≤ ‖c‖ → SteepDir κ c e → SteepDir κ c e' →
      0 < e.re → e'.re < 0 → u ^ 4 = 1 → ‖u‖ = 1 → u' ^ 4 = 1 → ‖u'‖ = 1 →
      NearAxis u (e / c) → NearAxis u' (e' / c) →
      ‖quarticAxis m ρ (c ^ 3) u - quarticAxis m ρ (c ^ 3) u' - quarticW m ρ c‖ ≤
        C * (‖quarticLead m ρ c‖ * ‖(c ^ 2)⁻¹‖ ^ 4) := by
  obtain ⟨C, R, hC, hR, h⟩ := rayIntegral_quartic_expansion hm ρ hκ
  refine ⟨2 * C, R, by positivity, hR, fun c e e' u u' hc hd hd' hr hr' hu hu1 hu' hu1' hn hn' ↦ ?_⟩
  obtain ⟨i1, b1⟩ := h c e hc hd
  obtain ⟨i2, b2⟩ := h c e' hc hd'
  have hδ : ‖(c ^ 2)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (hR.trans hc))
  obtain ⟨g, hg⟩ := exists_primitive (differentiable_quarticF m ρ (c ^ 3))
  obtain ⟨D, -, hD⟩ := exists_norm_quarticF_le m ρ (c ^ 3)
  have near : ∀ {u : ℂ}, ‖u‖ = 1 → NearAxis u u := fun {u} hu1 ↦ by
    have h1 : u * conj u = 1 := by rw [mul_conj, normSq_eq_norm_sq, hu1]; norm_num
    rw [NearAxis, h1]; norm_num
  have s1 := rayIntegral_sub_rayIntegral hg (convex_valleyCone u) (hD u hu hu1) hu1
    (hn.entersAt c) ((near hu1).entersAt 0) i1 (integrableOn_quarticAxis m ρ _ hu hu1)
  have s2 := rayIntegral_sub_rayIntegral hg (convex_valleyCone u') (hD u' hu' hu1') hu1'
    (hn'.entersAt c) ((near hu1').entersAt 0) i2 (integrableOn_quarticAxis m ρ _ hu' hu1')
  rw [rayIntegral_quarticS m hκ ρ hδ hd.norm_eq hd.gauss] at b1
  rw [rayIntegral_quarticS m hκ ρ hδ hd'.norm_eq hd'.gauss] at b2
  have s3 := rayIntegral_gauss_sub hκ ρ hd.norm_eq hd.gauss hr hd'.norm_eq hd'.gauss hr'
  have e1 : quarticAxis m ρ (c ^ 3) u - quarticAxis m ρ (c ^ 3) u' - quarticW m ρ c =
      (rayIntegral (quarticF m ρ (c ^ 3)) c (e / c) - quarticLead m ρ c *
        (quarticG m ρ (c ^ 2)⁻¹ * rayIntegral (quarticGauss ρ) 0 e - quarticQ m ρ (c ^ 2)⁻¹ 0)) -
      (rayIntegral (quarticF m ρ (c ^ 3)) c (e' / c) - quarticLead m ρ c *
        (quarticG m ρ (c ^ 2)⁻¹ * rayIntegral (quarticGauss ρ) 0 e' -
          quarticQ m ρ (c ^ 2)⁻¹ 0)) := by
    rw [quarticW, ← s3, quarticAxis, quarticAxis]
    linear_combination s2 - s1
  rw [e1]
  refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans_eq ?_)
  ring

/-! ### Directions of descent -/

/-- A criterion for directions of descent; `d` is the direction in the `s`-plane. -/
theorem steepDir_of {κ : ℝ} {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (h2 : κ * (‖d‖ * ‖c‖) ^ 2 ≤ ((d * c) ^ 2).re)
    (h : ∀ t : ℝ, 0 ≤ t → κ * (‖d‖ * ‖c‖) ^ 2 ≤
      6 * ((d * c) ^ 2).re + 4 * t * (d ^ 3 * c).re + t ^ 2 * (d ^ 4).re) :
    SteepDir κ c (d * c / (‖d‖ * ‖c‖ : ℝ)) := by
  have hn : 0 < ‖d‖ * ‖c‖ := by positivity
  set n := ‖d‖ * ‖c‖ with hne
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨?_, ?_, fun r hr ↦ ?_⟩
  · rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hn.le, div_self hn.ne']
  · rw [div_pow, ← ofReal_pow, div_ofReal_re, le_div_iff₀ (by positivity)]; exact h2
  · have e1 : (d * c / n) ^ 2 * (6 + 4 * r * (d * c / n) / c ^ 2 +
        r ^ 2 * (d * c / n) ^ 2 / c ^ 4) =
        (6 * (d * c) ^ 2 + ((4 * (r / n) : ℝ) : ℂ) * (d ^ 3 * c) +
          (((r / n) ^ 2 : ℝ) : ℂ) * d ^ 4) /
          ((n ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp
    have e2 : (6 * (d * c) ^ 2).re = 6 * ((d * c) ^ 2).re := by
      rw [show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
    rw [e1, div_ofReal_re, add_re, add_re, re_ofReal_mul, re_ofReal_mul, e2,
      le_div_iff₀ (by positivity)]
    exact h (r / n) (by positivity)

theorem nearAxis_of {u d c : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (h : NearAxis u d) :
    NearAxis u (d * c / (‖d‖ * ‖c‖ : ℝ) / c) := by
  have e : d * c / (‖d‖ * ‖c‖ : ℝ) / c * conj u = (((‖d‖ * ‖c‖)⁻¹ : ℝ) : ℂ) * (d * conj u) := by
    have : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc
    have : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hd
    push_cast; field_simp
  have hp : 0 < (‖d‖ * ‖c‖)⁻¹ := by positivity
  rw [NearAxis, e, re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_pos hp]
  refine ⟨mul_pos hp h.1, ?_⟩
  have := mul_le_mul_of_nonneg_left h.2 hp.le
  linarith

/-- A fourth root of unity on one of the four half-axes. -/
theorem sq_eq_of_pow_four {u : ℂ} (hu : u ^ 4 = 1) : u ^ 2 = 1 ∨ u ^ 2 = -1 := by
  have : (u ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hu
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [this, one_pow])

theorem mul_conj_self {u : ℂ} (hu1 : ‖u‖ = 1) : u * conj u = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hu1]; norm_num

/-- The criterion in terms of `z = c / u` and `k = d / u`. -/
theorem steepDir_of' {κ : ℝ} {u z k : ℂ} (hu : u ^ 4 = 1) (hu1 : ‖u‖ = 1) (hz : z ≠ 0) (hk : k ≠ 0)
    (h2 : κ * (‖k‖ ^ 2 * ‖z‖ ^ 2) ≤ ((k * z) ^ 2).re)
    (h : ∀ t : ℝ, 0 ≤ t → κ * (‖k‖ ^ 2 * ‖z‖ ^ 2) ≤
      6 * ((k * z) ^ 2).re + 4 * t * (k ^ 3 * z).re + t ^ 2 * (k ^ 4).re) :
    SteepDir κ (z * u) (u ^ 2 * (k * z) / (‖k‖ * ‖z‖ : ℝ)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have e1 : ((k * u) * (z * u)) ^ 2 = (k * z) ^ 2 := by linear_combination (k * z) ^ 2 * hu
  have e2 : (k * u) ^ 3 * (z * u) = k ^ 3 * z := by linear_combination k ^ 3 * z * hu
  have e3 : (k * u) ^ 4 = k ^ 4 := by linear_combination k ^ 4 * hu
  have e4 : u ^ 2 * (k * z) = (k * u) * (z * u) := by ring
  have e5 : ‖k‖ * ‖z‖ = ‖k * u‖ * ‖z * u‖ := by rw [norm_mul, norm_mul, hu1, mul_one, mul_one]
  rw [e4, e5]
  refine steepDir_of (mul_ne_zero hz hu0) (mul_ne_zero hk hu0) ?_ fun t ht ↦ ?_
  · rw [← e5, e1, mul_pow]; exact h2
  · rw [← e5, e1, e2, e3, mul_pow]; exact h t ht

theorem nearAxis_of' {u v z k : ℂ} (hu1 : ‖u‖ = 1) (hz : z ≠ 0) (hk : k ≠ 0)
    (h : NearAxis v (k * u)) :
    NearAxis v (u ^ 2 * (k * z) / (‖k‖ * ‖z‖ : ℝ) / (z * u)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have e4 : u ^ 2 * (k * z) = (k * u) * (z * u) := by ring
  have e5 : ‖k‖ * ‖z‖ = ‖k * u‖ * ‖z * u‖ := by rw [norm_mul, norm_mul, hu1, mul_one, mul_one]
  rw [e4, e5]
  exact nearAxis_of (mul_ne_zero hz hu0) (mul_ne_zero hk hu0) h

/-- A version of `quarticAxis_sub_expansion` which takes care of the orientation. -/
theorem quarticAxis_sub_expansion' {m : ℕ} (hm : m ≤ 2) (ρ : ℂ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z k k' u v : ℂ, R ≤ ‖z‖ → k ≠ 0 → k' ≠ 0 →
      u ^ 4 = 1 → ‖u‖ = 1 → v ^ 4 = 1 → ‖v‖ = 1 →
      SteepDir κ (z * u) (u ^ 2 * (k * z) / (‖k‖ * ‖z‖ : ℝ)) →
      SteepDir κ (z * u) (u ^ 2 * (k' * z) / (‖k'‖ * ‖z‖ : ℝ)) →
      0 < (k * z).re → (k' * z).re < 0 → NearAxis u (k * u) → NearAxis v (k' * u) →
      ‖u ^ 2 * (quarticAxis m ρ ((z * u) ^ 3) u - quarticAxis m ρ ((z * u) ^ 3) v) -
        quarticW m ρ (z * u)‖ ≤ C * (‖quarticLead m ρ (z * u)‖ * ‖((z * u) ^ 2)⁻¹‖ ^ 4) := by
  obtain ⟨C, R, hC, hR, h⟩ := quarticAxis_sub_expansion hm ρ hκ
  refine ⟨C, R, hC, hR, fun z k k' u v hz hk hk' hu hu1 hv hv1 hs hs' hr hr' hn hn' ↦ ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have n1 := nearAxis_of' (u := u) hu1 hz0 hk hn
  have n2 := nearAxis_of' (u := u) hu1 hz0 hk' hn'
  have hc : R ≤ ‖z * u‖ := by rwa [norm_mul, hu1, mul_one]
  have p1 : 0 < ‖k‖ * ‖z‖ := by positivity
  have p2 : 0 < ‖k'‖ * ‖z‖ := by positivity
  rcases sq_eq_of_pow_four hu with h1 | h1
  · rw [h1, one_mul] at hs hs' n1 n2
    rw [h1, one_mul]
    refine h _ _ _ _ _ hc hs hs' ?_ ?_ hu hu1 hv hv1 n1 n2
    · rw [div_ofReal_re]; positivity
    · rw [div_ofReal_re]; exact div_neg_of_neg_of_pos hr' p2
  · rw [h1, neg_one_mul] at hs hs' n1 n2
    rw [h1, neg_one_mul, neg_sub]
    refine h _ _ _ _ _ hc hs' hs ?_ ?_ hv hv1 hu hu1 n2 n1
    · rw [div_ofReal_re, neg_re]; exact div_pos (by linarith) p2
    · rw [div_ofReal_re, neg_re]; exact div_neg_of_neg_of_pos (by linarith) p1

/-- The integral from `-u` to `u`, for `c = z u` with `z` close to the positive axis. -/
theorem quarticAxis_line {m : ℕ} (hm : m ≤ 2) (ρ : ℂ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z u : ℂ, R ≤ ‖z‖ → u ^ 4 = 1 → ‖u‖ = 1 →
      0 < z.re → 36 * z.im ^ 2 ≤ 10 * z.re ^ 2 →
      ‖u ^ 2 * (quarticAxis m ρ ((z * u) ^ 3) u - quarticAxis m ρ ((z * u) ^ 3) (-u)) -
        quarticW m ρ (z * u)‖ ≤ C * (‖quarticLead m ρ (z * u)‖ * ‖((z * u) ^ 2)⁻¹‖ ^ 4) := by
  obtain ⟨C, R, hC, hR, h⟩ := quarticAxis_sub_expansion' hm ρ (κ := 1 / 50) (by norm_num)
  refine ⟨C, R, hC, hR, fun z u hz hu hu1 h1 h2 ↦ ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hs : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, mul_re]; ring
  have hp : 0 < z.re ^ 2 := by positivity
  refine h z 1 (-1) u (-u) hz one_ne_zero (by simp) hu hu1 (by rw [← hu]; ring)
    (by rwa [norm_neg]) ?_ ?_ (by simpa using h1) (by simpa using h1) ?_ ?_
  · refine steepDir_of' hu hu1 hz0 one_ne_zero ?_ fun t ht ↦ ?_
    · rw [norm_one, one_mul, norm_sq_eq, hs]; linarith
    · rw [norm_one, one_mul, norm_sq_eq, hs]
      simp only [one_pow, one_mul, one_re]
      nlinarith [sq_nonneg (t + 2 * z.re)]
  · refine steepDir_of' hu hu1 hz0 (by simp) ?_ fun t ht ↦ ?_
    · rw [norm_neg, norm_one, neg_one_mul, neg_sq, norm_sq_eq, hs]; linarith
    · rw [norm_neg, norm_one, neg_one_mul, neg_sq, norm_sq_eq, hs,
        show (-1 : ℂ) ^ 3 * z = -z by ring, show (-1 : ℂ) ^ 4 = 1 by norm_num, neg_re, one_re]
      nlinarith [sq_nonneg (t - 2 * z.re)]
  · rw [NearAxis, one_mul, mul_conj_self hu1]; norm_num
  · rw [NearAxis, neg_one_mul, map_neg, neg_mul_neg, mul_conj_self hu1]; norm_num

/-- The integral from `I u` to `u`, for `c = z u` with `z` close to the diagonal. -/
theorem quarticAxis_diagonal {m : ℕ} (hm : m ≤ 2) (ρ : ℂ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z u : ℂ, R ≤ ‖z‖ → u ^ 4 = 1 → ‖u‖ = 1 →
      0 < z.re → 10 * z.im ≤ 19 * z.re → 10 * z.re ≤ 19 * z.im →
      ‖u ^ 2 * (quarticAxis m ρ ((z * u) ^ 3) u - quarticAxis m ρ ((z * u) ^ 3) (I * u)) -
        quarticW m ρ (z * u)‖ ≤ C * (‖quarticLead m ρ (z * u)‖ * ‖((z * u) ^ 2)⁻¹‖ ^ 4) := by
  obtain ⟨C, R, hC, hR, h⟩ := quarticAxis_sub_expansion' hm ρ (κ := 1 / 50) (by norm_num)
  refine ⟨C, R, hC, hR, fun z u hz hu hu1 h0 h1 h2 ↦ ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hy : 0 < z.im := by linarith
  have n1 : ‖(3 - I : ℂ)‖ ^ 2 = 10 := by rw [norm_sq_eq]; norm_num
  have n2 : ‖(-1 + 3 * I : ℂ)‖ ^ 2 = 10 := by rw [norm_sq_eq]; norm_num
  have k1 : (3 - I : ℂ) ≠ 0 := fun h ↦ by rw [h] at n1; norm_num at n1
  have k2 : (-1 + 3 * I : ℂ) ≠ 0 := fun h ↦ by rw [h] at n2; norm_num at n2
  have q1 : (((3 - I) * z) ^ 2).re = 8 * (z.re ^ 2 - z.im ^ 2) + 12 * (z.re * z.im) := by
    simp [sq, mul_re, mul_im]; ring
  have q2 : (((-1 + 3 * I) * z) ^ 2).re = 8 * (z.im ^ 2 - z.re ^ 2) + 12 * (z.re * z.im) := by
    simp [sq, mul_re, mul_im]; ring
  have c1 : ((3 - I) ^ 3 * z).re = 18 * z.re + 26 * z.im := by
    rw [show (3 - I) ^ 3 = 18 - 26 * I by linear_combination (9 - I) * I_sq]
    simp
  have c2 : ((-1 + 3 * I) ^ 3 * z).re = 26 * z.re + 18 * z.im := by
    rw [show (-1 + 3 * I) ^ 3 = 26 - 18 * I by linear_combination (-27 + 27 * I) * I_sq]
    simp
  have f1 : ((3 - I) ^ 4).re = 28 := by
    rw [show (3 - I) ^ 4 = 28 - 96 * I by linear_combination (53 - 12 * I + I ^ 2) * I_sq]
    simp
  have f2 : ((-1 + 3 * I) ^ 4).re = 28 := by
    rw [show (-1 + 3 * I) ^ 4 = 28 + 96 * I by
      linear_combination (-27 - 108 * I + 81 * I ^ 2) * I_sq]
    simp
  have g1 : 1 / 5 * (z.re ^ 2 + z.im ^ 2) ≤ 8 * (z.re ^ 2 - z.im ^ 2) + 12 * (z.re * z.im) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) h0.le, mul_nonneg (sub_nonneg.2 h1) hy.le]
  have g2 : 1 / 5 * (z.re ^ 2 + z.im ^ 2) ≤ 8 * (z.im ^ 2 - z.re ^ 2) + 12 * (z.re * z.im) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h2) h0.le, mul_nonneg (sub_nonneg.2 h2) hy.le]
  have g0 : 0 ≤ z.re ^ 2 + z.im ^ 2 := by positivity
  have hI : (I * u) ^ 4 = 1 := by rw [mul_pow, I_pow_four, hu, one_mul]
  refine h z (3 - I) (-1 + 3 * I) u (I * u) hz k1 k2 hu hu1 hI
    (by rw [norm_mul, norm_I, hu1, one_mul]) ?_ ?_ ?_ ?_ ?_ ?_
  · refine steepDir_of' hu hu1 hz0 k1 ?_ fun t ht ↦ ?_
    · rw [n1, norm_sq_eq, q1]; linarith
    · rw [n1, norm_sq_eq, q1, c1, f1]
      have : 0 ≤ 4 * t * (18 * z.re + 26 * z.im) + t ^ 2 * 28 := by positivity
      linarith
  · refine steepDir_of' hu hu1 hz0 k2 ?_ fun t ht ↦ ?_
    · rw [n2, norm_sq_eq, q2]; linarith
    · rw [n2, norm_sq_eq, q2, c2, f2]
      have : 0 ≤ 4 * t * (26 * z.re + 18 * z.im) + t ^ 2 * 28 := by positivity
      linarith
  · simp; linarith
  · simp; linarith
  · rw [NearAxis, mul_assoc, mul_conj_self hu1]; norm_num
  · rw [NearAxis, map_mul, conj_I, show (-1 + 3 * I) * u * (-I * conj u) =
      (-1 + 3 * I) * -I * (u * conj u) by ring, mul_conj_self hu1]
    norm_num

/-! ### Dominated saddle points -/

theorem exists_norm_quarticW_le (m : ℕ) (ρ : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℂ, 1 ≤ ‖c‖ →
    ‖quarticW m ρ c‖ ≤ C * ‖quarticLead m ρ c‖ := by
  refine ⟨‖(√(2 * Real.pi / 3) * exp (ρ ^ 2 / 6) : ℂ)‖ *
    (1 + ‖quarticG1 m ρ‖ + ‖quarticG2 m ρ‖ + ‖quarticG3 m ρ‖), by positivity, fun c hc ↦ ?_⟩
  have hδ : ‖(c ^ 2)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hc)
  have h1 : ∀ (k : ℕ) (a : ℂ), ‖(c ^ 2)⁻¹ ^ k * a‖ ≤ ‖a‖ := fun k a ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hδ)
  have h2 : ‖quarticG m ρ (c ^ 2)⁻¹‖ ≤
      1 + ‖quarticG1 m ρ‖ + ‖quarticG2 m ρ‖ + ‖quarticG3 m ρ‖ := by
    unfold quarticG
    refine (norm_add₄_le ..).trans ?_
    have a1 := h1 1 (quarticG1 m ρ)
    rw [pow_one] at a1
    rw [norm_one]
    linarith [h1 2 (quarticG2 m ρ), h1 3 (quarticG3 m ρ)]
  rw [quarticW, norm_mul, norm_mul, mul_comm]
  gcongr

/-- A saddle point with a smaller real part of the phase is negligible. -/
theorem quarticLead_dominated (m : ℕ) (ρ : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c w : ℂ, 1 ≤ ‖c‖ → ‖w‖ = 1 →
      ((w * c) ^ 4).re + η * ‖c‖ ^ 4 ≤ (c ^ 4).re →
      ‖quarticLead m ρ (w * c)‖ ≤ C * (‖quarticLead m ρ c‖ * ‖(c ^ 2)⁻¹‖ ^ 4) := by
  refine ⟨24 * Real.exp ((‖ρ‖ + 1) ^ 2 / (3 * η)), by positivity, fun c w hc hw h ↦ ?_⟩
  have hc0 : 0 < ‖c‖ := by linarith
  have e1 : ∀ c : ℂ, (3 / 4 * c ^ 4 - ρ / 2 * c ^ 2).re =
      3 / 4 * (c ^ 4).re - (ρ / 2 * c ^ 2).re := fun c ↦ by
    rw [sub_re, show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
  have e2 : ∀ c' : ℂ, ‖c'‖ = ‖c‖ → |(ρ / 2 * c' ^ 2).re| ≤ ‖ρ‖ / 2 * ‖c‖ ^ 2 := fun c' h ↦ by
    refine (abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_div, norm_pow, h]; norm_num
  have hwc : ‖w * c‖ = ‖c‖ := by rw [norm_mul, hw, one_mul]
  have a1 := e2 (w * c) hwc
  have a2 := e2 c rfl
  set y := ‖c‖ ^ 2 with hy
  have hy0 : 0 < y := by positivity
  have h3 : Real.exp ((3 / 4 * (w * c) ^ 4 - ρ / 2 * (w * c) ^ 2).re) ≤
      Real.exp ((3 / 4 * c ^ 4 - ρ / 2 * c ^ 2).re) *
        (Real.exp ((‖ρ‖ + 1) ^ 2 / (3 * η)) * Real.exp (-y)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [e1, e1]
    have b1 : 0 ≤ 3 / 4 * η * (y - 2 * (‖ρ‖ + 1) / (3 * η)) ^ 2 := by positivity
    have b2 : 3 / 4 * η * (y - 2 * (‖ρ‖ + 1) / (3 * η)) ^ 2 =
        3 / 4 * η * y ^ 2 - (‖ρ‖ + 1) * y + (‖ρ‖ + 1) ^ 2 / (3 * η) := by field_simp; ring
    have b3 : ‖c‖ ^ 4 = y ^ 2 := by rw [hy]; ring
    rw [b3] at h
    have := (abs_le.1 a1).1
    have := (abs_le.1 a2).2
    linarith
  have h4 : Real.exp (-y) ≤ 24 * ‖(c ^ 2)⁻¹‖ ^ 4 := by
    have := Real.pow_div_factorial_le_exp y hy0.le 4
    rw [norm_inv, norm_pow, ← hy, Real.exp_neg, inv_pow, ← div_eq_mul_inv,
      inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    rw [div_le_iff₀ (by positivity)] at this
    norm_num [Nat.factorial] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h5 : ∀ c' : ℂ, ‖c'‖ = ‖c‖ → ‖quarticLead m ρ c'‖ =
      ‖c‖ ^ m / ‖c‖ * Real.exp ((3 / 4 * c' ^ 4 - ρ / 2 * c' ^ 2).re) := fun c' h ↦ by
    rw [quarticLead, norm_mul, norm_div, norm_pow, h, norm_exp]
  rw [h5 _ hwc, h5 c rfl]
  set E := Real.exp ((3 / 4 * c ^ 4 - ρ / 2 * c ^ 2).re)
  set F := Real.exp ((‖ρ‖ + 1) ^ 2 / (3 * η))
  calc _ ≤ ‖c‖ ^ m / ‖c‖ * (E * (F * Real.exp (-y))) := by gcongr
    _ ≤ ‖c‖ ^ m / ‖c‖ * (E * (F * (24 * ‖(c ^ 2)⁻¹‖ ^ 4))) := by gcongr
    _ = _ := by ring

theorem cubeRoot_re : cubeRoot.re = -1 / 2 := by simp [cubeRoot]

theorem cubeRoot_im : cubeRoot.im = √3 / 2 := by simp [cubeRoot]

theorem cubeRoot_sq_re : (cubeRoot ^ 2).re = -1 / 2 := by
  rw [show cubeRoot ^ 2 = -1 - cubeRoot by linear_combination cubeRoot_sq_add]
  rw [sub_re, cubeRoot_re]; norm_num

theorem cubeRoot_sq_im : (cubeRoot ^ 2).im = -(√3 / 2) := by
  rw [show cubeRoot ^ 2 = -1 - cubeRoot by linear_combination cubeRoot_sq_add]
  rw [sub_im, cubeRoot_im]; norm_num

theorem norm_cubeRoot : ‖cubeRoot‖ = 1 := by
  rw [cubeRoot_eq_exp, norm_exp_ofReal_mul_I]

theorem im_pow_four (z : ℂ) : (z ^ 4).im = 4 * z.re * z.im * (z.re ^ 2 - z.im ^ 2) := by
  rw [show z ^ 4 = (z * z) * (z * z) by ring]
  simp only [mul_re, mul_im]; ring

/-- The basic inequality between the phases at two saddle points. -/
theorem quartic_phase_gap {x y : ℝ} (hx : 0 < x) (h : 19 * x ≤ 10 * y) :
    1 / 100 * (x ^ 2 + y ^ 2) ^ 2 ≤ 3 / 2 * (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) -
      √3 / 2 * (4 * x * y * (x ^ 2 - y ^ 2)) := by
  obtain ⟨v, rfl⟩ : ∃ v, y = 19 / 10 * x + v := ⟨y - 19 / 10 * x, by ring⟩
  have hv : 0 ≤ v := by linarith
  have hs : 17 / 10 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h1 : 0 ≤ 4 * x * (19 / 10 * x + v) * ((19 / 10 * x + v) ^ 2 - x ^ 2) := by
    have : 0 ≤ (19 / 10 * x + v) ^ 2 - x ^ 2 := by nlinarith [mul_nonneg hx.le hv, sq_nonneg v]
    positivity
  have h2 := mul_le_mul_of_nonneg_right hs h1
  have h3 : 0 ≤ 3 / 2 * (x ^ 4 - 6 * x ^ 2 * (19 / 10 * x + v) ^ 2 + (19 / 10 * x + v) ^ 4) +
      17 / 20 * (4 * x * (19 / 10 * x + v) * ((19 / 10 * x + v) ^ 2 - x ^ 2)) -
      1 / 100 * (x ^ 2 + (19 / 10 * x + v) ^ 2) ^ 2 := by
    ring_nf
    positivity
  linarith

/-- **The integral from `I u` to `u`**, uniformly for `c = z u` in a wide sector around the
diagonal. -/
theorem quarticAxis_corner {m : ℕ} (hm : m ≤ 2) (ρ : ℂ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z u : ℂ, R ≤ ‖z‖ → u ^ 4 = 1 → ‖u‖ = 1 →
      0 < z.re → z.im ≤ 4 * z.re → z.re ≤ 4 * z.im →
      ‖u ^ 2 * (quarticAxis m ρ ((z * u) ^ 3) u - quarticAxis m ρ ((z * u) ^ 3) (I * u)) -
        quarticW m ρ (z * u)‖ ≤ C * (‖quarticLead m ρ (z * u)‖ * ‖((z * u) ^ 2)⁻¹‖ ^ 4) := by
  obtain ⟨C₁, R₁, hC₁, hR₁, h₁⟩ := quarticAxis_diagonal hm ρ
  obtain ⟨C₂, R₂, hC₂, hR₂, h₂⟩ := quarticAxis_line hm ρ
  obtain ⟨C₃, hC₃, h₃⟩ := exists_norm_quarticW_le m ρ
  obtain ⟨C₄, hC₄, h₄⟩ := quarticLead_dominated m ρ (η := 1 / 150) (by norm_num)
  refine ⟨C₁ + C₂ + (C₁ + C₃) * C₄, max R₁ R₂, by positivity, le_max_of_le_left hR₁,
    fun z u hz hu hu1 h0 h1 h2 ↦ ?_⟩
  have hz1 := (le_max_left _ _).trans hz
  have hz2 := (le_max_right _ _).trans hz
  have hy : 0 < z.im := by linarith
  have hs1 : 17 / 10 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs2 : √3 ≤ 18 / 10 := Real.sqrt_le_iff.2 (by norm_num)
  have hI : (I * u) ^ 4 = 1 := by rw [mul_pow, I_pow_four, hu, one_mul]
  have hI1 : ‖I * u‖ = 1 := by rw [norm_mul, norm_I, hu1, one_mul]
  have hI' : (-(I * u)) ^ 4 = 1 := by rw [← hI]; ring
  have hI1' : ‖-(I * u)‖ = 1 := by rw [norm_neg, hI1]
  have hc : ‖z * u‖ = ‖z‖ := by rw [norm_mul, hu1, mul_one]
  have hc4 : (z * u) ^ 4 = z ^ 4 := by rw [mul_pow, hu, mul_one]
  set T := ‖quarticLead m ρ (z * u)‖ * ‖((z * u) ^ 2)⁻¹‖ ^ 4 with hT
  have hT0 : 0 ≤ T := by positivity
  -- the contribution of a second saddle point
  have key : ∀ w : ℂ, ‖w‖ = 1 → ((w * (z * u)) ^ 4).re + 1 / 150 * ‖z * u‖ ^ 4 ≤
      ((z * u) ^ 4).re → ∀ X : ℂ, ‖X - quarticW m ρ (w * (z * u))‖ ≤
        C₁ * (‖quarticLead m ρ (w * (z * u))‖ * ‖((w * (z * u)) ^ 2)⁻¹‖ ^ 4) →
      ‖X‖ ≤ (C₁ + C₃) * C₄ * T := by
    intro w hw h X hX
    have n1 : 1 ≤ ‖z * u‖ := by rw [hc]; exact hR₁.trans hz1
    have n2 : ‖w * (z * u)‖ = ‖z * u‖ := by rw [norm_mul, hw, one_mul]
    have a1 := h₄ (z * u) w n1 hw h
    have a2 := h₃ (w * (z * u)) (by rwa [n2])
    have a3 : ‖((w * (z * u)) ^ 2)⁻¹‖ ^ 4 ≤ 1 := by
      rw [norm_inv, norm_pow, n2]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ n1))
    set L := ‖quarticLead m ρ (w * (z * u))‖
    have a4 : L * ‖((w * (z * u)) ^ 2)⁻¹‖ ^ 4 ≤ L := mul_le_of_le_one_right (norm_nonneg _) a3
    calc ‖X‖ = ‖(X - quarticW m ρ (w * (z * u))) + quarticW m ρ (w * (z * u))‖ := by
          rw [sub_add_cancel]
      _ ≤ C₁ * L + C₃ * L := (norm_add_le _ _).trans
          (add_le_add (hX.trans (mul_le_mul_of_nonneg_left a4 hC₁)) a2)
      _ = (C₁ + C₃) * L := by ring
      _ ≤ (C₁ + C₃) * (C₄ * T) := by gcongr
      _ = _ := by ring
  have hz4 : ‖z * u‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [hc, ← norm_sq_eq]; ring
  have hp : 0 ≤ (z.re ^ 2 + z.im ^ 2) ^ 2 := by positivity
  have hle : C₁ * T ≤ (C₁ + C₂ + (C₁ + C₃) * C₄) * T := by
    gcongr
    have : 0 ≤ (C₁ + C₃) * C₄ := by positivity
    linarith
  have hle' : C₂ * T + (C₁ + C₃) * C₄ * T ≤ (C₁ + C₂ + (C₁ + C₃) * C₄) * T := by
    rw [← add_mul]; gcongr; linarith
  rcases le_total (19 * z.re) (10 * z.im) with g1 | g1
  · -- close to the direction `I u`
    have b1 := h₂ (-I * z) (I * u) (by rwa [norm_mul, norm_neg, norm_I, one_mul]) hI hI1
      (by simpa using hy) (by
        have e1 : (-I * z).re = z.im := by simp
        have e2 : (-I * z).im = -z.re := by simp
        rw [e1, e2]; nlinarith)
    rw [show -I * z * (I * u) = z * u by linear_combination -(z * u) * I_sq] at b1
    have r1 : (cubeRoot ^ 2 * I * z).re = √3 / 2 * z.re + z.im / 2 := by
      simp only [mul_re, mul_im, I_re, I_im, cubeRoot_sq_re, cubeRoot_sq_im]; ring
    have r2 : (cubeRoot ^ 2 * I * z).im = √3 / 2 * z.im - z.re / 2 := by
      simp only [mul_re, mul_im, I_re, I_im, cubeRoot_sq_re, cubeRoot_sq_im]; ring
    have b2 := h₁ (cubeRoot ^ 2 * I * z) (-(I * u))
      (by rwa [norm_mul, norm_mul, norm_pow, norm_cubeRoot, norm_I, one_pow, one_mul, one_mul])
      hI' hI1' (by rw [r1]; positivity) (by rw [r1, r2]; nlinarith) (by rw [r1, r2]; nlinarith)
    rw [show cubeRoot ^ 2 * I * z * -(I * u) = cubeRoot ^ 2 * (z * u) by
        linear_combination -(cubeRoot ^ 2 * (z * u)) * I_sq,
      show I * -(I * u) = u by linear_combination -u * I_sq,
      show (cubeRoot ^ 2 * (z * u)) ^ 3 = (z * u) ^ 3 by
        linear_combination (z * u) ^ 3 * (cubeRoot ^ 3 + 1) * cubeRoot_pow_three] at b2
    have b3 := key (cubeRoot ^ 2) (by rw [norm_pow, norm_cubeRoot, one_pow]) ?_ _ b2
    · have e : u ^ 2 * (quarticAxis m ρ ((z * u) ^ 3) u - quarticAxis m ρ ((z * u) ^ 3) (I * u)) -
          quarticW m ρ (z * u) = ((I * u) ^ 2 * (quarticAxis m ρ ((z * u) ^ 3) (I * u) -
            quarticAxis m ρ ((z * u) ^ 3) (-(I * u))) - quarticW m ρ (z * u)) +
          (-(I * u)) ^ 2 * (quarticAxis m ρ ((z * u) ^ 3) (-(I * u)) -
            quarticAxis m ρ ((z * u) ^ 3) u) := by
        linear_combination u ^ 2 * (quarticAxis m ρ ((z * u) ^ 3) u -
          quarticAxis m ρ ((z * u) ^ 3) (I * u)) * I_sq
      rw [e]
      exact (norm_add_le _ _).trans ((add_le_add b1 b3).trans hle')
    · have e : (cubeRoot ^ 2 * (z * u)) ^ 4 = cubeRoot ^ 2 * z ^ 4 := by
        rw [mul_pow, hc4]
        linear_combination z ^ 4 * cubeRoot ^ 2 * (cubeRoot ^ 3 + 1) * cubeRoot_pow_three
      rw [e, hc4, hz4, mul_re, cubeRoot_sq_re, cubeRoot_sq_im, re_pow_four, im_pow_four]
      have := quartic_phase_gap h0 g1
      linarith
  rcases le_total (19 * z.im) (10 * z.re) with g2 | g2
  · -- close to the direction `u`
    have b1 := h₂ z u hz2 hu hu1 h0 (by nlinarith)
    have r1 : (-I * cubeRoot * z).re = √3 / 2 * z.re - z.im / 2 := by
      simp only [mul_re, mul_im, I_re, I_im, neg_re, neg_im, cubeRoot_re, cubeRoot_im]; ring
    have r2 : (-I * cubeRoot * z).im = √3 / 2 * z.im + z.re / 2 := by
      simp only [mul_re, mul_im, I_re, I_im, neg_re, neg_im, cubeRoot_re, cubeRoot_im]; ring
    have b2 := h₁ (-I * cubeRoot * z) (I * u)
      (by rwa [norm_mul, norm_mul, norm_neg, norm_cubeRoot, norm_I, one_mul, one_mul])
      hI hI1 (by rw [r1]; nlinarith) (by rw [r1, r2]; nlinarith) (by rw [r1, r2]; nlinarith)
    rw [show -I * cubeRoot * z * (I * u) = cubeRoot * (z * u) by
        linear_combination -(cubeRoot * (z * u)) * I_sq,
      show I * (I * u) = -u by linear_combination u * I_sq,
      show (cubeRoot * (z * u)) ^ 3 = (z * u) ^ 3 by
        linear_combination (z * u) ^ 3 * cubeRoot_pow_three] at b2
    have b3 := key cubeRoot norm_cubeRoot ?_ _ b2
    · have e : u ^ 2 * (quarticAxis m ρ ((z * u) ^ 3) u - quarticAxis m ρ ((z * u) ^ 3) (I * u)) -
          quarticW m ρ (z * u) = (u ^ 2 * (quarticAxis m ρ ((z * u) ^ 3) u -
            quarticAxis m ρ ((z * u) ^ 3) (-u)) - quarticW m ρ (z * u)) +
          (I * u) ^ 2 * (quarticAxis m ρ ((z * u) ^ 3) (I * u) -
            quarticAxis m ρ ((z * u) ^ 3) (-u)) := by
        linear_combination -(u ^ 2 * (quarticAxis m ρ ((z * u) ^ 3) (I * u) -
          quarticAxis m ρ ((z * u) ^ 3) (-u))) * I_sq
      rw [e]
      exact (norm_add_le _ _).trans ((add_le_add b1 b3).trans hle')
    · have e : (cubeRoot * (z * u)) ^ 4 = cubeRoot * z ^ 4 := by
        rw [mul_pow, hc4]
        linear_combination z ^ 4 * cubeRoot * cubeRoot_pow_three
      rw [e, hc4, hz4, mul_re, cubeRoot_re, cubeRoot_im, re_pow_four, im_pow_four]
      have := quartic_phase_gap hy g2
      linarith
  · exact (h₁ z u hz1 hu hu1 h0 g1 g2).trans hle

end RiemannHilbert
