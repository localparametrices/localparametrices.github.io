module

public import LocalParametrices.SpecialFunctions.GaussHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Gauss hypergeometric function near `x = 1`

Mathlib does not have the connection formula of `₂F₁` between `0` and `1`. We prove the part which
model Riemann-Hilbert problems need, the leading coefficient at `x = 1`.

* `gauss_one_one`: `₂F₁ s 1 1 x = (1 - x) ^ (-s)`.
* `tendsto_gauss_one`: if `s = a + b - c` has positive real part, then
  `(1 - x) ^ s * ₂F₁ a b c x` tends to `Γ(c) Γ(s) / (Γ(a) Γ(b))` as `x → 1⁻`.
* `connection_coeff`: the coefficient of the singular solution at `x = 1`, for every `s` which is
  not a nonpositive integer.
-/

@[expose] public section

open Complex Filter Topology Asymptotics Set
open scoped Nat

namespace GaussHypergeometric

variable {a b c s x : ℂ}

theorem one_ne_neg_nat (k : ℕ) : (1 : ℂ) ≠ -k := fun h ↦ by
  have : ((k + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
  exact k.succ_ne_zero (by exact_mod_cast this)

theorem one_sub_mem_slitPlane (hx : ‖x‖ < 1) : 1 - x ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  have := (abs_re_le_norm x).trans_lt hx
  rw [sub_re, one_re]
  linarith [le_abs_self x.re]

/-- The binomial series as a hypergeometric function. -/
theorem gauss_one_one (hx : ‖x‖ < 1) : ₂F₁ s 1 1 x = (1 - x) ^ (-s) := by
  have hd : ∀ y ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun y ↦ (1 - y) ^ s * ₂F₁ s 1 1 y) 0 y := by
    intro y hy
    have hy' := mem_ball_zero_iff.1 hy
    have h := one_sub_mem_slitPlane hy'
    have h0 := slitPlane_ne_zero h
    refine ((((hasDerivAt_id y).const_sub 1).cpow_const h).mul
      (hasDerivAt_gauss one_ne_neg_nat hy')).congr_deriv ?_
    have h1 := gauss_contiguous (a := s) (b := 1) one_ne_neg_nat hy'
    simp only [id]
    rw [cpow_sub _ _ h0, cpow_one]
    rw [sub_self, mul_zero, zero_div, zero_mul, sub_zero] at h1
    have h2 : ₂F₁ s 1 1 y = (1 - y) * ₂F₁ (s + 1) (1 + 1) (1 + 1) y := by
      have : (1 + 1 : ℂ) ≠ 0 := by norm_num
      refine mul_left_cancel₀ this ?_
      rw [← h1]; ring
    rw [h2]
    field_simp
    ring
  have h1 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy ↦ (hd y hy).deriv)
    (mem_ball_zero_iff.2 hx) (Metric.mem_ball_self one_pos)
  have h0 := slitPlane_ne_zero (one_sub_mem_slitPlane hx)
  simp only [sub_zero, one_cpow, one_mul, ordinaryHypergeometric_zero] at h1
  rw [cpow_neg]
  exact eq_inv_of_mul_eq_one_right h1

theorem pochhammer_eq_prod (n : ℕ) :
    (ascPochhammer ℂ n).eval s = ∏ j ∈ Finset.range n, (s + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Pochhammer symbols in terms of the sequence of Gauss for the Gamma function. -/
theorem pochhammer_mul_GammaSeq (hs : ∀ k : ℕ, s ≠ -k) (n : ℕ) :
    (ascPochhammer ℂ (n + 1)).eval s * GammaSeq s n = (n : ℂ) ^ s * n ! := by
  rw [GammaSeq, pochhammer_eq_prod]
  exact mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ ↦ add_nat_ne_zero hs j)

theorem pochhammer_ne_zero (hs : ∀ k : ℕ, s ≠ -k) (n : ℕ) : (ascPochhammer ℂ n).eval s ≠ 0 := by
  rw [pochhammer_eq_prod]
  exact Finset.prod_ne_zero_iff.2 fun j _ ↦ add_nat_ne_zero hs j

theorem coeff_one_one (n : ℕ) : coeff s 1 1 n = (n !⁻¹ : ℂ) * (ascPochhammer ℂ n).eval s := by
  rw [coeff, mul_assoc, mul_inv_cancel₀ (pochhammer_ne_zero one_ne_neg_nat n), mul_one]

/-- The ratio of the coefficients of `₂F₁ a b c` and of `(1 - x) ^ (-s)`, `s = a + b - c`. -/
theorem coeff_mul_GammaSeq (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hc : ∀ k : ℕ, c ≠ -k)
    (hs : ∀ k : ℕ, s ≠ -k) (h : a + b = c + s) {n : ℕ} (hn : n ≠ 0) :
    coeff a b c (n + 1) * (GammaSeq a n * GammaSeq b n) =
      coeff s 1 1 (n + 1) * (GammaSeq c n * GammaSeq s n) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have h1 : (n : ℂ) ^ a * (n : ℂ) ^ b = (n : ℂ) ^ c * (n : ℂ) ^ s := by
    rw [← cpow_add _ _ hn', ← cpow_add _ _ hn', h]
  have ea := pochhammer_mul_GammaSeq ha n
  have eb := pochhammer_mul_GammaSeq hb n
  have ec := pochhammer_mul_GammaSeq hc n
  have es := pochhammer_mul_GammaSeq hs n
  have pc := pochhammer_ne_zero hc (n + 1)
  rw [coeff_one_one, coeff]
  set A := (ascPochhammer ℂ (n + 1)).eval a
  set B := (ascPochhammer ℂ (n + 1)).eval b
  set C := (ascPochhammer ℂ (n + 1)).eval c
  set S := (ascPochhammer ℂ (n + 1)).eval s
  calc _ = (((n + 1)! : ℕ) : ℂ)⁻¹ * C⁻¹ * ((A * GammaSeq a n) * (B * GammaSeq b n)) := by ring
    _ = (((n + 1)! : ℕ) : ℂ)⁻¹ * C⁻¹ * ((C * GammaSeq c n) * (S * GammaSeq s n)) := by
      rw [ea, eb, ec, es]; linear_combination (((n + 1)! : ℕ) : ℂ)⁻¹ * C⁻¹ * (n ! : ℂ) ^ 2 * h1
    _ = _ := by field_simp

theorem exists_coeff_real {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ coeff (σ : ℂ) 1 1 n = r := by
  induction n with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, h⟩ := ih
    refine ⟨r * ((σ + n) * (1 + n) / ((1 + n) * (n + 1))), by positivity, ?_⟩
    rw [coeff_succ, h]
    push_cast
    rfl

theorem re_pos_ne (hs : 0 < s.re) (k : ℕ) : s ≠ -k := fun h ↦ by
  rw [h] at hs
  simp only [neg_re, natCast_re] at hs
  linarith [k.cast_nonneg (α := ℝ)]

/-- The coefficients of `(1 - x) ^ (-s)` are bounded by those of `(1 - x) ^ (-re s)`. -/
theorem isBigO_coeff (hs : 0 < s.re) :
    (fun n ↦ coeff s 1 1 (n + 1)) =O[atTop] fun n ↦ coeff (s.re : ℂ) 1 1 (n + 1) := by
  have h1 := re_pos_ne hs
  have h2 : ∀ k : ℕ, (s.re : ℂ) ≠ -k := re_pos_ne (by simpa using hs)
  have g1 := (GammaSeq_tendsto_Gamma s).norm
  have g2 := (GammaSeq_tendsto_Gamma (s.re : ℂ)).norm
  have g0 : 0 < ‖Gamma s‖ := norm_pos_iff.2 (Gamma_ne_zero h1)
  refine IsBigO.of_bound ((‖Gamma (s.re : ℂ)‖ + 1) / (‖Gamma s‖ / 2)) ?_
  filter_upwards [g1.eventually (lt_mem_nhds (half_lt_self g0)),
    g2.eventually (gt_mem_nhds (lt_add_one _)), eventually_ne_atTop 0] with n hn1 hn2 hn0
  have e1 := pochhammer_mul_GammaSeq h1 n
  have e2 := pochhammer_mul_GammaSeq h2 n
  have hn' : 0 < (n : ℝ) := by positivity
  have e3 : ‖(n : ℂ) ^ s‖ = ‖(n : ℂ) ^ (s.re : ℂ)‖ := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn', norm_cpow_eq_rpow_re_of_pos hn',
      ofReal_re]
  have e4 : ‖(ascPochhammer ℂ (n + 1)).eval s‖ * ‖GammaSeq s n‖ =
      ‖(ascPochhammer ℂ (n + 1)).eval (s.re : ℂ)‖ * ‖GammaSeq (s.re : ℂ) n‖ := by
    rw [← norm_mul, ← norm_mul, e1, e2, norm_mul, norm_mul, e3]
  rw [coeff_one_one, coeff_one_one, norm_mul, norm_mul, mul_left_comm]
  gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos g0)]
  calc _ ≤ ‖(ascPochhammer ℂ (n + 1)).eval s‖ * ‖GammaSeq s n‖ := by gcongr
    _ = _ := e4
    _ ≤ _ := by rw [mul_comm]; gcongr

/-- An Abelian comparison: if `e n = o(r n)`, then `∑ e n xⁿ ≤ M + ε ∑ r n xⁿ`. -/
theorem abel_comparison {e : ℕ → ℂ} {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (he : e =o[atTop] r) {ε : ℝ}
    (hε : 0 < ε) : ∃ M, ∀ x ∈ Ico (0 : ℝ) 1, ∀ E V, HasSum (fun n ↦ e n * (x : ℂ) ^ n) E →
      HasSum (fun n ↦ r n * x ^ n) V → ‖E‖ ≤ M + ε * V := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he.bound hε)
  refine ⟨∑ n ∈ Finset.range N, ‖e n‖, fun x hx E V hE hV ↦ ?_⟩
  have h1 : HasSum (fun n ↦ (if n ∈ Finset.range N then ‖e n‖ else 0) + ε * (r n * x ^ n))
      (∑ n ∈ Finset.range N, ‖e n‖ + ε * V) := by
    refine HasSum.add ?_ (hV.mul_left ε)
    have : HasSum (fun n ↦ if n ∈ Finset.range N then ‖e n‖ else 0)
        (∑ n ∈ Finset.range N, if n ∈ Finset.range N then ‖e n‖ else 0) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [hn]
    rwa [Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn] at this
  rw [← hE.tsum_eq]
  refine tsum_of_norm_bounded h1 fun n ↦ ?_
  have hx1 : x ^ n ≤ 1 := pow_le_one₀ hx.1 hx.2.le
  have hx0 : 0 ≤ x ^ n := pow_nonneg hx.1 n
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hx.1]
  have h3 := mul_nonneg hε.le (mul_nonneg (hr n) hx0)
  by_cases hn : n < N
  · rw [ite_eq_left (Finset.mem_range.2 hn)]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx1).trans (le_add_of_nonneg_right h3)
  · rw [ite_eq_right (by simpa using hn), zero_add]
    have h4 := hN n (not_lt.1 hn)
    rw [Real.norm_of_nonneg (hr n)] at h4
    calc _ ≤ ε * r n * x ^ n := by gcongr
      _ = _ := by ring

/-- **The behaviour of `₂F₁` at `x = 1`** when `s = a + b - c` has positive real part. -/
theorem tendsto_gauss_one (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hc : ∀ k : ℕ, c ≠ -k)
    (hs : 0 < s.re) (h : a + b = c + s) :
    Tendsto (fun x : ℝ ↦ (1 - x : ℂ) ^ s * ₂F₁ a b c (x : ℂ)) (𝓝[<] 1)
      (𝓝 (Gamma c * Gamma s / (Gamma a * Gamma b))) := by
  have hs' := re_pos_ne hs
  set L := Gamma c * Gamma s / (Gamma a * Gamma b) with hL
  choose r hr0 hr using exists_coeff_real hs
  have hab : Gamma a * Gamma b ≠ 0 := mul_ne_zero (Gamma_ne_zero ha) (Gamma_ne_zero hb)
  have he : (fun n ↦ coeff a b c n - L * coeff s 1 1 n) =o[atTop] r := by
    have h1 : Tendsto (fun n ↦ GammaSeq c n * GammaSeq s n / (GammaSeq a n * GammaSeq b n) - L)
        atTop (𝓝 0) := by
      rw [← sub_self L]
      exact ((((GammaSeq_tendsto_Gamma c).mul (GammaSeq_tendsto_Gamma s)).div
        ((GammaSeq_tendsto_Gamma a).mul (GammaSeq_tendsto_Gamma b)) hab)).sub_const L
    have h2 := (isBigO_coeff hs).mul_isLittleO ((isLittleO_one_iff ℂ).2 h1)
    have h3 : (fun n ↦ coeff a b c (n + 1) - L * coeff s 1 1 (n + 1)) =o[atTop]
        fun n ↦ r (n + 1) := by
      refine (h2.congr' ?_ .rfl).trans_isBigO ?_
      · filter_upwards [eventually_ne_atTop 0, ((GammaSeq_tendsto_Gamma a).mul
          (GammaSeq_tendsto_Gamma b)).eventually_ne hab] with n hn0 hn
        have := coeff_mul_GammaSeq ha hb hc hs' h hn0
        rw [eq_div_of_mul_eq hn this]
        ring
      · refine IsBigO.of_bound 1 (.of_forall fun n ↦ ?_)
        simp [hr]
    have h4 := h3.comp_tendsto (tendsto_sub_atTop_nat 1)
    refine h4.congr' ?_ ?_ <;> filter_upwards [eventually_ge_atTop 1] with n hn <;>
      simp [Function.comp, Nat.sub_add_cancel hn]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := abel_comparison (fun n ↦ (hr0 n).le) he (half_pos hε)
  have h5 : Tendsto (fun x : ℝ ↦ (1 - x) ^ s.re * M) (𝓝[<] 1) (𝓝 0) := by
    have h6 : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ s.re * M) 1 :=
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hs.le)).mul_const M
    have h7 := h6.tendsto
    simp only [sub_self, Real.zero_rpow hs.ne', zero_mul] at h7
    exact h7.mono_left nhdsWithin_le_nhds
  filter_upwards [h5.eventually (gt_mem_nhds (half_pos hε)),
    Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with x hx hx1
  have hxn : ‖(x : ℂ)‖ < 1 := by rw [norm_real, Real.norm_of_nonneg hx1.1.le]; exact hx1.2
  have hpos : 0 < 1 - x := sub_pos.2 hx1.2
  have e0 : (1 - x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  have h0 : (1 - x : ℂ) ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane hxn)
  have s1 := (hasSum_gauss (a := a) (b := b) hc hxn).sub
    ((hasSum_gauss (a := s) (b := 1) one_ne_neg_nat hxn).mul_left L)
  have s2 : HasSum (fun n ↦ r n * x ^ n) ((1 - x) ^ (-s.re)) := by
    have := hasSum_gauss (a := (s.re : ℂ)) (b := 1) one_ne_neg_nat hxn
    rw [gauss_one_one hxn, e0, ← ofReal_neg, ← ofReal_cpow hpos.le] at this
    simp only [hr] at this
    exact_mod_cast this
  have h8 := hM x ⟨hx1.1.le, hx1.2⟩ _ _ (s1.congr_fun fun n ↦ by ring) s2
  have e1 : (1 - x : ℂ) ^ s * ₂F₁ a b c (x : ℂ) - L =
      (1 - x : ℂ) ^ s * (₂F₁ a b c (x : ℂ) - L * ₂F₁ s 1 1 (x : ℂ)) := by
    rw [gauss_one_one hxn, cpow_neg]
    have : (1 - x : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff, h0]
    field_simp
  rw [dist_eq_norm, e1, norm_mul, e0, norm_cpow_eq_rpow_re_of_pos hpos]
  have hp := Real.rpow_pos_of_pos hpos s.re
  calc _ ≤ (1 - x) ^ s.re * (M + ε / 2 * (1 - x) ^ (-s.re)) := by gcongr
    _ = (1 - x) ^ s.re * M + ε / 2 := by
      rw [Real.rpow_neg hpos.le]; field_simp
    _ < ε := by linarith

/-- **The connection coefficient at `x = 1`.** If `₂F₁ a b c x = (1 - x) ^ (-s) h₁ x + h₂ x` for
`x` close to `1` on the left, with `h₁`, `h₂` analytic at `1` and `s = a + b - c`, then
`h₁ 1 = Γ(c) Γ(s) / (Γ(a) Γ(b))`. The case `re s > 0` is `tendsto_gauss_one`; the general case
follows by taking derivatives, which raise `s` by one. -/
theorem connection_coeff {h₁ h₂ : ℂ → ℂ} (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k)
    (hc : ∀ k : ℕ, c ≠ -k) (hs : ∀ k : ℕ, s ≠ -k) (h : a + b = c + s) (d₁ : AnalyticAt ℂ h₁ 1)
    (d₂ : AnalyticAt ℂ h₂ 1) (hF : ∀ᶠ x : ℝ in 𝓝[<] 1,
      ₂F₁ a b c (x : ℂ) = (1 - x : ℂ) ^ (-s) * h₁ x + h₂ x) :
    h₁ 1 = Gamma c * Gamma s / (Gamma a * Gamma b) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < s.re + N := by
    obtain ⟨N, hN⟩ := exists_nat_gt (-s.re)
    exact ⟨N, by linarith⟩
  have hball : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hof : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    have := (continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa using this
  have hnorm : ∀ x ∈ Ioo (0 : ℝ) 1, ‖(x : ℂ)‖ < 1 := fun x hx ↦ by
    rw [norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2
  induction N generalizing a b c s h₁ h₂ with
  | zero =>
    have hs0 : 0 < s.re := by simpa using hN
    refine tendsto_nhds_unique ?_ (tendsto_gauss_one ha hb hc hs0 h)
    have h5 : Tendsto (fun x : ℝ ↦ (1 - x : ℂ) ^ s) (𝓝[<] 1) (𝓝 0) := by
      have h6 : ContinuousAt (fun z : ℂ ↦ z ^ s) 0 :=
        continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) hs0
      have h7 : Tendsto (fun x : ℝ ↦ (1 - x : ℂ)) (𝓝[<] 1) (𝓝 0) := by
        simpa using hof.const_sub 1
      have h8 := h6.tendsto.comp h7
      rwa [zero_cpow (by rintro rfl; simp at hs0)] at h8
    have h9 := (d₁.continuousAt.tendsto.comp hof).add (h5.mul (d₂.continuousAt.tendsto.comp hof))
    rw [zero_mul, add_zero] at h9
    refine h9.congr' ?_
    filter_upwards [hF, hball] with x hx hx1
    have h0 : (1 - x : ℂ) ^ s ≠ 0 := by
      simp [cpow_eq_zero_iff, slitPlane_ne_zero (one_sub_mem_slitPlane (hnorm x hx1))]
    simp only [Function.comp]
    rw [hx, cpow_neg]
    field_simp
  | succ N ih =>
    have ha0 : a ≠ 0 := by simpa using ha 0
    have hb0 : b ≠ 0 := by simpa using hb 0
    have hc0 : c ≠ 0 := by simpa using hc 0
    have hs0 : s ≠ 0 := by simpa using hs 0
    have key := ih (h₁ := fun x ↦ c / (a * b) * (s * h₁ x + (1 - x) * deriv h₁ x))
      (h₂ := fun x ↦ c / (a * b) * deriv h₂ x) (succ_ne ha) (succ_ne hb) (succ_ne hc) (succ_ne hs)
      (by linear_combination h)
      (analyticAt_const.mul ((analyticAt_const.mul d₁).add
        ((analyticAt_const.sub analyticAt_id).mul d₁.deriv)))
      (analyticAt_const.mul d₂.deriv) ?_ (by push_cast at hN; simp only [add_re, one_re]; linarith)
    · beta_reduce at key
      rw [Gamma_add_one _ ha0, Gamma_add_one _ hb0, Gamma_add_one _ hc0, Gamma_add_one _ hs0,
        sub_self, zero_mul, add_zero] at key
      have g1 := Gamma_ne_zero ha
      have g2 := Gamma_ne_zero hb
      field_simp at key ⊢
      exact key
    · filter_upwards [eventually_eventually_nhdsWithin.2 hF, hball,
        hof.eventually d₁.eventually_analyticAt, hof.eventually d₂.eventually_analyticAt]
        with x hx hx1 a1 a2
      rw [isOpen_Iio.nhdsWithin_eq hx1.2] at hx
      have hsl := one_sub_mem_slitPlane (hnorm x hx1)
      have h0 := slitPlane_ne_zero hsl
      have e1 := (hasDerivAt_gauss (a := a) (b := b) hc (hnorm x hx1)).comp_ofReal
      have e2 := ((((hasDerivAt_id (x : ℂ)).const_sub 1).cpow_const (c := -s) hsl).mul
        a1.differentiableAt.hasDerivAt |>.add a2.differentiableAt.hasDerivAt).comp_ofReal
      have e3 := (e1.congr_of_eventuallyEq (hx.mono fun y hy ↦ hy.symm)).unique e2
      simp only [id] at e3
      have e4 : (1 - x : ℂ) ^ (-s) = (1 - x : ℂ) ^ (-(s + 1)) * (1 - x) := by
        rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ h0, cpow_one]
      have e5 : -s - 1 = -(s + 1) := by ring
      rw [e4, e5] at e3
      have e6 : ₂F₁ (a + 1) (b + 1) (c + 1) (x : ℂ) = c / (a * b) *
          (a * b / c * ₂F₁ (a + 1) (b + 1) (c + 1) (x : ℂ)) := by field_simp
      rw [e6, e3]
      ring

end GaussHypergeometric
