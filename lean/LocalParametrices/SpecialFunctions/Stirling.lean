module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Stirling's formula in the complex plane

Mathlib has Stirling's formula for the factorial. This file proves the expansion of
`Γ(w + h)` to every order, for `0 ≤ h ≤ 1`, uniformly in every sector `|arg w| ≤ θ` with `θ < π`
[DLMF 5.11.8].

* `norm_sub_sum_bernoulliFun_le`: the expansion of a function on `[0, 1]` in Bernoulli polynomials,
  which is the Euler-Maclaurin formula with a parameter.
* `stirlingCoeff h k`: the coefficient `(-1)^k B_{k+2}(h) / ((k+2)(k+1))` of `w^(-k-1)`.
* `exists_Gamma_stirling`: `Γ(w + h) = √(2π) exp ((w + h - 1/2) log w - w + ∑ … + O(w^(-K-1)))`.

The proof sums the formula for `log (w + h)` over `w, w + 1, w + 2, …` and uses Euler's limit
formula for `Γ`. The constant comes from Mathlib's Stirling formula.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real Nat

/-! ### Expansion in Bernoulli polynomials -/

private theorem norm_le_of_integral_eq_zero {g g' : ℝ → ℂ} {M : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t) (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ M)
    (h0 : ∫ t in (0 : ℝ)..1, g t = 0) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) : ‖g h‖ ≤ M := by
  have hc : ContinuousOn g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have h1 : g h = ∫ t in (0 : ℝ)..1, (g h - g t) := by
    rw [intervalIntegral.integral_sub (by simp) hc.intervalIntegrable, h0]; simp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  rw [h1]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun t ht ↦ ?_).trans
    (by simp)
  rw [uIoc_of_le zero_le_one] at ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  refine ((convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hg x hx).hasDerivWithinAt) hM ht' hh).trans ?_
  have : ‖h - t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hh.1, hh.2, ht'.1, ht'.2]
  nlinarith

/-- **Expansion in Bernoulli polynomials.** Here `f j` is the `j`-th derivative of `f 0`. -/
theorem norm_sub_sum_bernoulliFun_le (K : ℕ) {f : ℕ → ℝ → ℂ} {M : ℝ}
    (hf : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f j) (f (j + 1) t) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖f (K + 1) t‖ ≤ M) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    ‖f 0 h - (∫ t in (0 : ℝ)..1, f 0 t) - ∑ k ∈ Finset.range K,
      ((bernoulliFun (k + 1) h / (k + 1)! : ℝ) : ℂ) * (f k 1 - f k 0)‖ ≤ M := by
  induction K generalizing f h with
  | zero =>
    have hc : ContinuousOn (f 0) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact fun t ht ↦ (hf 0 t ht).continuousAt.continuousWithinAt
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    refine norm_le_of_integral_eq_zero (g := fun h ↦ f 0 h - ∫ t in (0 : ℝ)..1, f 0 t)
      (fun t ht ↦ (hf 0 t ht).sub_const _) hM ?_ hh
    rw [intervalIntegral.integral_sub hc.intervalIntegrable (by simp)]; simp
  | succ K ih =>
    have hc : ∀ j, ContinuousOn (f j) (uIcc 0 1) := fun j ↦ by
      rw [uIcc_of_le zero_le_one]
      exact fun t ht ↦ (hf j t ht).continuousAt.continuousWithinAt
    have hb : ∀ k (t : ℝ), HasDerivAt (fun h ↦ ((bernoulliFun (k + 1) h / (k + 1)! : ℝ) : ℂ))
        ((bernoulliFun k t / k ! : ℝ) : ℂ) t := fun k t ↦ by
      have h1 := ((hasDerivAt_bernoulliFun (k + 1) t).div_const ((k + 1)! : ℝ)).ofReal_comp
      convert h1 using 2
      rw [Nat.factorial_succ]
      have : (k ! : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    refine norm_le_of_integral_eq_zero (g := fun h ↦ f 0 h - (∫ t in (0 : ℝ)..1, f 0 t) -
      ∑ k ∈ Finset.range (K + 1), ((bernoulliFun (k + 1) h / (k + 1)! : ℝ) : ℂ) *
        (f k 1 - f k 0)) (g' := fun h ↦ f 1 h - ∑ k ∈ Finset.range (K + 1),
        ((bernoulliFun k h / k ! : ℝ) : ℂ) * (f k 1 - f k 0)) (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_ hh
    · exact ((hf 0 t ht).sub_const _).sub
        (HasDerivAt.fun_sum fun k _ ↦ (hb k t).mul_const _)
    · have h1 := ih (f := fun j ↦ f (j + 1)) (fun j ↦ hf (j + 1)) hM ht
      have h2 : ∫ t in (0 : ℝ)..1, f (0 + 1) t = f 0 1 - f 0 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx ↦ hf 0 x (by rwa [uIcc_of_le zero_le_one] at hx)) (hc 1).intervalIntegrable
      rw [h2] at h1
      refine le_of_eq_of_le (congrArg _ ?_) h1
      rw [Finset.sum_range_succ']
      simp [bernoulliFun_zero]
      ring
    · have hi : ∀ k ∈ Finset.range (K + 1), IntervalIntegrable (fun h ↦
          ((bernoulliFun (k + 1) h / (k + 1)! : ℝ) : ℂ) * (f k 1 - f k 0)) volume 0 1 :=
        fun k _ ↦ (Continuous.intervalIntegrable (by
          have := continuous_bernoulliFun (k + 1)
          fun_prop) _ _)
      have hs : IntervalIntegrable (fun h ↦ ∑ k ∈ Finset.range (K + 1),
          ((bernoulliFun (k + 1) h / (k + 1)! : ℝ) : ℂ) * (f k 1 - f k 0)) volume 0 1 :=
        Continuous.intervalIntegrable (continuous_finsetSum _ fun k _ ↦ by
          have := continuous_bernoulliFun (k + 1)
          fun_prop) _ _
      rw [intervalIntegral.integral_sub ((hc 0).intervalIntegrable.sub (by simp))
        hs, intervalIntegral.integral_sub (hc 0).intervalIntegrable
        (by simp), intervalIntegral.integral_finsetSum hi, Finset.sum_eq_zero]
      · simp
      · intro k _
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
          intervalIntegral.integral_div, integral_bernoulliFun]
        simp

namespace Complex

/-! ### The main part of `log Γ` -/

/-- The coefficients in Stirling's formula: `(-1)^k B_{k+2}(h) / ((k+2)(k+1))`. -/
noncomputable def stirlingCoeff (h : ℝ) (k : ℕ) : ℝ :=
  (-1) ^ k * bernoulliFun (k + 2) h / ((k + 2) * (k + 1))

/-- The sum of the first `K` inverse powers in Stirling's formula. -/
noncomputable def stirlingSum (h : ℝ) (K : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range K, (stirlingCoeff h k : ℂ) * (w⁻¹) ^ (k + 1)

/-- The main part of `log (Γ(w + h) / √(2π))`. -/
noncomputable def stirlingMain (h : ℝ) (K : ℕ) (w : ℂ) : ℂ :=
  (w + h - 1 / 2) * log w - w + stirlingSum h K w

variable {w : ℂ}

theorem add_ofReal_mem_slitPlane (hw : w ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    w + t ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hw ⊢
  rcases hw with h | h
  · left; simp; linarith
  · right; simpa using h

/-- The derivatives of `t ↦ log (w + t)`. -/
private noncomputable def logDerivs (w : ℂ) : ℕ → ℝ → ℂ
  | 0, t => log (w + t)
  | j + 1, t => (-1) ^ j * j ! * ((w + t)⁻¹) ^ (j + 1)

private theorem hasDerivAt_logDerivs (hw : w ∈ slitPlane) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (logDerivs w j) (logDerivs w (j + 1) t) t := by
  have h1 := add_ofReal_mem_slitPlane hw ht.1
  have h0 := slitPlane_ne_zero h1
  have h2 : HasDerivAt (fun t : ℝ ↦ w + (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp.const_add w
  cases j with
  | zero =>
    have h3 := h2.clog_real h1
    refine h3.congr_deriv ?_
    simp [logDerivs]
  | succ j =>
    have h3 := ((h2.fun_inv h0).fun_pow (j + 1)).const_mul ((-1 : ℂ) ^ j * j !)
    refine h3.congr_deriv ?_
    simp only [logDerivs, Nat.factorial_succ, Nat.add_sub_cancel]
    rw [div_eq_mul_inv, ← inv_pow]
    push_cast
    ring

private theorem integral_log_add (hw : w ∈ slitPlane) : ∫ t in (0 : ℝ)..1, log (w + t) =
    (w + 1) * log (w + 1) - w * log w - 1 := by
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (w + t) * log (w + t) - (w + t))
      (log (w + t)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have h1 := add_ofReal_mem_slitPlane hw ht.1
    have h2 : HasDerivAt (fun t : ℝ ↦ w + (t : ℂ)) 1 t :=
      (hasDerivAt_id t).ofReal_comp.const_add w
    refine ((h2.mul (h2.clog_real h1)).sub h2).congr_deriv ?_
    have h0 := slitPlane_ne_zero h1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · push_cast; ring_nf
  · refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact (hasDerivAt_logDerivs hw 0 ht).continuousAt.continuousWithinAt

/-- One step: `log (w + h)` is the difference of the main parts at `w + 1` and `w`. -/
theorem norm_log_sub_stirlingMain_le (K : ℕ) (hw : w ∈ slitPlane) {h c : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) (hc : 0 < c) (hcw : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ ‖w + t‖) :
    ‖log (w + h) - (stirlingMain h K (w + 1) - stirlingMain h K w)‖ ≤ (K + 1)! / c ^ (K + 2) := by
  have h1 := norm_sub_sum_bernoulliFun_le (K + 1) (f := logDerivs w) (M := (K + 1)! / c ^ (K + 2))
    (fun j t ht ↦ hasDerivAt_logDerivs hw j ht) (fun t ht ↦ ?_) hh
  · refine le_of_eq_of_le (congrArg _ ?_) h1
    have h2 : ∫ t in (0 : ℝ)..1, logDerivs w 0 t = _ := integral_log_add hw
    rw [h2, Finset.sum_range_succ']
    have h3 : ∑ k ∈ Finset.range K, ((bernoulliFun (k + 1 + 1) h / (k + 1 + 1)! : ℝ) : ℂ) *
        (logDerivs w (k + 1) 1 - logDerivs w (k + 1) 0) =
        stirlingSum h K (w + 1) - stirlingSum h K w := by
      rw [stirlingSum, stirlingSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h4 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      have h5 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
      have h6 : (k + 2 : ℂ) ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
      have h7 : (((k + 1 + 1)! : ℕ) : ℂ) = (k + 2) * ((k + 1) * k !) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      simp only [logDerivs, stirlingCoeff, ofReal_one, ofReal_zero, add_zero]
      push_cast
      rw [h7]
      field_simp
    rw [h3]
    simp only [logDerivs, stirlingMain, bernoulliFun_one, ofReal_one, ofReal_zero, add_zero,
      zero_add, Nat.factorial_one]
    push_cast
    ring
  · have h3 := hcw t ht
    simp only [logDerivs]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv,
      norm_natCast, inv_pow, ← div_eq_mul_inv]
    gcongr

/-! ### Lower bounds in a sector -/

theorem norm_add_ofReal_ge {θ : ℝ} (hθ : θ ≤ π) (hw : |arg w| ≤ θ) {s : ℝ} (hs : 0 ≤ s) :
    √((1 + Real.cos θ) / 2) * (‖w‖ + s) ≤ ‖w + s‖ := by
  have hcos : Real.cos θ ≤ Real.cos (arg w) := by
    rw [← Real.cos_abs (arg w)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ hw
  have h1 := Real.neg_one_le_cos θ
  have h2 := Real.cos_le_one θ
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [mul_pow, Real.sq_sqrt (by linarith), ← normSq_eq_norm_sq (w + s), normSq_apply]
  have h3 : w.re = ‖w‖ * Real.cos (arg w) := (norm_mul_cos_arg w).symm
  have h4 : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]
  have h5 : ‖w‖ * s * Real.cos θ ≤ ‖w‖ * s * Real.cos (arg w) := by gcongr
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (‖w‖ - s))]

private theorem sum_inv_sq_le {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((r + j) ^ 2)⁻¹ ≤ 2 * r⁻¹ := by
  have h : ∑ j ∈ Finset.range n, ((r + j) ^ 2)⁻¹ ≤ 2 * (r⁻¹ - (r + n)⁻¹) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : 1 ≤ r + n := by linarith [n.cast_nonneg (α := ℝ)]
      have h2 : ((r + n) ^ 2)⁻¹ ≤ 2 * ((r + n)⁻¹ - (r + (n + 1 : ℕ))⁻¹) := by
        push_cast
        rw [← sub_nonneg]
        have h3 : 2 * ((r + n)⁻¹ - (r + (n + 1))⁻¹) - ((r + n) ^ 2)⁻¹ =
            (r + n - 1) / ((r + n) ^ 2 * (r + n + 1)) := by
          have : r + n ≠ 0 := by linarith
          have : r + n + 1 ≠ 0 := by linarith
          rw [← add_assoc]
          field_simp
          ring
        rw [h3]
        exact div_nonneg (by linarith) (by positivity)
      linarith
  have : 0 ≤ (r + n)⁻¹ := by positivity
  linarith

/-! ### Euler's limit formula -/

private theorem tendsto_stirling_factor (h : ℝ) (K : ℕ) (hw : w ∈ slitPlane) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) ^ (w + h) * n ! * exp (-stirlingMain h K (w + (n + 1 : ℕ))))
      atTop (𝓝 (√(2 * π) : ℝ)) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℂ) * log (1 + (w + 1) / n)) atTop (𝓝 (w + 1)) := by
    refine tendsto_nat_mul_log_one_add_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have hlog0 : Tendsto (fun n : ℕ ↦ log (1 + (w + 1) / n)) atTop (𝓝 0) := by
    have h1 := hinv.mul hlog
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have hsum : Tendsto (fun n : ℕ ↦ stirlingSum h K (w + (n + 1 : ℕ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (w + (n + 1 : ℕ))⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv₀_cobounded.comp ?_
      exact (tendsto_const_add_cobounded w).comp
        (tendsto_natCast_atTop_cobounded.comp (tendsto_add_atTop_nat 1))
    have h2 := tendsto_finsetSum (Finset.range K) fun k _ ↦
      (h1.pow (k + 1)).const_mul (stirlingCoeff h k : ℂ)
    simpa [stirlingSum] using h2
  have hE : Tendsto (fun n : ℕ ↦ -((n : ℂ) * log (1 + (w + 1) / n)) -
      (w + h + 1 / 2) * log (1 + (w + 1) / n) + (w + 1) - stirlingSum h K (w + (n + 1 : ℕ)))
      atTop (𝓝 0) := by
    have := (((hlog.neg.sub (hlog0.const_mul (w + h + 1 / 2))).add_const (w + 1)).sub hsum)
    simpa using this
  have hS : Tendsto (fun n : ℕ ↦ ((Stirling.stirlingSeq n * √2 : ℝ) : ℂ)) atTop
      (𝓝 (√(2 * π) : ℝ)) := by
    have := (Stirling.tendsto_stirlingSeq_sqrt_pi.mul_const √2)
    rw [← Real.sqrt_mul Real.pi_pos.le, mul_comm π] at this
    exact (continuous_ofReal.tendsto _).comp this
  have hfin := hS.mul ((continuous_exp.tendsto 0).comp hE)
  rw [exp_zero, mul_one] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : w + (n + 1 : ℕ) = ((n : ℝ) : ℂ) * (1 + (w + 1) / n) := by
    push_cast; field_simp; ring
  have h0 : 1 + (w + 1) / n ≠ 0 := by
    intro h2
    have h3 := slitPlane_ne_zero (add_ofReal_mem_slitPlane hw (t := (n + 1 : ℕ)) (by positivity))
    rw [ofReal_natCast, h1, h2, mul_zero] at h3
    exact h3 rfl
  have h2 : log (w + (n + 1 : ℕ)) = log n + log (1 + (w + 1) / n) := by
    rw [h1, log_ofReal_mul hnr h0, ofReal_log hnr.le, ofReal_natCast]
  have h3 : ((Stirling.stirlingSeq n * √2 : ℝ) : ℂ) =
      n ! * exp (-((1 / 2 : ℂ) * log n + n * log n - n)) := by
    have h4 : Stirling.stirlingSeq n * √2 =
        n ! * Real.exp (-(1 / 2 * Real.log n + n * Real.log n - n)) := by
      have e1 : √(2 * n : ℝ) = √2 * √n := Real.sqrt_mul (by norm_num) _
      have e2 : √(n : ℝ) = Real.exp (1 / 2 * Real.log n) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnr, mul_comm]
      have e3 : ((n : ℝ) / Real.exp 1) ^ n = Real.exp (n * Real.log n - n) := by
        rw [Real.exp_sub, div_pow, ← Real.exp_natCast_mul, mul_one, Real.exp_natCast_mul,
          Real.exp_log hnr]
      rw [Stirling.stirlingSeq, e1, e2, e3, Real.exp_neg, add_sub_assoc, Real.exp_add]
      have : √2 ≠ 0 := by positivity
      field_simp
    rw [h4]
    push_cast
    ring
  change _ * exp _ = _
  rw [h3, cpow_def_of_ne_zero hn', mul_assoc, ← exp_add, mul_right_comm, ← exp_add, mul_comm,
    stirlingMain, h2]
  congr 2
  push_cast
  ring

/-! ### Stirling's formula -/

/-- **Stirling's formula in a sector, to every order** [DLMF 5.11.8]. -/
theorem exists_Gamma_stirling (K : ℕ) {h θ : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (hθ : θ < π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 1 ≤ ‖w‖ → |arg w| ≤ θ → ∃ S : ℂ, ‖S‖ ≤ C / ‖w‖ ^ (K + 1) ∧
      Gamma (w + h) = (√(2 * π) : ℝ) * exp (stirlingMain h K w + S) := by
  rcases lt_or_ge θ 0 with hneg | hθ0
  · exact ⟨0, le_rfl, fun w _ hw ↦ absurd ((abs_nonneg _).trans hw) (not_le.2 hneg)⟩
  set κ := √((1 + Real.cos θ) / 2)
  have hκ : 0 < κ := by
    have h1 : Real.cos π < Real.cos θ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hθ0 le_rfl hθ
    rw [Real.cos_pi] at h1
    exact Real.sqrt_pos.2 (by linarith)
  set A : ℝ := (K + 1)! / κ ^ (K + 2)
  have hA : 0 ≤ A := by positivity
  refine ⟨2 * A, by positivity, fun w hw1 hw ↦ ?_⟩
  have hs : w ∈ slitPlane := by
    refine mem_slitPlane_iff_arg.2 ⟨fun h ↦ ?_, norm_pos_iff.1 (by linarith)⟩
    rw [h, abs_of_pos Real.pi_pos] at hw; linarith
  set r := ‖w‖
  -- the error of each step
  set D : ℕ → ℂ := fun j ↦ log (w + j + h) -
    (stirlingMain h K (w + (j + 1 : ℕ)) - stirlingMain h K (w + j))
  have hD : ∀ j, ‖D j‖ ≤ A / r ^ K * ((r + j) ^ 2)⁻¹ := by
    intro j
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have h1 := norm_log_sub_stirlingMain_le K (w := w + j) (c := κ * (r + j))
      (by simpa using add_ofReal_mem_slitPlane hs hj) hh (by positivity) fun t ht ↦ by
        have h2 := norm_add_ofReal_ge hθ.le hw (s := j + t) (by linarith [ht.1])
        push_cast at h2
        rw [← add_assoc w] at h2
        have h3 : κ * (r + j) ≤ κ * (r + (j + t)) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.1]) hκ.le
        exact h3.trans h2
    have h3 : D j = log (w + j + h) -
        (stirlingMain h K (w + j + 1) - stirlingMain h K (w + j)) := by
      simp only [D]; push_cast; rw [add_assoc w (j : ℂ) 1]
    rw [h3]
    refine h1.trans ?_
    have h4 : (K + 1)! / (κ * (r + j)) ^ (K + 2) = A * ((r + j) ^ K)⁻¹ * ((r + j) ^ 2)⁻¹ := by
      simp only [A]; rw [mul_pow, pow_add (r + j)]; field_simp
    rw [h4, div_eq_mul_inv]
    gcongr
    linarith
  have hD1 : ∀ n, ∑ j ∈ Finset.range n, A / r ^ K * ((r + j) ^ 2)⁻¹ ≤ 2 * A / r ^ (K + 1) := by
    intro n
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_inv_sq_le hw1 n) (by positivity)).trans (le_of_eq ?_)
    have : r ≠ 0 := by linarith
    rw [pow_succ]
    field_simp
  have hsum : Summable fun j : ℕ ↦ A / r ^ K * ((r + j) ^ 2)⁻¹ :=
    summable_of_sum_range_le (fun j ↦ by positivity) hD1
  have hsumD : Summable D := .of_norm_bounded hsum hD
  refine ⟨-∑' j, D j, ?_, ?_⟩
  · rw [norm_neg]
    exact (tsum_of_norm_bounded hsum.hasSum hD).trans
      (hsum.tsum_le_of_sum_range_le hD1)
  -- Euler's formula
  have h1 : ∀ n : ℕ, ∏ j ∈ Finset.range (n + 1), (w + h + j) =
      exp (stirlingMain h K (w + (n + 1 : ℕ)) - stirlingMain h K w +
        ∑ j ∈ Finset.range (n + 1), D j) := by
    intro n
    have h2 : stirlingMain h K (w + (n + 1 : ℕ)) - stirlingMain h K w =
        ∑ j ∈ Finset.range (n + 1), (stirlingMain h K (w + (j + 1 : ℕ)) -
          stirlingMain h K (w + j)) := by
      rw [Finset.sum_range_sub fun j : ℕ ↦ stirlingMain h K (w + j)]; simp
    rw [h2, ← Finset.sum_add_distrib, exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h3 : w + j + h ∈ slitPlane := by
      have := add_ofReal_mem_slitPlane hs (t := j + h) (add_nonneg j.cast_nonneg hh.1)
      push_cast at this
      rwa [← add_assoc] at this
    simp only [D, add_sub_cancel]
    rw [exp_log (slitPlane_ne_zero h3)]; ring
  have h2 := (tendsto_stirling_factor h K hs).mul ((continuous_exp.tendsto _).comp
    ((hsumD.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).neg.const_add
      (stirlingMain h K w)))
  refine tendsto_nhds_unique (GammaSeq_tendsto_Gamma (w + h)) (h2.congr fun n ↦ ?_)
  rw [GammaSeq, h1, div_eq_mul_inv, ← exp_neg]
  simp only [Function.comp_apply]
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

end Complex
