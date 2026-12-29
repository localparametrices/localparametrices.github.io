module

public import LocalParametrices.SpecialFunctions.Stirling
public import LocalParametrices.SpecialFunctions.MeijerG
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Gamma function near a saddle point

For `s = t + i √t y` and `t → +∞`, the function `Γ (β + s) t ^ (-s)`, divided by
`t ^ (β - 1 / 2) exp (-t)`, tends to `√(2π) exp (-y ^ 2 / 2)`, and it is dominated by
`C / (1 + y ^ 2)`. This is what Laplace's method needs for Mellin-Barnes integrals.

* `tendsto_gammaSaddle`: the limit.
* `exists_norm_gammaSaddle_le`: the bound.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace RiemannHilbert

/-! ### Vertical decay relative to the real axis -/

theorem norm_Gamma_mul_pow_le (v : ℝ) {X : ℝ} (n : ℕ) {x : ℝ} (hx : 0 < x) (hX : x + n ≤ X) :
    ‖Gamma (x + v * I)‖ * √(1 + v ^ 2 / X ^ 2) ^ n ≤ Real.Gamma x := by
  induction n generalizing x with
  | zero => simpa using norm_Gamma_le_Gamma_re (s := x + v * I) (by simpa using hx)
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast at hX
    have hX0 : 0 < X := by linarith
    have h1 := ih (x := x + 1) (by linarith) (by linarith)
    have h0 : (x + v * I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg re h
      simp at this; linarith
    have h2 : x * √(1 + v ^ 2 / X ^ 2) ≤ ‖(x + v * I : ℂ)‖ := by
      rw [norm_add_mul_I]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h3 : x ^ 2 / X ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_left₀ hx.le (by linarith) 2
      calc x ^ 2 * (1 + v ^ 2 / X ^ 2) = x ^ 2 + x ^ 2 / X ^ 2 * v ^ 2 := by ring
        _ ≤ x ^ 2 + 1 * v ^ 2 := by gcongr
        _ = _ := by ring
    rw [show ((x + 1 : ℝ) : ℂ) + v * I = x + v * I + 1 by push_cast; ring, Gamma_add_one _ h0,
      Real.Gamma_add_one hx.ne', norm_mul] at h1
    refine le_of_mul_le_mul_left ?_ hx
    calc x * (‖Gamma (x + v * I)‖ * √(1 + v ^ 2 / X ^ 2) ^ (n + 1))
        = x * √(1 + v ^ 2 / X ^ 2) * ‖Gamma (x + v * I)‖ * √(1 + v ^ 2 / X ^ 2) ^ n := by
          rw [pow_succ]; ring
      _ ≤ ‖(x + v * I : ℂ)‖ * ‖Gamma (x + v * I)‖ * √(1 + v ^ 2 / X ^ 2) ^ n := by gcongr
      _ ≤ _ := h1

/-- `|Γ (x + i v)| / Γ x` decays at the scale `v ~ √x`. -/
theorem norm_Gamma_mul_le {x : ℝ} (hx : 1 ≤ x) (v : ℝ) :
    ‖Gamma (x + v * I)‖ * (1 + v ^ 2 / (25 * x)) ≤ Real.Gamma x := by
  have h0 : 0 < x := by linarith
  set m := ⌈x⌉₊
  have hm : x ≤ m := Nat.le_ceil x
  have hm' : (m : ℝ) ≤ 2 * x := by linarith [Nat.ceil_lt_add_one h0.le]
  have h1 := norm_Gamma_mul_pow_le v (X := 5 * x) (2 * m) h0 (by push_cast; linarith)
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans h1
  rw [pow_mul, Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (one_add_mul_le_pow (le_trans (by norm_num) (by positivity :
    (0 : ℝ) ≤ v ^ 2 / (5 * x) ^ 2)) m)
  have h2 : v ^ 2 / (25 * x) = x * (v ^ 2 / (5 * x) ^ 2) := by field_simp; ring
  rw [h2]
  gcongr

/-- The normalized Gamma function near the saddle point `s = t`. -/
noncomputable def gammaSaddle (β t y : ℝ) : ℂ :=
  Gamma (β + (t + √t * y * I)) *
    exp (t + (1 / 2 - β) * Real.log t - (t + √t * y * I) * Real.log t)

theorem gammaSaddle_add_one {β t : ℝ} (ht : 0 < t) (hβ : 0 < β + t) (y : ℝ) :
    gammaSaddle (β + 1) t y = (β / t + 1 + y * I / √t) * gammaSaddle β t y := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hs : (√t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
  have hs2 : (√t : ℂ) * √t = t := by rw [← ofReal_mul, Real.mul_self_sqrt ht.le]
  have h0 : (β + (t + √t * y * I) : ℂ) ≠ 0 := by
    intro h
    have := congrArg re h
    simp [-ofReal_eq_zero] at this
    linarith
  have h1 : exp (t + (1 / 2 - (β + 1 : ℝ)) * Real.log t - (t + √t * y * I) * Real.log t) =
      exp (t + (1 / 2 - β) * Real.log t - (t + √t * y * I) * Real.log t) / t := by
    have h2 : exp (Real.log t : ℂ) = t := by rw [← ofReal_exp, Real.exp_log ht]
    rw [eq_div_iff ht']
    nth_rw 3 [← h2]
    rw [← Complex.exp_add]
    push_cast; ring_nf
  rw [gammaSaddle, gammaSaddle, h1,
    show ((β + 1 : ℝ) : ℂ) + (t + √t * y * I) = β + (t + √t * y * I) + 1 by push_cast; ring,
    Gamma_add_one _ h0]
  have h3 : (β + (t + √t * y * I) : ℂ) / t = β / t + 1 + y * I / √t := by
    rw [← hs2]; field_simp; ring
  rw [← h3]; ring

/-! ### The limit -/

theorem tendsto_saddle_phase (y : ℝ) :
    Tendsto (fun t : ℝ ↦ (t + √t * y * I) * log (1 + y * I / √t) - √t * y * I) atTop
      (𝓝 (-y ^ 2 / 2 : ℂ)) := by
  set ε : ℝ → ℂ := fun t ↦ y * I / √t
  set δ : ℝ → ℂ := fun t ↦ log (1 + ε t) - (ε t - ε t ^ 2 / 2)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ ((y / √t : ℝ) : ℂ) * I) atTop (𝓝 ((0 : ℝ) * I)) :=
      ((continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)).mul_const I
    rw [ofReal_zero, zero_mul] at h2
    refine h2.congr fun t ↦ ?_
    simp only [ε]; push_cast; ring
  have hε2 : ∀ t : ℝ, 0 < t → t * ε t ^ 2 = -y ^ 2 := by
    intro t ht
    have hs : (√t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
    have hs2 : (√t : ℂ) ^ 2 = t := by rw [← ofReal_pow, Real.sq_sqrt ht.le]
    simp only [ε]
    rw [div_pow, hs2, mul_pow, I_sq]
    field_simp [ofReal_ne_zero.2 ht.ne']
  have hδ : Tendsto (fun t : ℝ ↦ t * δ t) atTop (𝓝 0) := by
    have h3 : Tendsto (fun t ↦ y ^ 2 * ‖ε t‖) atTop (𝓝 0) := by
      simpa using hε.norm.const_mul (y ^ 2)
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_gt_atTop 0, hε.norm.eventually (ge_mem_nhds
      (by norm_num : ‖(0 : ℂ)‖ < 1 / 2))] with t ht h4
    have h5 := norm_log_sub_logTaylor_le 2 (z := ε t) (by linarith)
    have h6 : logTaylor (2 + 1) (ε t) = ε t - ε t ^ 2 / 2 := by
      simp [logTaylor, Finset.sum_range_succ]; ring
    rw [h6] at h5
    have h7 : (1 - ‖ε t‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have h8 : ‖(t : ℂ)‖ * ‖ε t‖ ^ 2 = y ^ 2 := by
      rw [← norm_pow, ← norm_mul, hε2 t ht]; simp
    calc ‖(t : ℂ) * δ t‖ ≤ ‖(t : ℂ)‖ * (‖ε t‖ ^ (2 + 1) * (1 - ‖ε t‖)⁻¹ / (2 + 1)) := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast h5) (norm_nonneg _)
      _ ≤ ‖(t : ℂ)‖ * (‖ε t‖ ^ (2 + 1) * 2 / (2 + 1)) := by gcongr
      _ = ‖(t : ℂ)‖ * ‖ε t‖ ^ 2 * ‖ε t‖ * (2 / 3) := by ring
      _ ≤ y ^ 2 * ‖ε t‖ := by
          rw [h8]; exact mul_le_of_le_one_right (by positivity) (by norm_num)
  have h9 : Tendsto (fun t : ℝ ↦ -(y : ℂ) ^ 2 / 2 + y ^ 2 / 2 * ε t + (1 + ε t) * (t * δ t)) atTop
      (𝓝 (-(y : ℂ) ^ 2 / 2 + y ^ 2 / 2 * 0 + (1 + 0) * 0)) :=
    ((hε.const_mul _).const_add _).add ((hε.const_add 1).mul hδ)
  simp only [mul_zero, add_zero] at h9
  refine h9.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hs : (√t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
  have hs2 : (√t : ℂ) ^ 2 = t := by rw [← ofReal_pow, Real.sq_sqrt ht.le]
  have h10 : (√t : ℂ) * y * I = t * ε t := by
    simp only [ε]; rw [← hs2]; field_simp
  rw [h10]
  change _ = (t + t * ε t) * log (1 + ε t) - t * ε t
  simp only [δ]
  linear_combination (-(1 : ℂ) / 2 + ε t / 2) * hε2 t ht

private theorem tendsto_gammaSaddle_aux {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    Tendsto (fun t ↦ gammaSaddle h t y) atTop (𝓝 (√(2 * π) * exp (-y ^ 2 / 2))) := by
  obtain ⟨C, hC, h1⟩ := exists_Gamma_stirling 0 hh (show 3 * π / 4 < π by linarith [Real.pi_pos])
  set w : ℝ → ℂ := fun t ↦ t + √t * y * I
  have hre : ∀ t, (w t).re = t := fun t ↦ by simp [w]
  have hwn : ∀ t, 1 ≤ t → t ≤ ‖w t‖ := fun t ht ↦ by
    have := (le_abs_self _).trans (abs_re_le_norm (w t))
    rwa [hre] at this
  have h2 : ∀ t : ℝ, ∃ S : ℂ, 1 ≤ t → ‖S‖ ≤ C / t ∧
      Gamma (w t + h) = (√(2 * π) : ℝ) * exp (stirlingMain h 0 (w t) + S) := by
    intro t
    by_cases ht : 1 ≤ t
    · obtain ⟨S, h3, h4⟩ := h1 (w t) (ht.trans (hwn t ht)) (by
        have := abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (w t).re by rw [hre]; linarith)
        linarith [Real.pi_pos])
      refine ⟨S, fun _ ↦ ⟨h3.trans ?_, h4⟩⟩
      rw [zero_add, pow_one]
      gcongr
      exact hwn t ht
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose S hS using h2
  have hS0 : Tendsto S atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop 1] with t ht using (hS t ht).1
  have hε : Tendsto (fun t : ℝ ↦ (1 + y * I / √t : ℂ)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun t : ℝ ↦ ((y / √t : ℝ) : ℂ) * I) atTop (𝓝 ((0 : ℝ) * I)) :=
      ((continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)).mul_const I
    have := h2.const_add 1
    rw [ofReal_zero, zero_mul, add_zero] at this
    refine this.congr fun t ↦ ?_
    push_cast; ring
  have hlog : Tendsto (fun t : ℝ ↦ log (1 + y * I / √t)) atTop (𝓝 0) := by
    have := (continuousAt_clog (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp hε
    rwa [log_one] at this
  have h3 := ((tendsto_saddle_phase y).add ((hlog.const_mul (h - 1 / 2 : ℂ)).add hS0))
  rw [mul_zero, add_zero, add_zero] at h3
  refine (((continuous_exp.tendsto _).comp h3).const_mul (√(2 * π) : ℂ)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : 0 < t := by linarith
  have hs : (√t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ht0).ne'
  have hs2 : (√t : ℂ) ^ 2 = t := by rw [← ofReal_pow, Real.sq_sqrt ht0.le]
  have h4 : log (w t) = Real.log t + log (1 + y * I / √t) := by
    have h5 : w t = t * (1 + y * I / √t) := by
      simp only [w]; rw [← hs2]; field_simp
    have h6 : (1 + y * I / √t : ℂ) ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at h5
      have := hre t; rw [h5] at this; simp at this; linarith
    rw [h5, log_ofReal_mul ht0 h6]
  rw [gammaSaddle, show (h : ℂ) + (t + √t * y * I) = w t + h by simp only [w]; ring, (hS t ht).2,
    Function.comp_apply, mul_assoc (√(2 * π) : ℂ), ← Complex.exp_add]
  congr 2
  rw [stirlingMain, stirlingSum, Finset.sum_range_zero, h4]
  simp only [w]
  ring

/-- **The limit at the saddle point.** -/
theorem tendsto_gammaSaddle (β y : ℝ) :
    Tendsto (fun t ↦ gammaSaddle β t y) atTop (𝓝 (√(2 * π) * exp (-y ^ 2 / 2))) := by
  have hfac : ∀ β : ℝ, Tendsto (fun t : ℝ ↦ (β / t + 1 + y * I / √t : ℂ)) atTop (𝓝 1) := by
    intro β
    have h1 : Tendsto (fun t : ℝ ↦ ((β / t : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div_atTop tendsto_id)
    have h2 : Tendsto (fun t : ℝ ↦ ((y / √t : ℝ) : ℂ) * I) atTop (𝓝 ((0 : ℝ) * I)) :=
      ((continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)).mul_const I
    have := (h1.add_const 1).add h2
    simp only [ofReal_zero, zero_add, zero_mul, add_zero] at this
    refine this.congr fun t ↦ ?_
    push_cast; ring
  -- shifts by integers
  have hup : ∀ β : ℝ, Tendsto (fun t ↦ gammaSaddle β t y) atTop
      (𝓝 (√(2 * π) * exp (-y ^ 2 / 2))) ↔ Tendsto (fun t ↦ gammaSaddle (β + 1) t y) atTop
      (𝓝 (√(2 * π) * exp (-y ^ 2 / 2))) := by
    intro β
    have he : ∀ᶠ t : ℝ in atTop, gammaSaddle (β + 1) t y =
        (β / t + 1 + y * I / √t) * gammaSaddle β t y := by
      filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-β)] with t ht ht'
      exact gammaSaddle_add_one ht (by linarith) y
    constructor
    · intro h
      have := (hfac β).mul h
      rw [one_mul] at this
      exact this.congr' (he.mono fun t ht ↦ ht.symm)
    · intro h
      have := ((hfac β).inv₀ one_ne_zero).mul h
      rw [inv_one, one_mul] at this
      refine this.congr' ?_
      filter_upwards [he, (hfac β).eventually_ne one_ne_zero] with t ht ht'
      rw [ht, inv_mul_cancel_left₀ ht']
  have hint : ∀ n : ℕ, ∀ β : ℝ, (Tendsto (fun t ↦ gammaSaddle β t y) atTop
      (𝓝 (√(2 * π) * exp (-y ^ 2 / 2))) ↔ Tendsto (fun t ↦ gammaSaddle (β + n) t y) atTop
      (𝓝 (√(2 * π) * exp (-y ^ 2 / 2)))) := by
    intro n
    induction n with
    | zero => intro β; simp
    | succ n ih => intro β; rw [ih β, hup (β + n)]; push_cast; rw [add_assoc]
  have hfr := tendsto_gammaSaddle_aux ⟨Int.fract_nonneg β, (Int.fract_lt_one β).le⟩ y
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg ⌊β⌋
  · have := (hint n _).1 hfr
    rwa [show Int.fract β + n = β by
      have := Int.fract_add_floor β; rw [hn] at this; exact_mod_cast this] at this
  · refine (hint n β).2 ?_
    rwa [show β + n = Int.fract β by
      have := Int.fract_add_floor β; rw [hn] at this; push_cast at this; linarith]

/-! ### The bound -/

/-- **The bound near the saddle point.** -/
theorem exists_norm_gammaSaddle_le (β : ℝ) : ∃ C T : ℝ, 0 ≤ C ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ y : ℝ,
    ‖gammaSaddle β t y‖ ≤ C * (1 + y ^ 2)⁻¹ := by
  have h0 := (tendsto_gammaSaddle β 0).norm.eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h0.and ((eventually_ge_atTop (1 + |β|)).and
    (eventually_ge_atTop 1)))
  set M := ‖(√(2 * π) : ℂ) * exp (-((0 : ℝ) : ℂ) ^ 2 / 2)‖ + 1
  refine ⟨M * 50, max T 1, by positivity, le_max_right _ _, fun t ht y ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT t ((le_max_left _ _).trans ht)
  have hβ := abs_le.1 (show |β| ≤ t - 1 by linarith)
  have hx : 1 ≤ β + t := by linarith [neg_abs_le β]
  have ht0 : 0 < t := by linarith
  have h4 := norm_Gamma_mul_le hx (√t * y)
  have h5 : ‖gammaSaddle β t y‖ = ‖Gamma ((β + t : ℝ) + (√t * y : ℝ) * I)‖ *
      Real.exp (t + (1 / 2 - β) * Real.log t - t * Real.log t) := by
    rw [gammaSaddle, norm_mul, norm_exp]
    congr 2
    · push_cast; ring_nf
    · simp
  have h6 : ‖gammaSaddle β t 0‖ = Real.Gamma (β + t) *
      Real.exp (t + (1 / 2 - β) * Real.log t - t * Real.log t) := by
    rw [gammaSaddle, norm_mul, norm_exp]
    congr 1
    · rw [show (β + (t + √t * (0 : ℝ) * I) : ℂ) = ((β + t : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal, norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le]
    · simp
  have h7 : (1 + y ^ 2) / 50 ≤ 1 + (√t * y) ^ 2 / (25 * (β + t)) := by
    rw [mul_pow, Real.sq_sqrt ht0.le]
    have h8 : y ^ 2 / 50 ≤ t * y ^ 2 / (25 * (β + t)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith [sq_nonneg y]
    linarith
  rw [h6] at h1
  have h9 : 0 < 1 + y ^ 2 := by positivity
  rw [h5, ← div_eq_mul_inv, le_div_iff₀ h9]
  set E := Real.exp (t + (1 / 2 - β) * Real.log t - t * Real.log t)
  have hE : 0 ≤ E := Real.exp_nonneg _
  set N := ‖Gamma ((β + t : ℝ) + (√t * y : ℝ) * I)‖
  have h10 : N * ((1 + y ^ 2) / 50) ≤ Real.Gamma (β + t) :=
    (mul_le_mul_of_nonneg_left h7 (norm_nonneg _)).trans h4
  have h11 := mul_le_mul_of_nonneg_right h10 hE
  linarith

end RiemannHilbert
