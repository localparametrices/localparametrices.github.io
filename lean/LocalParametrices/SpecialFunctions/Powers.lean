module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Principal logarithms and powers of rotated numbers

`log` and `cpow` are Mathlib's principal branches, with `arg z ∈ (-π, π]`.
-/

@[expose] public section

open Set Complex
open scoped Real

namespace Complex

theorem log_exp_mul {s : ℂ} (hs : s ≠ 0) {γ : ℝ} (h : arg s + γ ∈ Ioc (-π) π) :
    log (exp (γ * I) * s) = log s + γ * I := by
  have e : exp (γ * I) * s = exp (log s + γ * I) := by
    rw [exp_add, exp_log hs, mul_comm]
  rw [e, log_exp] <;> simp only [add_im, log_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
    mul_zero, add_zero]
  exacts [h.1, h.2]

/-- Powers of a rotated number, as long as the argument stays in the principal range. -/
theorem exp_mul_cpow {s : ℂ} (hs : s ≠ 0) {γ : ℝ} (h : arg s + γ ∈ Ioc (-π) π) (a : ℂ) :
    (exp (γ * I) * s) ^ a = exp (γ * a * I) * s ^ a := by
  rw [cpow_def_of_ne_zero (mul_ne_zero (exp_ne_zero _) hs), cpow_def_of_ne_zero hs,
    log_exp_mul hs h, ← exp_add]
  congr 1; ring

theorem arg_exp_mul {s : ℂ} (hs : s ≠ 0) {γ : ℝ} (h : arg s + γ ∈ Ioc (-π) π) :
    arg (exp (γ * I) * s) = arg s + γ := by
  rw [← log_im, log_exp_mul hs h]; simp [log_im]

/-- In the sector `|arg t| ≤ π / 3` we have `‖t‖ ≤ 2 re t`. -/
theorem norm_le_two_mul_re {t : ℂ} (h : |arg t| ≤ π / 3) : ‖t‖ ≤ 2 * t.re := by
  have h1 : t.re = ‖t‖ * Real.cos (arg t) := (norm_mul_cos_arg t).symm
  have h2 : 1 / 2 ≤ Real.cos (arg t) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h
  rw [h1]; nlinarith [norm_nonneg t]

theorem log_sqrt {z : ℂ} (hz : z ≠ 0) : log (z ^ (1 / 2 : ℂ)) = log z / 2 := by
  have e : z ^ (1 / 2 : ℂ) = exp (log z / 2) := by
    rw [cpow_def_of_ne_zero hz]; congr 1; ring
  have h : (log z / 2).im = arg z / 2 := by
    rw [show log z / 2 = ((1 / 2 : ℝ) : ℂ) * log z by push_cast; ring, im_ofReal_mul, log_im]; ring
  rw [e, log_exp] <;> rw [h] <;> linarith [neg_pi_lt_arg z, arg_le_pi z, Real.pi_pos]

theorem arg_sqrt {z : ℂ} (hz : z ≠ 0) : arg (z ^ (1 / 2 : ℂ)) = arg z / 2 := by
  rw [← log_im, log_sqrt hz, show log z / 2 = ((1 / 2 : ℝ) : ℂ) * log z by push_cast; ring,
    im_ofReal_mul, log_im]; ring

theorem sqrt_ne_zero' {z : ℂ} (hz : z ≠ 0) : z ^ (1 / 2 : ℂ) ≠ 0 := by
  simp [cpow_eq_zero_iff, hz]

theorem sqrt_cpow {z : ℂ} (hz : z ≠ 0) (a : ℂ) : (z ^ (1 / 2 : ℂ)) ^ a = z ^ (a / 2) := by
  rw [cpow_def_of_ne_zero (sqrt_ne_zero' hz), log_sqrt hz, cpow_def_of_ne_zero hz]
  congr 1; ring

theorem sqrt_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [← cpow_nat_mul]; simp

/-- `(-w)^a = exp (-iπa) w^a` in the upper half-plane. -/
theorem neg_cpow_of_im_pos {w : ℂ} (h : 0 < w.im) (a : ℂ) :
    (-w) ^ a = exp (-(π * a * I)) * w ^ a := by
  have h0 : w ≠ 0 := by rintro rfl; simp at h
  have h1 : 0 < arg w := by
    refine lt_of_le_of_ne (arg_nonneg_iff.2 h.le) fun h2 ↦ ?_
    have := (arg_eq_zero_iff.1 h2.symm).2
    linarith
  have h2 := exp_mul_cpow h0 (γ := -π) ⟨by linarith, by linarith [arg_le_pi w, Real.pi_pos]⟩ a
  have e : exp ((-π : ℝ) * I) = -1 := by push_cast; rw [neg_mul, exp_neg, exp_pi_mul_I]; norm_num
  rw [e, neg_one_mul] at h2
  rw [h2]; congr 2; push_cast; ring

theorem ofReal_mul_cpow' {r : ℝ} (hr : 0 ≤ r) (w a : ℂ) :
    ((r : ℂ) * w) ^ a = (r : ℂ) ^ a * w ^ a := ofReal_mul_cpow hr w a

end Complex
