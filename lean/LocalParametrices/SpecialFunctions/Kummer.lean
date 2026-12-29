module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Kummer's equation

For Mathlib's regularized confluent hypergeometric function `regularizedHGFun {a} {b}`, that is
`₁F₁(a; b; z) / Γ(b)`, this file proves the contiguous relation and Kummer's differential equation
`z f'' + (b - z) f' - a f = 0`, for all complex `a`, `b`, `z`.
-/

@[expose] public section

open Filter Topology Set

namespace Complex

variable {a b z : ℂ}

theorem hasDerivAt_kummer (a b z : ℂ) : HasDerivAt (regularizedHGFun {a} {b})
    (a * regularizedHGFun {a + 1} {b + 1} z) z := by
  simpa using hasDerivAt_regularizedHGFun (a := {a}) (b := {b}) (z := z)
    (by rw [radius_regularizedHGFunSeries_eq_top (by simp)]; exact eNorm_lt_top)

theorem hasSum_kummer (a b z : ℂ) :
    HasSum (fun n ↦ regularizedHGFunCoeff {a} {b} n * z ^ n) (regularizedHGFun {a} {b} z) := by
  have h := (regularizedHGFunSeries {a} {b}).hasSum (x := z)
    (by rw [radius_regularizedHGFunSeries_eq_top (by simp)]; simp)
  simpa [regularizedHGFun, regularizedHGFunSeries, mul_comm] using h

theorem kummer_zero (a b : ℂ) : regularizedHGFun {a} {b} 0 = (Gamma b)⁻¹ := by
  simp [regularizedHGFunCoeff]

/-- The contiguous relation behind Kummer's equation. -/
theorem kummer_contiguous (a b z : ℂ) : regularizedHGFun {a} {b} z =
    (b - z) * regularizedHGFun {a + 1} {b + 1} z +
      z * ((a + 1) * regularizedHGFun {a + 2} {b + 2} z) := by
  have h0 := hasSum_kummer a b z
  have h1 := hasSum_kummer (a + 1) (b + 1) z
  have h2 := hasSum_kummer (a + 2) (b + 2) z
  rw [← hasSum_nat_add_iff' 1] at h0
  have h1' := h1
  rw [← hasSum_nat_add_iff' 1] at h1'
  have h3 := ((h1'.mul_left b).sub (h1.mul_left z)).add ((h2.mul_left (a + 1)).mul_left z)
  have hc : ∀ n, regularizedHGFunCoeff {a} {b} (n + 1) =
      b * regularizedHGFunCoeff {a + 1} {b + 1} (n + 1) - regularizedHGFunCoeff {a + 1} {b + 1} n +
        (a + 1) * regularizedHGFunCoeff {a + 2} {b + 2} n := by
    intro n
    have e1 := mul_regularizedHGFunCoeff (a := {a + 1}) (b := {b + 1}) n
    have e2 := mul_regularizedHGFunCoeff_of_mem_right (a := {a + 1}) (b := {b + 1}) (n + 1)
      (u := b + 1) (by simp)
    have e3 : regularizedHGFunCoeff {a + 1} {b} (n + 1) - regularizedHGFunCoeff {a} {b} (n + 1) =
        regularizedHGFunCoeff {a + 1} {b + 1} n := by
      have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
        Nat.factorial_succ]
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_left]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_one]
      push_cast
      rw [show b + (n + 1) = b + 1 + n by ring]
      by_cases hG : Gamma (b + 1 + n) = 0
      · simp [hG]
      field_simp
      ring
    simp only [Multiset.map_singleton, Multiset.prod_singleton, Multiset.erase_singleton,
      add_sub_cancel_right, Multiset.cons_zero, show a + 1 + 1 = a + 2 by ring,
      show b + 1 + 1 = b + 2 by ring] at e1 e2
    push_cast at e2
    linear_combination -e3 - e2 + e1
  have h4 := h0.unique (h3.congr_fun fun n ↦ ?_)
  · simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h4
    have h5 : regularizedHGFunCoeff {a} {b} 0 = b * regularizedHGFunCoeff {a + 1} {b + 1} 0 := by
      have := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one b
      simpa [regularizedHGFunCoeff] using this
    linear_combination h4 + h5
  · rw [hc]; ring

/-- The first derivative in Kummer's equation. -/
theorem hasDerivAt_kummer_deriv (a b z : ℂ) :
    HasDerivAt (fun z ↦ a * regularizedHGFun {a + 1} {b + 1} z)
      (a * ((a + 1) * regularizedHGFun {a + 2} {b + 2} z)) z := by
  have h := (hasDerivAt_kummer (a + 1) (b + 1) z).const_mul a
  rwa [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring] at h

end Complex
