module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# The Gauss hypergeometric function on the unit disk

Mathlib defines `₂F₁ a b c` by its power series. Here are its derivative and two contiguous
relations, all on the unit disk and for `c` not a nonpositive integer.

* `hasSum_gauss`, `hasDerivAt_gauss`, `analyticAt_gauss`
* `gauss_contiguous`, `gauss_lower`: the relations behind the hypergeometric equation.
-/

@[expose] public section

open Complex Filter Topology
open scoped Nat

namespace GaussHypergeometric

variable {a b c x : ℂ}

/-- The coefficients of `₂F₁ a b c`. -/
noncomputable def coeff (a b c : ℂ) (n : ℕ) : ℂ :=
  (n !⁻¹ : ℂ) * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
    ((ascPochhammer ℂ n).eval c)⁻¹

@[simp] theorem coeff_zero : coeff a b c 0 = 1 := by simp [coeff]

theorem coeff_symm (n : ℕ) : coeff a b c n = coeff b a c n := by simp only [coeff]; ring

theorem add_nat_ne_zero (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) : c + n ≠ 0 := fun h ↦
  hc n (eq_neg_of_add_eq_zero_left h)

theorem succ_ne (hc : ∀ k : ℕ, c ≠ -k) (k : ℕ) : c + 1 ≠ -k := fun h ↦ by
  refine hc (k + 1) ?_
  push_cast; linear_combination h

theorem coeff_succ (n : ℕ) :
    coeff a b c (n + 1) = coeff a b c n * ((a + n) * (b + n) / ((c + n) * (n + 1))) := by
  simp only [coeff, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_inv, div_eq_mul_inv]
  ring

/-- The coefficients of `₂F₁ a b c` in terms of those of `₂F₁ (a + 1) (b + 1) (c + 1)`. -/
theorem coeff_shift (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    (n + 1) * coeff a b c (n + 1) = a * b / c * coeff (a + 1) (b + 1) (c + 1) n := by
  have h0 : c ≠ 0 := by simpa using hc 0
  induction n with
  | zero => rw [coeff_succ]; simp
  | succ n ih =>
    have h1 := add_nat_ne_zero hc (n + 1)
    have h2 : c + 1 + n ≠ 0 := add_nat_ne_zero (succ_ne hc) n
    have h3 : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
    have h4 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (n + 1).cast_add_one_ne_zero (R := ℂ)
    push_cast at h1 ⊢
    rw [coeff_succ, coeff_succ (a := a + 1), ← mul_assoc (a * b / c), ← ih]
    push_cast
    have h1' : c + (n + 1 : ℂ) = c + 1 + n := by ring
    rw [h1']
    field_simp
    ring

/-- Raising the last parameter. -/
theorem coeff_raise (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    (c + n) * coeff a b (c + 1) n = c * coeff a b c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := add_nat_ne_zero hc n
    have h2 : c + 1 + n ≠ 0 := add_nat_ne_zero (succ_ne hc) n
    have h3 : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
    rw [coeff_succ, coeff_succ (c := c), ← mul_assoc c, ← ih]
    push_cast
    have h1' : c + (n + 1 : ℂ) = c + 1 + n := by ring
    rw [h1']
    field_simp

theorem gauss_eq_regularized (hc : ∀ k : ℕ, c ≠ -k) :
    (₂F₁ a b c : ℂ → ℂ) = fun x ↦ Gamma c * regularizedGaussHGFun a b c x := by
  funext x
  rw [← ordinaryHypergeometric_div_Gamma_eq hc, mul_div_cancel₀ _ (Gamma_ne_zero hc)]

theorem analyticAt_gauss (hc : ∀ k : ℕ, c ≠ -k) (hx : ‖x‖ < 1) :
    AnalyticAt ℂ (₂F₁ a b c : ℂ → ℂ) x := by
  rw [gauss_eq_regularized hc]
  exact analyticAt_const.mul
    (analyticAt_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c}) (by simp) hx)

theorem one_le_radius (hc : ∀ k : ℕ, c ≠ -k) :
    1 ≤ (ordinaryHypergeometricSeries ℂ a b c).radius := by
  by_cases h : ∃ k : ℕ, a = -k ∨ b = -k
  · obtain ⟨k, rfl | rfl⟩ := h
    · rw [ordinaryHypergeometric_radius_top_of_neg_nat₁]; exact le_top
    · rw [ordinaryHypergeometric_radius_top_of_neg_nat₂]; exact le_top
  · push Not at h
    refine (ordinaryHypergeometricSeries_radius_eq_one ℂ a b c fun k ↦ ⟨?_, ?_, ?_⟩).ge
    · exact fun e ↦ (h k).1 (by rw [e, neg_neg])
    · exact fun e ↦ (h k).2 (by rw [e, neg_neg])
    · exact fun e ↦ hc k (by rw [e, neg_neg])

theorem hasSum_gauss (hc : ∀ k : ℕ, c ≠ -k) (hx : ‖x‖ < 1) :
    HasSum (fun n ↦ coeff a b c n * x ^ n) (₂F₁ a b c x) := by
  have h1 : x ∈ Metric.eball 0 (ordinaryHypergeometricSeries ℂ a b c).radius := by
    refine Metric.eball_subset_eball (one_le_radius hc) ?_
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
  have h2 := (ordinaryHypergeometricSeries ℂ a b c).hasSum h1
  have h3 : (fun n ↦ coeff a b c n * x ^ n) =
      fun n ↦ ordinaryHypergeometricSeries ℂ a b c n fun _ ↦ x := by
    funext n
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, coeff]
  rw [h3]
  exact h2

theorem hasDerivAt_gauss (hc : ∀ k : ℕ, c ≠ -k) (hx : ‖x‖ < 1) :
    HasDerivAt (₂F₁ a b c : ℂ → ℂ) (a * b / c * ₂F₁ (a + 1) (b + 1) (c + 1) x) x := by
  have h0 : c ≠ 0 := by simpa using hc 0
  have h1 : ‖x‖ₑ < (regularizedHGFunSeries {a, b} {c}).radius := by
    refine lt_of_lt_of_le ?_ (radius_regularizedHGFunSeries_ge_one (a := {a, b}) (b := {c})
      (by simp))
    rwa [← ofReal_norm, ENNReal.ofReal_lt_one]
  rw [gauss_eq_regularized hc, gauss_eq_regularized (succ_ne hc), Gamma_add_one _ h0]
  refine ((hasDerivAt_regularizedHGFun h1).const_mul (Gamma c)).congr_deriv ?_
  have h2 : (Multiset.map (· + 1) ({a, b} : Multiset ℂ)) = {a + 1, b + 1} := by simp
  have h3 : (Multiset.map (· + 1) ({c} : Multiset ℂ)) = {c + 1} := by simp
  rw [h2, h3, Multiset.prod_pair]
  change Gamma c * (a * b * regularizedGaussHGFun _ _ _ x) = _
  field_simp

/-- The first contiguous relation. -/
theorem gauss_contiguous (hc : ∀ k : ℕ, c ≠ -k) (hx : ‖x‖ < 1) :
    (c + 1) * (1 - x) * ₂F₁ (a + 1) (b + 1) (c + 1) x =
      (c + 1) * ₂F₁ a b c x - (c - a) * (c - b) / c * (x * ₂F₁ (a + 1) (b + 1) (c + 2) x) := by
  have hc1 := succ_ne hc
  have e2 : c + 2 = c + 1 + 1 := by ring
  have hu := hasSum_gauss (a := a + 1) (b := b + 1) hc1 hx
  have hf := hasSum_gauss (a := a) (b := b) hc hx
  have hg := hasSum_gauss (a := a + 1) (b := b + 1) (succ_ne hc1) hx
  rw [e2]
  have hu1 := (hasSum_nat_add_iff' 1).2 hu
  have hf1 := (hasSum_nat_add_iff' 1).2 hf
  simp only [Finset.sum_range_one, coeff_zero, pow_zero, mul_one] at hu1 hf1
  have h1 := ((hu1.sub (hu.mul_left x)).mul_left (c + 1))
  have h2 := (hf1.mul_left (c + 1)).sub ((hg.mul_left x).mul_left ((c - a) * (c - b) / c))
  have h3 := h1.unique (h2.congr_fun fun n ↦ ?_)
  · linear_combination h3
  · have i1 := coeff_shift (a := a) (b := b) hc n
    have i2 := coeff_raise (a := a + 1) (b := b + 1) hc1 n
    have n0 : c ≠ 0 := by simpa using hc 0
    have n1 : c + 1 + n ≠ 0 := add_nat_ne_zero hc1 n
    have n2 : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
    rw [coeff_succ (a := a + 1)]
    set u := coeff (a + 1) (b + 1) (c + 1) n
    have j1 : coeff a b c (n + 1) = a * b / c * u / (n + 1) := by rw [← i1]; field_simp
    have j2 : coeff (a + 1) (b + 1) (c + 1 + 1) n = (c + 1) * u / (c + 1 + n) := by
      rw [← i2]; field_simp
    rw [j1, j2]
    field_simp
    ring

/-- The second relation: `x F' + c F = c F(c)` for `F = ₂F₁ a b (c + 1)`. -/
theorem gauss_lower (hc : ∀ k : ℕ, c ≠ -k) (hx : ‖x‖ < 1) :
    x * (a * b / (c + 1) * ₂F₁ (a + 1) (b + 1) (c + 1 + 1) x) + c * ₂F₁ a b (c + 1) x =
      c * ₂F₁ a b c x := by
  have hc1 := succ_ne hc
  have hf := (hasSum_nat_add_iff' 1).2 (hasSum_gauss (a := a) (b := b) hc hx)
  have hg := (hasSum_nat_add_iff' 1).2 (hasSum_gauss (a := a) (b := b) hc1 hx)
  have hu := hasSum_gauss (a := a + 1) (b := b + 1) (succ_ne hc1) hx
  simp only [Finset.sum_range_one, coeff_zero, pow_zero, mul_one] at hf hg
  have h3 := (((hu.mul_left (a * b / (c + 1))).mul_left x).add (hg.mul_left c)).unique
    ((hf.mul_left c).congr_fun fun n ↦ ?_)
  · linear_combination h3
  · have i1 := coeff_shift (a := a) (b := b) hc1 n
    have i2 := coeff_raise (a := a) (b := b) hc (n + 1)
    push_cast at i2
    linear_combination (-x ^ (n + 1)) * i1 + x ^ (n + 1) * i2

end GaussHypergeometric
