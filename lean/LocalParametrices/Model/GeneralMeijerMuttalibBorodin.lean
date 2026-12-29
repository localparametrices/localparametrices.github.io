module

public import LocalParametrices.Model.GeneralMeijerTheorem
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Chapter 16: the Muttalib-Borodin case `θ = 1 / r`

For the parameters `(α, 0, -1 / r, …, -(r - 1) / r)`, the numbers `exp (-2 π i b j)`, `j ≥ 1`, are
all the `r`-th roots of unity. So `c 1 = … = c (r - 1) = 0`, and the jumps on the two rays have
just one entry off the diagonal.
-/

@[expose] public section

open Set Complex Polynomial
open scoped Real

namespace RiemannHilbert

variable {r : ℕ}

/-- The parameters `(α, 0, -1 / r, …, -(r - 1) / r)`. -/
noncomputable def muttalibBorodin (r : ℕ) (α : ℝ) : Fin (r + 1) → ℝ :=
  Fin.cons α fun i ↦ -((i : ℕ) / r)

theorem isMeijerParam_muttalibBorodin {α : ℝ} (hα : -1 < α) :
    IsMeijerParam (muttalibBorodin r α) where
  lt j := by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact lt_add_one _
    · change -(((i : ℕ) : ℝ) / r) < α + 1
      have : 0 ≤ ((i : ℕ) : ℝ) / r := by positivity
      linarith
  anti i j hi hij := by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun h ↦ hi (Fin.le_zero_iff.1 (h ▸ hij)))
    change -(((j : ℕ) : ℝ) / r) ≤ -(((i : ℕ) : ℝ) / r)
    have h1 : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast Fin.succ_le_succ_iff.1 hij
    gcongr

theorem prod_tailSet_muttalibBorodin (hr : 0 < r) (α : ℝ) :
    ∏ j ∈ tailSet r r, ((X : ℂ[X]) - C (exp (-(2 * π * I * muttalibBorodin r α j)))) =
      X ^ r - 1 := by
  have h1 := isPrimitiveRoot_exp r hr.ne'
  have h2 : tailSet r r = Finset.univ.map (Fin.succEmb r) := by
    ext j
    rw [mem_tailSet, Finset.mem_map]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 (fun h0 : j = 0 ↦ by
        rw [h0, Fin.val_zero] at h; omega)
      exact ⟨i, Finset.mem_univ _, hi⟩
    · rintro ⟨i, -, rfl⟩
      rw [Fin.coe_succEmb, Fin.val_succ]; omega
  have h3 : ∀ i : Fin r, exp (-(2 * π * I * muttalibBorodin r α i.succ)) =
      exp (2 * π * I / r) ^ (i : ℕ) := by
    intro i
    rw [← exp_natCast_mul]
    congr 1
    change -(2 * π * I * ((-(((i : ℕ) : ℝ) / r) : ℝ) : ℂ)) = _
    push_cast; ring
  rw [h2, Finset.prod_map]
  simp only [Fin.coe_succEmb, h3]
  have h4 := h1.nthRoots_eq (one_pow r)
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ (X : ℂ[X]) - C (exp (2 * π * I / r) ^ i)) r,
    X_pow_sub_one_eq_prod hr h1, nthRootsFinset, ← Multiset.toFinset_eq h1.nthRoots_one_nodup,
    Finset.prod_mk]
  change _ = ((nthRoots r (1 : ℂ)).map fun ζ ↦ X - C ζ).prod
  rw [h4, Multiset.map_map]
  simp only [Function.comp_def, mul_one]
  rfl

theorem expEsymm_muttalibBorodin (hr : 0 < r) (α : ℝ) {k : ℕ} (hk : k ≤ r) :
    (-1) ^ k * expEsymm (muttalibBorodin r α) (tailSet r r) k =
      (X ^ r - 1 : ℂ[X]).coeff (r - k) := by
  have h1 : Multiset.card ((tailSet r r).val.map
      fun j ↦ exp (-(2 * π * I * muttalibBorodin r α j))) = r := by
    rw [Multiset.card_map]; exact card_tailSet (Nat.le_succ r)
  have h2 := Multiset.prod_X_sub_C_coeff ((tailSet r r).val.map
    fun j ↦ exp (-(2 * π * I * muttalibBorodin r α j))) (k := r - k) (by rw [h1]; omega)
  rw [h1, Nat.sub_sub_self hk, Multiset.map_map] at h2
  rw [← prod_tailSet_muttalibBorodin hr α]
  exact h2.symm

/-- The intermediate coefficients vanish. -/
theorem meijerRho_muttalibBorodin (α : ℝ) {k : ℕ} (h0 : 0 < k) (hk : k < r) :
    meijerRho (muttalibBorodin r α) k r = 0 := by
  have h1 := expEsymm_muttalibBorodin (h0.trans hk) α hk.le
  rw [coeff_sub, coeff_X_pow, coeff_one, ite_eq_right (by omega), ite_eq_right (by omega),
    sub_zero] at h1
  rw [meijerRho, mul_right_comm ((-1) ^ k), h1, zero_mul, zero_mul]

theorem meijerShift_muttalibBorodin (hr : 0 < r) (α : ℝ) :
    meijerShift (muttalibBorodin r α) = (α - r + 1 / 2) / (r + 1) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 : ∑ j, muttalibBorodin r α j = α - (r - 1) / 2 := by
    rw [Fin.sum_univ_succ]
    change α + ∑ i : Fin r, -(((i : ℕ) : ℝ) / r) = _
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ -((i : ℝ) / r)) r]
    have h2 : ∀ n : ℕ, ∑ i ∈ Finset.range n, -((i : ℝ) / r) = -(n * (n - 1) / 2 / r) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
    rw [h2]; field_simp; ring
  rw [meijerShift, meijerGamma, h1]
  simp only [Fintype.card_fin]
  push_cast
  congr 1
  ring

/-- The number `c 0 / c r = exp (i π (3 - 2 r α) / (r + 1))`. -/
theorem meijerRho_ratio_muttalibBorodin (hr : 0 < r) (α : ℝ) :
    meijerRho (muttalibBorodin r α) 0 r = exp (I * π * (3 - 2 * r * α) / (r + 1)) *
      meijerRho (muttalibBorodin r α) r r := by
  have hq : (r + 1 : ℂ) ≠ 0 := natCast_add_one_ne_zero' r
  have h0 := expEsymm_muttalibBorodin hr α (Nat.zero_le r)
  have h1 := expEsymm_muttalibBorodin hr α le_rfl
  rw [coeff_sub, coeff_X_pow, coeff_one, Nat.sub_zero, ite_eq_left rfl, ite_eq_right hr.ne',
    sub_zero] at h0
  rw [coeff_sub, coeff_X_pow, coeff_one, Nat.sub_self, ite_eq_right hr.ne, ite_eq_left rfl,
    zero_sub] at h1
  have h2 : exp (I * π * (2 * (0 : ℕ) - r) * meijerShift (muttalibBorodin r α)) =
      -(exp (I * π * (3 - 2 * r * α) / (r + 1)) *
        exp (I * π * (2 * r - r) * meijerShift (muttalibBorodin r α))) := by
    have h3 : exp (r * (2 * π * I) + -(2 * (2 * π * I)) + π * I) = -1 := by
      rw [exp_add, exp_add, exp_neg, exp_natCast_mul, exp_two_pi_mul_I, one_pow, exp_pi_mul_I]
      have := (exp_natCast_mul 2 (2 * π * I))
      rw [exp_two_pi_mul_I, one_pow] at this
      push_cast at this
      rw [this]; norm_num
    rw [← neg_one_mul, ← h3, ← exp_add, ← exp_add, meijerShift_muttalibBorodin hr]
    congr 1
    push_cast
    field_simp
    ring
  rw [meijerRho, meijerRho, h2]
  generalize exp (I * π * ∑ j ∈ tailSet r r, (muttalibBorodin r α j : ℂ)) = E
  linear_combination (-(E * (exp (I * π * (3 - 2 * r * α) / (r + 1)) *
    exp (I * π * (2 * r - r) * meijerShift (muttalibBorodin r α))))) * (h0 + h1)

/-- **The jump on the ray of angle `φ`** in the Muttalib-Borodin case. -/
theorem meijerJ1_muttalibBorodin (hr : 0 < r) (α : ℝ) : meijerJ1 (muttalibBorodin r α) =
    1 + Matrix.single 0 (Fin.last r) (exp (I * π * (3 - 2 * r * α) / (r + 1))) := by
  have hne := meijerRho_self_ne_zero (muttalibBorodin r α) le_rfl
  have hl : (0 : Fin (r + 1)) ≠ Fin.last r := fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero, Fin.val_last] at this; omega
  ext i j
  rw [meijerJ1, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hj : j = Fin.last r
  · subst hj
    rw [ite_eq_left rfl]
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_right hl, ite_eq_left ⟨rfl, rfl⟩, zero_add, Fin.val_zero,
        meijerRho_ratio_muttalibBorodin hr, mul_div_assoc, div_self hne, mul_one]
    · rw [ite_eq_right (fun h : 0 = i ∧ _ ↦ hi h.1.symm), add_zero]
      by_cases hi' : i = Fin.last r
      · rw [hi', ite_eq_left rfl, Fin.val_last, div_self hne]
      · rw [ite_eq_right hi', meijerRho_muttalibBorodin α (Fin.pos_iff_ne_zero.2 hi)
          (Fin.val_lt_last hi'), zero_div]
  · rw [ite_eq_right hj, ite_eq_right (fun h : _ ∧ Fin.last r = j ↦ hj h.2.symm), add_zero]

/-- **The jump on the ray of angle `-φ`** in the Muttalib-Borodin case. -/
theorem meijerJ3_muttalibBorodin (hr : 0 < r) (α : ℝ) : meijerJ3 (muttalibBorodin r α) =
    1 - Matrix.single (Fin.last r) 0 (exp (-(I * π * (3 - 2 * r * α) / (r + 1)))) := by
  have hne := meijerRho_self_ne_zero (muttalibBorodin r α) le_rfl
  have hl : (0 : Fin (r + 1)) ≠ Fin.last r := fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero, Fin.val_last] at this; omega
  ext i j
  rw [meijerJ3, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hj : j = 0
  · subst hj
    rw [ite_eq_left rfl]
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun h : _ ∧ _ ↦ hl h.1.symm), sub_zero]
    · rw [ite_eq_right hi, ite_eq_right hi, zero_sub]
      congr 1
      by_cases hi' : i = Fin.last r
      · subst hi'
        rw [ite_eq_left ⟨rfl, rfl⟩, meijerRho_ratio_muttalibBorodin hr, Fin.val_last, exp_neg]
        field_simp
      · rw [ite_eq_right (fun h : _ ∧ _ ↦ hi' h.1.symm),
          meijerRho_muttalibBorodin α (Fin.pos_iff_ne_zero.2 hi) (Fin.val_lt_last hi'), zero_div]
  · rw [ite_eq_right hj, ite_eq_right (fun h : _ ∧ 0 = j ↦ hj h.2.symm), sub_zero]

end RiemannHilbert
