module

public import LocalParametrices.SpecialFunctions.CyclicInfinity
public import LocalParametrices.SpecialFunctions.MeijerLaplace
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The Meijer function `G^{q,0}_{0,q}` at infinity

* `eulerProd_eq_sum`: the operator `∏ (ϑ - b)` in terms of iterated derivatives.
* `exists_norm_meijerMode_sub_le`: the full asymptotic expansion of `G^{q,0}_{0,q}` and of its
  derivatives, in the variable `t = z ^ (1 / q)`, uniformly for `|arg t| < π`. This is the largest
  sector: it covers `q` sheets of the logarithm.
-/

@[expose] public section

open Complex Filter Topology Polynomial
open scoped Real

namespace RiemannHilbert

/-! ### The operator in terms of iterated derivatives -/

/-- The polynomial `∏ (X - b)`. -/
noncomputable def eulerPoly (L : List ℝ) : ℂ[X] := (L.map fun b : ℝ ↦ X - C (b : ℂ)).prod

theorem natDegree_eulerPoly_le (L : List ℝ) : (eulerPoly L).natDegree ≤ L.length := by
  induction L with
  | nil => simp [eulerPoly]
  | cons b L ih =>
    have h1 : eulerPoly (b :: L) = (X - C (b : ℂ)) * eulerPoly L := by simp [eulerPoly]
    rw [h1, List.length_cons, add_comm]
    exact (natDegree_mul_le).trans (add_le_add (natDegree_X_sub_C_le _) ih)

theorem eulerProd_eq_sum (L : List ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ℓ : ℂ) :
    eulerProd L f ℓ =
      ∑ m ∈ Finset.range (L.length + 1), (eulerPoly L).coeff m * iteratedDeriv m f ℓ := by
  induction L generalizing f with
  | nil => simp [eulerPoly]
  | cons b L ih =>
    have h1 : eulerPoly (b :: L) = X * eulerPoly L - C (b : ℂ) * eulerPoly L := by
      simp [eulerPoly, sub_mul]
    have h2 : ∀ m, iteratedDeriv m (eulerOp b f) ℓ =
        iteratedDeriv (m + 1) f ℓ - b * iteratedDeriv m f ℓ := fun m ↦ by
      have h3 : ContDiff ℂ m (deriv f) := hf.deriv.contDiff
      have h4 : ContDiff ℂ m f := hf.contDiff
      have h5 : eulerOp b f = fun ℓ ↦ deriv f ℓ - (b : ℂ) * f ℓ := rfl
      rw [h5, iteratedDeriv_succ', iteratedDeriv_fun_sub h3.contDiffAt
        (contDiff_const.mul h4).contDiffAt, iteratedDeriv_const_mul_field]
    have h3 : (eulerPoly L).coeff (L.length + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (natDegree_eulerPoly_le L))
    rw [eulerProd_cons, ih (differentiable_eulerOp b hf), h1, List.length_cons]
    simp only [coeff_sub, coeff_C_mul, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ' (fun m ↦ (X * eulerPoly L : ℂ[X]).coeff m * iteratedDeriv m f ℓ)
        (L.length + 1),
      Finset.sum_range_succ (fun m ↦ (b : ℂ) * (eulerPoly L).coeff m * iteratedDeriv m f ℓ)
        (L.length + 1), h3]
    simp only [coeff_X_mul, coeff_X_mul_zero, h2, mul_sub, Finset.sum_sub_distrib, zero_mul,
      add_zero, mul_zero]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficients of the polynomial `∏ j, (X - b j)`. -/
noncomputable def meijerCoeff (b : ι → ℝ) (m : ℕ) : ℂ :=
  (∏ j, (X - C (b j : ℂ)) : ℂ[X]).coeff m

omit [DecidableEq ι] in
theorem eulerPoly_paramList (b : ι → ℝ) :
    eulerPoly (paramList b Finset.univ) = ∏ j, (X - C (b j : ℂ)) := by
  rw [eulerPoly, paramList, List.map_map, Finset.prod_map_toList]
  rfl

omit [DecidableEq ι] in
theorem meijerCoeff_card (b : ι → ℝ) : meijerCoeff b (Fintype.card ι) = 1 := by
  have h1 := monic_prod_X_sub_C (fun j ↦ (b j : ℂ)) (Finset.univ : Finset ι)
  have h2 := natDegree_finsetProd_X_sub_C_eq_card (Finset.univ : Finset ι) (fun j ↦ (b j : ℂ))
  rw [Monic, leadingCoeff, h2] at h1
  exact h1

omit [DecidableEq ι] in
theorem meijerCoeff_pred {r : ℕ} (hr : Fintype.card ι = r + 1) (b : ι → ℝ) :
    meijerCoeff b r = -∑ j, (b j : ℂ) := by
  have h1 := prod_X_sub_C_coeff_card_pred (Finset.univ : Finset ι) (fun j ↦ (b j : ℂ))
    (by rw [Finset.card_univ, hr]; exact r.succ_pos)
  rw [Finset.card_univ, hr, Nat.add_sub_cancel] at h1
  exact h1

omit [DecidableEq ι] in
theorem meijerGamma_eq {r : ℕ} (hr : Fintype.card ι = r + 1) (b : ι → ℝ) :
    (meijerGamma b : ℂ) = -meijerCoeff b r - r / 2 := by
  rw [meijerCoeff_pred hr, meijerGamma, hr]; push_cast; ring

/-- The equation, solved for the highest derivative. -/
theorem iteratedDeriv_meijerG_card [Nonempty ι] {r : ℕ} (hr : Fintype.card ι = r + 1)
    (b : ι → ℝ) (J : Finset ι) (ℓ : ℂ) :
    iteratedDeriv (r + 1) (meijerG b J) ℓ = (-1) ^ J.card * exp ℓ * meijerG b J ℓ -
      ∑ m ∈ Finset.range (r + 1), meijerCoeff b m * iteratedDeriv m (meijerG b J) ℓ := by
  have h1 := eulerProd_meijerG b J ℓ
  have h2 : (paramList b Finset.univ).length = r + 1 := by simp [paramList, hr]
  have h3 := meijerCoeff_card b
  rw [hr] at h3
  rw [eulerProd_eq_sum _ (differentiable_meijerG b J), h2, eulerPoly_paramList,
    Finset.sum_range_succ] at h1
  rw [← h1]
  change _ = _ + meijerCoeff b (r + 1) * _ - ∑ m ∈ Finset.range (r + 1), meijerCoeff b m * _
  rw [h3]; simp only [meijerCoeff]; ring

/-! ### The cyclic system -/

/-- The normalized derivatives of `G^{q,0}_{0,q}`, as functions of `t = z ^ (1 / q)`. -/
noncomputable def meijerMode (b : ι → ℝ) (j : ℕ) (t : ℂ) : ℂ :=
  exp (Fintype.card ι * t - meijerGamma b * log t) *
    iteratedDeriv j (meijerG b Finset.univ) (Fintype.card ι * log t) * (-t)⁻¹ ^ j

theorem hasDerivAt_iteratedDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) (m : ℕ) (ℓ : ℂ) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f ℓ) ℓ := by
  rw [iteratedDeriv_succ]
  have h1 : ContDiff ℂ (m + 1) f := hf.contDiff
  exact ((h1.differentiable_iteratedDeriv m (by exact_mod_cast m.lt_succ_self)) ℓ).hasDerivAt

theorem isCyclicSolution_meijerMode [Nonempty ι] {r : ℕ} (hr : Fintype.card ι = r + 1)
    (b : ι → ℝ) :
    IsCyclicSolution r (meijerGamma b) (meijerCoeff b) slitPlane (meijerMode b) where
  hasDerivAt t ht j _ := by
    have ht0 : t ≠ 0 := slitPlane_ne_zero ht
    have hq : ((Fintype.card ι : ℕ) : ℂ) = r + 1 := by rw [hr]; push_cast; rfl
    have hlog := hasDerivAt_log ht
    have h1 := (((hasDerivAt_id t).const_mul ((Fintype.card ι : ℕ) : ℂ)).sub
      (hlog.const_mul (meijerGamma b : ℂ))).cexp
    have h2 := (hasDerivAt_iteratedDeriv (differentiable_meijerG b Finset.univ) j
      (Fintype.card ι * log t)).comp t (hlog.const_mul ((Fintype.card ι : ℕ) : ℂ))
    have h3 : HasDerivAt (fun t : ℂ ↦ (-t)⁻¹ ^ j) (-(j / t) * (-t)⁻¹ ^ j) t := by
      have h4 : HasDerivAt (fun t : ℂ ↦ (-t)⁻¹ ^ j) _ t :=
        (((hasDerivAt_id' t).fun_neg).fun_inv (neg_ne_zero.2 ht0)).fun_pow j
      refine h4.congr_deriv ?_
      cases j with
      | zero => simp
      | succ j => simp only [Nat.add_sub_cancel, pow_succ]; field_simp
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    simp only [meijerMode, Function.comp_apply, id, hq, pow_succ, Pi.sub_apply, Pi.mul_apply]
    field_simp
    ring
  closing t ht := by
    have ht0 : t ≠ 0 := slitPlane_ne_zero ht
    have hq : exp (Fintype.card ι * log t) = t ^ (r + 1) := by
      rw [exp_natCast_mul, exp_log ht0, hr]
    simp only [meijerMode]
    rw [iteratedDeriv_meijerG_card hr, Finset.card_univ, hr]
    rw [hr] at hq
    rw [hq, iteratedDeriv_zero]
    have h1 : (-1 : ℂ) ^ (r + 1) * t ^ (r + 1) * (-t)⁻¹ ^ (r + 1) = 1 := by
      rw [← mul_pow, ← mul_pow]
      have : (-1 : ℂ) * t * (-t)⁻¹ = 1 := by field_simp
      rw [this, one_pow]
    rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun m hm ↦ ?_)
    · linear_combination (exp (((r + 1 : ℕ) : ℂ) * t - meijerGamma b * log t) *
        meijerG b Finset.univ (((r + 1 : ℕ) : ℂ) * log t)) * h1
    · have h2 : (-t)⁻¹ ^ (r + 1) = (-t)⁻¹ ^ (r + 1 - m) * (-t)⁻¹ ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.1 hm).le]
      rw [h2]; ring

theorem tendsto_meijerMode [Nonempty ι] (b : ι → ℝ) (j : ℕ) :
    Tendsto (fun x : ℝ ↦ meijerMode b j x) atTop (𝓝 (meijerConst (Fintype.card ι))) := by
  refine (tendsto_meijerG_univ b j).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [meijerMode, ofReal_mul, ofReal_log hx.le, inv_pow, div_eq_mul_inv]
  simp

/-- **The asymptotic expansion of `G^{q,0}_{0,q}`** and of its derivatives, uniformly for
`|arg t| < π`, where `t = z ^ (1 / q)`. -/
theorem exists_norm_meijerMode_sub_le {r : ℕ} (hr : Fintype.card ι = r + 1) (hr0 : 0 < r)
    (b : ι → ℝ) {N : ℕ} (hN : 0 < N) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ t ∈ slitPlane, R ≤ ‖t‖ → ∀ j ≤ r,
      ‖meijerMode b j t - meijerConst (r + 1) *
        cyclicSum r (meijerGamma b) (meijerCoeff b) N j t‖ ≤ C / ‖t‖ ^ N := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h1 := tendsto_meijerMode b
  rw [hr] at h1
  exact (isCyclicSolution_meijerMode hr b).exists_norm_sub_le_slitPlane hr0
    (meijerGamma_eq hr b) (fun j _ ↦ h1 j) hN

end RiemannHilbert
