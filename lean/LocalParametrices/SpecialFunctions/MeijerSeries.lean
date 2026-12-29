module

public import LocalParametrices.SpecialFunctions.MeijerOrigin
public import LocalParametrices.SpecialFunctions.MeijerLaplace
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The series of the Meijer function `G^{1,0}_{0,q}`

* `expSeries b c`: the series `∑ k, c k * exp ((b + k) ℓ)`, that is `z ^ b * ∑ k, c k * z ^ k`.
* `meijerG_singleton_eq_series`: if `b j < b i + 1` for all `j`, then
  `G^{1,0}_{0,q} = z ^ b i * ∑ k, (-z) ^ k / ∏ j, Γ (1 + b i - b j + k)`.
* `meijerG_singleton_sub`: the factor `exp (-2 π i b i)` of one turn around the origin.
* `meijerG_unique`: `G^{1,0}_{0,1} = z ^ b * exp (-z)`.
-/

@[expose] public section

open Complex Filter Topology Set Metric
open scoped Real

namespace RiemannHilbert

/-! ### Series of exponentials -/

/-- Coefficients of an entire function. -/
def IsEntireCoeff (c : ℕ → ℂ) : Prop := ∀ R : ℝ, 0 ≤ R → Summable fun k ↦ ‖c k‖ * R ^ k

/-- The function `z ^ b * ∑ k, c k * z ^ k` of `ℓ = log z`. -/
noncomputable def expSeries (b : ℝ) (c : ℕ → ℂ) (ℓ : ℂ) : ℂ := ∑' k, c k * exp ((b + k) * ℓ)

namespace IsEntireCoeff

variable {c : ℕ → ℂ}

theorem mul_linear (h : IsEntireCoeff c) (a : ℂ) : IsEntireCoeff fun k ↦ (a + k) * c k := by
  intro R hR
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    ((h (2 * R) (by positivity)).mul_left (‖a‖ + 1))
  have h1 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h3 : ‖a + k‖ ≤ (‖a‖ + 1) * 2 ^ k := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_natCast, add_mul, one_mul]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) h2) h1
  rw [norm_mul, mul_pow]
  calc ‖a + k‖ * ‖c k‖ * R ^ k ≤ (‖a‖ + 1) * 2 ^ k * ‖c k‖ * R ^ k := by gcongr
    _ = _ := by ring

theorem shift (h : IsEntireCoeff c) : IsEntireCoeff fun k ↦ c (k + 1) := by
  intro R hR
  have h1 := (summable_nat_add_iff 1).2 (h (R + 1) (by positivity))
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) h1
  gcongr
  calc R ^ k ≤ (R + 1) ^ k := by gcongr; linarith
    _ ≤ (R + 1) ^ (k + 1) := pow_le_pow_right₀ (by linarith) k.le_succ

theorem norm_term_le (c : ℕ → ℂ) (b : ℝ) (ℓ : ℂ) {A : ℝ} (hA : ℓ.re ≤ A) (k : ℕ) :
    ‖c k * exp ((b + k) * ℓ)‖ ≤ Real.exp (b * ℓ.re) * (‖c k‖ * Real.exp A ^ k) := by
  have h1 : ((b + k : ℂ) * ℓ).re = b * ℓ.re + k * ℓ.re := by simp; ring
  rw [norm_mul, norm_exp, h1, Real.exp_add, ← Real.exp_natCast_mul]
  calc _ ≤ ‖c k‖ * (Real.exp (b * ℓ.re) * Real.exp (k * A)) := by gcongr
    _ = _ := by ring

theorem summable (h : IsEntireCoeff c) (b : ℝ) (ℓ : ℂ) :
    Summable fun k ↦ c k * exp ((b + k) * ℓ) :=
  .of_norm_bounded ((h _ (Real.exp_pos ℓ.re).le).mul_left _) (norm_term_le c b ℓ le_rfl)

theorem isOriginO (h : IsEntireCoeff c) (b : ℝ) : IsOriginO b 0 (expSeries b c) := by
  intro A
  refine ⟨∑' k, ‖c k‖ * Real.exp A ^ k, tsum_nonneg fun k ↦ by positivity, fun ℓ hℓ _ ↦ ?_⟩
  have h1 := (h _ (Real.exp_pos A).le).mul_left (Real.exp (b * ℓ.re))
  refine (tsum_of_norm_bounded h1.hasSum (norm_term_le c b ℓ hℓ)).trans (le_of_eq ?_)
  rw [tsum_mul_left]; ring

theorem hasDerivAt (h : IsEntireCoeff c) (b : ℝ) (ℓ : ℂ) :
    HasDerivAt (expSeries b c) (expSeries b (fun k ↦ (b + k) * c k) ℓ) ℓ := by
  set R := ‖ℓ‖ + 1
  have hR : 0 ≤ R := by positivity
  have h1 := h.mul_linear b
  have h2 := ((h1 _ (Real.exp_pos R).le)).mul_left (Real.exp (|b| * R))
  refine hasDerivAt_tsum_of_isPreconnected (t := ball 0 R) (y₀ := ℓ)
    (g := fun k ℓ ↦ c k * exp ((b + k) * ℓ))
    (g' := fun k ℓ ↦ (b + k) * c k * exp ((b + k) * ℓ)) h2 isOpen_ball
    (convex_ball _ _).isPreconnected (fun k y _ ↦ ?_) (fun k y hy ↦ ?_) ?_ (h.summable b ℓ) ?_
  · refine (((hasDerivAt_id y).const_mul ((b : ℂ) + k)).cexp.const_mul (c k)).congr_deriv ?_
    simp only [id]; ring
  · have hy' : |y.re| ≤ R := (abs_re_le_norm y).trans (by simpa using (mem_ball_zero_iff.1 hy).le)
    refine (norm_term_le (fun k ↦ (b + k) * c k) b y ((le_abs_self _).trans hy') k).trans ?_
    have h3 : b * y.re ≤ |b| * R := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; gcongr
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h3) (by positivity)
  all_goals simp [R]

theorem differentiable (h : IsEntireCoeff c) (b : ℝ) : Differentiable ℂ (expSeries b c) :=
  fun ℓ ↦ (h.hasDerivAt b ℓ).differentiableAt

theorem expSeries_eq (h : IsEntireCoeff c) (b : ℝ) (ℓ : ℂ) :
    expSeries b c ℓ = c 0 * exp (b * ℓ) + expSeries (b + 1) (fun k ↦ c (k + 1)) ℓ := by
  rw [expSeries, (h.summable b ℓ).tsum_eq_zero_add, expSeries]
  congr 1
  · simp
  · refine tsum_congr fun k ↦ ?_
    push_cast; congr 3; ring

theorem eulerProd_expSeries (h : IsEntireCoeff c) (b : ℝ) (L : List ℝ) :
    IsEntireCoeff (fun k ↦ (L.map fun a : ℝ ↦ (b + k - a : ℂ)).prod * c k) ∧
    eulerProd L (expSeries b c) =
      expSeries b fun k ↦ (L.map fun a : ℝ ↦ (b + k - a : ℂ)).prod * c k := by
  induction L generalizing c with
  | nil => simpa using h
  | cons a L ih =>
    have h1 : IsEntireCoeff fun k ↦ (b + k - a) * c k := by
      have := h.mul_linear (b - a : ℂ)
      refine fun R hR ↦ (this R hR).congr fun k ↦ ?_
      congr 3; ring
    have h2 : eulerOp a (expSeries b c) = expSeries b fun k ↦ (b + k - a) * c k := by
      funext ℓ
      rw [eulerOp, (h.hasDerivAt b ℓ).deriv, expSeries, expSeries, expSeries, ← tsum_mul_left,
        ← ((h.mul_linear b).summable b ℓ).tsum_sub ((h.summable b ℓ).mul_left _)]
      exact tsum_congr fun k ↦ by ring
    obtain ⟨h3, h4⟩ := ih h1
    have h5 : (fun k : ℕ ↦ ((a :: L).map fun a : ℝ ↦ (b + k - a : ℂ)).prod * c k) =
        fun k : ℕ ↦ (L.map fun a : ℝ ↦ (b + k - a : ℂ)).prod * ((b + k - a) * c k) := by
      funext k; simp only [List.map_cons, List.prod_cons]; ring
    rw [h5, eulerProd_cons, h2]
    exact ⟨h3, h4⟩

end IsEntireCoeff

/-! ### The series of the Meijer function -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficients `(-1) ^ k / ∏ j, Γ (1 + b i - b j + k)`. For `j = i` the factor is
`1 / k!`. -/
noncomputable def meijerSeriesCoeff (b : ι → ℝ) (i : ι) (k : ℕ) : ℂ :=
  (-1) ^ k * ∏ j, (Gamma (1 + b i - b j + k))⁻¹

omit [DecidableEq ι] in
theorem meijerSeriesCoeff_succ (b : ι → ℝ) (i : ι) (k : ℕ) :
    (∏ j, (b i + (k + 1 : ℕ) - b j : ℂ)) * meijerSeriesCoeff b i (k + 1) =
      -meijerSeriesCoeff b i k := by
  have h1 : (∏ j, (b i + (k + 1 : ℕ) - b j : ℂ)) *
      ∏ j, (Gamma (1 + b i - b j + (k + 1 : ℕ)))⁻¹ = ∏ j, (Gamma (1 + b i - b j + k))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h2 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 + b i - b j + k : ℂ)
    rw [h2]
    push_cast
    congr 1
    · ring
    · congr 2; ring
  rw [meijerSeriesCoeff, meijerSeriesCoeff, ← h1]; ring

omit [DecidableEq ι] in
theorem isEntireCoeff_meijerSeriesCoeff (b : ι → ℝ) (i : ι) :
    IsEntireCoeff (meijerSeriesCoeff b i) := by
  classical
  intro R hR
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * R)
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have h0 : ∀ᶠ k : ℕ in atTop, ∀ j, (1 : ℝ) ≤ b i + (k + 1 : ℕ) - b j := by
    refine eventually_all.2 fun j ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (b j - b i)
    filter_upwards [eventually_ge_atTop M] with k hk
    have : (M : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  filter_upwards [h0, eventually_ge_atTop K] with k h1 h2
  have h3 : ((k : ℝ) + 1) ≤ ∏ j, (b i + (k + 1 : ℕ) - b j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h4 : 1 ≤ ∏ j ∈ Finset.univ.erase i, (b i + (k + 1 : ℕ) - b j) :=
      Finset.one_le_prod₀ fun j _ ↦ h1 j
    have h5 : b i + (k + 1 : ℕ) - b i = (k : ℝ) + 1 := by push_cast; ring
    rw [h5]
    exact le_mul_of_one_le_right (by positivity) h4
  have h4 := congrArg norm (meijerSeriesCoeff_succ b i k)
  have h5 : ‖(∏ j, (b i + (k + 1 : ℕ) - b j : ℂ))‖ = ∏ j, (b i + (k + 1 : ℕ) - b j) := by
    have : (∏ j, (b i + (k + 1 : ℕ) - b j : ℂ)) =
        ((∏ j, (b i + (k + 1 : ℕ) - b j) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, norm_real, Real.norm_of_nonneg]
    exact Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (h1 j)
  rw [norm_mul, h5, norm_neg] at h4
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← h4, pow_succ]
  have h6 : R ≤ 1 / 2 * ∏ j, (b i + (k + 1 : ℕ) - b j) := by
    have : (K : ℝ) ≤ k := by exact_mod_cast h2
    linarith
  calc ‖meijerSeriesCoeff b i (k + 1)‖ * (R ^ k * R) =
        R * (‖meijerSeriesCoeff b i (k + 1)‖ * R ^ k) := by ring
    _ ≤ (1 / 2 * ∏ j, (b i + (k + 1 : ℕ) - b j)) *
        (‖meijerSeriesCoeff b i (k + 1)‖ * R ^ k) := by gcongr
    _ = _ := by ring

omit [DecidableEq ι] in
/-- The series solves the equation of the Meijer function. -/
theorem eulerProd_meijerSeries (b : ι → ℝ) (i : ι) (ℓ : ℂ) :
    eulerProd (paramList b Finset.univ) (expSeries (b i) (meijerSeriesCoeff b i)) ℓ =
      -1 * exp ℓ * expSeries (b i) (meijerSeriesCoeff b i) ℓ := by
  have h := isEntireCoeff_meijerSeriesCoeff b i
  obtain ⟨h1, h2⟩ := h.eulerProd_expSeries (b i) (paramList b Finset.univ)
  have h3 : (fun k : ℕ ↦ ((paramList b Finset.univ).map fun a : ℝ ↦ (b i + k - a : ℂ)).prod *
      meijerSeriesCoeff b i k) = fun k : ℕ ↦ (∏ j, (b i + k - b j : ℂ)) *
        meijerSeriesCoeff b i k := by
    funext k
    rw [paramList, List.map_map, Finset.prod_map_toList]; rfl
  rw [h3] at h1 h2
  rw [h2, h1.expSeries_eq]
  have h4 : (∏ j, (b i + (0 : ℕ) - b j : ℂ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [h4, zero_mul, zero_mul, zero_add, expSeries, expSeries, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [meijerSeriesCoeff_succ]
  have : exp ((↑(b i + 1) + k) * ℓ) = exp ℓ * exp ((b i + k) * ℓ) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [this]; ring

/-- **The case `q = 1`**: `G^{1,0}_{0,1} = z ^ b * exp (-z)`. -/
theorem meijerG_unique (b : ℝ) (ℓ : ℂ) :
    meijerG (fun _ : Unit ↦ b) Finset.univ ℓ = exp (b * ℓ - exp ℓ) := by
  set G := meijerG (fun _ : Unit ↦ b) Finset.univ
  have hG : Differentiable ℂ G := differentiable_meijerG _ _
  have h1 : ∀ ℓ, HasDerivAt G (b * G ℓ - exp ℓ * G ℓ) ℓ := fun ℓ ↦ by
    have h2 := eulerProd_meijerG (fun _ : Unit ↦ b) Finset.univ ℓ
    have h3 : paramList (fun _ : Unit ↦ b) Finset.univ = [b] := by simp [paramList]
    rw [h3] at h2
    simp only [eulerProd_cons, eulerProd_nil, eulerOp, Finset.card_univ, Fintype.card_unit,
      pow_one] at h2
    refine (hG ℓ).hasDerivAt.congr_deriv ?_
    linear_combination h2
  have h2 : ∀ ℓ, HasDerivAt (fun ℓ ↦ G ℓ * exp (exp ℓ - b * ℓ)) 0 ℓ := fun ℓ ↦ by
    refine ((h1 ℓ).mul (((hasDerivAt_exp ℓ).sub
      ((hasDerivAt_id ℓ).const_mul (b : ℂ))).cexp)).congr_deriv ?_
    simp only [id, Pi.sub_apply]; ring
  have h3 : ∀ ℓ, G ℓ * exp (exp ℓ - b * ℓ) = G 0 * exp (exp 0 - b * 0) := fun ℓ ↦
    is_const_of_deriv_eq_zero (fun ℓ ↦ (h2 ℓ).differentiableAt) (fun ℓ ↦ (h2 ℓ).deriv) ℓ 0
  have h4 := tendsto_meijerG_univ (fun _ : Unit ↦ b) 0
  have h5 : Tendsto (fun _ : ℝ ↦ G 0 * exp (exp 0 - b * 0)) atTop (𝓝 1) := by
    have h6 : meijerConst (Fintype.card Unit) = 1 := by simp [meijerConst]
    rw [h6] at h4
    refine (h4.congr' ?_).trans (by simp)
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h7 : meijerGamma (fun _ : Unit ↦ b) = b := by simp [meijerGamma]
    have h8 : exp (Real.log t : ℂ) = t := by rw [← ofReal_exp, Real.exp_log ht]
    rw [← h3 (Real.log t), h7]
    simp only [Fintype.card_unit, Nat.cast_one, one_mul, iteratedDeriv_zero, pow_zero, div_one, h8]
    ring
  have h6 : G ℓ * exp (exp ℓ - b * ℓ) = 1 := by
    rw [h3 ℓ]; exact tendsto_nhds_unique tendsto_const_nhds h5
  have h7 : exp (exp ℓ - b * ℓ) * exp (b * ℓ - exp ℓ) = 1 := by
    rw [← exp_add, sub_add_sub_cancel, sub_self, exp_zero]
  calc G ℓ = G ℓ * (exp (exp ℓ - b * ℓ) * exp (b * ℓ - exp ℓ)) := by rw [h7, mul_one]
    _ = _ := by rw [← mul_assoc, h6, one_mul]

theorem differentiable_inv_Gamma_prod {ι : Type*} (b : ι → ℝ) (S : Finset ι) :
    Differentiable ℂ fun s : ℂ ↦ ∏ j ∈ S, (Gamma (1 - b j - s))⁻¹ :=
  Differentiable.fun_finsetProd fun j _ ↦
    Complex.differentiable_one_div_Gamma.comp (f := fun s : ℂ ↦ 1 - b j - s) (by fun_prop)

/-- The leading term at the origin, by the residue at the first pole. -/
theorem isOriginO_meijerG_singleton_sub (b : ι → ℝ) (i : ι) {κ : ℝ}
    (hκ : κ < b i + 1) : IsOriginO κ 0 fun ℓ ↦ meijerG b {i} ℓ -
      (∏ j ∈ Finset.univ.erase i, (Gamma (1 + b i - b j))⁻¹) * exp (b i * ℓ - exp ℓ) := by
  have : Nonempty ι := ⟨i⟩
  set h : ℂ → ℂ := fun s ↦ ∏ j ∈ Finset.univ.erase i, (Gamma (1 - b j - s))⁻¹
  have hh : Differentiable ℂ h := differentiable_inv_Gamma_prod b _
  set m := h (-b i)
  have hm : m = ∏ j ∈ Finset.univ.erase i, (Gamma (1 + b i - b j))⁻¹ :=
    Finset.prod_congr rfl fun j _ ↦ by congr 2; ring
  have hker : ∀ s, meijerKernel b {i} s = Gamma (b i + s) * h s := fun s ↦ by
    rw [meijerKernel, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Finset.mem_singleton, ite_true]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
  have hK : IsLoopKernel (-b i) (meijerKernel b {i}) :=
    isLoopKernel_meijerKernel fun j hj ↦ by rw [Finset.mem_singleton.1 hj]
  -- the rest has no pole at `-b i`
  set f : ℂ → ℂ := fun s ↦ Gamma (b i + s + 1) * dslope h (-b i) s
  have hf0 : ∀ s : ℂ, s ≠ -b i → f s = meijerKernel b {i} s + -m * Gamma (b i + s) := by
    intro s hs
    have h1 : (b i : ℂ) + s ≠ 0 := fun h ↦ hs (by linear_combination h)
    have h2 : s - -(b i : ℂ) ≠ 0 := by rwa [sub_neg_eq_add, add_comm]
    simp only [f]
    rw [hker, dslope_of_ne _ hs, slope_def_field, Gamma_add_one _ h1]
    have h3 : s - -(b i : ℂ) = b i + s := by ring
    rw [h3]
    field_simp
    simp only [m]; ring
  have hf : IsLoopKernel (-b i - 1) f := by
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · have h1 : DifferentiableAt ℂ (dslope h (-b i)) s :=
        ((differentiableOn_dslope univ_mem).2 hh.differentiableOn).differentiableAt univ_mem
      have h2 : ∀ n : ℕ, (b i : ℂ) + s + 1 ≠ -n := fun n hn ↦ by
        have h3 := congrArg re hn
        have h4 := congrArg im hn
        simp only [add_re, ofReal_re, one_re, neg_re, natCast_re] at h3
        simp only [add_im, ofReal_im, one_im, neg_im, natCast_im, zero_add, add_zero,
          neg_zero] at h4
        rcases hs with hs | hs
        · exact hs h4
        · have : (0 : ℝ) ≤ n := n.cast_nonneg
          linarith
      have h3 := (differentiableAt_Gamma _ h2).comp s
        (f := fun s : ℂ ↦ b i + s + 1) (by fun_prop)
      exact (h3.mul h1).differentiableWithinAt
    · obtain ⟨a, ha, h1⟩ := (hK.add ((isLoopKernel_Gamma (b i)).const_mul (-m))).bound
      refine ⟨a, ha, fun c B η hη ↦ ?_⟩
      obtain ⟨C, hC, h2⟩ := h1 c B η hη
      refine ⟨C, hC, fun s hs hsc ↦ ?_⟩
      rw [hf0 s fun h ↦ ?_]
      · exact h2 s hs hsc
      · rw [h] at hs; simp at hs; linarith
  have hGa : ∀ ℓ, (2 * π * I)⁻¹ * loopInt (fun s ↦ Gamma (b i + s)) (meijerBase b) ℓ =
      exp (b i * ℓ - exp ℓ) := by
    intro ℓ
    rw [← meijerG_unique, meijerG]
    congr 1
    have h1 : meijerKernel (fun _ : Unit ↦ b i) Finset.univ = fun s ↦ Gamma (b i + s) := by
      funext s; simp [meijerKernel]
    rw [h1]
    exact (isLoopKernel_Gamma (b i)).loopInt_eq (neg_lt_meijerBase b i)
      (neg_lt_meijerBase (fun _ : Unit ↦ b i) ()) ℓ
  have hdiff : ∀ ℓ, (2 * π * I)⁻¹ * loopInt f (meijerBase b) ℓ =
      meijerG b {i} ℓ - m * exp (b i * ℓ - exp ℓ) := by
    intro ℓ
    have h1 : loopInt f (meijerBase b) ℓ =
        loopInt (fun s ↦ meijerKernel b {i} s + -m * Gamma (b i + s)) (meijerBase b) ℓ := by
      refine IsLoopKernel.loopInt_congr (neg_lt_meijerBase b i) (fun s hs ↦ hf0 s fun h ↦ ?_) ℓ
      rw [h] at hs
      rcases hs with hs | hs <;> simp at hs
    rw [h1, hK.loopInt_add ((isLoopKernel_Gamma (b i)).const_mul (-m)) (neg_lt_meijerBase b i),
      loopInt_const_mul, ← hGa, meijerG]
    ring
  rw [← hm]
  have hcont : Continuous fun ℓ ↦ meijerG b {i} ℓ - m * exp (b i * ℓ - exp ℓ) :=
    (differentiable_meijerG b {i}).continuous.sub (by fun_prop)
  refine IsOriginO.of_nonpos hcont fun A ↦ ?_
  obtain ⟨C, hC, h1⟩ := hf.exists_norm_loopInt_le (c := -κ) (by linarith) A
  refine ⟨‖(2 * π * I : ℂ)⁻¹‖ * C, by positivity, fun ℓ hℓ hA ↦ ?_⟩
  rw [← hdiff, norm_mul, hf.loopInt_eq (c := meijerBase b) (c' := -κ)
    (by linarith [neg_lt_meijerBase b i]) (by linarith), pow_zero, mul_one]
  refine (mul_le_mul_of_nonneg_left (h1 ℓ hℓ hA) (norm_nonneg _)).trans_eq ?_
  rw [neg_neg]; ring

/-- **The series of the Meijer function** `G^{1,0}_{0,q}`. -/
theorem meijerG_singleton_eq_series {b : ι → ℝ} {i : ι} (hb : ∀ j, b j < b i + 1) (ℓ : ℂ) :
    meijerG b {i} ℓ = expSeries (b i) (meijerSeriesCoeff b i) ℓ := by
  have : Nonempty ι := ⟨i⟩
  have hc := isEntireCoeff_meijerSeriesCoeff b i
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max b
  obtain ⟨κ, h1, h2⟩ := exists_between (hb j₀)
  have hκ : ∀ a ∈ paramList b Finset.univ, a < κ := fun a ha ↦ by
    obtain ⟨j, _, rfl⟩ := mem_paramList.1 ha
    exact (hj₀ j).trans_lt h1
  set m := ∏ j ∈ Finset.univ.erase i, (Gamma (1 + b i - b j))⁻¹
  have h0 : meijerSeriesCoeff b i 0 = m := by
    rw [meijerSeriesCoeff, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp [m]
  -- the three remainders
  have e1 := isOriginO_meijerG_singleton_sub b i h2
  have e2 : IsOriginO κ 0 (expSeries (b i + 1) fun k ↦ meijerSeriesCoeff b i (k + 1)) :=
    (hc.shift.isOriginO (b i + 1)).mono_exp h2
  have e3 : IsOriginO κ 0 fun ℓ ↦ exp (b i * ℓ - exp ℓ) - exp (b i * ℓ) := by
    have h3 := isOriginO_meijerG_singleton_sub (fun _ : Unit ↦ b i) () h2
    have h4 : IsEntireCoeff (meijerSeriesCoeff (fun _ : Unit ↦ b i) ()) :=
      isEntireCoeff_meijerSeriesCoeff _ _
    have h5 : IsOriginO κ 0 (expSeries (b i + 1)
        fun k ↦ meijerSeriesCoeff (fun _ : Unit ↦ b i) () (k + 1)) :=
      (h4.shift.isOriginO (b i + 1)).mono_exp h2
    refine h5.congr fun ℓ ↦ ?_
    have h6 := h4.expSeries_eq (b i) ℓ
    have h7 : meijerSeriesCoeff (fun _ : Unit ↦ b i) () 0 = 1 := by simp [meijerSeriesCoeff]
    rw [h7, one_mul] at h6
    rw [← sub_eq_iff_eq_add'.2 h6, expSeries, sub_left_inj]
    have h8 : ∀ k : ℕ, meijerSeriesCoeff (fun _ : Unit ↦ b i) () k * exp ((b i + k) * ℓ) =
        exp (b i * ℓ) * ((-exp ℓ) ^ k / k.factorial) := fun k ↦ by
      have : exp ((b i + k) * ℓ) = exp (b i * ℓ) * exp ℓ ^ k := by
        rw [← exp_natCast_mul, ← exp_add]; congr 1; ring
      rw [this, neg_pow]
      simp only [meijerSeriesCoeff, Finset.univ_unique, Finset.prod_const, Finset.card_singleton,
        pow_one, add_sub_cancel_right, add_comm (1 : ℂ) (k : ℂ), Gamma_nat_eq_factorial]
      ring
    simp only [h8]
    rw [tsum_mul_left, sub_eq_add_neg, exp_add, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hd : Differentiable ℂ (expSeries (b i) (meijerSeriesCoeff b i)) := hc.differentiable _
  have hG : Differentiable ℂ (meijerG b {i}) := differentiable_meijerG b {i}
  have hs : IsOriginO κ 0 fun ℓ ↦ meijerG b {i} ℓ +
      -1 * expSeries (b i) (meijerSeriesCoeff b i) ℓ := by
    refine ((e1.add (e2.const_mul (-1))).add (e3.const_mul m)).congr fun ℓ ↦ ?_
    rw [hc.expSeries_eq, h0]; ring
  have h3 := eq_zero_of_eulerProd_eq hκ (hG.fun_add (hd.const_mul (-1))) hs (k := -1) (fun ℓ ↦ by
    have h4 := congrFun (eulerProd_add_smul (paramList b Finset.univ) hG hd (-1)) ℓ
    beta_reduce at h4 ⊢
    refine h4.trans ?_
    rw [eulerProd_meijerG, eulerProd_meijerSeries, Finset.card_singleton]; ring) ℓ
  linear_combination h3

/-- **One turn around the origin** multiplies `G^{1,0}_{0,q}` by a constant. -/
theorem meijerG_singleton_sub {b : ι → ℝ} {i : ι} (hb : ∀ j, b j < b i + 1) (ℓ : ℂ) :
    meijerG b {i} (ℓ - 2 * π * I) = exp (-(2 * π * I * b i)) * meijerG b {i} ℓ := by
  rw [meijerG_singleton_eq_series hb, meijerG_singleton_eq_series hb, expSeries, expSeries,
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have : exp ((b i + k) * (ℓ - 2 * π * I)) =
      exp (-(2 * π * I * b i)) * exp ((b i + k) * ℓ) := by
    have h1 := exp_int_mul_two_pi_mul_I (-k)
    calc _ = exp (-(2 * π * I * b i)) * exp ((b i + k) * ℓ) * exp ((-k : ℤ) * (2 * π * I)) := by
          rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
      _ = _ := by rw [h1, mul_one]
  rw [this]; ring

omit [DecidableEq ι] in
/-- The leading coefficient at the origin is not zero. -/
theorem meijerSeriesCoeff_zero_ne_zero {b : ι → ℝ} {i : ι} (hb : ∀ j, b j < b i + 1) :
    meijerSeriesCoeff b i 0 ≠ 0 := by
  rw [meijerSeriesCoeff, pow_zero, one_mul]
  refine Finset.prod_ne_zero_iff.2 fun j _ ↦ inv_ne_zero ?_
  have h1 : (1 + b i - b j + (0 : ℕ) : ℂ) = ((1 + b i - b j : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.Gamma_ofReal]
  exact_mod_cast (Real.Gamma_pos_of_pos (by linarith [hb j])).ne'

theorem isOriginO_meijerG_singleton_sub_exp {b : ι → ℝ} {i : ι} (hb : ∀ j, b j < b i + 1) {κ : ℝ}
    (hκ : κ < b i + 1) : IsOriginO κ 0 fun ℓ ↦
      meijerG b {i} ℓ - meijerSeriesCoeff b i 0 * exp (b i * ℓ) := by
  have hc := isEntireCoeff_meijerSeriesCoeff b i
  refine ((hc.shift.isOriginO (b i + 1)).mono_exp hκ).congr fun ℓ ↦ ?_
  rw [meijerG_singleton_eq_series hb, hc.expSeries_eq]; ring

end RiemannHilbert
