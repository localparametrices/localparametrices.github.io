module

public import LocalParametrices.Model.GeneralMeijerTheorem
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecificLimits.RCLike

/-!
# Chapter 16: differential equation, first coefficient, monodromy

* `meijerPsi_hasDerivAt`: the companion equation `ζ Ψ' = C₀⁻¹ A(ζ) C₀ Ψ`, with trace zero.
* `meijerM1_row_zero`: the first row of `M₁`.
* `meijerQ_zero_one`: the closed form of the first coefficient of the expansion.
* `trace_meijerM1`: `M₁` has trace zero.
* `meijerW_monodromy`: one turn around the origin multiplies the solution by the product of the
  three jump matrices.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {r : ℕ}

/-! ### The companion equation -/

/-- The companion matrix `A(ζ)`. The numbers `meijerCoeff b k` are the coefficients of the
polynomial `∏ (X - b j)`, up to signs the elementary symmetric functions of the parameters. -/
noncomputable def meijerCompanion (b : Fin (r + 1) → ℝ) (ζ : ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun j k ↦ (if j = k then (meijerSigma b : ℂ) else 0) + (if (j : ℕ) + 1 = k then -I else 0) -
    if j = Fin.last r then
      I ^ (r - (k : ℕ)) * ((if k = 0 then ζ else 0) + meijerCoeff b k) else 0

/-- The companion matrix has trace zero. -/
theorem trace_meijerCompanion (b : Fin (r + 1) → ℝ) (ζ : ℂ) (hr : 0 < r) :
    (meijerCompanion b ζ).trace = 0 := by
  have h1 : ∀ j : Fin (r + 1), meijerCompanion b ζ j j =
      meijerSigma b - if j = Fin.last r then meijerCoeff b r else 0 := by
    intro j
    simp only [meijerCompanion, Matrix.of_apply, ite_true]
    rw [ite_eq_right (by omega : ¬ (j : ℕ) + 1 = j), add_zero]
    by_cases h : j = Fin.last r
    · have h2 : (Fin.last r : Fin (r + 1)) ≠ 0 := fun h2 ↦ by
        have := congrArg Fin.val h2
        rw [Fin.val_last, Fin.val_zero] at this; omega
      rw [h, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h2, Fin.val_last, Nat.sub_self,
        pow_zero, one_mul, zero_add]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, h1]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    meijerCoeff_pred (Fintype.card_fin _)]
  have h2 := congrArg (ofReal : ℝ → ℂ) (sum_meijerSigma b)
  push_cast at h2
  rw [Finset.sum_add_distrib] at h2
  linear_combination h2

/-- The equation of the functions in the columns, solved for the highest derivative. -/
theorem iteratedDeriv_meijerCol (b : Fin (r + 1) → ℝ) (s : Fin 3) (k : Fin (r + 1)) (ℓ : ℂ) :
    iteratedDeriv (r + 1) (meijerCol b s k) ℓ = -(exp ℓ * meijerCol b s k ℓ) -
      ∑ m ∈ Finset.range (r + 1), meijerCoeff b m * iteratedDeriv m (meijerCol b s k) ℓ := by
  have hG : ∀ c : ℂ, iteratedDeriv (r + 1) (fun ℓ ↦ meijerG0 b ℓ * c) ℓ =
      -(exp ℓ * (meijerG0 b ℓ * c)) - ∑ m ∈ Finset.range (r + 1),
        meijerCoeff b m * iteratedDeriv m (fun ℓ ↦ meijerG0 b ℓ * c) ℓ := by
    intro c
    have h1 : (fun ℓ ↦ meijerG0 b ℓ * c) =
        fun ℓ ↦ (2 * π * I) ^ r * c * meijerG b {0} ℓ := by funext ℓ; rw [meijerG0]; ring
    have h2 := congrFun h1 ℓ
    beta_reduce at h2
    rw [h2, h1]
    simp only [iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_meijerG_card (Fintype.card_fin _), Finset.card_singleton, mul_sub,
      Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hS : ∀ k : ℕ, iteratedDeriv (r + 1) (meijerSheet b k) ℓ =
      -(exp ℓ * meijerSheet b k ℓ) - ∑ m ∈ Finset.range (r + 1),
        meijerCoeff b m * iteratedDeriv m (meijerSheet b k) ℓ := by
    intro k
    have h1 : exp (ℓ + I * π * (2 * k - r)) = (-1) ^ r * exp ℓ := by
      have h2 : ℓ + I * π * (2 * k - r) = ℓ + (k * (2 * π * I) + -(r * (π * I))) := by ring
      rw [h2, exp_add, exp_add, exp_neg, exp_natCast_mul, exp_natCast_mul, exp_two_pi_mul_I,
        one_pow, one_mul, exp_pi_mul_I, ← inv_pow]
      norm_num [mul_comm]
    have h3 : (-1 : ℂ) ^ (r + 1) * (-1) ^ r = -1 := by
      rw [pow_succ, mul_right_comm, ← mul_pow]; simp
    simp only [iteratedDeriv_meijerSheet]
    rw [iteratedDeriv_meijerG_card (Fintype.card_fin _), Finset.card_univ, Fintype.card_fin, h1,
      mul_sub, Finset.mul_sum, meijerSheet]
    congr 1
    · linear_combination (exp (-(I * π * (2 * k - r) * meijerShift b)) * exp ℓ *
        meijerG b Finset.univ (ℓ + I * π * (2 * k - r))) * h3
    · exact Finset.sum_congr rfl fun m _ ↦ by ring
  fin_cases s
  · change iteratedDeriv (r + 1) (if k = 0 then _ else _) ℓ = -(exp ℓ * (if k = 0 then _ else _ :
      ℂ → ℂ) ℓ) - ∑ m ∈ _, _ * iteratedDeriv m (if k = 0 then _ else _) ℓ
    split_ifs
    · exact hG _
    · exact hS k
  · exact hS k
  · change iteratedDeriv (r + 1) (if k = Fin.last r then _ else _) ℓ =
      -(exp ℓ * (if k = Fin.last r then _ else _ : ℂ → ℂ) ℓ) -
        ∑ m ∈ _, _ * iteratedDeriv m (if k = Fin.last r then _ else _) ℓ
    split_ifs
    · exact hG _
    · exact hS k

/-- **The equation of the Wronskian matrix**, in the variable `ℓ = log ζ`. -/
theorem hasDerivAt_meijerW (b : Fin (r + 1) → ℝ) (s : Fin 3) (ℓ : ℂ) :
    HasDerivAt (meijerW b s) (meijerCompanion b (exp ℓ) * meijerW b s ℓ) ℓ := by
  refine hasDerivAt_matrix fun j k ↦ ?_
  set f := meijerCol b s k
  set N := ((√(2 * π) : ℂ) ^ r)⁻¹
  have hf : Differentiable ℂ f := differentiable_meijerCol b s k
  have hW : ∀ j : Fin (r + 1), meijerW b s ℓ j k =
      N * I ^ (j : ℕ) * exp (meijerSigma b * ℓ) * iteratedDeriv j f ℓ := fun _ ↦ rfl
  have h1 : HasDerivAt (fun ℓ ↦ meijerW b s ℓ j k)
      (N * I ^ (j : ℕ) * (exp (meijerSigma b * ℓ) * meijerSigma b * iteratedDeriv j f ℓ +
        exp (meijerSigma b * ℓ) * iteratedDeriv (j + 1) f ℓ)) ℓ := by
    have h2 := (((hasDerivAt_id' ℓ).const_mul (meijerSigma b : ℂ)).cexp.mul
      (hasDerivAt_iteratedDeriv hf j ℓ)).const_mul (N * I ^ (j : ℕ))
    rw [mul_one] at h2
    refine h2.congr_of_eventuallyEq (.of_forall fun ℓ ↦ ?_)
    change N * I ^ (j : ℕ) * exp (meijerSigma b * ℓ) * iteratedDeriv j f ℓ = _
    simp only [Pi.mul_apply]; ring
  refine h1.congr_deriv ?_
  rw [Matrix.mul_apply]
  simp only [meijerCompanion, Matrix.of_apply, sub_mul, add_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hj : j = Fin.last r
  · have h3 : ∀ l : Fin (r + 1), ¬ r + 1 = (l : ℕ) := fun l h ↦ by omega
    have h6 : iteratedDeriv (r + 1) f ℓ = -(exp ℓ * f ℓ) - ∑ m ∈ Finset.range (r + 1),
        meijerCoeff b m * iteratedDeriv m f ℓ := iteratedDeriv_meijerCol b s k ℓ
    simp only [hj, Fin.val_last, h3, ite_false, Finset.sum_const_zero, ite_true]
    have h4 : ∑ l : Fin (r + 1), I ^ (r - (l : ℕ)) *
        ((if l = 0 then exp ℓ else 0) + meijerCoeff b l) * meijerW b s ℓ l k =
        N * I ^ r * exp (meijerSigma b * ℓ) * (exp ℓ * f ℓ +
          ∑ m ∈ Finset.range (r + 1), meijerCoeff b m * iteratedDeriv m f ℓ) := by
      have h5 : ∀ l : Fin (r + 1), I ^ (r - (l : ℕ)) *
          ((if l = 0 then exp ℓ else 0) + meijerCoeff b l) * meijerW b s ℓ l k =
          N * I ^ r * exp (meijerSigma b * ℓ) * ((if l = 0 then exp ℓ * f ℓ else 0) +
            meijerCoeff b l * iteratedDeriv l f ℓ) := by
        intro l
        have h6 : I ^ r = I ^ (r - (l : ℕ)) * I ^ (l : ℕ) := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 l.isLt)]
        rw [hW, h6]
        split_ifs with h7
        · rw [h7, Fin.val_zero, iteratedDeriv_zero]; ring
        · ring
      rw [Finset.sum_congr rfl fun l _ ↦ h5 l, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
        Fin.sum_univ_eq_sum_range (fun m ↦ meijerCoeff b m * iteratedDeriv m f ℓ)]
    rw [h4, hW, Fin.val_last, h6]; ring
  · have hj' : (j : ℕ) + 1 < r + 1 := by
      have := Nat.lt_succ_iff.1 j.isLt
      have h3 : (j : ℕ) ≠ r := fun h ↦ hj (Fin.ext h)
      omega
    have h3 : ∀ l : Fin (r + 1), (j : ℕ) + 1 = l ↔ (⟨j + 1, hj'⟩ : Fin (r + 1)) = l := fun l ↦ by
      rw [Fin.ext_iff]
    simp only [h3, hj, ite_false, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, sub_zero]
    rw [hW, hW]
    simp only [pow_succ]
    linear_combination (N * I ^ (j : ℕ) * exp (meijerSigma b * ℓ) *
      iteratedDeriv (j + 1) f ℓ) * I_sq

/-- **The companion equation** `ζ Ψ' = C₀⁻¹ A(ζ) C₀ Ψ`. -/
theorem meijerPsi_hasDerivAt {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (b : Fin (r + 1) → ℝ)
    (μ : Fin (r + 1) → ℕ) {z : ℂ} (hz : z ∈ (meijerRHP φ b μ).contourᶜ) :
    HasDerivAt (meijerPsi φ b)
      (z⁻¹ • ((meijerC b 0)⁻¹ * meijerCompanion b z * meijerC b 0 * meijerPsi φ b z)) z := by
  have hθ := meijerAngle_isSectorAngles h0 h1
  obtain ⟨hz0, k, hk⟩ := hθ.exists_sector (fun _ ↦ rfl) hz
  have h2 := meijerPsi_isSectorial h0 b
  rw [h2 k z hz0 hk]
  have hπ := Real.pi_pos
  -- the derivative of the logarithm
  have hlog : HasDerivAt (meijerLog k) z⁻¹ z ∧ exp (meijerLog k z) = z := by
    have e1 : ∀ w ∈ slitPlane, HasDerivAt log w⁻¹ w := fun w hw ↦ hasDerivAt_log hw
    have e2 : arg z ≠ 0 → HasDerivAt (fun z ↦ log (-z)) z⁻¹ z := fun h ↦ by
      refine ((e1 _ (neg_mem_slitPlane h)).comp z (hasDerivAt_neg z)).congr_deriv ?_
      rw [inv_neg]; ring
    obtain ⟨h3, h4⟩ := hk
    fin_cases k
    · change arg z < -φ at h4
      refine ⟨(e2 (by linarith)).sub_const _, ?_⟩
      change exp (log (-z) - π * I) = z
      rw [log_neg_of_neg (by linarith), exp_log hz0]
    · change arg z < φ at h4
      exact ⟨e1 z (mem_slitPlane_of_arg hz0 (by linarith)), exp_log hz0⟩
    · change φ < arg z at h3
      refine ⟨(e2 (by linarith)).add_const _, ?_⟩
      change exp (log (-z) + π * I) = z
      rw [log_neg_of_pos hz0 (by linarith), exp_log hz0]
  have h3 := ((hasDerivAt_meijerW b k (meijerLog k z)).scomp z hlog.1).const_mul (meijerC b 0)⁻¹
  rw [hlog.2] at h3
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [meijerPiece, Matrix.mul_smul]
    congr 1
    rw [Matrix.mul_assoc _ (meijerC b 0), Matrix.mul_nonsing_inv_cancel_left _ _
      (isUnit_det_meijerC_zero b), Matrix.mul_assoc]
  · filter_upwards [eventually_arg_mem (hθ.mem k).2 hz0 hk] with w hw using h2 k w hw.1 hw.2

/-! ### Monodromy -/

/-- **The monodromy**: continuation of the solution in `Ω₁` once around the origin, in the
negative direction, multiplies it by `J₁ J₂ J₃`. -/
theorem meijerW_monodromy {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b) (ℓ : ℂ) :
    meijerW b 1 (ℓ - 2 * π * I) = meijerW b 1 ℓ * (meijerJ1 b * meijerJ2 r * meijerJ3 b) := by
  rw [meijerW_J3, meijerW_J2 hb, sub_add_cancel, meijerW_J1]
  simp only [Matrix.mul_assoc]

/-! ### The first coefficient -/

/-- The first row of `M₁`. -/
theorem meijerM1_row_zero (b : Fin (r + 1) → ℝ) (l : Fin (r + 1)) :
    meijerM1 b 0 l = (-1) ^ r * I ^ (l : ℕ) * meijerQ b 0 (r + 1 - l) := by
  have h1 : meijerC b 0 * meijerM1 b = meijerC b 1 := by
    rw [meijerM1, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_det_meijerC_zero b)]
  have h2 : ∀ k, meijerC b 0 0 k = if k = 0 then 1 else 0 := by
    intro k
    simp only [meijerC, Matrix.of_apply, Fin.val_zero, mul_zero, add_zero, nonpos_iff_eq_zero,
      ← Fin.val_eq_zero_iff]
    split_ifs with h
    · simp [meijerQ]
    · rfl
  have h3 := congrFun (congrFun h1 0) l
  rw [Matrix.mul_apply] at h3
  simp only [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3
  have hl : (l : ℕ) ≤ r + 1 := l.isLt.le
  have h4 : (-I) ^ (r + 1 - (l : ℕ)) * I ^ (r + 1) = I ^ (l : ℕ) := by
    have h5 : I ^ (r + 1) = I ^ (r + 1 - (l : ℕ)) * I ^ (l : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hl]
    rw [h5, ← mul_assoc, ← mul_pow]; simp
  rw [h3]
  simp only [meijerC, Matrix.of_apply, Fin.val_zero, mul_one, zero_add, pow_one]
  rw [ite_eq_left hl]
  linear_combination (-1) ^ r * meijerQ b 0 (r + 1 - l) * h4

/-- The recursion of the coefficients in the index of the derivative. -/
theorem meijerQ_succ_succ (b : Fin (r + 1) → ℝ) (j n : ℕ) : meijerQ b (j + 1) (n + 1) =
    meijerQ b j (n + 1) - (meijerShift b + (j - n) / (r + 1)) * meijerQ b j n := by
  have h := natCast_add_one_ne_zero' r
  rw [meijerQ, cyclicQ_succ_succ, meijerQ, meijerQ, meijerShift]
  push_cast
  field_simp
  ring

theorem two_mul_esymm_two (s : Multiset ℂ) :
    2 * s.esymm 2 = s.sum ^ 2 - (s.map fun x ↦ x ^ 2).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    have h1 : (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.sum := by
      rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.powersetCard_one, Multiset.map_map, Multiset.map_map]
      have h2 : (s.map ((Multiset.prod ∘ Multiset.cons a) ∘ singleton)).sum = a * s.sum := by
        rw [← Multiset.map_id s, Multiset.map_map, ← Multiset.sum_map_mul_left]
        exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ ↦ by simp)
      rw [h2]; rfl
    rw [h1, mul_add, ih, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]; ring

theorem meijerCoeff_pred_pred (hr : 0 < r) (b : Fin (r + 1) → ℝ) :
    2 * meijerCoeff b (r - 1) = (∑ j, (b j : ℂ)) ^ 2 - ∑ j, (b j : ℂ) ^ 2 := by
  have h1 := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map fun j ↦ (b j : ℂ)) (k := r - 1)
    (by simp; omega)
  have h2 : Multiset.card (Finset.univ.val.map fun j : Fin (r + 1) ↦ (b j : ℂ)) - (r - 1) = 2 := by
    simp; omega
  rw [h2, Multiset.map_map] at h1
  have h3 : meijerCoeff b (r - 1) = (Finset.univ.val.map fun j ↦ (b j : ℂ)).esymm 2 := by
    rw [meijerCoeff, Finset.prod]
    refine h1.trans ?_
    norm_num
  rw [h3, two_mul_esymm_two, Multiset.map_map]; rfl

theorem sum_linear (g : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (g + i) = n * g + n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_cubic (g : ℂ) (n : ℕ) : ∑ l ∈ Finset.range n, (g + l - 1) * (l * g + l * (l - 1) / 2) =
    g ^ 2 * (n * (n - 1) / 2) + g * ((n * (n - 1) * (2 * n - 1) / 6 - n * (n - 1) / 2) * 3 / 2) +
      (n ^ 2 * (n - 1) ^ 2 / 4 - 2 * (n * (n - 1) * (2 * n - 1) / 6) + n * (n - 1) / 2) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **The first coefficient of the expansion of `G^{q,0}_{0,q}`**:
`M 1 = ∑ (b j - b̄)² / 2 - (q² - 1) / (24 q)`, where `b̄` is the mean value of the parameters. -/
theorem meijerQ_zero_one (hr : 0 < r) (b : Fin (r + 1) → ℝ) : meijerQ b 0 1 =
    (∑ j, ((b j : ℂ) - (∑ i, (b i : ℂ)) / (r + 1)) ^ 2) / 2 -
      ((r + 1 : ℂ) ^ 2 - 1) / (24 * (r + 1)) := by
  have h := natCast_add_one_ne_zero' r
  have h1 := meijerCoeff_pred_pred hr b
  have h2 := meijerCoeff_pred (Fintype.card_fin (r + 1)) b
  have h3 := meijerGamma_eq (Fintype.card_fin (r + 1)) b
  set S := ∑ j, (b j : ℂ)
  set T := ∑ j, (b j : ℂ) ^ 2
  set g : ℂ := (meijerGamma b : ℂ)
  have h4 : ∑ j, ((b j : ℂ) - S / (r + 1)) ^ 2 = T - S ^ 2 / (r + 1) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    push_cast; field_simp; ring
  have h5 : ∀ l : ℕ, ∑ i ∈ Finset.range l, (g + i - (0 : ℕ)) / (r + 1) *
      cyclicQ r g (meijerCoeff b) 0 i = (l * g + l * (l - 1) / 2) / (r + 1) := by
    intro l
    rw [← sum_linear, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [cyclicQ_zero]; push_cast; ring
  rw [meijerQ, cyclicQ]
  change (∑ l ∈ Finset.range (r + 1), (g + l - ((0 : ℕ) + 1)) / (r + 1) *
    -(∑ i ∈ Finset.range l, (g + i - (0 : ℕ)) / (r + 1) * cyclicQ r g (meijerCoeff b) 0 i) +
    meijerCoeff b r * -(∑ i ∈ Finset.range r, (g + i - (0 : ℕ)) / (r + 1) *
      cyclicQ r g (meijerCoeff b) 0 i) - _) / _ + _ = _
  simp only [h5]
  rw [Finset.sum_range_one, Finset.sum_range_zero, ite_eq_left (by omega : 0 + 1 ≤ r),
    cyclicQ_zero, Nat.sub_zero, h2]
  have h6 : ∑ l ∈ Finset.range (r + 1), (g + l - ((0 : ℕ) + 1)) / (r + 1) *
      -((l * g + l * (l - 1) / 2) / (r + 1)) = -(∑ l ∈ Finset.range (r + 1),
        (g + l - 1) * (l * g + l * (l - 1) / 2)) / (r + 1) ^ 2 := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by push_cast; field_simp; ring
  have h7 : meijerCoeff b (r - 1) = (S ^ 2 - T) / 2 := by linear_combination h1 / 2
  rw [h6, sum_cubic, h7, h4, h3, h2]
  push_cast
  field_simp
  ring

/-! ### The trace of `M₁` -/

theorem hasDerivAt_det_one_add_smul {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    HasDerivAt (fun t : ℂ ↦ (1 + t • M).det) M.trace 0 := by
  set p : Polynomial ℂ := Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)
  have h1 : (fun t : ℂ ↦ (1 + t • M).det) = fun t ↦ p.eval t := by
    funext t
    have h2 := RingHom.map_det (Polynomial.evalRingHom t)
      (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)
    rw [Polynomial.coe_evalRingHom] at h2
    rw [h2]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom, Matrix.add_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [h1, ← Matrix.derivative_det_one_add_X_smul]
  exact p.hasDerivAt 0

/-- If the determinant of `1 + u M + O(u²)` is one, then `M` has trace zero. -/
theorem trace_eq_zero_of_det {n α : Type*} [Fintype n] [DecidableEq n] {l : Filter α} [l.NeBot]
    {u : α → ℂ} (hu : Tendsto u l (𝓝 0)) (hu0 : ∀ᶠ x in l, u x ≠ 0) {Y : α → Matrix n n ℂ}
    {M : Matrix n n ℂ} (hY : (fun x ↦ Y x - (1 + u x • M)) =O[l] fun x ↦ ‖u x‖ ^ 2)
    (hdet : ∀ᶠ x in l, (Y x).det = 1) : M.trace = 0 := by
  have hd : HasFDerivAt (fun A : Matrix n n ℂ ↦ A.det) (fderiv ℂ (fun A : Matrix n n ℂ ↦ A.det) 1)
      1 := (ModelRHP.differentiable_det 1).hasFDerivAt
  set L := fderiv ℂ (fun A : Matrix n n ℂ ↦ A.det) 1
  have hL : L M = M.trace := by
    have h1 : HasDerivAt (fun t : ℂ ↦ 1 + t • M) M 0 := by
      exact (((hasDerivAt_id' (0 : ℂ)).smul_const M).const_add 1).congr_deriv (one_smul _ _)
    have h2 : HasFDerivAt (fun A : Matrix n n ℂ ↦ A.det) L (1 + (0 : ℂ) • M) := by
      rw [zero_smul, add_zero]; exact hd
    exact (h2.comp_hasDerivAt 0 h1).unique (hasDerivAt_det_one_add_smul M)
  have hsq : (fun x ↦ ‖u x‖ ^ 2) =o[l] u := by
    have h1 : (fun x ↦ ‖u x‖ * ‖u x‖) =o[l] fun x ↦ (1 : ℝ) * ‖u x‖ :=
      IsLittleO.mul_isBigO ((isLittleO_one_iff ℝ).2 (by simpa using hu.norm)) (isBigO_refl _ _)
    exact (h1.congr (fun x ↦ (sq _).symm) fun x ↦ one_mul _).of_norm_right
  have hR : (fun x ↦ Y x - (1 + u x • M)) =o[l] u := hY.trans_isLittleO hsq
  have hY1 : (fun x ↦ Y x - 1) =O[l] u := by
    have h1 : (fun x ↦ u x • M) =O[l] u := by
      refine .of_bound ‖M‖ (.of_forall fun x ↦ ?_)
      rw [norm_smul, mul_comm]
    exact (hR.isBigO.add h1).congr_left fun x ↦ by abel
  have hYt : Tendsto Y l (𝓝 1) := by
    have h1 := (hY1.trans_tendsto hu).add_const 1
    rw [zero_add] at h1
    exact h1.congr fun x ↦ sub_add_cancel _ _
  have h3 := (hasFDerivAt_iff_isLittleO.1 hd).comp_tendsto hYt
  have h4 : (fun x ↦ u x * M.trace) =o[l] u := by
    have h5 := (h3.trans_isBigO hY1).add ((L.isBigO_comp _ l).trans_isLittleO hR)
    refine (h5.neg_left).congr' ?_ .rfl
    filter_upwards [hdet] with x hx
    have e1 : Y x - 1 = u x • M + (Y x - (1 + u x • M)) := by abel
    have e2 : L (Y x - 1) = u x * M.trace + L (Y x - (1 + u x • M)) := by
      conv_lhs => rw [e1]
      rw [L.map_add, L.map_smul, hL, smul_eq_mul]
    change -(((Y x).det - (1 : Matrix n n ℂ).det - L (Y x - 1)) + L (Y x - (1 + u x • M))) = _
    rw [hx, Matrix.det_one, e2]
    ring
  have h6 : (fun _ : α ↦ M.trace) =o[l] fun _ ↦ (1 : ℂ) := by
    refine isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [isLittleO_iff.1 h4 hc, hu0] with x hx hx0
    rw [norm_mul, mul_comm] at hx
    rw [norm_one, mul_one]
    exact le_of_mul_le_mul_right hx (norm_pos_iff.2 hx0)
  exact tendsto_nhds_unique tendsto_const_nhds ((isLittleO_one_iff ℂ).1 h6)

/-- **The matrix `M₁` has trace zero.** -/
theorem trace_meijerM1 (hr : 0 < r) {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b) :
    (meijerM1 b).trace = 0 := by
  have hπ := Real.pi_pos
  have h0 : 0 < π / 2 := by linarith
  have h1 : π / 2 < π := by linarith
  set R := meijerRHP (π / 2) b (meijerMult b)
  have hsol := meijerPsi_isSolution h0 h1 hr hb (fun _ ↦ le_rfl)
  have hle : R.atInfinity ≤ cobounded ℂ := inf_le_left
  have hne : R.atInfinity.NeBot := by
    -- the positive axis is off the contour
    refine Filter.inf_principal_neBot_iff.2 fun U hU ↦ ?_
    obtain ⟨x, hx1, hx2⟩ := ((RCLike.tendsto_ofReal_atTop_cobounded ℂ).eventually hU |>.and
      (eventually_gt_atTop 0)).exists
    refine ⟨(x : ℂ), hx1, ((meijerAngle_isSectorAngles h0 h1).mem_contour_compl
      (D := R.toJumpData) (fun _ ↦ rfl)).2 ⟨by exact_mod_cast hx2.ne', fun k ↦ ?_⟩⟩
    rw [arg_ofReal_of_nonneg hx2.le]
    fin_cases k
    · change (0 : ℝ) ≠ -(π / 2); exact (neg_neg_of_pos h0).ne'
    · change (0 : ℝ) ≠ π / 2; exact h0.ne
    · exact hπ.ne
  refine trace_eq_zero_of_det (l := R.atInfinity) (u := fun z ↦ z⁻¹)
    (Y := fun z ↦ (R.leftFactor z)⁻¹ * meijerPsi (π / 2) b z * (R.rightFactor z)⁻¹)
    (tendsto_inv₀_cobounded.mono_left hle) ?_ ?_ ?_
  · filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono hle] with z hz
    exact inv_ne_zero hz
  · refine hsol.isBigO.congr_right fun z ↦ ?_
    change ‖z‖ ^ (-2 : ℝ) = ‖z⁻¹‖ ^ 2
    rw [norm_inv, inv_pow, Real.rpow_neg (norm_nonneg _)]; norm_cast
  · filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono hle,
      mem_inf_of_right (mem_principal_self _)] with z hz hzc
    change ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)⁻¹ * _ * (meijerRight r z)⁻¹).det = 1
    rw [inv_one, one_mul, Matrix.det_mul, Matrix.det_nonsing_inv, det_meijerRight hr hz,
      Ring.inverse_one, mul_one]
    exact meijerPsi_det h0 h1 hr hb _ z hzc

end RiemannHilbert
