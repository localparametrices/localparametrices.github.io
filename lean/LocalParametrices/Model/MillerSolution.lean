module

public import LocalParametrices.Model.Miller
public import LocalParametrices.RiemannHilbert.RealAxis

/-!
# Chapter 10: solution of the parabolic cylinder problem with complex parameters

* `millerP_isBigO`: the expansion at infinity with its explicit coefficients.
* `miller_existsUnique`: existence and uniqueness.
* `hasDerivAt_millerQ`: the differential equation.
* `miller_solvable_iff`: the complete list of the parameters for which the problem is solvable.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {p τp τm r s ξ : ℂ}

/-! ### Behaviour at infinity -/

/-- The expansion of a parabolic cylinder function on the sheet determined by `γ`. Here `ℓ` is any
logarithm of `ξ`. -/
theorem exists_weberH_sheet (a : ℂ) (γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ℓ : ℂ, exp ℓ = ξ → 1 ≤ ‖ξ‖ →
    |γ + ℓ.im| ≤ 13 * π / 24 →
      ‖exp (ℓ * a) * (2 ^ (a / 2) * exp (γ * a * I) * weberH a (√2 * (exp (γ * I) * ξ))) -
        (1 - a * (a + 1) / 4 * (exp (γ * I) ^ 2 * ξ ^ 2)⁻¹)‖ ≤ C / ‖ξ‖ ^ 4 := by
  obtain ⟨C, hC, h⟩ := exists_weberH_asymptotics a
  refine ⟨C, hC, fun ξ ℓ hℓ hξ hγ ↦ ?_⟩
  have h2 : (0 : ℝ) < √2 := by positivity
  have hπ := Real.pi_pos
  obtain ⟨hγ1, hγ2⟩ := abs_le.1 hγ
  have hn : ‖(√2 : ℂ) * (exp (γ * I) * ξ)‖ = √2 * ‖ξ‖ := by
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_of_nonneg h2.le]
  have hz : (√2 : ℂ) * (exp (γ * I) * ξ) = exp (Real.log √2 + γ * I + ℓ) := by
    rw [exp_add, exp_add, hℓ, ← ofReal_exp, Real.exp_log h2, mul_assoc]
  have hl : log ((√2 : ℂ) * (exp (γ * I) * ξ)) = Real.log √2 + γ * I + ℓ := by
    rw [hz, log_exp] <;> simp <;> linarith
  have hz0 : (√2 : ℂ) * (exp (γ * I) * ξ) ≠ 0 := by rw [hz]; exact exp_ne_zero _
  have harg : arg ((√2 : ℂ) * (exp (γ * I) * ξ)) = γ + ℓ.im := by
    rw [← log_im, hl]; simp
  have hs : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have h1 := h ((√2 : ℂ) * (exp (γ * I) * ξ)) (by rw [hn]; nlinarith) (by rw [harg]; exact hγ)
  have hlog2 : (Real.log √2 : ℂ) = log 2 / 2 := by
    rw [Real.log_sqrt (by norm_num)]; push_cast; rw [ofReal_log (by norm_num)]; norm_num
  have hp : ((√2 : ℂ) * (exp (γ * I) * ξ)) ^ a =
      exp (ℓ * a) * (2 ^ (a / 2) * exp (γ * a * I)) := by
    rw [cpow_def_of_ne_zero hz0, hl, cpow_def_of_ne_zero two_ne_zero, ← exp_add, ← exp_add, hlog2]
    ring_nf
  have hq : ((√2 : ℂ) * (exp (γ * I) * ξ)) ^ 2 = 2 * (exp (γ * I) ^ 2 * ξ ^ 2) := by
    linear_combination (exp (γ * I) ^ 2 * ξ ^ 2) * sqrt_two_mul_self'
  rw [hp, hq, hn] at h1
  calc _ = _ := by congr 1; rw [mul_inv 2]; ring
    _ ≤ _ := h1
    _ ≤ C / ‖ξ‖ ^ 4 := by
      gcongr
      nlinarith [norm_nonneg ξ]

/-- The sheets on which the first column is used: `exp (iγ) ^ 2 = i`. -/
theorem exists_millerU_bound (p s : ℂ) {γ : ℝ} (hγ : exp (γ * I) ^ 2 = I) : ∃ C : ℝ,
    ∀ ξ ℓ : ℂ, exp ℓ = ξ → 1 ≤ ‖ξ‖ → |γ + ℓ.im| ≤ 13 * π / 24 →
      ‖millerU p s γ ξ 0 * exp (ℓ * (I * p)) - (1 - p * (1 + I * p) / 4 * (ξ ^ 2)⁻¹)‖
          ≤ C * ‖‖ξ‖ ^ (-4 : ℝ)‖ ∧
      ‖millerU p s γ ξ 1 * exp (ℓ * (I * p)) - (I * s / 2 * ξ⁻¹ -
          s * (1 + I * p) * (2 + I * p) / 8 * (ξ ^ 3)⁻¹)‖ ≤ C * ‖‖ξ‖ ^ (-5 : ℝ)‖ := by
  obtain ⟨C, hC, h⟩ := exists_weberH_sheet (I * p) γ
  obtain ⟨C', hC', h'⟩ := exists_weberH_sheet (1 + I * p) γ
  refine ⟨C + ‖I * s / 2‖ * C', fun ξ ℓ hℓ hξ ha ↦ ?_⟩
  have h0 : ξ ≠ 0 := by rintro rfl; norm_num at hξ
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  have hI : I⁻¹ = -I := inv_I
  have hIs := I_sq
  constructor
  · calc _ = ‖exp (ℓ * (I * p)) * (2 ^ (I * p / 2) * exp (γ * (I * p) * I) *
          weberH (I * p) (√2 * (exp (γ * I) * ξ))) -
        (1 - I * p * (I * p + 1) / 4 * (exp (γ * I) ^ 2 * ξ ^ 2)⁻¹)‖ := by
          congr 1
          rw [hγ, mul_inv, hI]
          simp only [millerU, Matrix.cons_val_zero]
          linear_combination (p * (1 + I * p) / 4 * (ξ ^ 2)⁻¹) * hIs
      _ ≤ C / ‖ξ‖ ^ 4 := h ξ ℓ hℓ hξ ha
      _ ≤ (C + ‖I * s / 2‖ * C') / ‖ξ‖ ^ 4 := by gcongr; nlinarith [norm_nonneg (I * s / 2)]
      _ = _ := by
        rw [Real.rpow_neg hpos.le, Real.rpow_ofNat, Real.norm_of_nonneg (by positivity),
          div_eq_mul_inv]
  · have e1 : exp (ℓ * (1 + I * p)) = ξ * exp (ℓ * (I * p)) := by rw [mul_add, mul_one, exp_add, hℓ]
    have e2 : (2 : ℂ) ^ ((1 + I * p) / 2) = √2 * 2 ^ (I * p / 2) := by
      have := two_cpow_half_add (-(1 + I * p))
      rw [show -((-(1 + I * p) + 1) / 2) = I * p / 2 by ring,
        show -(-(1 + I * p) / 2) = (1 + I * p) / 2 by ring] at this
      rw [← this, mul_comm]
    have e3 : exp (γ * (1 + I * p) * I) = exp (γ * I) * exp (γ * (I * p) * I) := by
      rw [← exp_add]; ring_nf
    calc _ = ‖I * s / 2 * ξ⁻¹ * (exp (ℓ * (1 + I * p)) * (2 ^ ((1 + I * p) / 2) *
          exp (γ * (1 + I * p) * I) * weberH (1 + I * p) (√2 * (exp (γ * I) * ξ))) -
        (1 - (1 + I * p) * (1 + I * p + 1) / 4 * (exp (γ * I) ^ 2 * ξ ^ 2)⁻¹))‖ := by
          congr 1
          rw [hγ, mul_inv, hI, e1, e2, e3]
          simp only [millerU, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp
          linear_combination (8 * s * (1 + I * p) * (2 + I * p)) * hIs
      _ ≤ ‖I * s / 2 * ξ⁻¹‖ * (C' / ‖ξ‖ ^ 4) := by
        rw [norm_mul]; gcongr; exact h' ξ ℓ hℓ hξ ha
      _ = (‖I * s / 2‖ * C') / ‖ξ‖ ^ 5 := by rw [norm_mul, norm_inv]; field_simp
      _ ≤ (C + ‖I * s / 2‖ * C') / ‖ξ‖ ^ 5 := by gcongr; linarith
      _ = _ := by
        rw [Real.rpow_neg hpos.le, Real.rpow_ofNat, Real.norm_of_nonneg (by positivity),
          div_eq_mul_inv]

/-- The second column is the first one with `p`, `s` replaced by `-p`, `-r`. -/
theorem millerV_eq (p r : ℂ) (γ : ℝ) (ξ : ℂ) :
    millerV p r γ ξ = ![millerU (-p) (-r) γ ξ 1, millerU (-p) (-r) γ ξ 0] := by
  ext i
  fin_cases i <;> simp [millerU, millerV, neg_div, sub_eq_add_neg]

/-- The sheets on which the second column is used: `exp (iγ) ^ 2 = -i`. -/
theorem exists_millerV_bound (p r : ℂ) {γ : ℝ} (hγ : exp (γ * I) ^ 2 = -I) : ∃ C : ℝ,
    ∀ ξ ℓ : ℂ, exp ℓ = ξ → 1 ≤ ‖ξ‖ → |γ + ℓ.im| ≤ 13 * π / 24 →
      ‖millerV p r γ ξ 0 * exp (ℓ * (-(I * p))) - (-(I * r / 2) * ξ⁻¹ -
          r * (1 - I * p) * (2 - I * p) / 8 * (ξ ^ 3)⁻¹)‖ ≤ C * ‖‖ξ‖ ^ (-5 : ℝ)‖ ∧
      ‖millerV p r γ ξ 1 * exp (ℓ * (-(I * p))) - (1 - p * (1 - I * p) / 4 * (ξ ^ 2)⁻¹)‖
          ≤ C * ‖‖ξ‖ ^ (-4 : ℝ)‖ := by
  obtain ⟨C, hC, h⟩ := exists_weberH_sheet (-(I * p)) γ
  obtain ⟨C', hC', h'⟩ := exists_weberH_sheet (1 - I * p) γ
  refine ⟨C + ‖-(I * r / 2)‖ * C', fun ξ ℓ hℓ hξ ha ↦ ?_⟩
  have h0 : ξ ≠ 0 := by rintro rfl; norm_num at hξ
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  have hI : I⁻¹ = -I := inv_I
  have hIs := I_sq
  constructor
  · have e1 : exp (ℓ * (1 - I * p)) = ξ * exp (ℓ * (-(I * p))) := by
      rw [sub_eq_add_neg, mul_add, mul_one, exp_add, hℓ]
    have e2 : (2 : ℂ) ^ ((1 - I * p) / 2) = √2 * 2 ^ (-(I * p / 2)) := by
      have := two_cpow_half_add (-(1 - I * p))
      rw [show -((-(1 - I * p) + 1) / 2) = -(I * p / 2) by ring,
        show -(-(1 - I * p) / 2) = (1 - I * p) / 2 by ring] at this
      rw [← this, mul_comm]
    have e3 : exp (γ * (1 - I * p) * I) = exp (γ * I) * exp (γ * -(I * p) * I) := by
      rw [← exp_add]; ring_nf
    calc _ = ‖-(I * r / 2) * ξ⁻¹ * (exp (ℓ * (1 - I * p)) * (2 ^ ((1 - I * p) / 2) *
          exp (γ * (1 - I * p) * I) * weberH (1 - I * p) (√2 * (exp (γ * I) * ξ))) -
        (1 - (1 - I * p) * (1 - I * p + 1) / 4 * (exp (γ * I) ^ 2 * ξ ^ 2)⁻¹))‖ := by
          congr 1
          rw [hγ, mul_inv, inv_neg, hI, e1, e2, e3]
          simp only [millerV, Matrix.cons_val_zero]
          field_simp
          linear_combination (8 * r * (1 - I * p) * (2 - I * p)) * hIs
      _ ≤ ‖-(I * r / 2) * ξ⁻¹‖ * (C' / ‖ξ‖ ^ 4) := by
        rw [norm_mul]; gcongr; exact h' ξ ℓ hℓ hξ ha
      _ = (‖-(I * r / 2)‖ * C') / ‖ξ‖ ^ 5 := by rw [norm_mul, norm_inv]; field_simp
      _ ≤ (C + ‖-(I * r / 2)‖ * C') / ‖ξ‖ ^ 5 := by gcongr; linarith
      _ = _ := by
        rw [Real.rpow_neg hpos.le, Real.rpow_ofNat, Real.norm_of_nonneg (by positivity),
          div_eq_mul_inv]
  · calc _ = ‖exp (ℓ * (-(I * p))) * (2 ^ (-(I * p) / 2) * exp (γ * -(I * p) * I) *
          weberH (-(I * p)) (√2 * (exp (γ * I) * ξ))) -
        (1 - -(I * p) * (-(I * p) + 1) / 4 * (exp (γ * I) ^ 2 * ξ ^ 2)⁻¹)‖ := by
          congr 1
          rw [hγ, mul_inv, inv_neg, hI, neg_div (2 : ℂ) (I * p)]
          simp only [millerV, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          linear_combination (p * (1 - I * p) / 4 * (ξ ^ 2)⁻¹) * hIs
      _ ≤ C / ‖ξ‖ ^ 4 := h ξ ℓ hℓ hξ ha
      _ ≤ (C + ‖-(I * r / 2)‖ * C') / ‖ξ‖ ^ 4 := by
        gcongr; nlinarith [norm_nonneg (-(I * r / 2))]
      _ = _ := by
        rw [Real.rpow_neg hpos.le, Real.rpow_ofNat, Real.norm_of_nonneg (by positivity),
          div_eq_mul_inv]

/-- The first terms of the expansion at infinity. -/
noncomputable def millerExpansion (p r s ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + ξ⁻¹ • !![0, -(I * r / 2); I * s / 2, 0] +
    (ξ ^ 2)⁻¹ • !![-(p * (1 + I * p) / 4), 0; 0, -(p * (1 - I * p) / 4)] +
    (ξ ^ 3)⁻¹ • !![0, -(r * (1 - I * p) * (2 - I * p) / 8); -(s * (1 + I * p) * (2 + I * p) / 8), 0]

private theorem exp_sheet_sq : exp (((5 * π / 4 : ℝ) : ℂ) * I) ^ 2 = I ∧
    exp ((π / 4 : ℝ) * I) ^ 2 = I ∧ exp ((-(3 * π / 4) : ℝ) * I) ^ 2 = I ∧
    exp ((3 * π / 4 : ℝ) * I) ^ 2 = -I ∧ exp ((-(π / 4) : ℝ) * I) ^ 2 = -I ∧
    exp ((-(5 * π / 4) : ℝ) * I) ^ 2 = -I := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := exp_angles
  rw [a1, a2, a3, a4, a5, a6]
  have h := exp_quarter_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h
  · exact h
  · linear_combination h
  · linear_combination I ^ 2 * h + I * I_sq
  · linear_combination I ^ 2 * h + I * I_sq
  · linear_combination I ^ 2 * h + I * I_sq

theorem millerSheet_sq (k : Fin 5) : exp ((millerSheet k).1 * I) ^ 2 = I ∧
    exp ((millerSheet k).2 * I) ^ 2 = -I := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := exp_sheet_sq
  fin_cases k
  exacts [⟨a1, a4⟩, ⟨a2, a4⟩, ⟨a2, a5⟩, ⟨a3, a5⟩, ⟨a3, a6⟩]

theorem millerSheet_arg (k : Fin 5) {z : ℂ}
    (hz : arg z ∈ Ioo (sectorLo millerAngle k) (millerAngle k)) :
    |(millerSheet k).1 + arg z| ≤ π / 2 ∧ |(millerSheet k).2 + arg z| ≤ π / 2 := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := hz
  simp only [abs_le]
  fin_cases k
  · change -π < arg z at h1
    change arg z < -(3 * π / 4) at h2
    change (_ ≤ 5 * π / 4 + _ ∧ 5 * π / 4 + _ ≤ _) ∧ _ ≤ 3 * π / 4 + _ ∧ 3 * π / 4 + _ ≤ _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · change -(3 * π / 4) < arg z at h1
    change arg z < -(π / 4) at h2
    change (_ ≤ π / 4 + _ ∧ π / 4 + _ ≤ _) ∧ _ ≤ 3 * π / 4 + _ ∧ 3 * π / 4 + _ ≤ _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · change -(π / 4) < arg z at h1
    change arg z < π / 4 at h2
    change (_ ≤ π / 4 + _ ∧ π / 4 + _ ≤ _) ∧ _ ≤ -(π / 4) + _ ∧ -(π / 4) + _ ≤ _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · change π / 4 < arg z at h1
    change arg z < 3 * π / 4 at h2
    change (_ ≤ -(3 * π / 4) + _ ∧ -(3 * π / 4) + _ ≤ _) ∧ _ ≤ -(π / 4) + _ ∧ -(π / 4) + _ ≤ _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · change 3 * π / 4 < arg z at h1
    change arg z < π at h2
    change (_ ≤ -(3 * π / 4) + _ ∧ -(3 * π / 4) + _ ≤ _) ∧
      _ ≤ -(5 * π / 4) + _ ∧ -(5 * π / 4) + _ ≤ _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **The expansion at infinity**, entry by entry: the error is `O(ξ⁻⁴)` on the diagonal and
`O(ξ⁻⁵)` off the diagonal. -/
theorem millerP_entry_isBigO (p r s : ℂ) (i j : Fin 2) :
    (fun ξ ↦ (millerP p r s ξ * (millerRight p ξ)⁻¹ - millerExpansion p r s ξ) i j)
      =O[cobounded ℂ ⊓ 𝓟 (millerJumpData p τp τm).contourᶜ]
        fun ξ ↦ ‖ξ‖ ^ (if i = j then (-4 : ℝ) else -5) := by
  refine millerAngle_isSectorAngles.isBigO_atInfinity (fun _ ↦ rfl) fun k ↦ ?_
  obtain ⟨C, hC⟩ := exists_millerU_bound p s (millerSheet_sq k).1
  obtain ⟨C', hC'⟩ := exists_millerV_bound p r (millerSheet_sq k).2
  refine ⟨max C C', fun z hz hk ↦ ?_⟩
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  obtain ⟨h1, h2⟩ := millerSheet_arg k hk
  have hπ := Real.pi_pos
  obtain ⟨u0, u1⟩ := hC z (log z) (exp_log h0) hz (by rw [log_im]; linarith)
  obtain ⟨v0, v1⟩ := hC' z (log z) (exp_log h0) hz (by rw [log_im]; linarith)
  rw [← cpow_def_of_ne_zero h0] at u0 u1 v0 v1
  rw [millerP_isSectorial p r s k z h0 hk, millerRight_inv h0]
  have hm : ∀ t : ℝ, C * ‖t‖ ≤ max C C' * ‖t‖ := fun t ↦ by gcongr; exact le_max_left _ _
  have hm' : ∀ t : ℝ, C' * ‖t‖ ≤ max C C' * ‖t‖ := fun t ↦ by gcongr; exact le_max_right _ _
  match i, j with
  | 0, 0 =>
    refine (le_of_eq ?_).trans (u0.trans (hm _))
    congr 1; simp [millerMat, millerExpansion]; ring
  | 0, 1 =>
    refine (le_of_eq ?_).trans (v0.trans (hm' _))
    congr 1; simp [millerMat, millerExpansion]; ring
  | 1, 0 =>
    refine (le_of_eq ?_).trans (u1.trans (hm _))
    congr 1; simp [millerMat, millerExpansion]; ring
  | 1, 1 =>
    refine (le_of_eq ?_).trans (v1.trans (hm' _))
    congr 1; simp [millerMat, millerExpansion]; ring

/-- **The expansion at infinity** with an error `O(ξ⁻⁴)`. -/
theorem millerP_isBigO (p r s : ℂ) :
    (fun ξ ↦ millerP p r s ξ * (millerRight p ξ)⁻¹ - millerExpansion p r s ξ)
      =O[(millerRHP p τp τm).atInfinity] fun ξ ↦ ‖ξ‖ ^ (-4 : ℝ) := by
  refine isBigO_matrix fun i j ↦ (millerP_entry_isBigO (τp := τp) (τm := τm) p r s i j).trans ?_
  split_ifs
  · exact isBigO_refl _ _
  · exact (isLittleO_norm_rpow (by norm_num) inf_le_left).isBigO

/-! ### Existence and uniqueness -/

theorem millerP_isSolution (h : MillerCoeff p τp τm r s) :
    (millerRHP p τp τm).IsSolution (millerP p r s) where
  differentiableOn := (millerP_isSectorial p r s).differentiableOn millerAngle_isSectorAngles
    (fun _ ↦ rfl) fun k z _ _ ↦ differentiable_millerMat _ _ _ _ _ z
  hasJump := millerP_hasJump h
  localBehavior := (millerP_isSectorial p r s).isBigO_one millerAngle_isSectorAngles
    (fun _ ↦ rfl) fun k ↦ (differentiable_millerMat _ _ _ _ _).continuous.continuousAt
  isBigO := by
    have hl : (millerRHP p τp τm).atInfinity ≤ cobounded ℂ := inf_le_left
    have hn : ∀ (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ), 1 ≤ n → (fun z : ℂ ↦ (z ^ n)⁻¹ • A)
        =O[(millerRHP p τp τm).atInfinity] fun z ↦ ‖z‖ ^ (-1 : ℝ) := by
      intro n A hn
      refine IsBigO.of_bound ‖A‖ ?_
      filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono hl] with z hz
      rw [norm_smul, norm_inv, norm_pow, Real.rpow_neg_one, norm_inv, norm_norm, mul_comm]
      gcongr
      exact le_self_pow₀ hz (by omega)
    have h1 := (millerP_isBigO (τp := τp) (τm := τm) p r s).trans
      (isLittleO_norm_rpow (a := -4) (b := -1) (by norm_num) hl).isBigO
    refine (((h1.add (hn 1 !![0, -(I * r / 2); I * s / 2, 0] le_rfl)).add
      (hn 2 !![-(p * (1 + I * p) / 4), 0; 0, -(p * (1 - I * p) / 4)] (by norm_num))).add
      (hn 3 !![0, -(r * (1 - I * p) * (2 - I * p) / 8);
        -(s * (1 + I * p) * (2 + I * p) / 8), 0] (by norm_num))).congr_left fun z ↦ ?_
    simp only [millerRHP, millerExpansion, inv_one, Matrix.one_mul, pow_one]
    abel

/-- **Existence and uniqueness.** The chapter only asks for the limit `P ξ^(i p σ₃) → 1`. -/
theorem miller_existsUnique (h : MillerCoeff p τp τm r s) :
    (millerRHP p τp τm).IsLimitSolution (millerP p r s) ∧
      ∀ P, (millerRHP p τp τm).IsLimitSolution P →
        ∀ ξ ∈ (millerRHP p τp τm).contourᶜ, P ξ = millerP p r s ξ := by
  have hR := millerRHP_admissible p τp τm
  have h1 := (millerP_isSolution h).isLimitSolution hR fun _ ↦ rfl
  exact ⟨h1, fun P hP ↦ hR.unique_of_limit (fun _ ↦ rfl) hP h1⟩

/-- Every solution has determinant one. -/
theorem miller_det_eq_one {P : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (millerRHP p τp τm).IsLimitSolution P) :
    ∀ ξ ∈ (millerRHP p τp τm).contourᶜ, (P ξ).det = 1 :=
  (millerRHP_admissible p τp τm).det_eq_one_of_limit (fun _ ↦ rfl) h

/-! ### The differential equation -/

/-- `Q = P exp (-iξ² σ₃ / 2)`, on given sheets. -/
noncomputable def millerQ (p r s : ℂ) (γ₁ γ₂ : ℝ) (ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  millerMat p r s γ₁ γ₂ ξ * !![exp (-(I * ξ ^ 2 / 2)), 0; 0, exp (I * ξ ^ 2 / 2)]

private theorem hasDerivAt_sheet (a : ℂ) (γ : ℝ) (ξ : ℂ) :
    HasDerivAt (fun ξ ↦ weberH a (√2 * (exp (γ * I) * ξ)))
      (-a * weberH (a + 1) (√2 * (exp (γ * I) * ξ)) * (√2 * exp (γ * I))) ξ := by
  have h1 : HasDerivAt (fun ξ : ℂ ↦ (√2 : ℂ) * (exp (γ * I) * ξ)) (√2 * exp (γ * I)) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul (exp (γ * I))).const_mul (√2 : ℂ)
  exact (hasDerivAt_weberH a _).comp ξ h1

/-- **The differential equation** `Q' = B Q` with `B = [[-iξ, r], [s, iξ]]`. -/
theorem hasDerivAt_millerQ (hrs : r * s = -2 * p) {γ₁ γ₂ : ℝ} (h₁ : exp (γ₁ * I) ^ 2 = I)
    (h₂ : exp (γ₂ * I) ^ 2 = -I) (ξ : ℂ) :
    HasDerivAt (millerQ p r s γ₁ γ₂) (!![-(I * ξ), r; s, I * ξ] * millerQ p r s γ₁ γ₂ ξ) ξ := by
  have hs2 := sqrt_two_mul_self'
  have d1 : HasDerivAt (fun ξ : ℂ ↦ exp (-(I * ξ ^ 2 / 2)))
      (exp (-(I * ξ ^ 2 / 2)) * -(I * ξ)) ξ := by
    have := ((((hasDerivAt_id ξ).pow 2).const_mul I).div_const 2).neg.cexp
    refine this.congr_deriv ?_
    simp; ring
  have d2 : HasDerivAt (fun ξ : ℂ ↦ exp (I * ξ ^ 2 / 2)) (exp (I * ξ ^ 2 / 2) * (I * ξ)) ξ := by
    have := ((((hasDerivAt_id ξ).pow 2).const_mul I).div_const 2).cexp
    refine this.congr_deriv ?_
    simp; ring
  have r1 := weberH_recurrence (I * p) (√2 * (exp (γ₁ * I) * ξ))
  have r2 := weberH_recurrence (-(I * p)) (√2 * (exp (γ₂ * I) * ξ))
  rw [add_comm (I * p) 1, add_comm (I * p) 2] at r1
  rw [show -(I * p) + 1 = 1 - I * p by ring, show -(I * p) + 2 = 2 - I * p by ring] at r2
  have a1 := hasDerivAt_sheet (I * p) γ₁ ξ
  have a2 := hasDerivAt_sheet (1 + I * p) γ₁ ξ
  have a3 := hasDerivAt_sheet (1 - I * p) γ₂ ξ
  have a4 := hasDerivAt_sheet (-(I * p)) γ₂ ξ
  rw [add_comm (I * p) 1] at a1
  rw [show 1 + I * p + 1 = 2 + I * p by ring] at a2
  rw [show 1 - I * p + 1 = 2 - I * p by ring] at a3
  rw [show -(I * p) + 1 = 1 - I * p by ring] at a4
  refine hasDerivAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    have := (a1.const_mul (2 ^ (I * p / 2) * exp (γ₁ * (I * p) * I))).mul d1
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    · simp only [millerQ, millerMat, millerU, millerV, Matrix.mul_fin_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (-(I / 2) * (2 ^ (I * p / 2) * exp (γ₁ * (I * p) * I)) * (√2 *
        exp (γ₁ * I)) *
        weberH (1 + I * p) (√2 * (exp (γ₁ * I) * ξ)) * exp (-(I * ξ ^ 2 / 2))) * hrs
    · simp [millerQ, millerMat, millerU, Matrix.mul_apply]
  | 0, 1 =>
    have := (a3.const_mul (-(I * r / 2) * (√2 * exp (γ₂ * I)) *
      (2 ^ (-(I * p / 2)) * exp (γ₂ * -(I * p) * I)))).mul d2
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    · simp only [millerQ, millerMat, millerU, millerV, Matrix.mul_fin_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (-r * (2 ^ (-(I * p / 2)) * exp (γ₂ * -(I * p) * I)) * exp (I *
        ξ ^ 2 / 2)) * r2 +
        (I * r / 2 * (1 - I * p) * (2 ^ (-(I * p / 2)) * exp (γ₂ * -(I * p) * I)) *
          weberH (2 - I * p) (√2 * (exp (γ₂ * I) * ξ)) * exp (I * ξ ^ 2 / 2)) *
            (exp (γ₂ * I) ^ 2 * hs2 + 2 * h₂) -
        (r * (2 ^ (-(I * p / 2)) * exp (γ₂ * -(I * p) * I)) * exp (I * ξ ^ 2 / 2)) *
          ((1 - I * p) * weberH (2 - I * p) (√2 * (exp (γ₂ * I) * ξ)) +
            √2 * exp (γ₂ * I) * ξ * weberH (1 - I * p) (√2 * (exp (γ₂ * I) * ξ))) * I_sq
    · simp [millerQ, millerMat, millerV, Matrix.mul_apply]
  | 1, 0 =>
    have := (a2.const_mul (I * s / 2 * (√2 * exp (γ₁ * I)) *
      (2 ^ (I * p / 2) * exp (γ₁ * (I * p) * I)))).mul d1
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    · simp only [millerQ, millerMat, millerU, millerV, Matrix.mul_fin_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (-s * (2 ^ (I * p / 2) * exp (γ₁ * (I * p) * I)) * exp (-(I *
        ξ ^ 2 / 2))) * r1 -
        (I * s / 2 * (1 + I * p) * (2 ^ (I * p / 2) * exp (γ₁ * (I * p) * I)) *
          weberH (2 + I * p) (√2 * (exp (γ₁ * I) * ξ)) * exp (-(I * ξ ^ 2 / 2))) *
            (exp (γ₁ * I) ^ 2 * hs2 + 2 * h₁) -
        (s * (2 ^ (I * p / 2) * exp (γ₁ * (I * p) * I)) * exp (-(I * ξ ^ 2 / 2))) *
          ((1 + I * p) * weberH (2 + I * p) (√2 * (exp (γ₁ * I) * ξ)) +
            √2 * exp (γ₁ * I) * ξ * weberH (1 + I * p) (√2 * (exp (γ₁ * I) * ξ))) * I_sq
    · simp [millerQ, millerMat, millerU, Matrix.mul_apply]
  | 1, 1 =>
    have := (a4.const_mul (2 ^ (-(I * p / 2)) * exp (γ₂ * -(I * p) * I))).mul d2
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    · simp only [millerQ, millerMat, millerU, millerV, Matrix.mul_fin_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination ((I / 2) * (2 ^ (-(I * p / 2)) * exp (γ₂ * -(I * p) * I)) * (√2 *
        exp (γ₂ * I)) *
        weberH (1 - I * p) (√2 * (exp (γ₂ * I) * ξ)) * exp (I * ξ ^ 2 / 2)) * hrs
    · simp [millerQ, millerMat, millerV, Matrix.mul_apply]

end RiemannHilbert
