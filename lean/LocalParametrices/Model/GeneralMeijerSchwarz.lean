module

public import LocalParametrices.Model.GeneralMeijerTheorem
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Chapter 16: Schwarz reflection

`meijerPsi_schwarz`: `conj Ψ(conj ζ) = S Ψ(ζ) P`, where `S = diag ((-1) ^ j)` and where `P`
reverses the order of the columns.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics MeasureTheory
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

variable {r : ℕ}

/-! ### The function `G` -/

theorem conj_loopInt {f : ℂ → ℂ} (hf : ∀ s, conj (f (conj s)) = f s) (c : ℝ) (ℓ : ℂ) :
    conj (loopInt f c (conj ℓ)) = -loopInt f c ℓ := by
  have h1 : ∀ y, conj (loopPt c y) = loopPt c (-y) := by
    intro y
    simp only [loopPt, map_add, map_mul, conj_ofReal, conj_I, neg_sq, ofReal_neg]
    ring
  rw [loopInt, loopInt, ← integral_conj, ← integral_neg_eq_self, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  beta_reduce
  have h2 : conj (f (loopPt c (-y))) = f (loopPt c y) := by
    rw [← hf (loopPt c y), h1]
  simp only [map_mul, h2, ← exp_conj, map_neg, h1, conj_conj, map_sub, conj_I, conj_ofReal,
    map_ofNat, neg_neg, ofReal_neg]
  ring

theorem conj_meijerG {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (J : Finset ι) (ℓ : ℂ) :
    conj (meijerG b J (conj ℓ)) = meijerG b J ℓ := by
  have h1 : ∀ s, conj (meijerKernel b J (conj s)) = meijerKernel b J s := by
    intro s
    rw [meijerKernel, meijerKernel, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [← Gamma_conj, map_add, conj_ofReal, conj_conj]
    · rw [map_inv₀, ← Gamma_conj, map_sub, map_sub, conj_ofReal, conj_conj, map_one]
  rw [meijerG, map_mul, conj_loopInt h1, meijerG, map_inv₀, map_mul, map_mul, conj_I, conj_ofReal,
    map_ofNat]
  rw [mul_neg (2 * (π : ℂ)) I, inv_neg]; ring

theorem conj_two_pi_I_pow : conj ((2 * π * I) ^ r) = (-1) ^ r * (2 * π * I) ^ r := by
  rw [map_pow, map_mul, map_mul, conj_I, conj_ofReal, map_ofNat, ← mul_pow]; ring

theorem conj_meijerG0 (b : Fin (r + 1) → ℝ) (ℓ : ℂ) :
    conj (meijerG0 b (conj ℓ)) = (-1) ^ r * meijerG0 b ℓ := by
  rw [meijerG0, map_mul, conj_two_pi_I_pow, conj_meijerG, meijerG0, mul_assoc]

theorem conj_meijerSheet (b : Fin (r + 1) → ℝ) (k : Fin (r + 1)) (ℓ : ℂ) :
    conj (meijerSheet b k (conj ℓ)) = meijerSheet b k.rev ℓ := by
  have h1 : (2 * (k.rev : ℕ) - r : ℂ) = -(2 * (k : ℕ) - r) := by
    rw [Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub (Nat.lt_succ_iff.1 k.isLt)]; ring
  have h2 : conj ℓ + I * π * (2 * (k : ℕ) - r) =
      conj (ℓ + I * π * (2 * (k.rev : ℕ) - r)) := by
    rw [h1]
    simp only [map_add, map_mul, map_neg, map_sub, conj_I, conj_ofReal, map_ofNat, map_natCast]
    ring
  rw [meijerSheet, map_mul, h2, conj_meijerG, meijerSheet, ← exp_conj]
  congr 2
  rw [h1]
  simp only [map_mul, map_neg, map_sub, conj_I, conj_ofReal, map_ofNat, map_natCast]
  ring

theorem conj_meijerRho_zero (b : Fin (r + 1) → ℝ) :
    conj (meijerRho b 0 r) = (-1) ^ r * meijerRho b r r := by
  rw [meijerRho_zero, meijerRho_self b le_rfl, map_mul, ← exp_conj, ← exp_conj, ← mul_assoc,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  congr 2
  · simp only [map_mul, map_sum, conj_I, conj_ofReal]; ring
  · simp only [map_mul, map_neg, conj_I, conj_ofReal, map_natCast]; ring

/-- Reflection exchanges the two outer sectors, and reverses the columns. -/
theorem conj_meijerCol (b : Fin (r + 1) → ℝ) (s : Fin 3) (k : Fin (r + 1)) (ℓ : ℂ) :
    conj (meijerCol b s k (conj ℓ)) = meijerCol b s.rev k.rev ℓ := by
  have hm : ((-1 : ℂ) ^ r) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have h1 : conj (meijerRho b r r) = (-1) ^ r * meijerRho b 0 r := by
    have h2 := congrArg conj (conj_meijerRho_zero b)
    rw [conj_conj, map_mul, map_pow, map_neg, map_one] at h2
    rw [h2, ← mul_assoc, ← mul_pow]; simp
  fin_cases s
  · change conj ((if k = 0 then _ else _ : ℂ → ℂ) (conj ℓ)) =
      (if k.rev = Fin.last r then _ else _ : ℂ → ℂ) ℓ
    by_cases hk : k = 0
    · rw [ite_eq_left hk, ite_eq_left (by rw [hk, Fin.rev_zero])]
      rw [map_mul, conj_meijerG0, map_inv₀, conj_meijerRho_zero]
      field_simp
    · rw [ite_eq_right hk, ite_eq_right (fun h ↦ hk (by rw [← Fin.rev_rev k, h, Fin.rev_last]))]
      exact conj_meijerSheet b k ℓ
  · exact conj_meijerSheet b k ℓ
  · change conj ((if k = Fin.last r then _ else _ : ℂ → ℂ) (conj ℓ)) =
      (if k.rev = 0 then _ else _ : ℂ → ℂ) ℓ
    by_cases hk : k = Fin.last r
    · rw [ite_eq_left hk, ite_eq_left (by rw [hk, Fin.rev_last])]
      rw [map_mul, conj_meijerG0, map_inv₀, h1]
      field_simp
    · rw [ite_eq_right hk, ite_eq_right (fun h ↦ hk (by rw [← Fin.rev_rev k, h, Fin.rev_zero]))]
      exact conj_meijerSheet b k ℓ

/-! ### The matrices -/

/-- The sign matrix `diag ((-1) ^ j)`. -/
def meijerSign (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.diagonal fun j ↦ (-1) ^ (j : ℕ)

theorem meijerSign_mul_self (r : ℕ) : meijerSign r * meijerSign r = 1 := by
  rw [meijerSign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  rw [← mul_pow]; simp

theorem conj_iteratedDeriv {f g : ℂ → ℂ} (h : ∀ ℓ, conj (f (conj ℓ)) = g ℓ) (n : ℕ) (ℓ : ℂ) :
    conj (iteratedDeriv n f (conj ℓ)) = iteratedDeriv n g ℓ := by
  induction n generalizing ℓ with
  | zero => rw [iteratedDeriv_zero, iteratedDeriv_zero, h]
  | succ n ih =>
    have h1 : iteratedDeriv n g = conj ∘ iteratedDeriv n f ∘ conj := funext fun ℓ ↦ (ih ℓ).symm
    rw [iteratedDeriv_succ, iteratedDeriv_succ, h1, deriv_conj_conj]; rfl

theorem conj_meijerW (b : Fin (r + 1) → ℝ) (s : Fin 3) (ℓ : ℂ) :
    (meijerW b s (conj ℓ)).map conj = meijerSign r * (meijerW b s.rev ℓ).submatrix id Fin.rev := by
  ext j k
  rw [meijerSign, Matrix.diagonal_mul, Matrix.map_apply, Matrix.submatrix_apply]
  simp only [meijerW, meijerFrame, Matrix.of_apply, id, map_mul, map_inv₀, map_pow, conj_I,
    conj_ofReal, conj_iteratedDeriv (conj_meijerCol b s k), ← exp_conj, conj_conj]
  rw [neg_pow I]; ring

theorem conj_cyclicQ {g : ℂ} {e : ℕ → ℂ} (hg : conj g = g) (he : ∀ m, conj (e m) = e m)
    (n j : ℕ) : conj (cyclicQ r g e n j) = cyclicQ r g e n j := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    cases n with
    | zero => rw [cyclicQ_zero, map_one]
    | succ n =>
      rw [cyclicQ]
      have h1 := fun j ↦ ih n (Nat.lt_succ_self n) j
      have h2 := fun i j ↦ ih (n - i) (by omega) j
      simp only [map_add, map_sub, map_mul, map_div₀, map_neg, map_sum, map_one, map_natCast,
        map_pow, apply_ite conj, map_zero, hg, he, h1, h2]

theorem conj_meijerCoeff (b : Fin (r + 1) → ℝ) (m : ℕ) :
    conj (meijerCoeff b m) = meijerCoeff b m := by
  rw [meijerCoeff, ← Polynomial.coeff_map, Polynomial.map_prod]
  congr 1
  refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, conj_ofReal]

theorem conj_meijerC_zero (b : Fin (r + 1) → ℝ) :
    (meijerC b 0).map conj = meijerSign r * meijerC b 0 * meijerSign r := by
  ext j l
  rw [meijerSign, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
  simp only [meijerC, Matrix.of_apply, mul_zero, add_zero, pow_zero, mul_one]
  split_ifs with h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have h1 : ((-1 : ℂ) ^ (l : ℕ)) * (-1) ^ (l : ℕ) = 1 := by rw [← mul_pow]; simp
    rw [map_mul, map_pow, map_neg, conj_I, neg_neg, meijerQ,
      conj_cyclicQ (conj_ofReal _) (conj_meijerCoeff b), hd, Nat.add_sub_cancel_left, neg_pow I,
      pow_add]
    have h2 : ((-1 : ℂ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; simp
    generalize cyclicQ r _ _ _ _ = q
    linear_combination (-(I ^ d * q)) * ((-1) ^ d * (-1) ^ d * h1 + h2)
  · simp

theorem conj_inv_meijerC_zero (b : Fin (r + 1) → ℝ) :
    ((meijerC b 0)⁻¹).map conj = meijerSign r * (meijerC b 0)⁻¹ * meijerSign r := by
  have hu := isUnit_det_meijerC_zero b
  have h1 : (meijerC b 0).map conj * ((meijerC b 0)⁻¹).map conj = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : (meijerSign r * (meijerC b 0)⁻¹ * meijerSign r) * (meijerC b 0).map conj = 1 := by
    rw [conj_meijerC_zero]
    calc _ = meijerSign r * (meijerC b 0)⁻¹ * (meijerSign r * meijerSign r) * meijerC b 0 *
          meijerSign r := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [meijerSign_mul_self, Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_right _ _ hu,
          meijerSign_mul_self]
  calc _ = (meijerSign r * (meijerC b 0)⁻¹ * meijerSign r) * (meijerC b 0).map conj *
        ((meijerC b 0)⁻¹).map conj := by rw [h2, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc _ ((meijerC b 0).map conj), h1, Matrix.mul_one]

/-- **Schwarz reflection**: `conj Ψ(conj ζ) = S Ψ(ζ) P`, where `S = diag ((-1) ^ j)` and `P`
reverses the order of the columns. -/
theorem meijerPsi_schwarz {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (b : Fin (r + 1) → ℝ)
    (μ : Fin (r + 1) → ℕ) {ζ : ℂ} (hζ : ζ ∈ (meijerRHP φ b μ).contourᶜ) :
    (meijerPsi φ b (conj ζ)).map conj =
      meijerSign r * (meijerPsi φ b ζ).submatrix id Fin.rev := by
  obtain ⟨-, h2⟩ := ((meijerAngle_isSectorAngles h0 h1).mem_contour_compl
    (D := (meijerRHP φ b μ).toJumpData) (fun _ ↦ rfl)).1 hζ
  have e0 : arg ζ ≠ -φ := h2 0
  have e1 : arg ζ ≠ φ := h2 1
  have e2 : arg ζ ≠ π := h2 2
  have key : ∀ s : Fin 3, ((meijerC b 0)⁻¹ * meijerW b s (log (conj ζ))).map conj =
      meijerSign r * ((meijerC b 0)⁻¹ * meijerW b s.rev (log ζ)).submatrix id Fin.rev := by
    intro s
    have h3 : ((meijerC b 0)⁻¹ * meijerW b s.rev (log ζ)).submatrix id Fin.rev =
        (meijerC b 0)⁻¹ * (meijerW b s.rev (log ζ)).submatrix id Fin.rev := rfl
    rw [log_conj _ e2, Matrix.map_mul, conj_meijerW, conj_inv_meijerC_zero, h3]
    calc _ = meijerSign r * (meijerC b 0)⁻¹ * (meijerSign r * meijerSign r) *
          (meijerW b s.rev (log ζ)).submatrix id Fin.rev := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [meijerSign_mul_self, Matrix.mul_one, Matrix.mul_assoc]
  have h4 : arg (conj ζ) = -arg ζ := by rw [arg_conj, ite_eq_right e2]
  rw [meijerPsi, meijerPsi, h4]
  rcases lt_trichotomy (arg ζ) (-φ) with h | h | h
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h]
    exact key 2
  · exact absurd h e0
  · rw [ite_eq_right (not_lt.2 h.le)]
    rcases lt_or_gt_of_ne e1 with h5 | h5
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_left h5]
      exact key 1
    · rw [ite_eq_left (by linarith), ite_eq_right (not_lt.2 h5.le)]
      exact key 0

end RiemannHilbert
