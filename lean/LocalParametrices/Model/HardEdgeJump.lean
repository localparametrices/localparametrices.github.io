module

public import LocalParametrices.Model.TacnodeSymmetry
public import LocalParametrices.RiemannHilbert.BoundedForm
public import LocalParametrices.RiemannHilbert.LogForm

/-!
# The jumps of the hard-edge tacnode problem

* `htacJump ν`: the jumps, which contain the factors `exp (± π i ν)`. `ν = 0` gives `tacJump`.
* `IsHtacConn ν c A`: the connection matrix `A` of the first sector. It brings half of the monodromy
  to the normal form `htacHalf ν c`.
* `exists_isHtacConn`: such a matrix exists for all `ν`, with `c = 0` if `exp (2 π i ν) ≠ -1` and
  `c = 1 / π` otherwise.
-/

@[expose] public section

open Complex
open scoped Real

namespace RiemannHilbert

/-! ### The jumps -/

/-- The jumps in terms of `w = exp (π i ν)` and `v = exp (-π i ν)`. -/
def htacJumpAux (w v : ℂ) : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, 0, 1],
    !![1, -w, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, w, 1],
    !![1, 0, 0, 0; v, 1, 0, 0; 0, 0, 1, -v; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1],
    !![0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; -w, 1, 0, 0; 0, 0, 1, w; 0, 0, 0, 1],
    !![1, v, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, -v, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, 0, 1],
    !![1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0]]

/-- The jumps on the ten rays. -/
noncomputable def htacJump (ν : ℂ) : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ :=
  htacJumpAux (exp (π * ν * I)) (exp (-(π * ν * I)))

theorem det_htacJumpAux (w v : ℂ) (k : Fin 10) : (htacJumpAux w v k).det = 1 := by
  fin_cases k <;> simp [htacJumpAux, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem det_htacJump (ν : ℂ) (k : Fin 10) : (htacJump ν k).det = 1 := det_htacJumpAux _ _ k

theorem htacJump_zero (k : Fin 10) : htacJump 0 k = tacJump k := by
  fin_cases k <;> simp [htacJump, htacJumpAux, tacJump]

/-- The jumps on opposite rays. -/
theorem htacJumpAux_add (w v : ℂ) (k : Fin 10) :
    htacJumpAux w v k = tacSJ * htacJumpAux w v (k + 5) * tacSJ := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [htacJumpAux, tacSJ, Matrix.mul_apply, Fin.sum_univ_four]

theorem htacJump_add (ν : ℂ) (k : Fin 10) :
    htacJump ν k = tacSJ * htacJump ν (k + 5) * tacSJ := htacJumpAux_add _ _ k

/-! ### Half of the monodromy -/

/-- The product of the jumps in the lower half plane and on the positive axis, times `S_J`. -/
def htacHAux (w v : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-w, 0, 0, 0; 1, 0, 0, -v; 0, -1, v, -1; -1, -w, 0, v - w]

theorem htacHAux_eq {w v : ℂ} (h : w * v = 1) : htacJumpAux w v 0 * htacJumpAux w v 1 *
    htacJumpAux w v 2 * htacJumpAux w v 3 * htacJumpAux w v 4 * tacSJ = htacHAux w v := by
  have h1 : htacJumpAux w v 0 * htacJumpAux w v 1 * htacJumpAux w v 2 =
      !![1 - w * v, -w, 0, 0; v, 1, 0, 0; 0, 0, 1, -v; -v, -1, w, 1 - w * v] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [htacJumpAux, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [h1, h, sub_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [htacJumpAux, tacSJ, htacHAux, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- The normal form of half of the monodromy: `K(ζ exp (-π i)) = S K(ζ) htacHalf ν c`. -/
noncomputable def htacHalf (ν c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-(π * ν * I)), -(π * I * c) * exp (-(π * ν * I)); 0, -exp (π * ν * I)]

/-- The connection matrix of the first sector. The number `c` is the coefficient of the
logarithm. -/
structure IsHtacConn (ν c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) : Prop where
  det : A.det = 1
  log : c = 0 ∨ exp (2 * π * ν * I) = -1
  conj : A * htacHAux (exp (π * ν * I)) (exp (-(π * ν * I))) =
    tacBlock (htacHalf ν c) (htacHalf ν c) * A

theorem htacConn_iff {ν c : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ} : IsHtacConn ν c A ↔
    A.det = 1 ∧ (c = 0 ∨ exp (2 * π * ν * I) = -1) ∧
      A * htacHAux (exp (π * ν * I)) (exp (-(π * ν * I))) =
        tacBlock (htacHalf ν c) (htacHalf ν c) * A :=
  ⟨fun h ↦ ⟨h.det, h.log, h.conj⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

theorem exp_mul_exp_neg (x : ℂ) : exp x * exp (-x) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

theorem exp_two_pi_mul (ν : ℂ) : exp (2 * π * ν * I) = exp (π * ν * I) ^ 2 := by
  rw [← exp_natCast_mul]; congr 1; push_cast; ring

theorem isHtacConn_generic {ν : ℂ} (h : exp (2 * π * ν * I) ≠ -1) :
    IsHtacConn ν 0 (Matrix.diagonal ![(exp (π * ν * I) + exp (-(π * ν * I)))⁻¹,
      (exp (π * ν * I) + exp (-(π * ν * I)))⁻¹, 1, 1] *
      !![0, 1, -(exp (π * ν * I) + exp (-(π * ν * I))), 1;
        1, exp (π * ν * I), 0, -exp (-(π * ν * I)); 1, 0, 0, 0; 0, 1, 0, 1]) := by
  have e1 := exp_mul_exp_neg (π * ν * I)
  have e2 : exp (2 * π * ν * I) = exp (π * ν * I) ^ 2 := exp_two_pi_mul ν
  rw [e2] at h
  have hH : htacHalf ν 0 = !![exp (-(π * ν * I)), 0; 0, -exp (π * ν * I)] := by simp [htacHalf]
  rw [htacConn_iff, hH]
  set w := exp (π * ν * I)
  set v := exp (-(π * ν * I))
  have h0 : w + v ≠ 0 := fun h3 ↦ h (by linear_combination w * h3 - e1)
  refine ⟨?_, .inl rfl, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_diagonal]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Fin.prod_univ_succ]
    field_simp
    ring
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [htacHAux, tacBlock] <;> field_simp <;> ring1

set_option linter.flexible false in
/-- The case with a logarithm. -/
theorem isHtacConn_log {ν : ℂ} (h : exp (2 * π * ν * I) = -1) :
    IsHtacConn ν (1 / π) (exp (π / 4 * I) • !![0, 1, 1, 0; 0, 0, 1, 0;
      I * exp (π * ν * I), -(I * exp (π * ν * I)) - I, 0, -(I * exp (π * ν * I)) - I;
      0, -(I * exp (π * ν * I)), 0, -(I * exp (π * ν * I))]) := by
  have e1 := exp_mul_exp_neg (π * ν * I)
  have e2 : exp (2 * π * ν * I) = exp (π * ν * I) ^ 2 := exp_two_pi_mul ν
  have e3 : exp (π / 4 * I) ^ 4 = -1 := by
    rw [← exp_natCast_mul, ← exp_pi_mul_I]; congr 1; push_cast; ring
  rw [e2] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e5 : exp (-(π * ν * I)) = -exp (π * ν * I) := by
    linear_combination (exp (-(π * ν * I))) * h - exp (π * ν * I) * e1
  have e6 : π * I * (1 / π) = I := by field_simp
  have e4 : -(π * I * (1 / π)) * exp (-(π * ν * I)) = I * exp (π * ν * I) := by
    rw [e6, e5]; ring
  refine ⟨?_, .inr (by rw [e2, h]), ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, e3]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    linear_combination (-1) * h + exp (π * ν * I) ^ 2 * I_sq
  · rw [htacHalf, e4, e5, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    set w := exp (π * ν * I)
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [htacHAux, tacBlock] <;>
      first
        | ring1
        | linear_combination h
        | linear_combination -h
        | linear_combination I * h
        | linear_combination -I * h
        | linear_combination w ^ 2 * I_sq - h
        | linear_combination -w ^ 2 * I_sq + h
        | linear_combination w ^ 2 * I_sq
        | linear_combination -w ^ 2 * I_sq
        | linear_combination w * I_sq
        | linear_combination -w * I_sq
        | linear_combination 2 * w * I_sq + I ^ 2 * h - I_sq
        | (ring_nf; simp only [I_sq, h]; ring1)

/-- **The connection matrix exists for all `ν`.** -/
theorem exists_isHtacConn (ν : ℂ) : ∃ c A, IsHtacConn ν c A ∧
    (c ≠ 0 → exp (2 * π * ν * I) = -1) := by
  by_cases h : exp (2 * π * ν * I) = -1
  · exact ⟨_, _, isHtacConn_log h, fun _ ↦ h⟩
  · exact ⟨_, _, isHtacConn_generic h, fun h ↦ absurd rfl h⟩

variable {ν c : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ}

theorem partialProd_mk (J : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ) (j : ℕ) (hj : j + 1 < 10) :
    partialProd J ⟨j + 1, hj⟩ = partialProd J ⟨j, by omega⟩ * J ⟨j, by omega⟩ := rfl

theorem partialProd_succ {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (J : Fin (n + 1) → Matrix m m ℂ) (j : Fin n) :
    partialProd J j.succ = partialProd J j.castSucc * J j.castSucc := rfl

theorem partialProd_five (J : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ) :
    partialProd J 5 = J 0 * J 1 * J 2 * J 3 * J 4 := by
  change 1 * J 0 * J 1 * J 2 * J 3 * J 4 = _
  rw [Matrix.one_mul]

theorem IsHtacConn.conj' (hA : IsHtacConn ν c A) :
    A * partialProd (htacJump ν) 5 * tacSJ = tacBlock (htacHalf ν c) (htacHalf ν c) * A := by
  rw [← hA.conj, ← htacHAux_eq (exp_mul_exp_neg _), Matrix.mul_assoc, partialProd_five]
  rfl

/-- The connection matrices of opposite sectors. -/
theorem IsHtacConn.partialProd_add (hA : IsHtacConn ν c A) (k : Fin 5) :
    tacBlock (htacHalf ν c) (htacHalf ν c) * (A * partialProd (htacJump ν) (k.castAdd 5)) * tacSJ =
      A * partialProd (htacJump ν) (k.natAdd 5) := by
  have hS := tacSJ_mul_self
  have hJ : ∀ (k : Fin 10) (X : Matrix (Fin 4) (Fin 4) ℂ),
      X * htacJump ν k * tacSJ = X * tacSJ * htacJump ν (k + 5) := fun k X ↦ by
    rw [htacJump_add ν k]
    simp only [Matrix.mul_assoc, hS, Matrix.mul_one]
  have h0 : tacBlock (htacHalf ν c) (htacHalf ν c) * A * tacSJ =
      A * partialProd (htacJump ν) 5 := by
    rw [← hA.conj', Matrix.mul_assoc _ tacSJ, hS, Matrix.mul_one]
  have key : ∀ j : ℕ, ∀ hj : j < 5,
      tacBlock (htacHalf ν c) (htacHalf ν c) * (A * partialProd (htacJump ν) ⟨j, by omega⟩) *
        tacSJ = A * partialProd (htacJump ν) ⟨5 + j, by omega⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [show partialProd (htacJump ν) ⟨0, by omega⟩ = 1 from rfl, Matrix.mul_one]
      exact h0
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : (⟨j, by omega⟩ : Fin 10) + 5 = ⟨5 + j, by omega⟩ := by
        ext1; simp only [Fin.val_add]; change (j + 5) % 10 = 5 + j; omega
      rw [partialProd_mk _ j, show partialProd (htacJump ν) ⟨5 + (j + 1), by omega⟩ = _ from
        partialProd_mk _ (5 + j) (by omega), ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, h2,
        ← Matrix.mul_assoc A, ← h1, ← Matrix.mul_assoc]
  exact key k k.isLt

end RiemannHilbert
