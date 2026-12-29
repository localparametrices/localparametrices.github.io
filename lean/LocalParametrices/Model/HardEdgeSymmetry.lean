module

public import LocalParametrices.Model.HardEdge

/-!
# The connection matrix and the symplectic symmetry of the hard-edge tacnode problem

* `IsHtacConn.isSolution`: for `-1/2 < Re ν` the model problem does not depend on the choice of the
  connection matrix `A`, nor of the constant `c`.
* `IsHtacConn.re_nu`: then also the hypothesis on `ν` of the theorems on the Lax pair holds.
* `htac_inv_transpose`: `M(ζ; -l) = K M(ζ; l)⁻ᵀ K⁻¹`, the symplectic symmetry.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

variable {φ₁ φ₂ r₁ r₂ : ℝ} {ν c c' s₁ s₂ l : ℂ} {A A' : Matrix (Fin 4) (Fin 4) ℂ}
  {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}

theorem ModelRHP.IsSolution.of_localBehavior {n ι : Type*} [Fintype n] [DecidableEq n]
    {R : ModelRHP n ι} {Ψ : ℂ → Matrix n n ℂ} (h : R.IsSolution Ψ) {b : (ℂ → Matrix n n ℂ) → Prop}
    (hb : b Ψ) : ({ R with localBehavior := b } : ModelRHP n ι).IsSolution Ψ :=
  ⟨h.differentiableOn, h.hasJump, hb, h.isBigO⟩

/-! ### Two connection matrices -/

set_option linter.flexible false in
/-- In the exceptional case there is a logarithm. -/
theorem IsHtacConn.ne_zero (hA : IsHtacConn ν c A) (h : exp (2 * π * ν * I) = -1) : c ≠ 0 := by
  rintro rfl
  have e1 := exp_mul_exp_neg (π * ν * I)
  rw [exp_two_pi_mul] at h
  have e5 : exp (π * ν * I) = -exp (-(π * ν * I)) := by
    linear_combination exp (-(π * ν * I)) * h - exp (π * ν * I) * e1
  have h1 : tacBlock (htacHalf ν 0) (htacHalf ν 0) = exp (-(π * ν * I)) • 1 := by
    rw [htacHalf, e5]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tacBlock]
  have hu : IsUnit A.det := by rw [hA.det]; exact isUnit_one
  have h2 := congrArg (fun X ↦ A⁻¹ * X) hA.conj
  beta_reduce at h2
  rw [h1, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hu,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] at h2
  have h3 := congr_fun (congr_fun h2 1) 0
  simp [htacHAux] at h3

/-- `G` with the upper right block multiplied by `x`, and without the lower left block. -/
def htacTrans (G : Matrix (Fin 4) (Fin 4) ℂ) (x : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![G 0 0, G 0 1, x * G 0 2, x * G 0 3; G 1 0, G 1 1, x * G 1 2, x * G 1 3;
    0, 0, G 2 2, G 2 3; 0, 0, G 3 2, G 3 3]

set_option linter.flexible false in
/-- The quotient of two connection matrices is triangular. -/
theorem IsHtacConn.quotient (hA : IsHtacConn ν c A) (hA' : IsHtacConn ν c' A')
    {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : G * A = A') :
    (G 2 0 = 0 ∧ G 2 1 = 0 ∧ G 3 0 = 0 ∧ G 3 1 = 0) ∧
    (c' * G 2 2 = c * G 0 0 ∧ c' * G 2 3 = c * G 0 1 ∧ c' * G 3 2 = c * G 1 0 ∧
      c' * G 3 3 = c * G 1 1) ∧
    (exp (2 * π * ν * I) = -1 ∨ G 0 2 = 0 ∧ G 0 3 = 0 ∧ G 1 2 = 0 ∧ G 1 3 = 0) := by
  have hu : IsUnit A.det := by rw [hA.det]; exact isUnit_one
  have h1 : G * tacBlock (htacHalf ν c) (htacHalf ν c) =
      tacBlock (htacHalf ν c') (htacHalf ν c') * G := by
    have h2 := hA'.conj
    rw [← hG, Matrix.mul_assoc, hA.conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h2
    have h3 := congrArg (fun X ↦ X * A⁻¹) h2
    beta_reduce at h3
    rwa [Matrix.mul_assoc _ A, Matrix.mul_assoc _ A, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
      Matrix.mul_one] at h3
  have H : ∀ i j, (G * tacBlock (htacHalf ν c) (htacHalf ν c)) i j =
      (tacBlock (htacHalf ν c') (htacHalf ν c') * G) i j := fun i j ↦ by rw [h1]
  have e1 := exp_mul_exp_neg (π * ν * I)
  have hv : exp (-(π * ν * I)) ≠ 0 := exp_ne_zero _
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  by_cases h : exp (2 * π * ν * I) = -1
  · have hc := hA.ne_zero h
    have hc' := hA'.ne_zero h
    rw [exp_two_pi_mul] at h
    have e5 : exp (π * ν * I) = -exp (-(π * ν * I)) := by
      linear_combination exp (-(π * ν * I)) * h - exp (π * ν * I) * e1
    simp only [htacHalf, e5] at H
    set v := exp (-(π * ν * I))
    have k1 : ∀ x : ℂ, π * I * c' * v * x = 0 → x = 0 := fun x hx ↦
      (mul_eq_zero.1 hx).resolve_left (mul_ne_zero (mul_ne_zero hπ hc') hv)
    have k2 : ∀ x y : ℂ, π * I * v * (c' * x - c * y) = 0 → c' * x = c * y := fun x y hx ↦
      sub_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left (mul_ne_zero hπ hv))
    have a1 := H 0 0
    have a2 := H 0 1
    have a3 := H 1 0
    have a4 := H 1 1
    have b1 := H 0 2
    have b2 := H 0 3
    have b3 := H 1 2
    have b4 := H 1 3
    simp [tacBlock, Matrix.mul_apply, Fin.sum_univ_four] at a1 a2 a3 a4 b1 b2 b3 b4
    refine ⟨⟨k1 _ ?_, k1 _ ?_, k1 _ ?_, k1 _ ?_⟩, ⟨k2 _ _ ?_, k2 _ _ ?_, k2 _ _ ?_, k2 _ _ ?_⟩,
      .inl (by rw [exp_two_pi_mul, h])⟩
    · linear_combination a1
    · linear_combination a2
    · linear_combination a3
    · linear_combination a4
    · linear_combination b1
    · linear_combination b2
    · linear_combination b3
    · linear_combination b4
  · obtain rfl : c = 0 := hA.log.resolve_right h
    obtain rfl : c' = 0 := hA'.log.resolve_right h
    rw [exp_two_pi_mul] at h
    simp only [htacHalf] at H
    set v := exp (-(π * ν * I))
    set w := exp (π * ν * I)
    have h0 : w + v ≠ 0 := fun h3 ↦ h (by linear_combination w * h3 - e1)
    have k1 : ∀ x : ℂ, (w + v) * x = 0 → x = 0 := fun x hx ↦ (mul_eq_zero.1 hx).resolve_left h0
    have a1 := H 2 0
    have a2 := H 2 1
    have a3 := H 3 0
    have a4 := H 3 1
    have b1 := H 0 2
    have b2 := H 0 3
    have b3 := H 1 2
    have b4 := H 1 3
    simp [tacBlock, Matrix.mul_apply, Fin.sum_univ_four] at a1 a2 a3 a4 b1 b2 b3 b4
    refine ⟨⟨k1 _ ?_, k1 _ ?_, k1 _ ?_, k1 _ ?_⟩, by simp, .inr ⟨k1 _ ?_, k1 _ ?_, k1 _ ?_,
      k1 _ ?_⟩⟩
    · linear_combination a1
    · linear_combination a2
    · linear_combination a3
    · linear_combination a4
    · linear_combination -b1
    · linear_combination -b2
    · linear_combination -b3
    · linear_combination -b4

set_option linter.flexible false in
theorem htacPow_mul_trans {G : Matrix (Fin 4) (Fin 4) ℂ}
    (h1 : G 2 0 = 0 ∧ G 2 1 = 0 ∧ G 3 0 = 0 ∧ G 3 1 = 0)
    (h2 : c' * G 2 2 = c * G 0 0 ∧ c' * G 2 3 = c * G 0 1 ∧ c' * G 3 2 = c * G 1 0 ∧
      c' * G 3 3 = c * G 1 1) (ℓ : ℂ) :
    htacPow ν c' ℓ * G = htacTrans G (exp (ν * ℓ) ^ 2) * htacPow ν c ℓ := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := h2
  have e1 := exp_mul_exp_neg (ν * ℓ)
  have e2 : ∀ x : ℂ, exp (ν * ℓ) ^ 2 * x * exp (-(ν * ℓ)) = exp (ν * ℓ) * x := fun x ↦ by
    linear_combination (exp (ν * ℓ) * x) * e1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [htacPow, tacBlock, logPow, htacTrans, Matrix.mul_apply, Fin.sum_univ_four, a1, a2, a3,
      a4, e2] <;> first
    | ring1
    | linear_combination (exp (ν * ℓ) * ℓ) * b1
    | linear_combination (exp (ν * ℓ) * ℓ) * b2
    | linear_combination (exp (ν * ℓ) * ℓ) * b3
    | linear_combination (exp (ν * ℓ) * ℓ) * b4

set_option linter.flexible false in
/-- In the exceptional case `2 ν` is a positive integer. -/
theorem exists_two_mul_eq (h : exp (2 * π * ν * I) = -1) (hν : -(1 / 2) < ν.re) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 * ν = n := by
  have h1 : exp (2 * π * ν * I) = exp (π * I) := by rw [h, exp_pi_mul_I]
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h1
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have h2 : 2 * ν = (1 + 2 * m : ℤ) := by
    refine mul_left_cancel₀ hπ ?_
    push_cast
    linear_combination hm
  have h3 : (-1 : ℝ) < (1 + 2 * m : ℤ) := by
    have h4 := congrArg re h2
    rw [intCast_re] at h4
    rw [← h4]
    simp
    linarith
  have h4 : (-1 : ℤ) < 1 + 2 * m := by exact_mod_cast h3
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 1 + 2 * m by omega)
  exact ⟨n, by omega, by rw [h2, hn, Int.cast_natCast]⟩

/-- The hypothesis on `ν` of the theorems on the Lax pair holds for `-1/2 < Re ν`. -/
theorem IsHtacConn.re_nu (hA : IsHtacConn ν c A) (hν : -(1 / 2) < ν.re) :
    c = 0 ∨ 1 ≤ 2 * ν.re := by
  refine hA.log.imp_right fun h ↦ ?_
  obtain ⟨n, h1, h2⟩ := exists_two_mul_eq h hν
  have h3 := congrArg re h2
  rw [natCast_re, two_mul, add_re, ← two_mul] at h3
  rw [h3]
  exact_mod_cast h1

/-- In the exceptional case `ζ^(2ν)` is a power with a natural exponent. -/
theorem exists_exp_sq_eq_pow (h : exp (2 * π * ν * I) = -1) (hν : -(1 / 2) < ν.re) :
    ∃ n : ℕ, ∀ z : ℂ, z ≠ 0 → exp (ν * Complex.log z) ^ 2 = z ^ n := by
  obtain ⟨n, -, h2⟩ := exists_two_mul_eq h hν
  refine ⟨n, fun z hz ↦ ?_⟩
  rw [← exp_natCast_mul, show ((2 : ℕ) : ℂ) * (ν * Complex.log z) = (2 * ν) * Complex.log z by
    push_cast; ring, h2, exp_natCast_mul, exp_log hz]

/-- Local forms with different connection matrices differ by a holomorphic factor on the left. -/
theorem IsHtacConn.exists_factor (hA : IsHtacConn ν c A) (hA' : IsHtacConn ν c' A')
    (hν : -(1 / 2) < ν.re) : ∃ E : ℂ → Matrix (Fin 4) (Fin 4) ℂ, Differentiable ℂ E ∧
      ∀ (P : Matrix (Fin 4) (Fin 4) ℂ) (z : ℂ), z ≠ 0 →
        htacPow ν c' (Complex.log z) * (A' * P) =
          E z * (htacPow ν c (Complex.log z) * (A * P)) := by
  have hu : IsUnit A.det := by rw [hA.det]; exact isUnit_one
  have hG : A' * A⁻¹ * A = A' := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  set G := A' * A⁻¹
  obtain ⟨h1, h2, h3⟩ := hA.quotient hA' hG
  have key : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ z : ℂ, z ≠ 0 → htacTrans G (exp (ν * Complex.log z) ^ 2) = htacTrans G (f z) := by
    rcases h3 with h3 | ⟨a1, a2, a3, a4⟩
    · obtain ⟨n, hn⟩ := exists_exp_sq_eq_pow h3 hν
      exact ⟨fun z ↦ z ^ n, differentiable_pow n, fun z hz ↦ by rw [hn z hz]⟩
    · exact ⟨fun _ ↦ 0, differentiable_const _, fun z _ ↦ by simp [htacTrans, a1, a2, a3, a4]⟩
  obtain ⟨f, hf, h4⟩ := key
  refine ⟨fun z ↦ htacTrans G (f z), fun z ↦ differentiableWithinAt_univ.1
    (ModelRHP.differentiableWithinAt_matrix fun i j ↦ differentiableWithinAt_univ.2 ?_),
    fun P z hz ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> first
      | exact differentiableAt_const _
      | exact (hf z).mul_const _
  · beta_reduce
    nth_rw 1 [← hG]
    rw [← h4 z hz, Matrix.mul_assoc G, ← Matrix.mul_assoc _ G, htacPow_mul_trans h1 h2]
    simp only [Matrix.mul_assoc]

theorem IsHtacConn.hasLocalForm (hA : IsHtacConn ν c A) (hA' : IsHtacConn ν c' A')
    (hν : -(1 / 2) < ν.re) (hφ : IsTacAngles φ₁ φ₂)
    (h : HasLocalForm (htacLocal φ₁ φ₂ ν c A) Ψ (htacData φ₁ φ₂ ν).contour 0) :
    HasLocalForm (htacLocal φ₁ φ₂ ν c' A') Ψ (htacData φ₁ φ₂ ν).contour 0 := by
  obtain ⟨E, hE, h1⟩ := hA'.exists_factor hA hν
  obtain ⟨H, hH, h2⟩ := h
  refine ⟨fun z ↦ H z * E z, hH.mono fun z hz ↦ hz.mul (hE z), ?_⟩
  filter_upwards [h2, self_mem_nhdsWithin] with z hz hz'
  obtain ⟨h0, k, hk⟩ := hφ.sector.exists_sector (D := htacData φ₁ φ₂ ν) (fun _ ↦ rfl) hz'
  rw [hz, htacLocal, htacLocal, sectorForm_isSectorial hφ.sector _ _ k z h0 hk,
    sectorForm_isSectorial hφ.sector _ _ k z h0 hk]
  beta_reduce
  rw [h1 (partialProd (htacJump ν) k) z h0]
  simp only [Matrix.mul_assoc]

/-- **The problem does not depend on the choice of the connection matrix.** -/
theorem IsHtacConn.isSolution (hA : IsHtacConn ν c A) (hA' : IsHtacConn ν c' A')
    (hν : -(1 / 2) < ν.re) (hφ : IsTacAngles φ₁ φ₂)
    (h : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution Ψ) :
    (htacRHP φ₁ φ₂ r₁ r₂ ν c' A' s₁ s₂ l).IsSolution Ψ :=
  h.of_localBehavior (b := fun Ψ ↦ HasLocalForm (htacLocal φ₁ φ₂ ν c' A') Ψ
    (htacData φ₁ φ₂ ν).contour 0)
    (hA.hasLocalForm hA' hν hφ h.localBehavior)

theorem IsHtacConn.of_conj' (h1 : A.det = 1) (h2 : c = 0 ∨ exp (2 * π * ν * I) = -1)
    (h3 : A * partialProd (htacJump ν) 5 * tacSJ = tacBlock (htacHalf ν c) (htacHalf ν c) * A) :
    IsHtacConn ν c A := by
  refine ⟨h1, h2, ?_⟩
  rw [← h3, ← htacHAux_eq (exp_mul_exp_neg _), Matrix.mul_assoc A, partialProd_five]
  rfl

/-! ### The symplectic symmetry -/

/-- `K X⁻ᵀ K⁻¹`, with the adjugate in place of the inverse. -/
noncomputable def tacInvT (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  tacK * X.adjugateᵀ * -tacK

theorem tacInvT_mul (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    tacInvT (X * Y) = tacInvT X * tacInvT Y := by
  have hK : -tacK * tacK = 1 := mul_eq_one_comm.1 tacK_mul_neg
  rw [tacInvT, tacInvT, tacInvT, Matrix.adjugate_mul_distrib, Matrix.transpose_mul]
  calc _ = tacK * X.adjugateᵀ * 1 * Y.adjugateᵀ * -tacK := by
        simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← hK]; simp only [Matrix.mul_assoc]

theorem tacInvT_eq {X : Matrix (Fin 4) (Fin 4) ℂ} {e : ℂ} (h1 : X.det = 1) (he : e * e = 1)
    (h : X * tacK * Xᵀ = e • tacK) : tacInvT X = e • X := by
  have hu : IsUnit X.det := by rw [h1]; exact isUnit_one
  have h2 : X * tacK = e • (tacK * X⁻¹ᵀ) := by
    rw [← Matrix.smul_mul, ← h, Matrix.mul_assoc _ Xᵀ, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one, Matrix.mul_one]
  have h3 : X = e • tacInvT X := by
    rw [tacInvT, ← inv_eq_adjugate_of_det h1, ← Matrix.smul_mul, ← h2, Matrix.mul_assoc,
      tacK_mul_neg, Matrix.mul_one]
  nth_rw 2 [h3]
  rw [smul_smul, he, one_smul]

theorem htacJump_symplectic (k : Fin 10) :
    htacJump ν k * tacK * (htacJump ν k)ᵀ = (1 : ℂ) • tacK := by
  rw [one_smul]
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [htacJump, htacJumpAux, tacK, Matrix.mul_apply, Fin.sum_univ_four]

theorem tacInvT_htacJump (k : Fin 10) : tacInvT (htacJump ν k) = htacJump ν k := by
  rw [tacInvT_eq (det_htacJump ν k) (one_mul 1) (htacJump_symplectic k), one_smul]

theorem tacInvT_partialProd (k : Fin 10) :
    tacInvT (partialProd (htacJump ν) k) = partialProd (htacJump ν) k := by
  induction k using Fin.induction with
  | zero =>
    change tacInvT 1 = 1
    rw [tacInvT_eq Matrix.det_one (one_mul 1) (by simp), one_smul]
  | succ j ih => rw [partialProd_succ, tacInvT_mul, ih, tacInvT_htacJump]

set_option linter.flexible false in
theorem tacBlock_symplectic (X : Matrix (Fin 2) (Fin 2) ℂ) :
    tacBlock X X * tacK * (tacBlock X X)ᵀ = X.det • tacK := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tacBlock, tacK, Matrix.mul_apply, Fin.sum_univ_four, Matrix.det_fin_two] <;> ring

theorem tacInvT_htacPow (ℓ : ℂ) : tacInvT (htacPow ν c ℓ) = htacPow ν c ℓ := by
  rw [tacInvT_eq (det_htacPow ℓ) (one_mul 1) (by rw [htacPow, tacBlock_symplectic, det_logPow]),
    one_smul]

theorem tacSJ_symplectic : tacSJ * tacK * tacSJᵀ = (-1 : ℂ) • tacK := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tacSJ, tacK, Matrix.mul_apply, Fin.sum_univ_four]

theorem det_tacSJ : tacSJ.det = 1 := by
  simp [tacSJ, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem det_htacHalf : (htacHalf ν c).det = -1 := by
  rw [htacHalf, Matrix.det_fin_two_of]
  linear_combination -exp_mul_exp_neg (π * ν * I)

theorem det_tacInvT (h : A.det = 1) : (tacInvT A).det = 1 := by
  have h1 := congrArg Matrix.det tacK_mul_neg
  rw [Matrix.det_mul, Matrix.det_one] at h1
  rw [tacInvT, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_adjugate, h,
    one_pow, mul_one, h1]

theorem IsHtacConn.invT (hA : IsHtacConn ν c A) : IsHtacConn ν c (tacInvT A) := by
  refine .of_conj' (det_tacInvT hA.det) hA.log ?_
  have h1 := congrArg tacInvT hA.conj'
  have e1 : tacInvT tacSJ = (-1 : ℂ) • tacSJ :=
    tacInvT_eq (e := -1) det_tacSJ (by norm_num) tacSJ_symplectic
  have e2 : tacInvT (tacBlock (htacHalf ν c) (htacHalf ν c)) =
      (-1 : ℂ) • tacBlock (htacHalf ν c) (htacHalf ν c) :=
    tacInvT_eq (e := -1) (by rw [det_tacBlock, det_htacHalf]; norm_num) (by norm_num)
      (by rw [tacBlock_symplectic, det_htacHalf])
  rw [tacInvT_mul, tacInvT_mul, tacInvT_mul, tacInvT_partialProd, e1, e2, Matrix.mul_smul,
    Matrix.smul_mul] at h1
  exact smul_right_injective _ (by norm_num : (-1 : ℂ) ≠ 0) h1

/-- **The symplectic symmetry** `M(ζ; -l) = K M(ζ; l)⁻ᵀ K⁻¹`. -/
theorem htac_isSolution_inv_transpose (hφ : IsTacAngles φ₁ φ₂) (hA : IsHtacConn ν c A)
    (hν : -(1 / 2) < ν.re) (h : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution Ψ) :
    (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ (-l)).IsSolution
      fun z ↦ tacK * (Ψ z).adjugateᵀ * -tacK := by
  have hz : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (htacData φ₁ φ₂ ν).contourᶜ, z ≠ 0 :=
    (eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left
  refine hA.invT.isSolution hA hν hφ ?_
  refine h.inv_transpose (htac_admissible hφ hA.det _ _ _ _ _ _ _) tacK_mul_neg rfl
    (fun k _ ↦ det_htacJump ν k) (fun k _ ↦ ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (hz.mono fun z hz ↦ ?_) (hz.mono fun z hz ↦ ?_) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl ?_
  · change htacJump ν k = tacK * (htacJump ν k)⁻¹ᵀ * -tacK
    rw [inv_eq_adjugate_of_det (det_htacJump ν k)]
    exact (tacInvT_htacJump k).symm
  · simp only [htacRHP]; exact det_tacGauge hz
  · simp only [htacRHP]; exact tacGauge_inv_transpose hz
  · obtain ⟨H, hH, h2⟩ := h.localBehavior
    refine ⟨fun z ↦ tacInvT (H z), ?_, ?_⟩
    · filter_upwards [hH] with z hz
      have h3 := (ModelRHP.differentiable_adjugate (n := Fin 4)).differentiableAt.comp z hz
      have h4 : DifferentiableAt ℂ (fun z ↦ (H z).adjugateᵀ) z :=
        differentiableWithinAt_univ.1 (ModelRHP.differentiableWithinAt_matrix fun i j ↦
          (differentiableAt_pi.1 (differentiableAt_pi.1 h3 j) i).differentiableWithinAt)
      exact ((differentiableAt_const _).mul h4).mul (differentiableAt_const _)
    · filter_upwards [h2, self_mem_nhdsWithin] with z hz hz'
      obtain ⟨h0, k, hk⟩ := hφ.sector.exists_sector (D := htacData φ₁ φ₂ ν) (fun _ ↦ rfl) hz'
      change tacInvT (Ψ z) = _
      rw [hz, tacInvT_mul, htacLocal, htacLocal,
        sectorForm_isSectorial hφ.sector _ _ k z h0 hk,
        sectorForm_isSectorial hφ.sector _ _ k z h0 hk]
      beta_reduce
      rw [tacInvT_mul, tacInvT_mul, tacInvT_htacPow, tacInvT_partialProd]

/-- **The symplectic symmetry**, as an identity for two solutions. -/
theorem htac_inv_transpose (hφ : IsTacAngles φ₁ φ₂) (hA : IsHtacConn ν c A)
    (hν : -(1 / 2) < ν.re) {Ψ' : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (h : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution Ψ)
    (h' : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ (-l)).IsSolution Ψ') {z : ℂ}
    (hz : z ∈ (htacData φ₁ φ₂ ν).contourᶜ) : Ψ' z = tacK * (Ψ z)⁻¹ᵀ * -tacK := by
  rw [inv_eq_adjugate_of_det (htac_det_eq_one hφ hA.det h z hz)]
  exact htac_unique hφ hA.det h' (htac_isSolution_inv_transpose hφ hA hν h) hz

end RiemannHilbert
