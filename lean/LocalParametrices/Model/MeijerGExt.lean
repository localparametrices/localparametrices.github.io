module

public import LocalParametrices.Model.HardEdgeMeijerFormulas
public import LocalParametrices.RiemannHilbert.Gauge
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Chapters 7 & 12 (extensions): Meijer-G monodromy, Jordan blocks, 4-ray contour, and `M₁^{MB}`

* **Chapter 6 (`16-general-meijer-g`)**:
  * `mgMonodromy_eigenvalue_prod`: `λ₁ * λ₂ * λ₃ = 1` and `λ₂ * λ₃ = -ω² p⁻¹`.
  * `mgMonodromy_jordanForm`, `mgMonodromy_jordan_block`, `mgMonodromy_not_diagonalizable`:
    when `2 * α ∈ ℤ`, `M₀ = J₁ J₂ J₃` is similar to `diag(J₂(λ), -λ)`, has a rank-2
    Jordan chain vector for `λ = exp(-2πi(2α/3 + 1/6))`, and is not diagonalizable.
  * `mg4JumpData`, `mg4Psi`, `mg4Psi_hasJump`, `mgPsi_eq_mg4Psi`, `mg4_contour_jump_equiv`:
    4-ray Muttalib-Borodin contour equivalence (Remarks 12.2(iii)–(iv)) realizing all four outward
    jump matrices and showing the exact sectorwise right gauge relating the 3-ray and 4-ray models.
* **Chapter 7 (`16-general-meijer-g`)**:
  * `meijerMonodromy`: `M₀ = J₁ J₂ J₃` of size `(r + 1) × (r + 1)`.
  * `det_sub_meijerMonodromy`, `meijerMonodromy_charpoly`:
    `det (x I - M₀) = ∏ j, (x - exp (-2πi(σ + b j)))`.
  * `meijerMonodromy_eigenspace_dim_le_one`, `meijerMonodromy_minpoly_eq_charpoly`:
    `M₀` is cyclic (nonderogatory), with every eigenspace at most 1-dimensional.
  * `meijerMonodromy_resonance_iff`, `meijerMonodromy_jordan_of_resonance`,
    `meijerMonodromy_not_diagonalizable_of_resonance`, `muttalibBorodin_resonance_iff`:
    whenever `b j - b k ∈ ℤ` (`j ≠ k`) — in particular for Muttalib-Borodin whenever
    `r * α ∈ ℤ` — `M₀` develops a nontrivial Jordan block and is not diagonalizable.
  * `meijerQ_zero_one_muttalibBorodin`, `meijerM1_topRight_muttalibBorodin`:
    closed-form formula for `M₁^{MB}(α; r)` (eq. (7.3.8)).
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Polynomial
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### Part 1: Chapter 12 — Monodromy eigenvalues and Jordan block at `α ∈ (1/2)ℤ` -/

/-- Relations among the three eigenvalues of the `3 × 3` monodromy matrix `M₀`. -/
theorem mgMonodromy_eigenvalue_prod (α : ℝ) :
    let μ₁ := exp (-(2 * π * I * (2 * α / 3 + 1 / 6)))
    let μ₂ := exp (2 * π * I * (α / 3 + 1 / 3))
    let μ₃ := exp (2 * π * I * (α / 3 - 1 / 6))
    μ₁ * μ₂ * μ₃ = 1 ∧ μ₂ * μ₃ = -(mgOmega ^ 2 * exp (4 * π * I * α / 3)) := by
  refine ⟨?_, ?_⟩
  · rw [← exp_add, ← exp_add, ← exp_zero]
    congr 1; ring
  · rw [mgOmega, ← exp_natCast_mul, ← exp_add, ← exp_add, ← exp_sub_pi_mul_I]
    congr 1; push_cast; ring

/-- When `2 * α ∈ ℤ`, the `3 × 3` monodromy matrix `M₀` is explicitly similar to the Jordan
normal form `!![μ, 1, 0; 0, μ, 0; 0, 0, -μ]` with `μ = exp (-2πi(2α/3 + 1/6))`. -/
theorem mgMonodromy_jordanForm {α : ℝ} {k : ℤ} (hα : 2 * α = k) :
    let μ := exp (-(2 * π * I * (2 * α / 3 + 1 / 6)))
    ∃ P : Matrix (Fin 3) (Fin 3) ℂ, IsUnit P.det ∧
      P⁻¹ * mgMonodromy α * P = !![μ, 1, 0; 0, μ, 0; 0, 0, -μ] := by
  set p := exp (-(4 * π * I * α / 3))
  set r := -p
  set μ := exp (-(2 * π * I * (2 * α / 3 + 1 / 6)))
  have hω3 : mgOmega ^ 3 = 1 := mgOmega_pow_three
  have hω0 : mgOmega ≠ 0 := fun h ↦ by rw [h] at hω3; norm_num at hω3
  have hp3 : p ^ 3 = 1 := by
    rw [show p = exp (-(4 * π * I * α / 3)) from rfl, ← exp_natCast_mul]
    have h1 : ((3 : ℕ) : ℂ) * -(4 * π * I * α / 3) = ((-k : ℤ) : ℂ) * (2 * π * I) := by
      have hk : (2 : ℂ) * (α : ℂ) = (k : ℂ) := by exact_mod_cast hα
      push_cast; linear_combination -(2 * π * I) * hk
    rw [h1, exp_int_mul_two_pi_mul_I]
  have hr3 : r ^ 3 = -1 := by
    change (-p) ^ 3 = -1
    linear_combination -hp3
  have hpinv : exp (4 * π * I * α / 3) = r ^ 2 := by
    have h1 : exp (4 * π * I * α / 3) * p = 1 := by
      rw [show p = exp (-(4 * π * I * α / 3)) from rfl, ← exp_add, add_neg_cancel, exp_zero]
    change exp (4 * π * I * α / 3) = (-p) ^ 2
    linear_combination p ^ 2 * h1 - exp (4 * π * I * α / 3) * hp3
  have hμ : μ = mgOmega * r := by
    rw [show μ = exp (-(2 * π * I * (2 * α / 3 + 1 / 6))) from rfl, mgOmega,
      show r = -exp (-(4 * π * I * α / 3)) from rfl, mul_neg, ← exp_add, ← exp_sub_pi_mul_I]
    congr 1; ring
  let P : Matrix (Fin 3) (Fin 3) ℂ :=
    !![r, mgOmega⁻¹, -r ^ 2; 0, mgOmega⁻¹ * r, -2; 1, 0, r]
  have hdetP : P.det = -4 * mgOmega⁻¹ := by
    simp [P, Matrix.det_fin_three]
    linear_combination 2 * mgOmega⁻¹ * hr3
  have hunitP : IsUnit P.det := by
    rw [hdetP]
    exact (mul_ne_zero (by norm_num) (inv_ne_zero hω0)).isUnit
  have hmul : mgMonodromy α * P = P * !![μ, 1, 0; 0, μ, 0; 0, 0, -μ] := by
    have hp4 : p ^ 4 = p := by linear_combination p * hp3
    ext i j
    rw [mgMonodromy, hpinv, hμ]
    change (mgOmega • !![-p, 1, 0; r ^ 2, 0, 1; 1, 0, 0] * P) i j = _
    fin_cases i <;> fin_cases j <;>
      simp [P, r, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hω0] <;> ring_nf <;> simp only [hp3, hp4] <;> ring
  refine ⟨P, hunitP, ?_⟩
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunitP, Matrix.one_mul]

/-- Explicit rank-2 Jordan block properties of `mgMonodromy α` when `2 * α ∈ ℤ`:
characteristic polynomial `(x - μ)² (x + μ)`, a generalized eigenvector `v` with
`(M₀ - μ I) v ≠ 0` and `(M₀ - μ I)² v = 0`, and minimal polynomial `(x - μ)²(x + μ)`. -/
theorem mgMonodromy_jordan_block {α : ℝ} {k : ℤ} (hα : 2 * α = k) :
    let μ := exp (-(2 * π * I * (2 * α / 3 + 1 / 6)))
    (∀ x : ℂ, (x • 1 - mgMonodromy α).det = (x - μ) ^ 2 * (x + μ)) ∧
    (∃ v : Fin 3 → ℂ, (mgMonodromy α - μ • 1).mulVec v ≠ 0 ∧
      ((mgMonodromy α - μ • 1) ^ 2).mulVec v = 0) ∧
    (mgMonodromy α - μ • 1) * (mgMonodromy α + μ • 1) ≠ 0 ∧
    (mgMonodromy α - μ • 1) ^ 2 * (mgMonodromy α + μ • 1) = 0 := by
  obtain ⟨P, hP, hJ⟩ := mgMonodromy_jordanForm hα
  set μ := exp (-(2 * π * I * (2 * α / 3 + 1 / 6)))
  set J : Matrix (Fin 3) (Fin 3) ℂ := !![μ, 1, 0; 0, μ, 0; 0, 0, -μ]
  have hM : mgMonodromy α = P * J * P⁻¹ := by
    calc mgMonodromy α = (P * P⁻¹) * mgMonodromy α * (P * P⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hP, Matrix.one_mul, Matrix.mul_one]
      _ = P * (P⁻¹ * mgMonodromy α * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * J * P⁻¹ := by rw [hJ]
  have hconj : ∀ A : Matrix (Fin 3) (Fin 3) ℂ, P * A * P⁻¹ = 0 → A = 0 := fun A hA ↦ by
    calc A = (P⁻¹ * P) * A * (P⁻¹ * P) := by
          rw [Matrix.nonsing_inv_mul _ hP, Matrix.one_mul, Matrix.mul_one]
      _ = P⁻¹ * (P * A * P⁻¹) * P := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hA, Matrix.mul_zero, Matrix.zero_mul]
  have hsub : mgMonodromy α - μ • 1 = P * (J - μ • 1) * P⁻¹ := by
    rw [hM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hP]
  have hadd : mgMonodromy α + μ • 1 = P * (J + μ • 1) * P⁻¹ := by
    rw [hM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hP]
  have hsq : (mgMonodromy α - μ • 1) ^ 2 = P * (J - μ • 1) ^ 2 * P⁻¹ := by
    rw [sq, sq, hsub]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
  have hμ0 : μ ≠ 0 := exp_ne_zero _
  refine ⟨fun x ↦ ?_, ⟨P.mulVec ![0, 1, 0], ?_, ?_⟩, ?_, ?_⟩
  · have h1 : x • 1 - mgMonodromy α = P * (x • 1 - J) * P⁻¹ := by
      rw [hM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_nonsing_inv _ hP]
    rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, mul_right_comm,
      mul_comm P.det, Ring.inverse_eq_inv', inv_mul_cancel₀ hP.ne_zero, one_mul,
      Matrix.det_fin_three]
    simp [J, sq, mul_assoc]
  · intro hv
    rw [hsub, Matrix.mulVec_mulVec, Matrix.mul_assoc (P * (J - μ • 1)),
      Matrix.nonsing_inv_mul _ hP, Matrix.mul_one] at hv
    have hv' := congrArg (P⁻¹.mulVec) hv
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul,
      Matrix.mulVec_zero] at hv'
    have h0 := congrFun hv' 0
    simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
  · rw [hsq, Matrix.mulVec_mulVec, Matrix.mul_assoc (P * (J - μ • 1) ^ 2),
      Matrix.nonsing_inv_mul _ hP, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have h0 : ((J - μ • 1) ^ 2).mulVec ![0, 1, 0] = 0 := by
      ext i; fin_cases i <;>
        simp [J, sq, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
    rw [h0, Matrix.mulVec_zero]
  · intro h0
    have h1 : P * ((J - μ • 1) * (J + μ • 1)) * P⁻¹ = 0 := by
      rw [← h0, hsub, hadd]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
    have h2 := congrFun (congrFun (hconj _ h1) 0) 1
    simp [J, Matrix.mul_apply, Fin.sum_univ_three] at h2
    exact hμ0 h2
  · have h1 : (mgMonodromy α - μ • 1) ^ 2 * (mgMonodromy α + μ • 1) =
        P * ((J - μ • 1) ^ 2 * (J + μ • 1)) * P⁻¹ := by
      rw [hsq, hadd]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
    rw [h1]
    have h2 : (J - μ • 1) ^ 2 * (J + μ • 1) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [J, sq, Matrix.mul_apply, Fin.sum_univ_three]
    rw [h2, Matrix.mul_zero, Matrix.zero_mul]

/-- When `2 * α ∈ ℤ`, `mgMonodromy α` is not diagonalizable over `ℂ`. -/
theorem mgMonodromy_not_diagonalizable {α : ℝ} {k : ℤ} (hα : 2 * α = k) :
    ¬ ∃ (Q : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℂ),
      IsUnit Q.det ∧ Q⁻¹ * mgMonodromy α * Q = Matrix.diagonal d := by
  rintro ⟨Q, d, hQ, hD⟩
  obtain ⟨hchar, -, hne, -⟩ := mgMonodromy_jordan_block hα
  set μ := exp (-(2 * π * I * (2 * α / 3 + 1 / 6)))
  have hdiag_root : ∀ i : Fin 3, (d i - μ) * (d i + μ) = 0 := by
    intro i
    have h1 := hchar (d i)
    have h2 : (d i • 1 - mgMonodromy α).det = 0 := by
      have h3 : Q⁻¹ * (d i • 1 - mgMonodromy α) * Q = d i • 1 - Matrix.diagonal d := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ hQ, hD]
      have h4 : (d i • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.diagonal d).det = 0 := by
        have heq : d i • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.diagonal d =
            Matrix.diagonal fun l ↦ d i - d l := by
          ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
        rw [heq, Matrix.det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have h5 := congrArg Matrix.det h3
      rw [h4, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, mul_right_comm,
        Ring.inverse_eq_inv', inv_mul_cancel₀ hQ.ne_zero, one_mul] at h5
      exact h5
    rw [h2] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · rw [sq_eq_zero_iff.1 h, zero_mul]
    · rw [h, mul_zero]
  have hD0 : (Matrix.diagonal d - μ • 1) * (Matrix.diagonal d + μ • 1) = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp [hdiag_root i]
      · intro l _ hl; simp [Matrix.diagonal_apply, hl.symm]
      · simp
    · rw [Finset.sum_eq_zero fun l _ ↦ ?_]
      · simp
      · by_cases hil : i = l
        · subst hil; simp [hij]
        · simp [Matrix.diagonal_apply, hil]
  have hM : mgMonodromy α = Q * Matrix.diagonal d * Q⁻¹ := by
    calc mgMonodromy α = (Q * Q⁻¹) * mgMonodromy α * (Q * Q⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Q⁻¹ * mgMonodromy α * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal d * Q⁻¹ := by rw [hD]
  have hM0 : (mgMonodromy α - μ • 1) * (mgMonodromy α + μ • 1) = 0 := by
    have hs : mgMonodromy α - μ • 1 = Q * (Matrix.diagonal d - μ • 1) * Q⁻¹ := by
      rw [hM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_nonsing_inv _ hQ]
    have ha : mgMonodromy α + μ • 1 = Q * (Matrix.diagonal d + μ • 1) * Q⁻¹ := by
      rw [hM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_nonsing_inv _ hQ]
    rw [hs, ha]
    calc _ = Q * ((Matrix.diagonal d - μ • 1) * (Matrix.diagonal d + μ • 1)) * Q⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q⁻¹ Q, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
      _ = 0 := by rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
  exact hne hM0

/-! ### Part 2: Chapter 12 — 4-ray Muttalib–Borodin contour (Remarks 12.2(iii)–(iv)) -/

/-- Angles of the 4-ray Muttalib–Borodin contour (`-φ`, `0`, `φ`, `π`), for `0 < φ < π`.
Taking `φ = π / 3` gives Remark 12.2(iv) (`ℝ ∪ e^{±iπ/3} ℝ₊`); `φ = π / 2` gives the
cross contour `ℝ ∪ iℝ` of Remark 12.2(iii). -/
noncomputable def mg4Angle (φ : ℝ) : Fin 4 → ℝ := ![-φ, 0, φ, π]

theorem mg4Angle_isSectorAngles {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) :
    IsSectorAngles (mg4Angle φ) where
  strictMono := by
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> simp [mg4Angle] <;> linarith
  neg_pi_lt := by simp [mg4Angle]; linarith
  last := rfl

/-- The four outward jump matrices of the 4-ray Muttalib–Borodin contour (Remark 12.2(iv)),
listed in increasing angle order `-φ, 0, φ, π`. -/
noncomputable def mg4J (α : ℝ) : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![1, 0, 0; 1, 1, 0; 0, 0, 1],
    !![0, 1, 0; -1, 0, 0; 0, 0, 1],
    !![1, 0, 0; 1, 1, 0; 0, 0, 1],
    !![exp (-(2 * π * I * α)), 0, 0; 0, 0, 1; 0, 1, 0]]

/-- Jump data on the 4-ray Muttalib–Borodin contour. -/
noncomputable def mg4JumpData (φ : ℝ) (α : ℝ) : JumpData (Fin 3) (Fin 4) where
  ray k := Ray.ofAngle (mg4Angle φ k)
  jump k _ := mg4J α k

theorem det_mg4J_last (α : ℝ) : (mg4J α 3).det = -exp (-(2 * π * I * α)) := by
  simp [mg4J, Matrix.det_fin_three]

/-- Unprefactored Wronskian matrix `(ϑ^j f_k)` in `ℓ = log ζ`. -/
noncomputable def mg4Wronskian (f : Fin 3 → ℂ → ℂ) (ℓ : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  .of fun j k ↦ iteratedDeriv j (f k) ℓ

/-- The four sector column triples built from `g₃(e^{±2πi} ζ)`, `g₃(ζ)`,
and `-4π²i g₀(ζ)` (Remark 12.2(iv)), listed by increasing angle:
`(-π, -φ)`, `(-φ, 0)`, `(0, φ)`, `(φ, π)`. -/
noncomputable def mg4Col (α : ℝ) : Fin 4 → Fin 3 → ℂ → ℂ :=
  ![![fun ℓ ↦ -(4 * π ^ 2 * I) * mgG0 α ℓ, fun ℓ ↦ mgG3 α (ℓ + 2 * π * I), mgG3 α],
    ![fun ℓ ↦ mgG3 α (ℓ - 2 * π * I), fun ℓ ↦ mgG3 α (ℓ + 2 * π * I), mgG3 α],
    ![fun ℓ ↦ -mgG3 α (ℓ + 2 * π * I), fun ℓ ↦ mgG3 α (ℓ - 2 * π * I), mgG3 α],
    ![fun ℓ ↦ -(4 * π ^ 2 * I) * mgG0 α ℓ, fun ℓ ↦ mgG3 α (ℓ - 2 * π * I), mgG3 α]]

/-- The unprefactored 4-ray Muttalib–Borodin Wronskian matrix. -/
noncomputable def mg4Psi (φ : ℝ) (α : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if arg ζ < -φ then mg4Wronskian (mg4Col α 0) (log ζ)
  else if arg ζ < 0 then mg4Wronskian (mg4Col α 1) (log ζ)
  else if arg ζ < φ then mg4Wronskian (mg4Col α 2) (log ζ)
  else mg4Wronskian (mg4Col α 3) (log ζ)

private theorem differentiable_mgG0 (α : ℝ) : Differentiable ℂ (mgG0 α) :=
  differentiable_meijerG _ _

private theorem differentiable_mgG3 (α : ℝ) : Differentiable ℂ (mgG3 α) :=
  differentiable_meijerG _ _

private theorem differentiable_mg4Col (α : ℝ) (s : Fin 4) (k : Fin 3) :
    Differentiable ℂ (mg4Col α s k) := by
  fin_cases s <;> fin_cases k
  · exact (differentiable_mgG0 α).const_mul _
  · exact (differentiable_mgG3 α).comp (differentiable_id.add_const _)
  · exact differentiable_mgG3 α
  · exact (differentiable_mgG3 α).comp (differentiable_id.sub_const _)
  · exact (differentiable_mgG3 α).comp (differentiable_id.add_const _)
  · exact differentiable_mgG3 α
  · exact ((differentiable_mgG3 α).comp (differentiable_id.add_const _)).neg
  · exact (differentiable_mgG3 α).comp (differentiable_id.sub_const _)
  · exact differentiable_mgG3 α
  · exact (differentiable_mgG0 α).const_mul _
  · exact (differentiable_mgG3 α).comp (differentiable_id.sub_const _)
  · exact differentiable_mgG3 α

private theorem differentiable_mg4Wronskian {f : Fin 3 → ℂ → ℂ}
    (hf : ∀ k, Differentiable ℂ (f k)) :
    Differentiable ℂ (mg4Wronskian f) := fun z ↦
  (ModelRHP.differentiableWithinAt_matrix (s := univ) fun j k ↦
    (hasDerivAt_iteratedDeriv (hf k) j z).differentiableAt.differentiableWithinAt
  ).differentiableAt univ_mem

private theorem mg4Wronskian_eq_mul {f f' : Fin 3 → ℂ → ℂ}
    (hf : ∀ k, Differentiable ℂ (f k)) {A : Matrix (Fin 3) (Fin 3) ℂ}
    (h : ∀ m ℓ, f' m ℓ = ∑ l, f l ℓ * A l m) (ℓ : ℂ) :
    mg4Wronskian f' ℓ = mg4Wronskian f ℓ * A := by
  ext j m
  have h1 : iteratedDeriv j (f' m) ℓ = ∑ l, iteratedDeriv j (f l) ℓ * A l m := by
    have h2 : f' m = fun ℓ ↦ ∑ l, A l m * f l ℓ := funext fun ℓ ↦ by
      rw [h]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [h2, iteratedDeriv_fun_sum fun l _ ↦ (contDiff_const.mul (hf l).contDiff).contDiffAt]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [iteratedDeriv_const_mul_field, mul_comm]
  simp only [mg4Wronskian, Matrix.mul_apply, Matrix.of_apply]
  exact h1

private theorem mgG0_sub_two_pi {α : ℝ} (hα : -1 < α) (ℓ : ℂ) :
    mgG0 α (ℓ - 2 * π * I) = exp (-(2 * π * I * α)) * mgG0 α ℓ := by
  have hb := (isMeijerParam_muttalibBorodin (r := 2) hα).lt
  rw [muttalibBorodin_two] at hb
  have h1 := meijerG_singleton_sub hb ℓ
  simpa [mgG0] using h1

private theorem mg4Wronskian_jumps {α : ℝ} (hα : -1 < α) (ℓ : ℂ) :
    mg4Wronskian (mg4Col α 1) ℓ = mg4Wronskian (mg4Col α 0) ℓ * mg4J α 0 ∧
    mg4Wronskian (mg4Col α 2) ℓ = mg4Wronskian (mg4Col α 1) ℓ * mg4J α 1 ∧
    mg4Wronskian (mg4Col α 3) ℓ = mg4Wronskian (mg4Col α 2) ℓ * mg4J α 2 ∧
    mg4Wronskian (mg4Col α 0) (ℓ - 2 * π * I) = mg4Wronskian (mg4Col α 3) ℓ * mg4J α 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine mg4Wronskian_eq_mul (differentiable_mg4Col α 0) (fun m ℓ ↦ ?_) ℓ
    have hc := mgG3_connection α ℓ
    fin_cases m <;> simp [mg4Col, mg4J, Fin.sum_univ_three]
    linear_combination hc
  · refine mg4Wronskian_eq_mul (differentiable_mg4Col α 1) (fun m ℓ ↦ ?_) ℓ
    fin_cases m <;> simp [mg4Col, mg4J, Fin.sum_univ_three]
  · refine mg4Wronskian_eq_mul (differentiable_mg4Col α 2) (fun m ℓ ↦ ?_) ℓ
    have hc := mgG3_connection α ℓ
    fin_cases m <;> simp [mg4Col, mg4J, Fin.sum_univ_three]
    linear_combination -hc
  · have hshift : mg4Wronskian (mg4Col α 0) (ℓ - 2 * π * I) =
        mg4Wronskian (fun k x ↦ mg4Col α 0 k (x - 2 * π * I)) ℓ := by
      ext j k
      simp only [mg4Wronskian, Matrix.of_apply]
      rw [show (fun x ↦ mg4Col α 0 k (x - 2 * π * I)) =
        fun x ↦ mg4Col α 0 k (x + -(2 * π * I)) by rfl,
        iteratedDeriv_comp_add_const, sub_eq_add_neg]
    rw [hshift]
    refine mg4Wronskian_eq_mul (differentiable_mg4Col α 3) (fun m ℓ ↦ ?_) ℓ
    fin_cases m <;> simp [mg4Col, mg4J, Fin.sum_univ_three]
    rw [mgG0_sub_two_pi hα]; ring

/-- **4-ray Muttalib–Borodin contour jumps** (Remark 12.2(iv)): for every `0 < φ < π`
(in particular `φ = π / 3` and `φ = π / 2`) and `α > -1`, `mg4Psi φ α` realizes all four
outward jump matrices on `(-φ, 0, φ, π)`. -/
theorem mg4Psi_hasJump {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) {α : ℝ} (hα : -1 < α) :
    (mg4JumpData φ α).HasJump (mg4Psi φ α) := by
  let mg4Log : Fin 4 → ℂ → ℂ :=
    ![fun ζ ↦ log (-ζ) - π * I, log, log, fun ζ ↦ log (-ζ) + π * I]
  let piece : Fin 4 → ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
    fun s ζ ↦ mg4Wronskian (mg4Col α s) (mg4Log s ζ)
  have hsec : IsSectorial (mg4Angle φ) (mg4Psi φ α) piece := by
    intro k z hz ⟨ha, hb⟩
    fin_cases k
    · change arg z < -φ at hb
      rw [mg4Psi, ite_eq_left hb]
      change mg4Wronskian (mg4Col α 0) (log z) = mg4Wronskian (mg4Col α 0) (log (-z) - π * I)
      rw [log_neg_of_neg (by linarith)]
    · change -φ < arg z at ha; change arg z < 0 at hb
      rw [mg4Psi, ite_eq_right (by linarith), ite_eq_left hb]; rfl
    · change 0 < arg z at ha; change arg z < φ at hb
      rw [mg4Psi, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hb]; rfl
    · change φ < arg z at ha
      rw [mg4Psi, ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith)]
      change mg4Wronskian (mg4Col α 3) (log z) = mg4Wronskian (mg4Col α 3) (log (-z) + π * I)
      rw [log_neg_of_pos hz (by linarith)]
  have hdiff : ∀ (s : Fin 4) {ζ : ℂ}, DifferentiableAt ℂ (mg4Log s) ζ →
      DifferentiableAt ℂ (piece s) ζ := fun s ζ h ↦
    ((differentiable_mg4Wronskian (differentiable_mg4Col α s)) _).comp ζ h
  have hπ := Real.pi_pos
  have hneg_log : ∀ {ζ : ℂ}, arg ζ ≠ 0 →
      DifferentiableAt ℂ (fun w ↦ log (-w)) ζ := fun h ↦
    differentiableAt_id.fun_neg.clog (neg_mem_slitPlane h)
  refine hsec.hasJump (mg4Angle_isSectorAngles h0 h1) (fun _ ↦ rfl)
    (fun k z hz hk ↦ (hdiff k ?_).continuousAt)
    (fun j z hz hj ↦ (hdiff _ ?_).continuousAt)
    (fun z hz h ↦ (hdiff _ ?_).continuousAt)
    (fun j z hz hj ↦ ?_) (fun z hz h ↦ ?_)
  · fin_cases k
    · change arg z = -φ at hk
      exact (hneg_log (by linarith)).sub_const _
    · change arg z = 0 at hk
      exact differentiableAt_log (mem_slitPlane_of_arg hz (by linarith))
    · change arg z = φ at hk
      exact differentiableAt_log (mem_slitPlane_of_arg hz (by linarith))
    · change arg z = π at hk
      exact (hneg_log (by linarith)).add_const _
  · fin_cases j
    · change arg z = -φ at hj
      exact differentiableAt_log (mem_slitPlane_of_arg hz (by linarith))
    · change arg z = 0 at hj
      exact differentiableAt_log (mem_slitPlane_of_arg hz (by linarith))
    · change arg z = φ at hj
      exact (hneg_log (by linarith)).add_const _
  · exact (hneg_log (by linarith)).sub_const _
  · fin_cases j
    · change arg z = -φ at hj
      change mg4Wronskian (mg4Col α 1) (log z) =
        mg4Wronskian (mg4Col α 0) (log (-z) - π * I) * mg4J α 0
      rw [log_neg_of_neg (by linarith)]
      exact (mg4Wronskian_jumps hα (log z)).1
    · change arg z = 0 at hj
      exact (mg4Wronskian_jumps hα (log z)).2.1
    · change arg z = φ at hj
      change mg4Wronskian (mg4Col α 3) (log (-z) + π * I) =
        mg4Wronskian (mg4Col α 2) (log z) * mg4J α 2
      rw [log_neg_of_pos hz (by linarith)]
      exact (mg4Wronskian_jumps hα (log z)).2.2.1
  · change mg4Wronskian (mg4Col α 0) (log (-z) - π * I) =
      mg4Wronskian (mg4Col α 3) (log (-z) + π * I) * mg4J α 3
    have e : log (-z) - π * I = (log (-z) + π * I) - 2 * π * I := by ring
    rw [e]
    exact (mg4Wronskian_jumps hα (log (-z) + π * I)).2.2.2

/-- Piecewise-constant right-transition matrix `K_4(φ, α, ζ)` relating the 3-ray solution
`mgPsi α` to the 4-ray Wronskian `mg4Psi φ α` for any `0 < φ < 2 * π / 3`. -/
noncomputable def mg4K (φ : ℝ) (α : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let qp := exp (2 * π * I * α / 3)
  let qm := exp (-(2 * π * I * α / 3))
  if arg ζ < -(2 * π / 3) then !![-qp, 0, 0; 0, 0, -qm; 0, 1, 0]
  else if arg ζ < -φ then !![-qp, 0, 0; -qp, 0, -qm; 0, 1, 0]
  else if arg ζ < 0 then !![-qp, 0, 0; 0, 0, -qm; 0, 1, 0]
  else if arg ζ < φ then !![0, 0, qm; -qp, 0, 0; 0, 1, 0]
  else if arg ζ < 2 * π / 3 then !![0, 0, qm; -qp, 0, -qm; 0, 1, 0]
  else !![0, 0, qm; -qp, 0, 0; 0, 1, 0]

/-- Exact transformation between the 3-ray solution `mgPsi α` and the 4-ray Wronskian
`mg4Psi φ α` for any `0 < φ < 2 * π / 3` (including `φ = π / 3` and `φ = π / 2`). -/
theorem mgPsi_eq_mg4Psi {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 2 * π / 3) (α : ℝ) (ζ : ℂ) :
    mgPsi α ζ = ((2 * π : ℂ)⁻¹ * exp ((1 / 6 - α / 3) * log ζ)) •
      ((mgC0 α)⁻¹ * Matrix.diagonal ![1, -I, 1] * mg4Psi φ α ζ * mg4K φ α ζ) := by
  have hW : ∀ (f g : Fin 3 → ℂ → ℂ) (K : Matrix (Fin 3) (Fin 3) ℂ),
      (∀ k, Differentiable ℂ (g k)) →
      (∀ m ℓ, f m ℓ = ∑ l, g l ℓ * K l m) →
      (mgC0 α)⁻¹ * mgWronskian α f (log ζ) =
        ((2 * π : ℂ)⁻¹ * exp ((1 / 6 - α / 3) * log ζ)) •
          ((mgC0 α)⁻¹ * Matrix.diagonal ![1, -I, 1] * mg4Wronskian g (log ζ) * K) := by
    intro f g K hg hfg
    have h1 : mgWronskian α f (log ζ) =
        ((2 * π : ℂ)⁻¹ * exp ((1 / 6 - α / 3) * log ζ)) •
          (Matrix.diagonal ![1, -I, 1] * mg4Wronskian f (log ζ)) := by
      ext j k
      rw [mgWronskian, Matrix.of_apply, Matrix.smul_apply, Matrix.diagonal_mul, mg4Wronskian,
        Matrix.of_apply, smul_eq_mul]
      ring
    rw [h1, mg4Wronskian_eq_mul hg hfg, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  rw [mgPsi, mg4Psi, mg4K]
  by_cases c1 : arg ζ < -(2 * π / 3)
  · rw [ite_eq_left c1, ite_eq_left (by linarith : arg ζ < -φ), ite_eq_left c1]
    refine hW _ _ _ (differentiable_mg4Col α 0) fun m ℓ ↦ ?_
    fin_cases m <;> simp [mgCol, mgU, mg4Col, Fin.sum_univ_three] <;> ring
  · by_cases c2 : arg ζ < -φ
    · rw [ite_eq_right c1, ite_eq_left (by linarith : arg ζ < 2 * π / 3),
        ite_eq_left c2, ite_eq_right c1, ite_eq_left c2]
      refine hW _ _ _ (differentiable_mg4Col α 0) fun m ℓ ↦ ?_
      have hc := mgG3_connection α ℓ
      fin_cases m <;> simp [mgCol, mgU, mg4Col, Fin.sum_univ_three]
      · linear_combination -exp (2 * π * I * α / 3) * hc
      · ring
    · by_cases c3 : arg ζ < 0
      · rw [ite_eq_right c1, ite_eq_left (by linarith : arg ζ < 2 * π / 3),
          ite_eq_right c2, ite_eq_left c3, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
        refine hW _ _ _ (differentiable_mg4Col α 1) fun m ℓ ↦ ?_
        fin_cases m <;> simp [mgCol, mgU, mg4Col, Fin.sum_univ_three] <;> ring
      · by_cases c4 : arg ζ < φ
        · rw [ite_eq_right c1, ite_eq_left (by linarith : arg ζ < 2 * π / 3),
            ite_eq_right c2, ite_eq_right c3, ite_eq_left c4,
            ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]
          refine hW _ _ _ (differentiable_mg4Col α 2) fun m ℓ ↦ ?_
          fin_cases m <;> simp [mgCol, mgU, mg4Col, Fin.sum_univ_three] <;> ring
        · by_cases c5 : arg ζ < 2 * π / 3
          · rw [ite_eq_right c1, ite_eq_left c5,
              ite_eq_right c2, ite_eq_right c3, ite_eq_right c4,
              ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5]
            refine hW _ _ _ (differentiable_mg4Col α 3) fun m ℓ ↦ ?_
            have hc := mgG3_connection α ℓ
            fin_cases m <;> simp [mgCol, mgU, mg4Col, Fin.sum_univ_three]
            · ring
            · linear_combination exp (-(2 * π * I * α / 3)) * hc
          · rw [ite_eq_right c1, ite_eq_right c5,
              ite_eq_right c2, ite_eq_right c3, ite_eq_right c4,
              ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5]
            refine hW _ _ _ (differentiable_mg4Col α 3) fun m ℓ ↦ ?_
            fin_cases m <;> simp [mgCol, mgU, mg4Col, Fin.sum_univ_three] <;> ring

/-- Algebraic verification of the 3-ray to 4-ray contour jump transformation: the sectorwise
matrices `K` of `mg4K` cancel the jumps `mgJ1 α` (on `Σ₁`) and `mgJ3 α` (on `Σ₃`)
while generating all four Muttalib–Borodin jumps `mg4J α` on `(-φ, 0, φ, π)`. -/
theorem mg4_contour_jump_equiv (α : ℝ) :
    let qp := exp (2 * π * I * α / 3)
    let qm := exp (-(2 * π * I * α / 3))
    let K_up0 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, qm; -qp, 0, 0; 0, 1, 0]
    let K_up1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, qm; -qp, 0, -qm; 0, 1, 0]
    let K_dn0 : Matrix (Fin 3) (Fin 3) ℂ := !![-qp, 0, 0; 0, 0, -qm; 0, 1, 0]
    let K_dn1 : Matrix (Fin 3) (Fin 3) ℂ := !![-qp, 0, 0; -qp, 0, -qm; 0, 1, 0]
    let s2 := exp (2 * π * I * (1 / 6 - α / 3))
    K_up1 * mgJ1 α = K_up0 ∧
    K_dn0 * mgJ3 α = K_dn1 ∧
    K_dn1 = mg4J α 0 * K_dn0 ∧
    K_dn0 = mg4J α 1 * K_up0 ∧
    K_up0 = mg4J α 2 * K_up1 ∧
    s2 • (K_up0 * mgJ2) = mg4J α 3 * K_dn0 := by
  have hqq : exp (2 * π * I * α / 3) * exp (-(2 * π * I * α / 3)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hqp2 : exp (4 * π * I * α / 3) = exp (2 * π * I * α / 3) ^ 2 := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have hqm2 : exp (-(4 * π * I * α / 3)) = exp (-(2 * π * I * α / 3)) ^ 2 := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have hs : exp (2 * π * I * (1 / 6 - α / 3)) * mgOmega = -exp (-(2 * π * I * α / 3)) := by
    rw [mgOmega, ← exp_add, ← exp_add_pi_mul_I]; congr 1; ring
  have hqm3 : exp (-(2 * π * I * α / 3)) ^ 3 = exp (-(2 * π * I * α)) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; rw [mgJ1, hqm2]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination exp (-(2 * π * I * α / 3)) * hqq
  · ext i j; rw [mgJ3, hqp2]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination exp (2 * π * I * α / 3) * hqq
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mg4J, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mg4J, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mg4J, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; rw [mgJ2, Matrix.mul_smul, smul_smul, hs]
    fin_cases i <;> fin_cases j <;> simp [mg4J, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination exp (2 * π * I * α / 3) * hqm3 -
        exp (-(2 * π * I * α / 3)) ^ 2 * hqq
    · linear_combination hqq

/-! ### Part 3: Chapter 7 — General `(r+1)×(r+1)` monodromy eigenvalues & resonance -/

variable {r : ℕ}

/-- The general `(r + 1) × (r + 1)` monodromy matrix `M₀ = J₁ J₂ J₃`. -/
noncomputable def meijerMonodromy (b : Fin (r + 1) → ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  meijerJ1 b * meijerJ2 r * meijerJ3 b

/-- A column-companion matrix: column `0` is `u`, and column `j` (`j ≥ 1`) is `e_{j-1}`. -/
def companionCol (u : Fin (r + 1) → ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun i j ↦ if j = 0 then u i else if (i : ℕ) + 1 = j then 1 else 0

/-- The first column of `η⁻¹ M₀` for `meijerMonodromy b`. -/
noncomputable def meijerMonodromyCol (b : Fin (r + 1) → ℝ) (i : Fin (r + 1)) : ℂ :=
  meijerRho b i r / meijerRho b r r -
    if (i : ℕ) < r then meijerRho b ((i : ℕ) + 1) r / meijerRho b 0 r else 0

/-- `meijerMonodromy b` is `exp (i π r / (r + 1))` times the column-companion matrix with first
column `meijerMonodromyCol b`. -/
theorem meijerMonodromy_eq_smul_companionCol (b : Fin (r + 1) → ℝ) :
    meijerMonodromy b = exp (I * π * r / (r + 1)) • companionCol (meijerMonodromyCol b) := by
  have h1 : meijerJ1 b * Matrix.of (fun i j : Fin (r + 1) ↦ if i + 1 = j then (1 : ℂ) else 0) =
      .of fun i k : Fin (r + 1) ↦ if k = 0 then meijerRho b i r / meijerRho b r r
        else if (i : ℕ) + 1 = k then 1 else 0 := by
    ext i k
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have hsum : ∀ l : Fin (r + 1), l + 1 = k ↔ l = k - 1 := fun l ↦ eq_sub_iff_add_eq.symm
    simp only [hsum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [meijerJ1, Matrix.of_apply]
    by_cases hk : k = 0
    · subst hk
      have hlast : (0 : Fin (r + 1)) - 1 = Fin.last r := by
        rw [sub_eq_iff_eq_add, Fin.last_add_one]
      rw [hlast, ite_eq_left rfl, ite_eq_left rfl]
    · obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 hk
      have hpred : m.succ - 1 = m.castSucc := by
        rw [sub_eq_iff_eq_add, Fin.coeSucc_eq_succ]
      have hne : m.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last m).ne
      rw [hpred, ite_eq_right hne, ite_eq_right (Fin.succ_ne_zero m)]
      have hiff : (i = m.castSucc) ↔ (i : ℕ) + 1 = (m.succ : ℕ) := by
        rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
      simp [hiff]
  rw [meijerMonodromy, meijerJ2, Matrix.mul_smul, Matrix.smul_mul, h1]
  congr 1
  ext i j
  rw [Matrix.mul_apply, companionCol, Matrix.of_apply]
  by_cases hj : j = 0
  · subst hj
    rw [ite_eq_left rfl, Fin.sum_univ_succ]
    simp only [meijerJ3, Matrix.of_apply, ite_true, Fin.succ_ne_zero, ite_false, mul_one]
    rw [meijerMonodromyCol, sub_eq_add_neg]
    congr 1
    by_cases hi : (i : ℕ) < r
    · rw [ite_eq_left hi]
      rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin r)]
      · simp
      · intro l _ hl
        have hne : (i : ℕ) ≠ (l : ℕ) := fun h ↦ hl (Fin.ext h.symm)
        simp [hne]
      · simp
    · rw [ite_eq_right hi, neg_zero]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : (i : ℕ) ≠ (l : ℕ) := by have := l.isLt; omega
      simp [hne]
  · rw [ite_eq_right hj]
    simp only [meijerJ3, Matrix.of_apply, hj, ite_false, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Characteristic determinant of a column-companion matrix:
`det (x I - companionCol u) = x^{r+1} - ∑_{i=0}^r u_i x^{r - i}`. -/
theorem det_sub_companionCol : ∀ {r : ℕ} (u : Fin (r + 1) → ℂ) (x : ℂ),
    (x • 1 - companionCol u).det =
      x ^ (r + 1) - ∑ i : Fin (r + 1), u i * x ^ (r - (i : ℕ))
  | 0, u, x => by
    simp [companionCol]
  | r + 1, u, x => by
    set M := x • (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ) - companionCol u
    rw [Matrix.det_succ_row M (Fin.last (r + 1))]
    have hrow : ∀ j : Fin (r + 2), j ≠ 0 → j ≠ Fin.last (r + 1) →
        M (Fin.last (r + 1)) j = 0 := by
      intro j hj0 hjl
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        companionCol, Matrix.of_apply, hj0, ite_false]
      rw [ite_eq_right hjl.symm, mul_zero, ite_eq_right (by
        rw [Fin.val_last]; have := j.isLt; omega), sub_zero]
    have h0ne : (0 : Fin (r + 2)) ≠ Fin.last (r + 1) := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [Finset.sum_eq_add (0 : Fin (r + 2)) (Fin.last (r + 1)) h0ne
      (fun j _ ⟨hj0, hjl⟩ ↦ by rw [hrow j hj0 hjl, mul_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    -- Term `j = 0`: the `(last, 0)` minor is lower-triangular with `-1` on the diagonal
    have hM0 : M (Fin.last (r + 1)) 0 = -u (Fin.last (r + 1)) := by
      simp [M, companionCol, h0ne.symm]
    have hsub0 : (M.submatrix (Fin.last (r + 1)).succAbove (0 : Fin (r + 2)).succAbove).det =
        (-1 : ℂ) ^ (r + 1) := by
      rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
      · calc ∏ i : Fin (r + 1),
              (M.submatrix (Fin.last (r + 1)).succAbove
                (0 : Fin (r + 2)).succAbove).transpose i i
            = ∏ _i : Fin (r + 1), (-1 : ℂ) := Finset.prod_congr rfl fun i _ ↦ by
              simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Fin.succAbove_last,
                Fin.succAbove_zero, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
                smul_eq_mul, companionCol, Matrix.of_apply, Fin.succ_ne_zero, ite_false]
              have hne : i.castSucc ≠ i.succ := by
                intro h; have h' := congrArg Fin.val h
                rw [Fin.val_castSucc, Fin.val_succ] at h'; omega
              have hval : (i.castSucc : ℕ) + 1 = (i.succ : ℕ) := by
                rw [Fin.val_castSucc, Fin.val_succ]
              rw [ite_eq_right hne, mul_zero, ite_eq_left hval, zero_sub]
          _ = (-1 : ℂ) ^ (r + 1) := by simp
      · intro i j (hij : j < i)
        simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Fin.succAbove_last,
          Fin.succAbove_zero, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, companionCol, Matrix.of_apply, Fin.succ_ne_zero, ite_false]
        have hij' : (j : ℕ) < (i : ℕ) := hij
        have h1 : j.castSucc ≠ i.succ := by
          intro h; have h' := congrArg Fin.val h
          rw [Fin.val_castSucc, Fin.val_succ] at h'; omega
        have h2 : (j.castSucc : ℕ) + 1 ≠ (i.succ : ℕ) := by
          rw [Fin.val_castSucc, Fin.val_succ]; omega
        rw [ite_eq_right h1, mul_zero, ite_eq_right h2, sub_zero]
    -- Term `j = last`: the `(last, last)` minor is the `r`-case of `companionCol`
    have hMl : M (Fin.last (r + 1)) (Fin.last (r + 1)) = x := by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul,
        mul_one, companionCol, Matrix.of_apply, h0ne.symm, ite_false]
      rw [ite_eq_right (by rw [Fin.val_last]; omega), sub_zero]
    have hsubl : M.submatrix (Fin.last (r + 1)).succAbove (Fin.last (r + 1)).succAbove =
        x • 1 - companionCol (fun i : Fin (r + 1) ↦ u i.castSucc) := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, M, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, companionCol, Matrix.of_apply]
      have h1 : i.castSucc = j.castSucc ↔ i = j := Fin.castSucc_inj
      have h2 : j.castSucc = 0 ↔ j = 0 := by rw [← Fin.castSucc_zero, Fin.castSucc_inj]
      simp only [h1, h2, Fin.val_castSucc]
    rw [hM0, hsub0, hMl, hsubl, det_sub_companionCol (fun i : Fin (r + 1) ↦ u i.castSucc) x,
      Fin.val_last, Fin.val_zero, add_zero]
    have hsign1 : (-1 : ℂ) ^ (r + 1) * -u (Fin.last (r + 1)) * (-1) ^ (r + 1) =
        -u (Fin.last (r + 1)) := by
      have : ((-1 : ℂ) ^ (r + 1)) * (-1) ^ (r + 1) = 1 := by rw [← mul_pow]; simp
      linear_combination -u (Fin.last (r + 1)) * this
    have hsign2 : (-1 : ℂ) ^ (r + 1 + (r + 1)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hsum : x * ∑ i : Fin (r + 1), u i.castSucc * x ^ (r - (i : ℕ)) =
        ∑ i : Fin (r + 1), u i.castSucc * x ^ (r + 1 - (i : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.isLt
      rw [show r + 1 - (i : ℕ) = (r - (i : ℕ)) + 1 by omega, pow_succ]
      ring
    rw [hsign1, hsign2, one_mul, mul_sub, hsum]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc]
    ring

private theorem esymm_map_const_mul (α : ℂ) (t : Multiset ℂ) (k : ℕ) :
    (t.map (α * ·)).esymm k = α ^ k * t.esymm k := by
  rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map,
    ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun u hu ↦ ?_
  have hcard : u.card = k := (Multiset.mem_powersetCard.1 hu).2
  simp only [Function.comp_apply]
  have hprod : ∀ (v : Multiset ℂ), (v.map (α * ·)).prod = α ^ v.card * v.prod := by
    intro v
    induction v using Multiset.induction_on with
    | empty => simp
    | cons a v ih => simp [ih, pow_succ]; ring
  rw [hprod, hcard]

/-- **Eigenvalues of the general `(r + 1) × (r + 1)` monodromy matrix `M₀ = J₁ J₂ J₃`**:
`det (x I - M₀) = ∏_{j=0}^r (x - exp (-2πi(σ + b_j)))`. -/
theorem det_sub_meijerMonodromy (b : Fin (r + 1) → ℝ) (x : ℂ) :
    (x • 1 - meijerMonodromy b).det =
      ∏ j : Fin (r + 1), (x - exp (-(2 * π * I * (meijerSigma b + b j)))) := by
  set η : ℂ := exp (I * π * r / (r + 1))
  have hη0 : η ≠ 0 := exp_ne_zero _
  have hc0 : meijerRho b 0 r ≠ 0 := meijerRho_zero_ne_zero b r
  have hcr : meijerRho b r r ≠ 0 := meijerRho_self_ne_zero b le_rfl
  -- Pull out `η` and evaluate the companion determinant
  have hdet : (x • 1 - meijerMonodromy b).det =
      η ^ (r + 1) * ((x * η⁻¹) • 1 - companionCol (meijerMonodromyCol b)).det := by
    rw [meijerMonodromy_eq_smul_companionCol]
    have h1 := Matrix.det_smul ((x * η⁻¹) • 1 - companionCol (meijerMonodromyCol b)) η
    rw [Fintype.card_fin, smul_sub, smul_smul, mul_comm η (x * η⁻¹), mul_assoc,
      inv_mul_cancel₀ hη0, mul_one] at h1
    exact h1
  rw [hdet, det_sub_companionCol, mul_sub, Finset.mul_sum]
  have hpow1 : η ^ (r + 1) * (x * η⁻¹) ^ (r + 1) = x ^ (r + 1) := by
    rw [mul_pow, ← mul_assoc, mul_comm (η ^ (r + 1)), mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hη0, one_pow, mul_one]
  have hterm : ∀ i : Fin (r + 1),
      η ^ (r + 1) * (meijerMonodromyCol b i * (x * η⁻¹) ^ (r - (i : ℕ))) =
        (meijerRho b i r / meijerRho b r r * η ^ ((i : ℕ) + 1) * x ^ (r - (i : ℕ))) -
          if (i : ℕ) < r then
            meijerRho b ((i : ℕ) + 1) r / meijerRho b 0 r *
              η ^ ((i : ℕ) + 1) * x ^ (r - (i : ℕ))
          else 0 := by
    intro i
    have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.isLt
    have hηp : η ^ (r + 1) * (η⁻¹) ^ (r - (i : ℕ)) = η ^ ((i : ℕ) + 1) := by
      generalize (i : ℕ) = m at hi ⊢
      rw [show r + 1 = (m + 1) + (r - m) by omega, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hη0, one_pow, mul_one]
    rw [meijerMonodromyCol, mul_pow]
    split_ifs with h
    · linear_combination
        (meijerRho b i r / meijerRho b r r * x ^ (r - (i : ℕ)) -
          meijerRho b ((i : ℕ) + 1) r / meijerRho b 0 r * x ^ (r - (i : ℕ))) * hηp
    · linear_combination (meijerRho b i r / meijerRho b r r * x ^ (r - (i : ℕ))) * hηp
  rw [hpow1, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib]
  -- Reindex the second sum and factor as `(x - η c₀/cᵣ) * ∑ (c_k/c₀) η^k x^{r-k}`
  have hfac : x ^ (r + 1) -
      ((∑ i : Fin (r + 1),
          meijerRho b i r / meijerRho b r r * η ^ ((i : ℕ) + 1) * x ^ (r - (i : ℕ))) -
        ∑ i : Fin (r + 1),
          if (i : ℕ) < r then
            meijerRho b ((i : ℕ) + 1) r / meijerRho b 0 r *
              η ^ ((i : ℕ) + 1) * x ^ (r - (i : ℕ))
          else 0) =
      (x - η * meijerRho b 0 r / meijerRho b r r) *
        ∑ k : Fin (r + 1),
          meijerRho b k r / meijerRho b 0 r * η ^ (k : ℕ) * x ^ (r - (k : ℕ)) := by
    have hs1 : x * ∑ k : Fin (r + 1),
          meijerRho b k r / meijerRho b 0 r * η ^ (k : ℕ) * x ^ (r - (k : ℕ)) =
        x ^ (r + 1) + ∑ i : Fin (r + 1),
          if (i : ℕ) < r then
            meijerRho b ((i : ℕ) + 1) r / meijerRho b 0 r *
              η ^ ((i : ℕ) + 1) * x ^ (r - (i : ℕ))
          else 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.val_zero, div_self hc0, one_mul, pow_zero,
        one_mul, Nat.sub_zero, Fin.val_last, ite_eq_right (lt_irrefl r), add_zero, mul_add,
        ← pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (k : ℕ) < r := k.isLt
      rw [Fin.val_castSucc, Fin.val_succ, ite_eq_left hk]
      have he : r - (k : ℕ) = (r - ((k : ℕ) + 1)) + 1 := by omega
      rw [he, pow_succ]; ring
    have hs2 : (η * meijerRho b 0 r / meijerRho b r r) *
          ∑ k : Fin (r + 1),
            meijerRho b k r / meijerRho b 0 r * η ^ (k : ℕ) * x ^ (r - (k : ℕ)) =
        ∑ k : Fin (r + 1),
          meijerRho b k r / meijerRho b r r * η ^ ((k : ℕ) + 1) * x ^ (r - (k : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]; field_simp [hc0, hcr]
    rw [sub_mul, hs1, hs2]; ring
  rw [hfac]
  -- Match the first factor `x - exp(-2πi(σ + b₀))`
  have hfirst : η * meijerRho b 0 r / meijerRho b r r =
      exp (-(2 * π * I * (meijerSigma b + b 0))) := by
    have hconst := meijerJ2_const' b
    rw [div_eq_iff hcr, ← hconst]
    have e : exp (-(2 * π * I * (meijerSigma b + b 0))) *
        (exp (2 * π * I * meijerSigma b) * exp (2 * π * I * b 0)) = 1 := by
      rw [← exp_add, ← exp_add, ← exp_zero]; congr 1; ring
    linear_combination -(η * meijerRho b 0 r) * e
  -- Match the second factor with `∏_{j ∈ tailSet r r} (x - exp(-2πi(σ + b_j)))`
  have hsecond : ∑ k : Fin (r + 1),
        meijerRho b k r / meijerRho b 0 r * η ^ (k : ℕ) * x ^ (r - (k : ℕ)) =
      ∏ j ∈ tailSet r r, (x - exp (-(2 * π * I * (meijerSigma b + b j)))) := by
    set α : ℂ := exp (-(2 * π * I * meijerSigma b))
    have hshift : exp (2 * π * I * meijerShift b) * η = α := by
      have hc := meijerJ2_const b
      have hα : α * exp (2 * π * I * meijerSigma b) = 1 := by
        rw [← exp_add, neg_add_cancel, exp_zero]
      linear_combination α * hc - exp (2 * π * I * meijerShift b) * η * hα
    have hcoeff : ∀ k : ℕ, meijerRho b k r / meijerRho b 0 r * η ^ k =
        (-1) ^ k * α ^ k * expEsymm b (tailSet r r) k := by
      intro k
      rw [meijerRho, meijerRho_zero]
      have hratio : exp (I * π * (2 * k - r) * meijerShift b) /
          exp (-(I * π * r * meijerShift b)) = exp (2 * π * I * meijerShift b) ^ k := by
        rw [← exp_natCast_mul, ← exp_sub]; congr 1; ring
      have hE0 : exp (I * π * ∑ j ∈ tailSet r r, (b j : ℂ)) ≠ 0 := exp_ne_zero _
      have hS0 : exp (-(I * π * r * meijerShift b)) ≠ 0 := exp_ne_zero _
      calc (-1) ^ k * exp (I * π * ∑ j ∈ tailSet r r, (b j : ℂ)) *
              expEsymm b (tailSet r r) k *
            exp (I * π * (2 * k - r) * meijerShift b) /
            (exp (I * π * ∑ j ∈ tailSet r r, (b j : ℂ)) *
              exp (-(I * π * r * meijerShift b))) *
            η ^ k
          = (-1) ^ k * expEsymm b (tailSet r r) k *
              (exp (I * π * (2 * k - r) * meijerShift b) /
                exp (-(I * π * r * meijerShift b))) * η ^ k := by
            field_simp [hE0, hS0]
        _ = (-1) ^ k * (exp (2 * π * I * meijerShift b) * η) ^ k *
              expEsymm b (tailSet r r) k := by
            rw [hratio, mul_pow]; ring
        _ = (-1) ^ k * α ^ k * expEsymm b (tailSet r r) k := by rw [hshift]
    set s : Multiset ℂ :=
      (tailSet r r).val.map fun j ↦ exp (-(2 * π * I * (meijerSigma b + b j)))
    have hcard : Multiset.card s = r := by
      rw [Multiset.card_map]; exact card_tailSet (Nat.le_succ r)
    have hes : ∀ k : ℕ, s.esymm k = α ^ k * expEsymm b (tailSet r r) k := by
      intro k
      have hs : s =
          ((tailSet r r).val.map fun j ↦ exp (-(2 * π * I * (b j : ℂ)))).map (α * ·) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun j _ ↦ ?_
        simp only [Function.comp_apply, α, ← exp_add]
        congr 1; ring
      rw [hs, expEsymm, esymm_map_const_mul]
    set P : Polynomial ℂ := ∏ j ∈ tailSet r r, (Polynomial.X -
      Polynomial.C (exp (-(2 * π * I * (meijerSigma b + b j)))))
    have hPeval : P.eval x =
        ∏ j ∈ tailSet r r, (x - exp (-(2 * π * I * (meijerSigma b + b j)))) := by
      simp [P, Polynomial.eval_prod]
    have hPeq : P = (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      change ((tailSet r r).val.map fun j ↦
        Polynomial.X - Polynomial.C (exp (-(2 * π * I * (meijerSigma b + b j))))).prod = _
      rw [Multiset.map_map]; rfl
    rw [← hPeval, Polynomial.eval_eq_sum_range' (n := r + 1)]
    · rw [Fin.sum_univ_eq_sum_range (fun k ↦
        meijerRho b k r / meijerRho b 0 r * η ^ k * x ^ (r - k)), ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hPcoeff : P.coeff k = (-1) ^ (r - k) * s.esymm (r - k) := by
        have h1 := Multiset.prod_X_sub_C_coeff s (k := k) (by rw [hcard]; omega)
        rw [hcard] at h1
        rw [hPeq, h1]
      have e1 : r + 1 - 1 - k = r - k := by omega
      have e2 : r - (r - k) = k := Nat.sub_sub_self hk'
      rw [e1, hcoeff, e2, hPcoeff, hes]; ring
    · have hPdeg : P.natDegree = r := by
        have h1 := Polynomial.natDegree_prod_of_monic (s := tailSet r r)
          (f := fun j ↦ Polynomial.X - Polynomial.C (exp (-(2 * π * I * (meijerSigma b + b j)))))
          (fun _ _ ↦ Polynomial.monic_X_sub_C _)
        rw [h1]
        simp [card_tailSet (Nat.le_succ r)]
      omega
  rw [hfirst, hsecond, tailSet_self,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (r + 1)))]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j; simp

/-- The characteristic polynomial of `meijerMonodromy b` factors completely over `ℂ` into
`∏ j, (X - C (exp (-2πi(σ + b j))))`. -/
theorem meijerMonodromy_charpoly (b : Fin (r + 1) → ℝ) :
    (meijerMonodromy b).charpoly =
      ∏ j : Fin (r + 1),
        (Polynomial.X - Polynomial.C (exp (-(2 * π * I * (meijerSigma b + b j))))) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← det_sub_meijerMonodromy b x, Matrix.charpoly]
  have h1 := RingHom.map_det (Polynomial.evalRingHom x) (Matrix.charmatrix (meijerMonodromy b))
  rw [Polynomial.coe_evalRingHom] at h1
  rw [h1]
  congr 1
  ext i j
  simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Every eigenspace of `meijerMonodromy b` has dimension at most `1`: any two eigenvectors with
the same eigenvalue are linearly dependent. -/
theorem meijerMonodromy_eigenspace_dim_le_one (b : Fin (r + 1) → ℝ) (μ : ℂ)
    {v w : Fin (r + 1) → ℂ} (hv : (meijerMonodromy b).mulVec v = μ • v)
    (hw : (meijerMonodromy b).mulVec w = μ • w) : w 0 • v = v 0 • w := by
  set z : Fin (r + 1) → ℂ := w 0 • v - v 0 • w
  have hz : (meijerMonodromy b).mulVec z = μ • z := by
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hv, hw, smul_sub, smul_comm μ]
  have hz0 : z 0 = 0 := by simp [z, mul_comm]
  have hall : ∀ (k : ℕ) (hk : k < r + 1), z ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hz0
    | succ k ih =>
      intro hk
      have hk0 : k < r + 1 := Nat.lt_of_succ_lt hk
      have hrow := congrFun hz ⟨k, hk0⟩
      rw [meijerMonodromy_eq_smul_companionCol, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul] at hrow
      have hmul : (companionCol (meijerMonodromyCol b)).mulVec z ⟨k, hk0⟩ =
          meijerMonodromyCol b ⟨k, hk0⟩ * z 0 + z ⟨k + 1, hk⟩ := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        simp only [companionCol, Matrix.of_apply, ite_true, Fin.succ_ne_zero, ite_false]
        congr 1
        rw [Finset.sum_eq_single (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin r)]
        · simp
        · intro l _ hl
          have hne : k ≠ (l : ℕ) := fun h ↦ hl (Fin.ext h.symm)
          simp [hne]
        · simp
      rw [hmul, hz0, mul_zero, zero_add, ih hk0, mul_zero] at hrow
      exact (mul_eq_zero.1 hrow).resolve_left (exp_ne_zero _)
  ext i
  have h1 := hall i.val i.isLt
  simpa [z, sub_eq_zero] using h1

/-- Powers of `companionCol u` act on the last standard basis vector `e_r` by shifting down:
`(companionCol u ^ k) *ᵥ e_r = e_{r - k}` for `k ≤ r`. -/
private theorem companionCol_pow_mulVec_last (u : Fin (r + 1) → ℂ) :
    ∀ k : ℕ, (hk : k ≤ r) →
      (companionCol u ^ k).mulVec (Pi.single (Fin.last r) 1) =
        Pi.single ⟨r - k, by omega⟩ 1
  | 0, _ => by
    rw [pow_zero, Matrix.one_mulVec]; rfl
  | k + 1, hk => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, companionCol_pow_mulVec_last u k (by omega)]
    ext i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨r - k, by omega⟩ : Fin (r + 1))]
    · simp only [Pi.single_eq_same, mul_one, companionCol, Matrix.of_apply]
      have hne : (⟨r - k, by omega⟩ : Fin (r + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [ite_eq_right hne, Pi.single_apply]
      by_cases hi : i = ⟨r - (k + 1), by omega⟩
      · subst hi
        have hval : r - (k + 1) + 1 = r - k := by omega
        rw [ite_eq_left hval, ite_eq_left rfl]
      · rw [ite_eq_right hi, ite_eq_right]
        intro h; apply hi; ext; dsimp only at h ⊢; omega
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp

/-- `meijerMonodromy b` is cyclic (nonderogatory): for every nonzero polynomial `p` of
degree `≤ r`, `p(M₀) *ᵥ e_r ≠ 0`. -/
theorem meijerMonodromy_aeval_ne_zero (b : Fin (r + 1) → ℝ) {p : Polynomial ℂ} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ r) :
    (Polynomial.aeval (meijerMonodromy b) p).mulVec (Pi.single (Fin.last r) 1) ≠ 0 := by
  set η : ℂ := exp (I * π * r / (r + 1))
  have hη0 : η ≠ 0 := exp_ne_zero _
  set d := p.natDegree
  have hcoord : ((Polynomial.aeval (meijerMonodromy b) p).mulVec
      (Pi.single (Fin.last r) 1)) ⟨r - d, by omega⟩ = p.coeff d * η ^ d := by
    have haeval : Polynomial.aeval (meijerMonodromy b) p =
        ∑ k ∈ Finset.range (d + 1),
          (p.coeff k • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)) * meijerMonodromy b ^ k := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one]
    have hsum : (Polynomial.aeval (meijerMonodromy b) p).mulVec (Pi.single (Fin.last r) 1) =
        ∑ k ∈ Finset.range (d + 1),
          (p.coeff k * η ^ k) • (companionCol (meijerMonodromyCol b) ^ k).mulVec
            (Pi.single (Fin.last r) 1) := by
      rw [haeval]
      simp only [Matrix.sum_mulVec, Matrix.smul_mul, Matrix.one_mul,
        meijerMonodromy_eq_smul_companionCol, smul_pow, Matrix.smul_mulVec, smul_smul]
      rfl
    rw [hsum, Finset.sum_apply, Finset.sum_eq_single d]
    · rw [Pi.smul_apply, companionCol_pow_mulVec_last _ d hdeg, Pi.single_eq_same, smul_eq_mul,
        mul_one]
    · intro k hk hkd
      have hk' : k ≤ r := by have := Finset.mem_range.1 hk; omega
      rw [Pi.smul_apply, companionCol_pow_mulVec_last _ k hk', Pi.single_eq_of_ne, smul_zero]
      intro h; have := congrArg Fin.val h; simp at this; omega
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) h
  intro h0
  have h1 := congrFun h0 ⟨r - d, by omega⟩
  rw [hcoord, Pi.zero_apply] at h1
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hp) (pow_ne_zero d hη0) h1

/-- The minimal polynomial of `meijerMonodromy b` equals its characteristic polynomial. -/
theorem meijerMonodromy_minpoly_eq_charpoly (b : Fin (r + 1) → ℝ) :
    minpoly ℂ (meijerMonodromy b) = (meijerMonodromy b).charpoly := by
  have hint : IsIntegral ℂ (meijerMonodromy b) := Matrix.isIntegral (meijerMonodromy b)
  have hdvd : minpoly ℂ (meijerMonodromy b) ∣ (meijerMonodromy b).charpoly :=
    Matrix.minpoly_dvd_charpoly (meijerMonodromy b)
  have hm_monic : (minpoly ℂ (meijerMonodromy b)).Monic := minpoly.monic hint
  have hc_monic : (meijerMonodromy b).charpoly.Monic := Matrix.charpoly_monic (meijerMonodromy b)
  have hdeg_ge : r + 1 ≤ (minpoly ℂ (meijerMonodromy b)).natDegree := by
    by_contra hlt
    push Not at hlt
    have h0 := minpoly.aeval ℂ (meijerMonodromy b)
    have h1 := meijerMonodromy_aeval_ne_zero b hm_monic.ne_zero (Nat.lt_succ_iff.1 hlt)
    rw [h0, Matrix.zero_mulVec] at h1
    exact h1 rfl
  have hch_deg : (meijerMonodromy b).charpoly.natDegree = r + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨g, hg⟩ := hdvd
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg; exact hc_monic.ne_zero hg
  have hdeg_add : (meijerMonodromy b).charpoly.natDegree =
      (minpoly ℂ (meijerMonodromy b)).natDegree + g.natDegree := by
    rw [hg, Polynomial.natDegree_mul hm_monic.ne_zero hg0]
  have hg_deg : g.natDegree = 0 := by omega
  have hg_lc : g.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hg
    rw [Polynomial.leadingCoeff_mul, hc_monic.leadingCoeff, hm_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hg1 : g = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg]
    have : g.coeff 0 = 1 := by rwa [← hg_deg]
    rw [this, map_one]
  rw [hg, hg1, mul_one]

/-- Resonance characterization: two eigenvalues of `meijerMonodromy b` coincide if and only if
`b j - b k ∈ ℤ`. -/
theorem meijerMonodromy_resonance_iff (b : Fin (r + 1) → ℝ) (j k : Fin (r + 1)) :
    exp (-(2 * π * I * (meijerSigma b + b j))) = exp (-(2 * π * I * (meijerSigma b + b k))) ↔
      ∃ m : ℤ, b j - b k = m := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have h1 : (2 * π * I : ℂ) * ((b j - b k : ℝ) : ℂ) =
        (2 * π * I : ℂ) * ((-n : ℤ) : ℂ) := by
      push_cast; linear_combination -hn
    exact_mod_cast mul_left_cancel₀ hpi h1
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    have h1 : ((b j : ℂ) - (b k : ℂ)) = (m : ℂ) := by exact_mod_cast hm
    push_cast
    linear_combination -(2 * π * I) * h1

/-- **Nontrivial Jordan block under resonance**: whenever `b j - b k ∈ ℤ` for some `j ≠ k`,
the repeated eigenvalue `μ = exp (-2πi(σ + b j))` has a generalized eigenvector `v` with
`(M₀ - μ I) v ≠ 0` and `(M₀ - μ I)² v = 0`. -/
theorem meijerMonodromy_jordan_of_resonance (b : Fin (r + 1) → ℝ)
    {j k : Fin (r + 1)} (hjk : j ≠ k) (hres : ∃ m : ℤ, b j - b k = m) :
    let μ := exp (-(2 * π * I * (meijerSigma b + b j)))
    ∃ v : Fin (r + 1) → ℂ,
      (meijerMonodromy b - μ • 1).mulVec v ≠ 0 ∧
      ((meijerMonodromy b - μ • 1) ^ 2).mulVec v = 0 := by
  set μ := exp (-(2 * π * I * (meijerSigma b + b j)))
  have hμk : exp (-(2 * π * I * (meijerSigma b + b k))) = μ :=
    ((meijerMonodromy_resonance_iff b j k).2 hres).symm
  let S : Finset (Fin (r + 1)) := (Finset.univ.erase j).erase k
  let q : Polynomial ℂ := ∏ i ∈ S,
    (Polynomial.X - Polynomial.C (exp (-(2 * π * I * (meijerSigma b + b i)))))
  have hjk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩
  have hfac : (meijerMonodromy b).charpoly = (Polynomial.X - Polynomial.C μ) ^ 2 * q := by
    rw [meijerMonodromy_charpoly, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ hjk_mem, hμk]
    ring
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hq_deg : q.natDegree = r - 1 := by
    have hcard : S.card = r - 1 := by
      rw [Finset.card_erase_of_mem hjk_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
      omega
    have h1 := Polynomial.natDegree_prod_of_monic (s := S)
      (f := fun i ↦ Polynomial.X - Polynomial.C (exp (-(2 * π * I * (meijerSigma b + b i)))))
      (fun _ _ ↦ Polynomial.monic_X_sub_C _)
    rw [h1]
    simp [hcard]
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    exact hjk (Fin.ext (by have := j.isLt; have := k.isLt; omega))
  let p : Polynomial ℂ := (Polynomial.X - Polynomial.C μ) * q
  have hp_monic : p.Monic := (Polynomial.monic_X_sub_C μ).mul hq_monic
  have hp_deg : p.natDegree ≤ r := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C μ).ne_zero hq_monic.ne_zero,
      Polynomial.natDegree_X_sub_C, hq_deg]
    omega
  refine ⟨(Polynomial.aeval (meijerMonodromy b) q).mulVec (Pi.single (Fin.last r) 1), ?_, ?_⟩
  · have ha : Polynomial.aeval (meijerMonodromy b) p =
        (meijerMonodromy b - μ • 1) * Polynomial.aeval (meijerMonodromy b) q := by
      simp [p, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.mulVec_mulVec, ← ha]
    exact meijerMonodromy_aeval_ne_zero b hp_monic.ne_zero hp_deg
  · have ha : Polynomial.aeval (meijerMonodromy b) (meijerMonodromy b).charpoly =
        (meijerMonodromy b - μ • 1) ^ 2 * Polynomial.aeval (meijerMonodromy b) q := by
      rw [hfac]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [Matrix.mulVec_mulVec, ← ha, Matrix.aeval_self_charpoly, Matrix.zero_mulVec]

/-- Under resonance `b j - b k ∈ ℤ` (`j ≠ k`), `meijerMonodromy b` is not diagonalizable
over `ℂ`. -/
theorem meijerMonodromy_not_diagonalizable_of_resonance (b : Fin (r + 1) → ℝ)
    {j k : Fin (r + 1)} (hjk : j ≠ k) (hres : ∃ m : ℤ, b j - b k = m) :
    ¬ ∃ (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (d : Fin (r + 1) → ℂ),
      IsUnit Q.det ∧ Q⁻¹ * meijerMonodromy b * Q = Matrix.diagonal d := by
  rintro ⟨Q, d, hQ, hD⟩
  obtain ⟨v, hv1, hv2⟩ := meijerMonodromy_jordan_of_resonance b hjk hres
  set μ := exp (-(2 * π * I * (meijerSigma b + b j)))
  have hM : meijerMonodromy b = Q * Matrix.diagonal d * Q⁻¹ := by
    calc meijerMonodromy b = (Q * Q⁻¹) * meijerMonodromy b * (Q * Q⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Q⁻¹ * meijerMonodromy b * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal d * Q⁻¹ := by rw [hD]
  have hsub : meijerMonodromy b - μ • 1 = Q * (Matrix.diagonal d - μ • 1) * Q⁻¹ := by
    rw [hM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hQ]
  have hsq : (meijerMonodromy b - μ • 1) ^ 2 =
      Q * (Matrix.diagonal d - μ • 1) ^ 2 * Q⁻¹ := by
    rw [sq, sq, hsub]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q⁻¹ Q, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  set w := Q⁻¹.mulVec v
  have hw2 : ((Matrix.diagonal d - μ • 1) ^ 2).mulVec w = 0 := by
    rw [hsq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv2
    have h1 := congrArg (Q⁻¹.mulVec) hv2
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
  have hw1 : (Matrix.diagonal d - μ • 1).mulVec w = 0 := by
    ext i
    have hi := congrFun hw2 i
    have hd : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ),
        M = Matrix.diagonal (fun l ↦ d l - μ) →
        (M.mulVec w) i = (d i - μ) * w i ∧ ((M ^ 2).mulVec w) i = (d i - μ) ^ 2 * w i := by
      rintro _ rfl
      refine ⟨by simp [Matrix.mulVec_diagonal], ?_⟩
      rw [sq, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]; ring
    have heq : Matrix.diagonal d - μ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) =
        Matrix.diagonal (fun l ↦ d l - μ) := by
      ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
    obtain ⟨h1, h2⟩ := hd _ heq
    rw [h2, Pi.zero_apply, mul_eq_zero] at hi
    rw [h1, Pi.zero_apply]
    rcases hi with h | h
    · rw [sq_eq_zero_iff.1 h, zero_mul]
    · rw [h, mul_zero]
  apply hv1
  rw [hsub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw1, Matrix.mulVec_zero]

/-- In the Muttalib–Borodin specialization `θ = 1 / r`, a resonance `b j - b k ∈ ℤ`
(`j ≠ k`) occurs if and only if `r * α ∈ ℤ` (i.e. `α ∈ (1 / r)ℤ`). -/
theorem muttalibBorodin_resonance_iff (hr : 0 < r) (α : ℝ) :
    (∃ j k : Fin (r + 1), j ≠ k ∧ ∃ m : ℤ,
        muttalibBorodin r α j - muttalibBorodin r α k = m) ↔
      ∃ m : ℤ, (r : ℝ) * α = m := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor
  · rintro ⟨j, k, hjk, m, hm⟩
    have hnot_tail : ∀ a b : Fin r, a ≠ b →
        ¬ ∃ n : ℤ, -(((a : ℕ) : ℝ) / r) - -(((b : ℕ) : ℝ) / r) = n := by
      rintro a b hab ⟨n, hn⟩
      have h1 : (((b : ℕ) : ℝ) - (a : ℕ)) / r = n := by rw [sub_div]; linarith
      have h2 : (((b : ℕ) : ℝ) - (a : ℕ)) = n * r := by rwa [div_eq_iff hr0] at h1
      have ha0 : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ (b : ℕ) := Nat.cast_nonneg _
      have ha : ((a : ℕ) : ℝ) < r := by exact_mod_cast a.isLt
      have hb : ((b : ℕ) : ℝ) < r := by exact_mod_cast b.isLt
      have hlt : |((b : ℕ) : ℝ) - (a : ℕ)| < r := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [h2, abs_mul, abs_of_pos (by exact_mod_cast hr : (0 : ℝ) < r)] at hlt
      have hn0 : |(n : ℝ)| < 1 := by
        have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
        nlinarith
      have hn_eq : n = 0 := by
        rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
        · have hle : (1 : ℝ) ≤ |(n : ℝ)| := by
            rw [abs_of_neg (by exact_mod_cast hn_neg)]
            exact_mod_cast (show (1 : ℤ) ≤ -n by omega)
          linarith
        · rfl
        · have hle : (1 : ℝ) ≤ |(n : ℝ)| := by
            rw [abs_of_pos (by exact_mod_cast hn_pos)]
            exact_mod_cast (show (1 : ℤ) ≤ n by omega)
          linarith
      rw [hn_eq, Int.cast_zero, zero_mul] at h2
      have hab' : (a : ℕ) = (b : ℕ) := by exact_mod_cast (sub_eq_zero.1 h2).symm
      exact hab (Fin.ext hab')
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨a, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨b, rfl⟩
      · exact absurd rfl hjk
      · change α - -(((b : ℕ) : ℝ) / r) = m at hm
        refine ⟨m * r - b, ?_⟩
        push_cast
        have : α = m - ((b : ℕ) : ℝ) / r := by linarith
        rw [this]; field_simp [hr0]
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨b, rfl⟩
      · change -(((a : ℕ) : ℝ) / r) - α = m at hm
        refine ⟨-(m * r + a), ?_⟩
        push_cast
        have : α = -m - ((a : ℕ) : ℝ) / r := by linarith
        rw [this]; field_simp [hr0]; ring
      · exact absurd ⟨m, hm⟩ (hnot_tail a b fun h ↦ hjk (congrArg Fin.succ h))
  · rintro ⟨m, hm⟩
    have hmod : ∃ q : ℤ, ∃ a : ℕ, a < r ∧ m + a = q * r := by
      refine ⟨-((-m) / r), ((-m) % r).toNat, ?_, ?_⟩
      · have hpos : (0 : ℤ) < r := by exact_mod_cast hr
        have h1 := Int.emod_nonneg (-m) hpos.ne'
        have h2 := Int.emod_lt_of_pos (-m) hpos
        omega
      · have hpos : (0 : ℤ) < r := by exact_mod_cast hr
        have h1 := Int.emod_nonneg (-m) hpos.ne'
        have h2 := Int.emod_add_mul_ediv (-m) r
        rw [Int.toNat_of_nonneg h1]
        linear_combination h2
    obtain ⟨q, a, ha, hmq⟩ := hmod
    refine ⟨0, (⟨a, ha⟩ : Fin r).succ, (Fin.succ_ne_zero _).symm, q, ?_⟩
    change α - -(((a : ℕ) : ℝ) / r) = q
    have h1 : (m : ℝ) + (a : ℕ) = q * r := by exact_mod_cast hmq
    have h2 : (r : ℝ) * (α - -(((a : ℕ) : ℝ) / r)) = (r : ℝ) * q := by
      field_simp [hr0]; linarith
    exact mul_left_cancel₀ hr0 h2

/-! ### Part 4: Chapter 7 — Explicit closed form for `M₁^{MB}` (eq. (7.3.8)) -/

private theorem sum_range_sq_complex (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℂ) ^ 2) = n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **Explicit formula for `M₁^{MB}(α; r)`** (eq. (7.3.8)):
`M₁^{MB}(α; r) = (12 r² α² + 12 r (r - 1) α + (2 r² - 7 r + 2)) / (24 r (r + 1))`. -/
theorem meijerQ_zero_one_muttalibBorodin (hr : 0 < r) (α : ℝ) :
    meijerQ (muttalibBorodin r α) 0 1 =
      (12 * (r : ℂ) ^ 2 * α ^ 2 + 12 * r * (r - 1) * α + (2 * r ^ 2 - 7 * r + 2)) /
        (24 * r * (r + 1)) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hq0 : (r : ℂ) + 1 ≠ 0 := natCast_add_one_ne_zero' r
  set S : ℂ := ∑ j : Fin (r + 1), (muttalibBorodin r α j : ℂ)
  set T : ℂ := ∑ j : Fin (r + 1), (muttalibBorodin r α j : ℂ) ^ 2
  have hS : S = α - (r - 1) / 2 := by
    simp only [S, Fin.sum_univ_succ]
    change (α : ℂ) + ∑ i : Fin r, ((-(((i : ℕ) : ℝ) / r) : ℝ) : ℂ) = _
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((-(((i : ℕ) : ℝ) / r) : ℝ) : ℂ)) r]
    have h1 : ∑ i ∈ Finset.range r, ((-(((i : ℕ) : ℝ) / r) : ℝ) : ℂ) =
        -(∑ i ∈ Finset.range r, ((0 : ℂ) + i)) / r := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    rw [h1, sum_linear]
    field_simp [hr0]; ring
  have hT : T = α ^ 2 + (r - 1) * (2 * r - 1) / (6 * r) := by
    simp only [T, Fin.sum_univ_succ]
    change (α : ℂ) ^ 2 + ∑ i : Fin r, ((-(((i : ℕ) : ℝ) / r) : ℝ) : ℂ) ^ 2 = _
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((-(((i : ℕ) : ℝ) / r) : ℝ) : ℂ) ^ 2) r]
    have h1 : ∑ i ∈ Finset.range r, ((-(((i : ℕ) : ℝ) / r) : ℝ) : ℂ) ^ 2 =
        (∑ i ∈ Finset.range r, ((i : ℂ) ^ 2)) / (r : ℂ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    rw [h1, sum_range_sq_complex]
    field_simp [hr0]
  have hvar : ∑ j : Fin (r + 1), ((muttalibBorodin r α j : ℂ) - S / (r + 1)) ^ 2 =
      T - S ^ 2 / (r + 1) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    change T - (2 * S) * (S / (r + 1)) + (r + 1 : ℕ) * (S / (r + 1)) ^ 2 = _
    push_cast; field_simp [hq0]; ring
  rw [meijerQ_zero_one hr, hvar, hS, hT]
  field_simp [hr0, hq0]
  ring

/-- The `(0, r)` entry of `meijerM1 (muttalibBorodin r α)` in terms of `M₁^{MB}(α; r)`. -/
theorem meijerM1_topRight_muttalibBorodin (hr : 0 < r) (α : ℝ) :
    meijerM1 (muttalibBorodin r α) 0 (Fin.last r) =
      (-1) ^ r * I ^ r *
        ((12 * (r : ℂ) ^ 2 * α ^ 2 + 12 * r * (r - 1) * α + (2 * r ^ 2 - 7 * r + 2)) /
          (24 * r * (r + 1))) := by
  rw [meijerM1_row_zero, Fin.val_last, Nat.add_sub_cancel_left,
    meijerQ_zero_one_muttalibBorodin hr]

end RiemannHilbert
