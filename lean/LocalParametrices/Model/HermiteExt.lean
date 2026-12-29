module

public import LocalParametrices.Model.Hermite
public import LocalParametrices.RiemannHilbert.Gauge
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Chapter 3 (extensions): cyclic relation, Weber–Hermite ODE, and Laguerre companion

Additional results for the birth-of-a-cut Hermite local parametrix (`Model/Hermite.lean`):

* `hermiteJump_cyclic`, `hermitePsiJump_cyclic`: cyclic compatibility `J₁ J₂ = 1` and
  `J_{Ψ,1} J_{Ψ,2} = 1` (Remark 3.2(ii)).
* `trace_hermiteYOne`, `trace_hermiteYTwo_add_det_hermiteYOne`: unit-determinant coefficient
  identities (Remark 3.2(i)).
* `hermitePsi_conj`, `hermitePsi_neg`: Schwarz reflection and parity for `Ψ_k` (Remark 3.2(iii)).
* `det_hermiteA`, `hasDerivAt_deriv_hermitePsi`, `hasDerivAt_deriv_hermitePsi_row0`,
  `hasDerivAt_deriv_hermitePsi_row1`: determinant `det A_k(ζ) = -ζ² + 2k` and the second-order
  Weber–Hermite ODE `u'' = (ζ² - 2k ∓ 1) u` satisfied by the entries of `Ψ_k` (eq. 3.2.4,
  Remark 3.2(ii)).
* Laguerre hard-edge outpost companion (Remark 3.3): monic generalized Laguerre polynomials
  `laguerreMonic α n`, derivative identity, shift identity, three-term recurrence, Laguerre
  2nd-order ODE, orthogonality on `(0, ∞)` with norms `h_n^(α) = n! Γ(n + α + 1)`, the explicit
  Cauchy-transform matrix `laguerreY α k`, its holomorphicity on `ℂ \ [0, ∞)`, unit determinant
  `det (laguerreY α k ζ) = 1`, Sokhotski–Plemelj jump on `Σ₁ = (0, ∞)` for all `α > -1`,
  `O(ζ⁻²)` expansion at infinity with exact `Y_{k,1}^(α)`, and the constant-jump gauge.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics MeasureTheory Polynomial
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

variable {k : ℕ} {ζ : ℂ}

/-! ### Cyclic compatibility, coefficient identities, and `Ψ_k` symmetries (Remark 3.2) -/

/-- **Cyclic relation (Remark 3.2(ii)).** `J₁(ζ) J₂(ζ) = I` (in particular at `ζ = 0`). -/
theorem hermiteJump_cyclic (ζ : ℂ) :
    hermiteJumpData.jump 0 ζ * hermiteJumpData.jump 1 ζ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermiteJumpData, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Cyclic relation on constant jumps (Remark 3.2(ii)).** `J_{Ψ,1} J_{Ψ,2} = I`. -/
theorem hermitePsiJump_cyclic (ζ : ℂ) :
    hermitePsiJumpData.jump 0 ζ * hermitePsiJumpData.jump 1 ζ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermitePsiJumpData, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Tr Y_{k,1} = 0` (Remark 3.2(i)). -/
theorem trace_hermiteYOne (k : ℕ) : (hermiteYOne k).trace = 0 := by
  cases k <;> simp [hermiteYOne, Matrix.trace_fin_two]

/-- `Tr Y_{k,2} + det Y_{k,1} = 0` (Remark 3.2(i)). -/
theorem trace_hermiteYTwo_add_det_hermiteYOne (k : ℕ) :
    (hermiteYTwo k).trace + (hermiteYOne k).det = 0 := by
  cases k with
  | zero => simp [hermiteYOne, hermiteYTwo, Matrix.trace_fin_two, Matrix.det_fin_two]
  | succ k =>
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hn := hermiteNorm_ne_zero k
    simp only [hermiteYOne, hermiteYTwo, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hermiteNorm_succ]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring

/-- Schwarz reflection symmetry for `Ψ_k` (Remark 3.2(iii)). -/
theorem hermitePsi_conj (k : ℕ) (ζ : ℂ) : hermitePsi k ζ =
    !![1, 0; 0, -1] * (hermitePsi k (conj ζ)).map conj * !![1, 0; 0, -1] := by
  have hY := hermiteY_conj k ζ
  have hS : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hD : (!![exp (-(conj ζ) ^ 2 / 2), 0; 0, exp ((conj ζ) ^ 2 / 2)] :
      Matrix (Fin 2) (Fin 2) ℂ).map conj =
      !![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] := by
    rw [Matrix.eta_fin_two (Matrix.map _ _)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← exp_conj, map_ofNat]
  have hDS : !![1, 0; 0, -1] *
      (!![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![1, 0; 0, -1] = !![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hermitePsi, hermitePsi, map_conj_mul, hD, hY]
  calc _ = !![1, 0; 0, -1] * (hermiteY k (conj ζ)).map conj * !![1, 0; 0, -1] *
        (!![1, 0; 0, -1] * !![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] * !![1, 0; 0, -1]) := by
        rw [hDS]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc !![1, 0; 0, -1] !![1, 0; 0, -1], hS, Matrix.one_mul]

/-- Parity symmetry for `Ψ_k` (Remark 3.2(iii)). -/
theorem hermitePsi_neg (k : ℕ) (ζ : ℂ) : hermitePsi k (-ζ) =
    (-1 : ℂ) ^ k • (!![1, 0; 0, -1] * hermitePsi k ζ * !![1, 0; 0, -1]) := by
  have hY := hermiteY_neg k ζ
  have hS : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hDS : !![1, 0; 0, -1] *
      (!![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![1, 0; 0, -1] = !![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hermitePsi, hermitePsi, neg_sq, hY, Matrix.smul_mul]
  congr 1
  calc _ = !![1, 0; 0, -1] * hermiteY k ζ * !![1, 0; 0, -1] *
        (!![1, 0; 0, -1] * !![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] * !![1, 0; 0, -1]) := by
        rw [hDS]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc !![1, 0; 0, -1] !![1, 0; 0, -1], hS, Matrix.one_mul]

/-! ### Weber–Hermite second-order ODE (eq. 3.2.4, Remark 3.2(ii)) -/

theorem trace_hermiteA (k : ℕ) (ζ : ℂ) : (hermiteA k ζ).trace = 0 := by
  cases k <;> simp [hermiteA, Matrix.trace_fin_two]

/-- `det A_k(ζ) = -ζ² + 2k` (eq. 3.2.4). -/
theorem det_hermiteA (k : ℕ) (ζ : ℂ) : (hermiteA k ζ).det = -ζ ^ 2 + 2 * k := by
  cases k with
  | zero => simp [hermiteA, Matrix.det_fin_two]; ring
  | succ k =>
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hn := hermiteNorm_ne_zero k
    simp only [hermiteA, Matrix.det_fin_two_of, hermiteNorm_succ]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring

theorem hermiteA_sq (k : ℕ) (ζ : ℂ) :
    hermiteA k ζ * hermiteA k ζ =
      (ζ ^ 2 - 2 * (k : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  cases k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermiteA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  | succ k =>
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hn := hermiteNorm_ne_zero k
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermiteA, Matrix.mul_apply, Fin.sum_univ_two, hermiteNorm_succ]
    · field_simp; ring_nf; simp only [I_sq]; ring
    · ring
    · ring
    · field_simp; ring_nf; simp only [I_sq]; ring

theorem hasDerivAt_hermiteA (k : ℕ) (ζ : ℂ) :
    HasDerivAt (hermiteA k) !![-1, 0; 0, 1] ζ := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  cases k <;> match i, j with
    | 0, 0 => simpa [hermiteA] using (hasDerivAt_id' ζ).fun_neg
    | 0, 1 => simpa [hermiteA] using hasDerivAt_const ζ _
    | 1, 0 => simpa [hermiteA] using hasDerivAt_const ζ _
    | 1, 1 => simpa [hermiteA] using hasDerivAt_id' ζ

/-- **Matrix second-order Weber–Hermite ODE.** Off the real axis,
`Ψ_k''(ζ) = diag(ζ² - 2k - 1, ζ² - 2k + 1) * Ψ_k(ζ)`. -/
theorem hasDerivAt_deriv_hermitePsi (k : ℕ) (h : ζ.im ≠ 0) :
    HasDerivAt (deriv (hermitePsi k))
      (!![ζ ^ 2 - 2 * (k : ℂ) - 1, 0; 0, ζ ^ 2 - 2 * (k : ℂ) + 1] * hermitePsi k ζ) ζ := by
  have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage continuous_im
  have heq : deriv (hermitePsi k) =ᶠ[𝓝 ζ] fun z ↦ hermiteA k z * hermitePsi k z := by
    filter_upwards [hopen.mem_nhds h] with z hz using (hasDerivAt_hermitePsi k hz).deriv
  have hd := (hasDerivAt_hermiteA k ζ).mul (hasDerivAt_hermitePsi k h)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← Matrix.mul_assoc, ← Matrix.add_mul, hermiteA_sq]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Weber–Hermite scalar ODE (row 0).** Each entry `u(ζ) = (Ψ_k(ζ))_{0,j}` satisfies
`u''(ζ) = (ζ² - 2k - 1) u(ζ)` off the real axis (eq. 3.2.4, Remark 3.2(ii)). -/
theorem hasDerivAt_deriv_hermitePsi_row0 (k : ℕ) (j : Fin 2) (h : ζ.im ≠ 0) :
    HasDerivAt (deriv fun z ↦ hermitePsi k z 0 j)
      ((ζ ^ 2 - 2 * (k : ℂ) - 1) * hermitePsi k ζ 0 j) ζ := by
  have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage continuous_im
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ 0 j)
  have h1 : ∀ z, z.im ≠ 0 →
      deriv (fun w ↦ hermitePsi k w 0 j) z = L (deriv (hermitePsi k) z) := by
    intro z hz
    have hd := hasDerivAt_hermitePsi k hz
    rw [hd.deriv]
    exact (L.hasFDerivAt.comp_hasDerivAt z hd).deriv
  have heq : deriv (fun z ↦ hermitePsi k z 0 j) =ᶠ[𝓝 ζ]
      fun z ↦ L (deriv (hermitePsi k) z) := by
    filter_upwards [hopen.mem_nhds h] with z hz using h1 z hz
  have hd2 := L.hasFDerivAt.comp_hasDerivAt ζ (hasDerivAt_deriv_hermitePsi k h)
  refine (hd2.congr_of_eventuallyEq heq).congr_deriv ?_
  change ((!![ζ ^ 2 - 2 * (k : ℂ) - 1, 0;
    0, ζ ^ 2 - 2 * (k : ℂ) + 1] : Matrix (Fin 2) (Fin 2) ℂ) * hermitePsi k ζ) 0 j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Weber–Hermite scalar ODE (row 1).** Each entry `v(ζ) = (Ψ_k(ζ))_{1,j}` satisfies
`v''(ζ) = (ζ² - 2k + 1) v(ζ)` off the real axis. -/
theorem hasDerivAt_deriv_hermitePsi_row1 (k : ℕ) (j : Fin 2) (h : ζ.im ≠ 0) :
    HasDerivAt (deriv fun z ↦ hermitePsi k z 1 j)
      ((ζ ^ 2 - 2 * (k : ℂ) + 1) * hermitePsi k ζ 1 j) ζ := by
  have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage continuous_im
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ 1 j)
  have h1 : ∀ z, z.im ≠ 0 →
      deriv (fun w ↦ hermitePsi k w 1 j) z = L (deriv (hermitePsi k) z) := by
    intro z hz
    have hd := hasDerivAt_hermitePsi k hz
    rw [hd.deriv]
    exact (L.hasFDerivAt.comp_hasDerivAt z hd).deriv
  have heq : deriv (fun z ↦ hermitePsi k z 1 j) =ᶠ[𝓝 ζ]
      fun z ↦ L (deriv (hermitePsi k) z) := by
    filter_upwards [hopen.mem_nhds h] with z hz using h1 z hz
  have hd2 := L.hasFDerivAt.comp_hasDerivAt ζ (hasDerivAt_deriv_hermitePsi k h)
  refine (hd2.congr_of_eventuallyEq heq).congr_deriv ?_
  change ((!![ζ ^ 2 - 2 * (k : ℂ) - 1, 0;
    0, ζ ^ 2 - 2 * (k : ℂ) + 1] : Matrix (Fin 2) (Fin 2) ℂ) * hermitePsi k ζ) 1 j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Laguerre hard-edge outpost companion (Remark 3.3) -/

/-- The monic generalized Laguerre polynomials `π_n^(α) = (-1)^n n! L_n^(α)`, defined via the
Rodrigues raising operator on `(0, ∞)` with weight `s^α e^(-s)`. -/
noncomputable def laguerreMonic : ℝ → ℕ → ℂ[X]
  | _, 0 => 1
  | α, n + 1 =>
      (X - C ((α : ℂ) + 1)) * laguerreMonic (α + 1) n -
        X * derivative (laguerreMonic (α + 1) n)

@[simp] theorem laguerreMonic_zero (α : ℝ) : laguerreMonic α 0 = 1 := rfl

@[simp] theorem laguerreMonic_one (α : ℝ) : laguerreMonic α 1 = X - C ((α : ℂ) + 1) := by
  simp [laguerreMonic]

/-- Derivative identity: `(π_{n+1}^(α))' = (n + 1) π_n^(α+1)`. -/
theorem derivative_laguerreMonic_succ (α : ℝ) (n : ℕ) :
    derivative (laguerreMonic α (n + 1)) = C ((n + 1 : ℕ) : ℂ) * laguerreMonic (α + 1) n := by
  induction n generalizing α with
  | zero => simp [laguerreMonic]
  | succ n ih =>
    rw [laguerreMonic, derivative_sub, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, derivative_mul, derivative_X, one_mul, ih (α + 1), derivative_C_mul]
    have h1 : (C (((n + 1 + 1 : ℕ) : ℂ)) : ℂ[X]) = C ((n + 1 : ℕ) : ℂ) + 1 := by
      push_cast; rw [C_add, C_1]
    have h2 : (C ((α : ℂ) + 1) : ℂ[X]) + 1 = C (((α + 1 : ℝ) : ℂ) + 1) := by
      rw [← C_1, ← C_add]; congr 1; push_cast; ring
    have hdef : laguerreMonic (α + 1) (n + 1) =
        (X - C (((α + 1 : ℝ) : ℂ) + 1)) * laguerreMonic (α + 1 + 1) n -
          X * derivative (laguerreMonic (α + 1 + 1) n) := rfl
    rw [h1]
    linear_combination -C ((n + 1 : ℕ) : ℂ) * hdef -
      C ((n + 1 : ℕ) : ℂ) * laguerreMonic (α + 1 + 1) n * h2

/-- **Laguerre second-order ODE.**
`X (π_n^(α))'' + (α + 1 - X) (π_n^(α))' + n π_n^(α) = 0`. -/
theorem laguerreMonic_ode (α : ℝ) (n : ℕ) :
    X * derivative (derivative (laguerreMonic α n)) +
      (C ((α : ℂ) + 1) - X) * derivative (laguerreMonic α n) +
      C (n : ℂ) * laguerreMonic α n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_laguerreMonic_succ, derivative_C_mul]
    conv_lhs => arg 2; rw [laguerreMonic]
    ring

/-- Shift identity: `π_{n+1}^(α) = π_{n+1}^(α+1) + (n + 1) π_n^(α+1)`. -/
theorem laguerreMonic_shift (α : ℝ) (n : ℕ) :
    laguerreMonic α (n + 1) =
      laguerreMonic (α + 1) (n + 1) + C ((n + 1 : ℕ) : ℂ) * laguerreMonic (α + 1) n := by
  induction n generalizing α with
  | zero =>
    simp [laguerreMonic, C_add, C_1]
    ring
  | succ n ih =>
    have h1 := ih (α + 1)
    have h2 : (C ((α : ℂ) + 1) : ℂ[X]) + 1 = C (((α + 1 : ℝ) : ℂ) + 1) := by
      rw [← C_1, ← C_add]; congr 1; push_cast; ring
    have h3 : (C (((n + 1 + 1 : ℕ) : ℂ)) : ℂ[X]) = C ((n + 1 : ℕ) : ℂ) + 1 := by
      push_cast; rw [C_add, C_1]
    conv_lhs => rw [laguerreMonic, h1, derivative_add, derivative_C_mul]
    conv_rhs => rw [laguerreMonic, h3]
    have hdef : laguerreMonic (α + 1) (n + 1) =
        (X - C (((α + 1 : ℝ) : ℂ) + 1)) * laguerreMonic (α + 1 + 1) n -
          X * derivative (laguerreMonic (α + 1 + 1) n) := rfl
    linear_combination -C ((n + 1 : ℕ) : ℂ) * hdef -
      (laguerreMonic (α + 1 + 1) (n + 1) +
        C ((n + 1 : ℕ) : ℂ) * laguerreMonic (α + 1 + 1) n) * h2 - h1

/-- Contiguous identity: `X π_n^(α+1) = π_{n+1}^(α) + (n + α + 1) π_n^(α)`. -/
theorem laguerreMonic_X_mul_shift (α : ℝ) (n : ℕ) :
    X * laguerreMonic (α + 1) n =
      laguerreMonic α (n + 1) + C ((n : ℂ) + α + 1) * laguerreMonic α n := by
  induction n generalizing α with
  | zero => simp [laguerreMonic]
  | succ n ih =>
    have hdef : laguerreMonic α (n + 2) =
        (X - C ((α : ℂ) + 1)) * laguerreMonic (α + 1) (n + 1) -
          X * derivative (laguerreMonic (α + 1) (n + 1)) := rfl
    rw [derivative_laguerreMonic_succ, ← mul_assoc, mul_comm X, mul_assoc, ih (α + 1)] at hdef
    have hsh := laguerreMonic_shift α n
    have hC1 : (C (((n + 1 : ℕ) : ℂ) + α + 1) : ℂ[X]) =
        C ((α : ℂ) + 1) + C ((n + 1 : ℕ) : ℂ) := by
      push_cast; rw [← C_add]; congr 1; ring
    have hC2 : (C ((n : ℂ) + ((α + 1 : ℝ) : ℂ) + 1) : ℂ[X]) =
        C ((α : ℂ) + 1) + C ((n + 1 : ℕ) : ℂ) := by
      push_cast; rw [← C_add]; congr 1; ring
    rw [hC2] at hdef
    rw [hC1]
    linear_combination -hdef - (C ((α : ℂ) + 1) + C ((n + 1 : ℕ) : ℂ)) * hsh

/-- **Three-term recurrence** for monic Laguerre polynomials [DLMF Table 18.9.1]:
`π_{n+2}^(α) = (X - (2n + α + 3)) π_{n+1}^(α) - (n + 1)(n + α + 1) π_n^(α)`. -/
theorem laguerreMonic_add_two (α : ℝ) (n : ℕ) :
    laguerreMonic α (n + 2) =
      (X - C (2 * (n : ℂ) + α + 3)) * laguerreMonic α (n + 1) -
        C ((n + 1 : ℂ) * ((n : ℂ) + α + 1)) * laguerreMonic α n := by
  have h1 := laguerreMonic_X_mul_shift α (n + 1)
  have h2 := laguerreMonic_X_mul_shift α n
  have h3 := laguerreMonic_shift α n
  have hC1 : (C (2 * (n : ℂ) + α + 3) : ℂ[X]) =
      C (((n + 1 : ℕ) : ℂ) + α + 1) + C ((n + 1 : ℕ) : ℂ) := by
    push_cast; rw [← C_add]; congr 1; ring
  have hC2 : (C ((n + 1 : ℂ) * ((n : ℂ) + α + 1)) : ℂ[X]) =
      C ((n + 1 : ℕ) : ℂ) * C ((n : ℂ) + α + 1) := by
    push_cast; rw [C_mul]
  rw [hC1, hC2]
  linear_combination -h1 - X * h3 - C ((n + 1 : ℕ) : ℂ) * h2

/-- Monicity, degree `n`, and subleading coefficient `-n(n + α)` of `laguerreMonic α n`. -/
theorem laguerreMonic_monic_and_coeff (α : ℝ) (n : ℕ) :
    (laguerreMonic α n).Monic ∧ (laguerreMonic α n).natDegree = n ∧
    (n ≥ 1 → (laguerreMonic α n).coeff (n - 1) = -(n : ℂ) * ((n : ℂ) + α)) := by
  induction n generalizing α with
  | zero => simp
  | succ n ih =>
    obtain ⟨hm, hd, hc⟩ := ih (α + 1)
    have hX : (X * laguerreMonic (α + 1) n).Monic := monic_X.mul hm
    have hXd : (X * laguerreMonic (α + 1) n).natDegree = n + 1 := by
      rw [monic_X.natDegree_mul hm, natDegree_X, hd, add_comm]
    have hrest : (C ((α : ℂ) + 1) * laguerreMonic (α + 1) n +
        X * derivative (laguerreMonic (α + 1) n)).degree <
        (X * laguerreMonic (α + 1) n).degree := by
      rw [degree_eq_natDegree hX.ne_zero, hXd]
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · calc (C ((α : ℂ) + 1) * laguerreMonic (α + 1) n).degree
            ≤ (C ((α : ℂ) + 1)).degree + (laguerreMonic (α + 1) n).degree := degree_mul_le _ _
          _ ≤ 0 + (laguerreMonic (α + 1) n).degree := by gcongr; exact degree_C_le
          _ = (n : WithBot ℕ) := by rw [zero_add, degree_eq_natDegree hm.ne_zero, hd]
          _ < ((n + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast n.lt_succ_self
      · refine (degree_mul_le _ _).trans_lt ?_
        rw [degree_X]
        by_cases hn : n = 0
        · subst hn; simp [laguerreMonic]
        · have hder : (derivative (laguerreMonic (α + 1) n)).degree ≤ (n - 1 : ℕ) := by
            have := natDegree_derivative_le (laguerreMonic (α + 1) n)
            rw [hd] at this
            exact degree_le_natDegree.trans (by exact_mod_cast this)
          calc (1 : WithBot ℕ) + (derivative (laguerreMonic (α + 1) n)).degree
              ≤ (1 : WithBot ℕ) + ((n - 1 : ℕ) : WithBot ℕ) := by gcongr
            _ < ((n + 1 : ℕ) : WithBot ℕ) := by norm_cast; omega
    have hsub : laguerreMonic α (n + 1) =
        X * laguerreMonic (α + 1) n -
          (C ((α : ℂ) + 1) * laguerreMonic (α + 1) n +
            X * derivative (laguerreMonic (α + 1) n)) := by
      rw [laguerreMonic]; ring
    refine ⟨?_, ?_, fun _ ↦ ?_⟩
    · rw [hsub]; exact hX.sub_of_left hrest
    · rw [hsub, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hrest), hXd]
    · rw [hsub, Nat.add_sub_cancel]
      cases n with
      | zero => simp [laguerreMonic]; ring
      | succ m =>
        rw [coeff_sub, coeff_add, coeff_X_mul, coeff_C_mul, coeff_X_mul, coeff_derivative]
        have hlead : (laguerreMonic (α + 1) (m + 1)).coeff (m + 1) = 1 := by
          have := hm.leadingCoeff
          rwa [Polynomial.leadingCoeff, hd] at this
        have hcm := hc (Nat.succ_pos m)
        rw [Nat.add_sub_cancel] at hcm
        rw [hlead, hcm]
        push_cast
        ring

/-- Asymptotic expansion of `π_n^(α)` at infinity:
`π_n^(α)(ζ) ζ^(-n) = 1 - n(n + α) ζ⁻¹ + O(ζ⁻²)`. -/
theorem laguerreMonic_isBigO (α : ℝ) (n : ℕ) :
    (fun ζ : ℂ ↦ (laguerreMonic α n).eval ζ * (ζ ^ n)⁻¹ -
        (1 - (n : ℂ) * ((n : ℂ) + α) * ζ⁻¹))
      =O[cobounded ℂ] fun ζ ↦ (ζ ^ 2)⁻¹ := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using isBigO_zero _ _
  | one =>
    refine (isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_ne_cobounded 0] with ζ h
    simp [laguerreMonic_one]; field_simp; ring
  | more n h1 h2 =>
    have hinv : (fun ζ : ℂ ↦ ζ⁻¹) =O[cobounded ℂ] fun _ ↦ (1 : ℂ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with ζ h
      rw [norm_inv, norm_one, mul_one]
      exact inv_le_one_of_one_le₀ h
    have hcub : (fun ζ : ℂ ↦ (ζ ^ 3)⁻¹) =O[cobounded ℂ] fun ζ ↦ (ζ ^ 2)⁻¹ := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with ζ h
      rw [norm_inv, norm_pow, norm_inv, norm_pow, one_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h (by norm_num))
    have hsq : (fun ζ : ℂ ↦ (ζ ^ 2)⁻¹) =O[cobounded ℂ] fun ζ ↦ (ζ ^ 2)⁻¹ :=
      isBigO_refl _ _
    have t1 := h2.mul (isBigO_const_const (1 : ℂ) one_ne_zero _)
    have t2 := (h2.mul hinv).const_mul_left (-(2 * (n : ℂ) + α + 3))
    have t3 := (h1.mul hsq).const_mul_left (-((n + 1 : ℂ) * ((n : ℂ) + α + 1)))
    have t4 := hcub.const_mul_left
      ((n + 1 : ℂ) * ((n : ℂ) + α + 1) * ((n : ℂ) * ((n : ℂ) + α)))
    have t5 := hsq.const_mul_left
      ((2 * (n : ℂ) + α + 3) * ((n + 1 : ℂ) * ((n + 1 : ℂ) + α)) -
        (n + 1 : ℂ) * ((n : ℂ) + α + 1))
    have hinv2 : (fun ζ : ℂ ↦ (ζ ^ 2)⁻¹ * (ζ ^ 2)⁻¹) =O[cobounded ℂ]
        fun ζ ↦ (ζ ^ 2)⁻¹ := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with ζ h
      rw [norm_mul, norm_inv, norm_pow, one_mul]
      exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h))
    simp only [mul_one] at t1 t2
    have t3' := t3.trans hinv2
    refine ((((t1.add t2).add t3').add t4).add t5).congr' ?_ .rfl
    filter_upwards [eventually_ne_cobounded 0] with ζ h
    rw [laguerreMonic_add_two]
    simp only [eval_sub, eval_mul, eval_X, eval_C]
    push_cast
    field_simp
    ring

/-! ### Laguerre weight on `(0, ∞)` and orthogonality -/

/-- A polynomial times the Laguerre weight `s^α e^(-s)` on `(0, ∞)`. -/
noncomputable def polyLag (α : ℝ) (p : ℂ[X]) (s : ℝ) : ℂ :=
  p.eval (s : ℂ) * ((s ^ α * Real.exp (-s) : ℝ) : ℂ)

/-- The squared `L²((0, ∞), s^α e^(-s) ds)` norm `h_n^(α) = n! Γ(n + α + 1)`. -/
noncomputable def laguerreNorm (α : ℝ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * (Real.Gamma ((n : ℝ) + α + 1) : ℂ)

theorem laguerreNorm_ne_zero {α : ℝ} (hα : -1 < α) (n : ℕ) : laguerreNorm α n ≠ 0 := by
  have h1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h2 : (Real.Gamma ((n : ℝ) + α + 1) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  exact mul_ne_zero h1 h2

theorem laguerreNorm_succ {α : ℝ} (hα : -1 < α) (n : ℕ) :
    laguerreNorm α (n + 1) = (n + 1 : ℂ) * ((n : ℂ) + α + 1) * laguerreNorm α n := by
  have hG : Real.Gamma (((n + 1 : ℕ) : ℝ) + α + 1) =
      ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + α + 1) := by
    rw [show (((n + 1 : ℕ) : ℝ) + α + 1) = ((n : ℝ) + α + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]
  rw [laguerreNorm, laguerreNorm, Nat.factorial_succ, hG]
  push_cast; ring

theorem polyLag_add (α : ℝ) (p q : ℂ[X]) (s : ℝ) :
    polyLag α (p + q) s = polyLag α p s + polyLag α q s := by simp [polyLag, add_mul]

theorem polyLag_C_mul (α : ℝ) (c : ℂ) (p : ℂ[X]) (s : ℝ) :
    polyLag α (C c * p) s = c * polyLag α p s := by simp [polyLag, mul_assoc]

theorem polyLag_X_pow_mul (α : ℝ) (j : ℕ) (p : ℂ[X]) (s : ℝ) :
    polyLag α (X ^ j * p) s = (s : ℂ) ^ j * polyLag α p s := by simp [polyLag, mul_assoc]

theorem integrableOn_polyLag {α : ℝ} (hα : -1 < α) (p : ℂ[X]) :
    IntegrableOn (polyLag α p) (Ioi (0 : ℝ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (.of_forall fun s ↦ (polyLag_add α p q s).symm)
  | monomial n a =>
    have hG := Real.GammaIntegral_convergent (s := (n : ℝ) + α + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hG' : IntegrableOn
        (fun s : ℝ ↦ a * ((s ^ ((n : ℝ) + α) * Real.exp (-s) : ℝ) : ℂ)) (Ioi 0) := by
      have h1 : IntegrableOn
          (fun s : ℝ ↦ ((Real.exp (-s) * s ^ ((n : ℝ) + α) : ℝ) : ℂ)) (Ioi 0) := by
        simpa [add_sub_cancel_right] using hG.ofReal (𝕜 := ℂ)
      exact (h1.const_mul a).congr (.of_forall fun s ↦ by ring)
    refine hG'.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    have hs : 0 < s := hs
    simp only [polyLag, eval_monomial, ofReal_mul]
    rw [Real.rpow_add hs, Real.rpow_natCast, ofReal_mul, ofReal_pow]
    ring

theorem integral_polyLag_one {α : ℝ} (hα : -1 < α) :
    ∫ s in Ioi (0 : ℝ), polyLag α 1 s = (Real.Gamma (α + 1) : ℂ) := by
  rw [Real.Gamma_eq_integral (by linarith), ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  simp only [polyLag, eval_one, one_mul, add_sub_cancel_right, ofReal_mul]; ring

private theorem tendsto_polyLag_atTop (γ : ℝ) (p : ℂ[X]) :
    Tendsto (polyLag γ p) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa using (hp.add hq).congr fun s ↦ (polyLag_add γ p q s).symm
  | monomial n a =>
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) + γ) 1 one_pos
    have h2 : Tendsto (fun s : ℝ ↦ a * ((s ^ ((n : ℝ) + γ) * Real.exp (-s) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      simpa [one_mul] using (continuous_ofReal.tendsto 0 |>.comp h1).const_mul a
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    simp only [polyLag, eval_monomial, ofReal_mul]
    rw [Real.rpow_add hs, Real.rpow_natCast, ofReal_mul, ofReal_pow]
    ring

/-- Integration by parts on `(0, ∞)` for the Laguerre weight `s^α e^(-s)`. -/
theorem integral_polyLag_derivative {α : ℝ} (hα : -1 < α) (p : ℂ[X]) :
    ∫ s in Ioi (0 : ℝ), polyLag (α + 1) (derivative p) s =
      ∫ s in Ioi (0 : ℝ), polyLag α ((X - C ((α : ℂ) + 1)) * p) s := by
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (polyLag (α + 1) p)
      (polyLag (α + 1) (derivative p) s - polyLag α ((X - C ((α : ℂ) + 1)) * p) s) s := by
    intro s hs
    have hs : 0 < s := hs
    have h1 : HasDerivAt (fun x : ℝ ↦ p.eval (x : ℂ)) ((derivative p).eval (s : ℂ)) s :=
      (p.hasDerivAt (s : ℂ)).comp_ofReal
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (α + 1) * Real.exp (-x))
        (((α + 1) * s ^ α - s ^ (α + 1)) * Real.exp (-s)) s := by
      have d1 := Real.hasDerivAt_rpow_const (x := s) (p := α + 1) (Or.inl hs.ne')
      rw [add_sub_cancel_right] at d1
      have d2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      refine (d1.mul d2).congr_deriv ?_; ring
    refine (h1.mul h2.ofReal_comp).congr_deriv ?_
    have hsp : s ^ (α + 1) = s ^ α * s := Real.rpow_add_one hs.ne' α
    simp only [polyLag, eval_mul, eval_sub, eval_X, eval_C, hsp, ofReal_mul, ofReal_sub,
      ofReal_add, ofReal_one]
    ring
  have hcont : ContinuousWithinAt (polyLag (α + 1) p) (Ici 0) 0 := by
    have h1 : ContinuousAt (fun x : ℝ ↦ p.eval (x : ℂ)) 0 :=
      ((Polynomial.differentiable (𝕜 := ℂ) p).continuous.comp continuous_ofReal).continuousAt
    have h2 : ContinuousAt (fun x : ℝ ↦ x ^ (α + 1)) 0 :=
      Real.continuousAt_rpow_const 0 (α + 1) (Or.inr (by linarith))
    have h3 : ContinuousAt (fun x : ℝ ↦ x ^ (α + 1) * Real.exp (-x)) 0 :=
      h2.mul (by fun_prop)
    exact (h1.mul (continuous_ofReal.continuousAt.comp h3)).continuousWithinAt
  have ht : Tendsto (polyLag (α + 1) p) atTop (𝓝 0) := tendsto_polyLag_atTop (α + 1) p
  have i1 := integrableOn_polyLag (by linarith : -1 < α + 1) (derivative p)
  have i2 := integrableOn_polyLag hα ((X - C ((α : ℂ) + 1)) * p)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd (i1.sub i2) ht
  have h0 : polyLag (α + 1) p 0 = 0 := by
    simp [polyLag, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  rw [integral_sub i1 i2, h0, zero_sub, neg_zero] at h
  exact sub_eq_zero.1 h

/-- One step of Rodrigues integration by parts for `laguerreMonic`. -/
theorem integral_laguerreMonic_succ_mul {α : ℝ} (hα : -1 < α) (n : ℕ) (q : ℂ[X]) :
    ∫ s in Ioi (0 : ℝ), polyLag α (laguerreMonic α (n + 1) * q) s =
      ∫ s in Ioi (0 : ℝ), polyLag (α + 1) (laguerreMonic (α + 1) n * derivative q) s := by
  have h := integral_polyLag_derivative hα (laguerreMonic (α + 1) n * q)
  have e1 : ∀ s : ℝ, polyLag (α + 1) (derivative (laguerreMonic (α + 1) n * q)) s =
      polyLag (α + 1) (derivative (laguerreMonic (α + 1) n) * q) s +
        polyLag (α + 1) (laguerreMonic (α + 1) n * derivative q) s := fun s ↦ by
    rw [derivative_mul, polyLag_add]
  have e2 : ∀ s ∈ Ioi (0 : ℝ), polyLag α (laguerreMonic α (n + 1) * q) s =
      polyLag α ((X - C ((α : ℂ) + 1)) * (laguerreMonic (α + 1) n * q)) s -
        polyLag (α + 1) (derivative (laguerreMonic (α + 1) n) * q) s := by
    intro s hs
    have hs : 0 < s := hs
    rw [laguerreMonic]
    simp only [polyLag, eval_mul, eval_sub, eval_X, eval_C, Real.rpow_add_one hs.ne', ofReal_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ e1 s,
    integral_add (integrableOn_polyLag (by linarith) _) (integrableOn_polyLag (by linarith) _)] at h
  rw [setIntegral_congr_fun measurableSet_Ioi e2,
    integral_sub (integrableOn_polyLag hα _) (integrableOn_polyLag (by linarith) _)]
  linear_combination -h

/-- Integrating against `π_n^(α)` differentiates `n` times and shifts `α ↦ α + n`. -/
theorem integral_laguerreMonic_mul_eq {α : ℝ} (hα : -1 < α) (n : ℕ) (q : ℂ[X]) :
    ∫ s in Ioi (0 : ℝ), polyLag α (laguerreMonic α n * q) s =
      ∫ s in Ioi (0 : ℝ), polyLag (α + n) (derivative^[n] q) s := by
  induction n generalizing α q with
  | zero => simp
  | succ n ih =>
    rw [integral_laguerreMonic_succ_mul hα, ih (by linarith), Function.iterate_succ_apply]
    push_cast; rw [add_assoc, add_comm (1 : ℝ)]

/-- **Orthogonality** of the monic generalized Laguerre polynomials on `(0, ∞)` for `α > -1`. -/
theorem integral_laguerreMonic_mul {α : ℝ} (hα : -1 < α) (m n : ℕ) :
    ∫ s in Ioi (0 : ℝ), polyLag α (laguerreMonic α m * laguerreMonic α n) s =
      if m = n then laguerreNorm α n else 0 := by
  have key : ∀ m n, m < n →
      ∫ s in Ioi (0 : ℝ), polyLag α (laguerreMonic α n * laguerreMonic α m) s = 0 := by
    intro m n h
    rw [integral_laguerreMonic_mul_eq hα,
      iterate_derivative_eq_zero (by rwa [(laguerreMonic_monic_and_coeff α m).2.1])]
    simp [polyLag]
  have hd : ∀ (β : ℝ) (n : ℕ),
      derivative^[n] (laguerreMonic β n) = C (n.factorial : ℂ) := by
    intro β n
    induction n generalizing β with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, derivative_laguerreMonic_succ, iterate_derivative_C_mul,
        ih (β + 1), ← C_mul, Nat.factorial_succ]
      push_cast; rfl
  split_ifs with h
  · subst h
    have e : ∀ s, polyLag (α + m) (C (m.factorial : ℂ)) s =
        (m.factorial : ℂ) * polyLag (α + m) 1 s := fun s ↦ by
      rw [← polyLag_C_mul, mul_one]
    rw [integral_laguerreMonic_mul_eq hα, hd,
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ e s, integral_const_mul,
      integral_polyLag_one (by linarith [Nat.cast_nonneg (α := ℝ) m]), laguerreNorm,
      add_comm α (m : ℝ)]
  · rcases lt_or_gt_of_ne h with h | h
    · rw [mul_comm]; exact key m n h
    · exact key n m h

/-- The moments of `π_n^(α)(s) s^α e^(-s)` on `(0, ∞)`. -/
theorem integral_pow_mul_laguerreMonic {α : ℝ} (hα : -1 < α) (n j : ℕ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ j * polyLag α (laguerreMonic α n) s =
      (j.descFactorial n : ℂ) *
        (Real.Gamma (((j - n : ℕ) : ℝ) + (α + n) + 1) : ℂ) := by
  have h := integral_laguerreMonic_mul_eq hα n (X ^ j)
  rw [iterate_derivative_X_pow_eq_C_mul] at h
  simp only [polyLag_C_mul] at h
  rw [integral_const_mul] at h
  have e1 : ∀ s : ℝ, (s : ℂ) ^ j * polyLag α (laguerreMonic α n) s =
      polyLag α (laguerreMonic α n * X ^ j) s := fun s ↦ by
    rw [mul_comm (laguerreMonic α n), polyLag_X_pow_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ e1 s, h]
  congr 1
  have e2 : ∀ s ∈ Ioi (0 : ℝ), polyLag (α + n) (X ^ (j - n)) s =
      polyLag (((j - n : ℕ) : ℝ) + (α + n)) 1 s := by
    intro s hs
    have hs : 0 < s := hs
    simp only [polyLag, eval_pow, eval_X, eval_one, one_mul, Real.rpow_add hs, Real.rpow_natCast,
      ofReal_mul, ofReal_pow]
    ring
  have hα' : -1 < ((j - n : ℕ) : ℝ) + (α + n) := by
    have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : (0 : ℝ) ≤ (j - n : ℕ) := Nat.cast_nonneg _
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_polyLag_one hα']

theorem integral_pow_mul_laguerreMonic_of_lt {α : ℝ} (hα : -1 < α) {n j : ℕ} (h : j < n) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ j * polyLag α (laguerreMonic α n) s = 0 := by
  rw [integral_pow_mul_laguerreMonic hα, Nat.descFactorial_of_lt h]; simp

theorem integral_pow_mul_laguerreMonic_self {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ n * polyLag α (laguerreMonic α n) s =
      laguerreNorm α n := by
  rw [integral_pow_mul_laguerreMonic hα, Nat.descFactorial_self, Nat.sub_self, laguerreNorm]
  simp [add_comm α (n : ℝ)]

theorem integral_pow_mul_laguerreMonic_add_one {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (n + 1) * polyLag α (laguerreMonic α n) s =
      (n + 1 : ℂ) * ((n : ℂ) + α + 1) * laguerreNorm α n := by
  have hd : (n + 1).descFactorial n = (n + 1).factorial := by
    have := Nat.factorial_mul_descFactorial (show n ≤ n + 1 by omega)
    simpa [Nat.factorial_one] using this
  rw [integral_pow_mul_laguerreMonic hα, hd, Nat.add_sub_cancel_left,
    show (((1 : ℕ) : ℝ) + (α + n) + 1) = ((n : ℝ) + α + 1) + 1 by push_cast; ring,
    Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n]), Nat.factorial_succ,
    laguerreNorm]
  push_cast; ring

/-! ### Laguerre Cauchy transform, jumps, determinant, and asymptotics (Remark 3.3) -/

/-- The Laguerre density extended by `0` on `(-∞, 0]`. -/
noncomputable def laguerreWeight (α : ℝ) (p : ℂ[X]) (s : ℝ) : ℂ :=
  if 0 < s then polyLag α p s else 0

/-- The Cauchy transform
`C_+[π_n^(α) w_α](ζ) = (2πi)⁻¹ ∫_0^∞ π_n^(α)(s) s^α e^(-s) / (s - ζ) ds`. -/
noncomputable def laguerreCauchy (α : ℝ) (n : ℕ) (ζ : ℂ) : ℂ :=
  cauchyTransform (laguerreWeight α (laguerreMonic α n)) ζ

/-- The single-ray jump data of the Laguerre hard-edge companion RHP on `Σ₁ = (0, +∞)`. -/
noncomputable def laguerreJumpData (α : ℝ) : JumpData (Fin 2) (Fin 1) where
  ray _ := Ray.ofAngle 0
  jump _ ζ := !![1, ζ ^ (α : ℂ) * exp (-ζ); 0, 1]

/-- The explicit Fokas–Its–Kitaev solution `Y_k^(α)` of the Laguerre hard-edge outpost RHP
(Remark 3.3). -/
noncomputable def laguerreY (α : ℝ) : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, ζ => !![1, laguerreCauchy α 0 ζ; 0, 1]
  | k + 1, ζ => !![(laguerreMonic α (k + 1)).eval ζ, laguerreCauchy α (k + 1) ζ;
      -(2 * π * I) / laguerreNorm α k * (laguerreMonic α k).eval ζ,
      -(2 * π * I) / laguerreNorm α k * laguerreCauchy α k ζ]

/-- The `ζ⁻¹` expansion coefficient `Y_{k,1}^(α)` (Remark 3.3). -/
noncomputable def laguerreYOne (α : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, I * laguerreNorm α 0 / (2 * π); 0, 0]
  | k + 1 => !![-((k + 1 : ℂ) * ((k + 1 : ℂ) + α)), I * laguerreNorm α (k + 1) / (2 * π);
      -(2 * π * I) / laguerreNorm α k, (k + 1 : ℂ) * ((k + 1 : ℂ) + α)]

theorem det_laguerreJump (α : ℝ) (ζ : ℂ) : ((laguerreJumpData α).jump 0 ζ).det = 1 := by
  simp [laguerreJumpData, Matrix.det_fin_two]

theorem trace_laguerreYOne (α : ℝ) (k : ℕ) : (laguerreYOne α k).trace = 0 := by
  cases k <;> simp [laguerreYOne, Matrix.trace_fin_two]

/-- Constant-jump gauge on `Σ₁ = (0, +∞)`: conjugating `J_Lag(x)` by
`diag(x^(α/2) e^(-x/2), ...)` yields the constant unipotent jump `!![1, 1; 0, 1]`. -/
theorem laguerre_constant_jump_gauge (α : ℝ) {x : ℝ} (hx : 0 < x) :
    let d : ℂ := (x : ℂ) ^ (α / 2 : ℂ) * exp (-(x : ℂ) / 2)
    !![d⁻¹, 0; 0, d] * (laguerreJumpData α).jump 0 x * !![d, 0; 0, d⁻¹] =
      !![1, 1; 0, 1] := by
  intro d
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hp0 : (x : ℂ) ^ (α / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hx0]
  have hd0 : d ≠ 0 := mul_ne_zero hp0 (exp_ne_zero _)
  have hp : ((x : ℂ) ^ (α / 2 : ℂ))⁻¹ * (x : ℂ) ^ (α : ℂ) *
      ((x : ℂ) ^ (α / 2 : ℂ))⁻¹ = 1 := by
    rw [← cpow_neg, ← cpow_add _ _ hx0, ← cpow_add _ _ hx0]
    have e : -(α / 2 : ℂ) + (α : ℂ) + -(α / 2 : ℂ) = 0 := by ring
    rw [e, cpow_zero]
  have he : (exp (-(x : ℂ) / 2))⁻¹ * exp (-(x : ℂ)) * (exp (-(x : ℂ) / 2))⁻¹ = 1 := by
    rw [← exp_neg, ← exp_add, ← exp_add]
    have e : -(-(x : ℂ) / 2) + -(x : ℂ) + -(-(x : ℂ) / 2) = 0 := by ring
    rw [e, exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laguerreJumpData, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hd0,
      mul_inv_cancel₀ hd0]
  simp only [d, mul_inv]
  calc ((x : ℂ) ^ (α / 2 : ℂ))⁻¹ * (exp (-(x : ℂ) / 2))⁻¹ *
        ((x : ℂ) ^ (α : ℂ) * exp (-(x : ℂ))) *
        (((x : ℂ) ^ (α / 2 : ℂ))⁻¹ * (exp (-(x : ℂ) / 2))⁻¹)
      = (((x : ℂ) ^ (α / 2 : ℂ))⁻¹ * (x : ℂ) ^ (α : ℂ) *
          ((x : ℂ) ^ (α / 2 : ℂ))⁻¹) *
        ((exp (-(x : ℂ) / 2))⁻¹ * exp (-(x : ℂ)) * (exp (-(x : ℂ) / 2))⁻¹) := by ring
    _ = 1 := by rw [hp, he, mul_one]

theorem mem_laguerre_contour_compl :
    ζ ∈ (laguerreJumpData α).contourᶜ ↔ ζ.im ≠ 0 ∨ ζ.re < 0 := by
  have hπ := Real.pi_pos
  simp only [JumpData.contour, laguerreJumpData, mem_compl_iff, mem_iUnion, Unique.exists_iff]
  rw [Ray.mem_closedCarrier_ofAngle ⟨by linarith, hπ.le⟩, not_or, arg_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1⟩
    by_cases him : ζ.im = 0
    · right
      by_contra! hre
      exact h1 ⟨hre, him⟩
    · exact Or.inl him
  · rintro (him | hre)
    · exact ⟨fun h ↦ him (by simp [h]), fun h ↦ him h.2⟩
    · exact ⟨fun h ↦ by simp [h] at hre, fun h ↦ by linarith [h.1]⟩

private theorem dist_nonneg_of_mem_compl {ζ : ℂ} (hζ : ζ.im ≠ 0 ∨ ζ.re < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → δ ≤ ‖(s : ℂ) - ζ‖ := by
  rcases hζ with him | hre
  · exact ⟨|ζ.im|, abs_pos.2 him, fun s _ ↦ abs_im_le_norm_sub s ζ⟩
  · refine ⟨-ζ.re, by linarith, fun s hs ↦ ?_⟩
    have h1 := abs_re_le_norm ((s : ℂ) - ζ)
    simp only [sub_re, ofReal_re] at h1
    exact (by linarith : -ζ.re ≤ s - ζ.re).trans ((le_abs_self _).trans h1)

private theorem integrable_laguerreWeight {α : ℝ} (hα : -1 < α) (p : ℂ[X]) :
    Integrable (laguerreWeight α p) := by
  have h := integrableOn_polyLag hα p
  rw [← integrable_indicator_iff measurableSet_Ioi] at h
  refine h.congr (.of_forall fun s ↦ ?_)
  simp [laguerreWeight, indicator]

private theorem laguerreCauchy_eq_setIntegral (α : ℝ) (n : ℕ) (ζ : ℂ) :
    laguerreCauchy α n ζ =
      (2 * π * I)⁻¹ * ∫ s in Ioi (0 : ℝ), polyLag α (laguerreMonic α n) s / (s - ζ) := by
  rw [laguerreCauchy, cauchyTransform, ← integral_indicator measurableSet_Ioi]
  congr 2; funext s
  by_cases hs : 0 < s <;> simp [laguerreWeight, indicator, hs]

private theorem hasDerivAt_cauchyTransform_laguerre {α : ℝ} (hα : -1 < α) (p : ℂ[X])
    {ζ : ℂ} (hζ : ζ.im ≠ 0 ∨ ζ.re < 0) :
    HasDerivAt (cauchyTransform (laguerreWeight α p))
      ((2 * π * I)⁻¹ * ∫ s : ℝ, laguerreWeight α p s / (s - ζ) ^ 2) ζ := by
  obtain ⟨δ, hδ, hdist⟩ := dist_nonneg_of_mem_compl hζ
  have hf := integrable_laguerreWeight hα p
  have hball : ∀ z ∈ Metric.ball ζ (δ / 2), ∀ s : ℝ, 0 < s →
      δ / 2 ≤ ‖(s : ℂ) - z‖ := by
    intro z hz s hs
    have h1 := hdist s hs.le
    have h2 : ‖z - ζ‖ < δ / 2 := by simpa [dist_eq_norm] using hz
    have h3 : ‖(s : ℂ) - ζ‖ ≤ ‖(s : ℂ) - z‖ + ‖z - ζ‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le ((s : ℂ) - z) (z - ζ)
    linarith
  have hi : ∀ z ∈ Metric.ball ζ (δ / 2),
      Integrable fun s : ℝ ↦ laguerreWeight α p s / (s - z) := by
    intro z hz
    refine hf.norm.mul_const ((δ / 2)⁻¹) |>.mono' ?_ (.of_forall fun s ↦ ?_)
    · have hm : AEStronglyMeasurable (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) volume := by
        have : Measurable fun s : ℝ ↦ ((s : ℂ) - z)⁻¹ := by fun_prop
        exact this.aestronglyMeasurable
      exact (hf.aestronglyMeasurable.mul hm).congr
        (.of_forall fun s ↦ by simp only [Pi.mul_apply, div_eq_mul_inv])
    · by_cases hs : 0 < s
      · rw [norm_div, div_eq_mul_inv]
        gcongr
        exact hball z hz s hs
      · simp [laguerreWeight, hs]
  have hi2 : Integrable fun s : ℝ ↦ laguerreWeight α p s / (s - ζ) ^ 2 := by
    refine hf.norm.mul_const (((δ / 2) ^ 2)⁻¹) |>.mono' ?_ (.of_forall fun s ↦ ?_)
    · have hm : AEStronglyMeasurable (fun s : ℝ ↦ (((s : ℂ) - ζ) ^ 2)⁻¹) volume := by
        have : Measurable fun s : ℝ ↦ (((s : ℂ) - ζ) ^ 2)⁻¹ := by fun_prop
        exact this.aestronglyMeasurable
      exact (hf.aestronglyMeasurable.mul hm).congr
        (.of_forall fun s ↦ by simp only [Pi.mul_apply, div_eq_mul_inv])
    · by_cases hs : 0 < s
      · rw [norm_div, norm_pow, div_eq_mul_inv]
        gcongr
        exact hball ζ (Metric.mem_ball_self (half_pos hδ)) s hs
      · simp [laguerreWeight, hs]
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (z : ℂ) (s : ℝ) ↦ laguerreWeight α p s / (s - z))
    (F' := fun z s ↦ laguerreWeight α p s / (s - z) ^ 2)
    (bound := fun s ↦ ‖laguerreWeight α p s‖ * ((δ / 2) ^ 2)⁻¹)
    (Metric.ball_mem_nhds ζ (half_pos hδ))
    (by filter_upwards [Metric.ball_mem_nhds ζ (half_pos hδ)] with z hz using
      (hi z hz).aestronglyMeasurable)
    (hi ζ (Metric.mem_ball_self (half_pos hδ))) hi2.aestronglyMeasurable
    (.of_forall fun s z hz ↦ ?_) (hf.norm.mul_const _)
    (.of_forall fun s z hz ↦ ?_)).2
  · exact hdiff.const_mul (2 * π * I)⁻¹
  · by_cases hs : 0 < s
    · rw [norm_div, norm_pow, div_eq_mul_inv]
      gcongr
      exact hball z hz s hs
    · simp [laguerreWeight, hs]
  · by_cases hs : 0 < s
    · have hne : (s : ℂ) - z ≠ 0 := norm_pos_iff.1 ((half_pos hδ).trans_le (hball z hz s hs))
      have h1 : HasDerivAt (fun w : ℂ ↦ (s : ℂ) - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (s : ℂ)
      refine ((h1.inv hne).const_mul (laguerreWeight α p s)).congr_deriv ?_
      field_simp
    · simp only [laguerreWeight, hs, ↓reduceIte, zero_div]
      exact hasDerivAt_const z (0 : ℂ)

/-- **Holomorphicity (Remark 3.3).** `laguerreY α k` is analytic on `ℂ \ [0, ∞)` for
all `α > -1`. -/
theorem laguerreY_differentiableOn {α : ℝ} (hα : -1 < α) (k : ℕ) :
    DifferentiableOn ℂ (laguerreY α k) (laguerreJumpData α).contourᶜ := by
  intro ζ hζ
  have h := mem_laguerre_contour_compl.1 hζ
  have hC : ∀ n, DifferentiableAt ℂ (laguerreCauchy α n) ζ := fun n ↦
    (hasDerivAt_cauchyTransform_laguerre hα (laguerreMonic α n) h).differentiableAt
  have hP : ∀ n, DifferentiableAt ℂ (fun z ↦ (laguerreMonic α n).eval z) ζ := fun n ↦
    (laguerreMonic α n).differentiableAt
  refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
    DifferentiableAt.differentiableWithinAt ?_
  cases k with
  | zero =>
    match i, j with
    | 0, 0 => exact differentiableAt_const _
    | 0, 1 => exact hC 0
    | 1, 0 => exact differentiableAt_const _
    | 1, 1 => exact differentiableAt_const _
  | succ k =>
    match i, j with
    | 0, 0 => exact hP _
    | 0, 1 => exact hC _
    | 1, 0 => exact (hP k).const_mul _
    | 1, 1 => exact (hC k).const_mul _

/-- **Unit determinant (Remark 3.3).** `det (laguerreY α k ζ) = 1` for all `α > -1` and
`ζ ∈ ℂ \ [0, ∞)`. -/
theorem laguerreY_det {α : ℝ} (hα : -1 < α) (k : ℕ) {ζ : ℂ}
    (hζ : ζ ∈ (laguerreJumpData α).contourᶜ) : (laguerreY α k ζ).det = 1 := by
  cases k with
  | zero => simp [laguerreY, Matrix.det_fin_two]
  | succ k =>
    have h := mem_laguerre_contour_compl.1 hζ
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hI := I_ne_zero
    have hn := laguerreNorm_ne_zero hα k
    obtain ⟨δ, hδ, hdist⟩ := dist_nonneg_of_mem_compl h
    have hi : ∀ p : ℂ[X], IntegrableOn (fun s : ℝ ↦ polyLag α p s / (s - ζ)) (Ioi 0) := by
      intro p
      have hp := integrableOn_polyLag hα p
      refine hp.norm.mul_const δ⁻¹ |>.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
        (.of_forall fun s hs ↦ ?_))
      · have hm : Measurable fun s : ℝ ↦ ((s : ℂ) - ζ)⁻¹ := by fun_prop
        exact (hp.aestronglyMeasurable.mul hm.aestronglyMeasurable).congr
          (.of_forall fun s ↦ by simp only [Pi.mul_apply, div_eq_mul_inv])
      · rw [norm_div, div_eq_mul_inv]
        gcongr
        exact hdist s (le_of_lt hs)
    -- Use `p(s) - p(ζ) = (s - ζ) * q(s)` for both `π_{k+1}` and `π_k`.
    have hdiv : ∀ p : ℂ[X], ∃ q : ℂ[X], p - C (p.eval ζ) = (X - C ζ) * q ∧
        (p.Monic → p.natDegree ≥ 1 → q.Monic ∧ q.natDegree = p.natDegree - 1) ∧
        (p.natDegree ≥ 1 → q.natDegree < p.natDegree) ∧
        (p.natDegree = 0 → q = 0) := by
      intro p
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (show (p - C (p.eval ζ)).IsRoot ζ by simp)
      refine ⟨q, hq, ?_, ?_, ?_⟩
      · intro hm hdeg
        have hsub : (p - C (p.eval ζ)).Monic ∧ (p - C (p.eval ζ)).natDegree = p.natDegree := by
          have hlt : (C (p.eval ζ)).degree < p.degree := by
            refine degree_C_le.trans_lt ?_
            rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast hdeg
          exact ⟨hm.sub_of_left hlt,
            natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt)⟩
        have hX : (X - C ζ).Monic := monic_X_sub_C ζ
        have hq0 : q ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hq; exact hsub.1.ne_zero hq
        have hqm : q.Monic := by
          have := hsub.1
          rw [hq, Monic, leadingCoeff_mul, hX.leadingCoeff, one_mul] at this
          exact this
        have hqd : q.natDegree = p.natDegree - 1 := by
          have := hsub.2
          rw [hq, hX.natDegree_mul hqm, natDegree_X_sub_C] at this
          omega
        exact ⟨hqm, hqd⟩
      · intro hdeg
        by_cases hq0 : q = 0
        · rw [hq0, natDegree_zero]; exact hdeg
        · have hX : (X - C ζ).Monic := monic_X_sub_C ζ
          have hnd : (p - C (p.eval ζ)).natDegree ≤ p.natDegree :=
            (natDegree_sub_le _ _).trans (by simp)
          rw [hq, hX.natDegree_mul' hq0, natDegree_X_sub_C] at hnd
          omega
      · intro hdeg
        have hpC : p = C (p.eval ζ) := by
          rw [eq_C_of_natDegree_eq_zero hdeg]; simp
        rw [hpC, eval_C, sub_self] at hq
        exact (mul_eq_zero.1 hq.symm).resolve_left (monic_X_sub_C ζ).ne_zero
    obtain ⟨q₁, hq₁, hq₁m, -, -⟩ := hdiv (laguerreMonic α (k + 1))
    obtain ⟨q₂, hq₂, -, hq₂lt, hq₂z⟩ := hdiv (laguerreMonic α k)
    obtain ⟨hm₁, hd₁, -⟩ := laguerreMonic_monic_and_coeff α (k + 1)
    obtain ⟨hm₂, hd₂, -⟩ := laguerreMonic_monic_and_coeff α k
    obtain ⟨hq₁_monic, hq₁_deg⟩ := hq₁m hm₁ (by omega)
    rw [hd₁, Nat.add_sub_cancel] at hq₁_deg
    have hI1 : ∫ s in Ioi (0 : ℝ), polyLag α (laguerreMonic α k * q₁) s =
        laguerreNorm α k := by
      have hiter_add : ∀ (m : ℕ) (p q : ℂ[X]),
          derivative^[m] (p + q) = derivative^[m] p + derivative^[m] q := by
        intro m
        induction m with
        | zero => intro p q; rfl
        | succ m ih =>
          intro p q
          rw [Function.iterate_succ_apply, derivative_add, ih,
            Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hdk : derivative^[k] q₁ = C (k.factorial : ℂ) := by
        have hdecomp : q₁ = X ^ k + (q₁ - X ^ k) := by ring
        have hlt : (q₁ - X ^ k).natDegree < k ∨ q₁ - X ^ k = 0 := by
          by_cases h0 : q₁ - X ^ k = 0
          · exact Or.inr h0
          · left
            have hdeg_lt : (q₁ - X ^ k).degree < (k : WithBot ℕ) := by
              rw [← hq₁_deg, ← degree_eq_natDegree hq₁_monic.ne_zero]
              exact degree_sub_lt_left
                (by rw [degree_eq_natDegree hq₁_monic.ne_zero, hq₁_deg, degree_X_pow])
                hq₁_monic.ne_zero (by rw [hq₁_monic.leadingCoeff, leadingCoeff_X_pow])
            exact_mod_cast (degree_eq_natDegree h0 ▸ hdeg_lt)
        have hzero : derivative^[k] (q₁ - X ^ k) = 0 := by
          rcases hlt with hlt | h0
          · exact iterate_derivative_eq_zero hlt
          · rw [h0]; simp
        rw [hdecomp, hiter_add, hzero, add_zero, iterate_derivative_X_pow_eq_C_mul]
        simp [Nat.descFactorial_self]
      rw [integral_laguerreMonic_mul_eq hα, hdk]
      have e : ∀ s, polyLag (α + k) (C (k.factorial : ℂ)) s =
          (k.factorial : ℂ) * polyLag (α + k) 1 s := fun s ↦ by
        rw [← polyLag_C_mul, mul_one]
      rw [setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ e s, integral_const_mul,
        integral_polyLag_one (by linarith [Nat.cast_nonneg (α := ℝ) k]), laguerreNorm,
        add_comm α (k : ℝ)]
    have hI2 : ∫ s in Ioi (0 : ℝ), polyLag α (laguerreMonic α (k + 1) * q₂) s = 0 := by
      have hlt : q₂.natDegree < k + 1 := by
        cases k with
        | zero => rw [hq₂z hd₂]; simp
        | succ m => exact (hq₂lt (by omega)).trans (by omega)
      rw [integral_laguerreMonic_mul_eq hα, iterate_derivative_eq_zero hlt]
      simp [polyLag]
    have hcomb : (laguerreMonic α (k + 1)).eval ζ * laguerreCauchy α k ζ -
        (laguerreMonic α k).eval ζ * laguerreCauchy α (k + 1) ζ =
        -laguerreNorm α k / (2 * π * I) := by
      rw [laguerreCauchy_eq_setIntegral, laguerreCauchy_eq_setIntegral]
      have e : ∀ s ∈ Ioi (0 : ℝ),
          (laguerreMonic α (k + 1)).eval ζ * (polyLag α (laguerreMonic α k) s / (s - ζ)) -
          (laguerreMonic α k).eval ζ * (polyLag α (laguerreMonic α (k + 1)) s / (s - ζ)) =
          polyLag α (laguerreMonic α (k + 1) * q₂) s -
            polyLag α (laguerreMonic α k * q₁) s := by
        intro s hs
        have hne : (s : ℂ) - ζ ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hdist s (le_of_lt hs)))
        have e1 := congrArg (eval (s : ℂ)) hq₁
        have e2 := congrArg (eval (s : ℂ)) hq₂
        simp only [eval_sub, eval_C, eval_mul, eval_X] at e1 e2
        simp only [polyLag, eval_mul]
        field_simp
        linear_combination ((s ^ α * Real.exp (-s) : ℝ) : ℂ) *
          ((laguerreMonic α (k + 1)).eval s * e2 - (laguerreMonic α k).eval s * e1)
      have hsub := integral_sub
        ((hi (laguerreMonic α k)).const_mul ((laguerreMonic α (k + 1)).eval ζ))
        ((hi (laguerreMonic α (k + 1))).const_mul ((laguerreMonic α k).eval ζ))
      rw [integral_const_mul, integral_const_mul] at hsub
      have hint : ∫ s in Ioi (0 : ℝ),
          ((laguerreMonic α (k + 1)).eval ζ * (polyLag α (laguerreMonic α k) s / (s - ζ)) -
            (laguerreMonic α k).eval ζ * (polyLag α (laguerreMonic α (k + 1)) s / (s - ζ))) =
          -laguerreNorm α k := by
        rw [setIntegral_congr_fun measurableSet_Ioi e,
          integral_sub (integrableOn_polyLag hα _) (integrableOn_polyLag hα _),
          hI2, hI1, zero_sub]
      have lhs_eq : (laguerreMonic α (k + 1)).eval ζ *
            ((2 * π * I)⁻¹ *
              ∫ s in Ioi (0 : ℝ), polyLag α (laguerreMonic α k) s / (s - ζ)) -
          (laguerreMonic α k).eval ζ *
            ((2 * π * I)⁻¹ *
              ∫ s in Ioi (0 : ℝ), polyLag α (laguerreMonic α (k + 1)) s / (s - ζ)) =
          (2 * π * I)⁻¹ *
            ((laguerreMonic α (k + 1)).eval ζ *
              (∫ s in Ioi (0 : ℝ), polyLag α (laguerreMonic α k) s / (s - ζ)) -
            (laguerreMonic α k).eval ζ *
              (∫ s in Ioi (0 : ℝ), polyLag α (laguerreMonic α (k + 1)) s / (s - ζ))) := by
        ring
      rw [lhs_eq, ← hsub, hint]
      field_simp
    simp only [laguerreY, Matrix.det_fin_two_of]
    calc (laguerreMonic α (k + 1)).eval ζ *
            (-(2 * π * I) / laguerreNorm α k * laguerreCauchy α k ζ) -
          laguerreCauchy α (k + 1) ζ *
            (-(2 * π * I) / laguerreNorm α k * (laguerreMonic α k).eval ζ)
        = -(2 * π * I) / laguerreNorm α k *
            ((laguerreMonic α (k + 1)).eval ζ * laguerreCauchy α k ζ -
              (laguerreMonic α k).eval ζ * laguerreCauchy α (k + 1) ζ) := by ring
      _ = -(2 * π * I) / laguerreNorm α k * (-laguerreNorm α k / (2 * π * I)) := by rw [hcomb]
      _ = 1 := by field_simp

/-! ### Smooth-cutoff Sokhotski–Plemelj jump on `Σ₁ = (0, +∞)` -/

private theorem exists_isCauchyDensity_laguerre_high {β : ℝ} (hβ : 1 < β) (p : ℂ[X]) :
    ∃ K, IsCauchyDensity (laguerreWeight β p) K := by
  have hbound : ∀ (γ : ℝ) (q : ℂ[X]), 0 ≤ γ →
      ∃ M : ℝ, ∀ s : ℝ, 0 < s → ‖polyLag γ q s‖ ≤ M := by
    intro γ q hγ
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h1 h2 =>
      obtain ⟨M₁, hM₁⟩ := h1
      obtain ⟨M₂, hM₂⟩ := h2
      exact ⟨M₁ + M₂, fun s hs ↦ by
        rw [polyLag_add]; exact (norm_add_le _ _).trans (add_le_add (hM₁ s hs) (hM₂ s hs))⟩
    | monomial m a =>
      obtain ⟨N, hN⟩ := exists_nat_ge (m + γ)
      refine ⟨‖a‖ * (N.factorial * Real.exp 1), fun s hs ↦ ?_⟩
      have h1 : s ^ (m + γ) ≤ (1 + s) ^ N := by
        calc s ^ (m + γ) ≤ (1 + s) ^ (m + γ) :=
              Real.rpow_le_rpow hs.le (by linarith) (by positivity)
          _ ≤ (1 + s) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hN
          _ = (1 + s) ^ N := Real.rpow_natCast _ _
      have h2 := Real.pow_div_factorial_le_exp (1 + s) (by linarith) N
      rw [div_le_iff₀' (by positivity), Real.exp_add] at h2
      rw [polyLag, eval_monomial, norm_mul, norm_mul, norm_pow, norm_real, norm_real,
        Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (by positivity),
        mul_assoc ‖a‖, ← mul_assoc (s ^ m), ← Real.rpow_natCast s m, ← Real.rpow_add hs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
      have h3 : (1 + s) ^ N * Real.exp (-s) ≤ N.factorial * Real.exp 1 := by
        calc (1 + s) ^ N * Real.exp (-s)
            ≤ (Real.exp 1 * Real.exp s * N.factorial) * Real.exp (-s) := by
              gcongr; linarith
          _ = N.factorial * Real.exp 1 * (Real.exp s * Real.exp (-s)) := by ring
          _ = N.factorial * Real.exp 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero,
                mul_one]
      calc s ^ ((m : ℝ) + γ) * Real.exp (-s) ≤ (1 + s) ^ N * Real.exp (-s) := by gcongr
        _ ≤ _ := h3
  obtain ⟨K, hK⟩ := hbound β ((1 + X ^ 2) * p) (by linarith)
  obtain ⟨L₁, hL₁⟩ := hbound (β - 1) (C (β : ℂ) * p) (by linarith)
  obtain ⟨L₂, hL₂⟩ := hbound β (derivative p - p) (by linarith)
  set L := max 0 (L₁ + L₂)
  have hderiv : ∀ s : ℝ, HasDerivAt (laguerreWeight β p)
      (if 0 < s then polyLag (β - 1) (C (β : ℂ) * p) s + polyLag β (derivative p - p) s else 0)
      s := by
    intro s
    rcases lt_trichotomy 0 s with hs | rfl | hs
    · have hd1 : HasDerivAt (fun x : ℝ ↦ p.eval (x : ℂ)) ((derivative p).eval (s : ℂ)) s :=
        (p.hasDerivAt (s : ℂ)).comp_ofReal
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ β * Real.exp (-x))
          ((β * s ^ (β - 1) - s ^ β) * Real.exp (-s)) s := by
        have d1 := Real.hasDerivAt_rpow_const (x := s) (p := β) (Or.inl hs.ne')
        have d2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_neg s).exp
        refine (d1.mul d2).congr_deriv ?_; ring
      have hd : HasDerivAt (laguerreWeight β p)
          ((derivative p).eval (s : ℂ) * ((s ^ β * Real.exp (-s) : ℝ) : ℂ) +
            p.eval (s : ℂ) * (((β * s ^ (β - 1) - s ^ β) * Real.exp (-s) : ℝ) : ℂ)) s :=
        (hd1.mul hd2.ofReal_comp).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
          have hx : 0 < x := hx
          simp only [laguerreWeight, hx, ↓reduceIte, polyLag, Pi.mul_apply])
      refine hd.congr_deriv ?_
      simp only [hs, ↓reduceIte, polyLag, eval_mul, eval_C, eval_sub, ofReal_mul, ofReal_sub]
      ring
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [lt_self_iff_false, ↓reduceIte, laguerreWeight, sub_zero, zero_add]
      obtain ⟨M, hM⟩ := hbound 0 p le_rfl
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 one_pos)
      have hpow : Tendsto (fun t : ℝ ↦ M * |t| ^ (β - 1)) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ |t| ^ (β - 1)) (𝓝 0) (𝓝 0) := by
          have := (Real.continuousAt_rpow_const 0 (β - 1) (Or.inr (by linarith))).tendsto.comp
            (by simpa using continuous_abs.tendsto (0 : ℝ))
          simpa [Function.comp_def, Real.zero_rpow (by linarith : β - 1 ≠ 0)] using this
        simpa using (h1.const_mul M).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hpow
      filter_upwards [self_mem_nhdsWithin] with t ht
      by_cases htp : 0 < t
      · simp only [htp, ↓reduceIte]
        have hrel : polyLag β p t = ((t ^ β : ℝ) : ℂ) * polyLag 0 p t := by
          simp only [polyLag, Real.rpow_zero, one_mul, ofReal_mul]; ring
        rw [hrel, norm_smul, norm_mul, norm_inv, norm_real,
          Real.norm_of_nonneg htp.le, Real.norm_of_nonneg (by positivity), abs_of_pos htp]
        have htp' : t⁻¹ * t ^ β = t ^ (β - 1) := by
          rw [Real.rpow_sub htp, Real.rpow_one, div_eq_inv_mul]
        calc t⁻¹ * (t ^ β * ‖polyLag 0 p t‖) = t ^ (β - 1) * ‖polyLag 0 p t‖ := by
              rw [← mul_assoc, htp']
          _ ≤ t ^ (β - 1) * M := by gcongr; exact hM t htp
          _ = M * t ^ (β - 1) := mul_comm _ _
      · simp [htp]; positivity
    · have hd : HasDerivAt (laguerreWeight β p) 0 s :=
        (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Iio.mem_nhds hs] with x hx
          have hx : x < 0 := hx
          simp [laguerreWeight, not_lt.2 hx.le])
      simpa [not_lt.2 hs.le] using hd
  refine ⟨max K L, fun s ↦ ?_, fun s t ↦ ?_⟩
  · by_cases hs : 0 < s
    · have h1 : polyLag β ((1 + X ^ 2) * p) s = ((1 + s ^ 2 : ℝ) : ℂ) * polyLag β p s := by
        simp [polyLag, mul_assoc]
      have h2 : (0 : ℝ) < 1 + s ^ 2 := by positivity
      have h3 := hK s hs
      rw [h1, norm_mul, norm_real, Real.norm_of_nonneg h2.le] at h3
      simp only [laguerreWeight, hs, ↓reduceIte]
      rw [← div_eq_mul_inv, le_div_iff₀' h2]
      exact h3.trans (le_max_left _ _)
    · simp only [laguerreWeight, hs, ↓reduceIte, norm_zero]
      have hL0 : 0 ≤ L := le_max_left _ _
      have : 0 ≤ max K L := le_trans hL0 (le_max_right _ _)
      positivity
  · have hbnd : ∀ x : ℝ, ‖if 0 < x then
        polyLag (β - 1) (C (β : ℂ) * p) x + polyLag β (derivative p - p) x
        else 0‖ ≤ L := by
      intro x
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte]
        exact ((norm_add_le _ _).trans
          (add_le_add (hL₁ x hx) (hL₂ x hx))).trans (le_max_right _ _)
      · simp only [hx, ↓reduceIte, norm_zero]; exact le_max_left _ _
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := laguerreWeight β p) (C := L) (fun x _ ↦ (hderiv x).hasDerivWithinAt)
      (fun x _ ↦ hbnd x) (mem_univ t) (mem_univ s)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- Algebraic reduction of `cauchyTransform (laguerreWeight α p)` to `α + 2 > 1`. -/
private theorem cauchyTransform_laguerre_shift2 {α : ℝ} (hα : -1 < α) (p : ℂ[X])
    {ζ : ℂ} (hζ : ζ.im ≠ 0 ∨ ζ.re < 0) :
    cauchyTransform (laguerreWeight α p) ζ =
      (ζ ^ 2)⁻¹ * cauchyTransform (laguerreWeight (α + 2) p) ζ -
      (2 * π * I)⁻¹ * (ζ ^ 2)⁻¹ *
        ((∫ s in Ioi (0 : ℝ), polyLag (α + 1) p s) +
          ζ * (∫ s in Ioi (0 : ℝ), polyLag α p s)) := by
  have h0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  obtain ⟨δ, hδ, hdist⟩ := dist_nonneg_of_mem_compl hζ
  have hi : ∀ (γ : ℝ), -1 < γ →
      IntegrableOn (fun s : ℝ ↦ polyLag γ p s / (s - ζ)) (Ioi 0) := by
    intro γ hγ
    have hp := integrableOn_polyLag hγ p
    refine hp.norm.mul_const δ⁻¹ |>.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun s hs ↦ ?_))
    · have hm : Measurable fun s : ℝ ↦ ((s : ℂ) - ζ)⁻¹ := by fun_prop
      exact (hp.aestronglyMeasurable.mul hm.aestronglyMeasurable).congr
        (.of_forall fun s ↦ by simp only [Pi.mul_apply, div_eq_mul_inv])
    · rw [norm_div, div_eq_mul_inv]
      gcongr
      exact hdist s (le_of_lt hs)
  have hct : ∀ γ : ℝ, cauchyTransform (laguerreWeight γ p) ζ =
      (2 * π * I)⁻¹ * ∫ s in Ioi (0 : ℝ), polyLag γ p s / (s - ζ) := fun γ ↦ by
    rw [cauchyTransform, ← integral_indicator measurableSet_Ioi]
    congr 2; funext s
    by_cases hs : 0 < s <;> simp [laguerreWeight, indicator, hs]
  have e : ∀ s ∈ Ioi (0 : ℝ), polyLag (α + 2) p s / (s - ζ) =
      ζ ^ 2 * (polyLag α p s / (s - ζ)) + (polyLag (α + 1) p s + ζ * polyLag α p s) := by
    intro s hs
    have hs : 0 < s := hs
    have hne : (s : ℂ) - ζ ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hdist s hs.le))
    have h1 : s ^ (α + 1) = s ^ α * s := Real.rpow_add_one hs.ne' α
    have h2 : s ^ (α + 2) = s ^ α * s ^ 2 := by rw [Real.rpow_add hs]; norm_cast
    simp only [polyLag, h1, h2, ofReal_mul, ofReal_pow]
    field_simp; ring
  have hint : ∫ s in Ioi (0 : ℝ), polyLag (α + 2) p s / (s - ζ) =
      ζ ^ 2 * (∫ s in Ioi (0 : ℝ), polyLag α p s / (s - ζ)) +
      ((∫ s in Ioi (0 : ℝ), polyLag (α + 1) p s) +
        ζ * (∫ s in Ioi (0 : ℝ), polyLag α p s)) := by
    have h1 := integral_add ((hi α hα).const_mul (ζ ^ 2))
      ((integrableOn_polyLag (α := α + 1) (by linarith) p).add
        ((integrableOn_polyLag hα p).const_mul ζ))
    have h2 := integral_add (integrableOn_polyLag (α := α + 1) (by linarith) p)
      ((integrableOn_polyLag hα p).const_mul ζ)
    simp only [Pi.add_apply] at h1 h2
    rw [setIntegral_congr_fun measurableSet_Ioi e, h1, integral_const_mul, h2, integral_const_mul]
  rw [hct α, hct (α + 2), hint]
  field_simp; ring

/-- One-sided boundary values and Sokhotski–Plemelj jump of `laguerreCauchy α n` at every
`x > 0` for all `α > -1`. -/
theorem exists_laguerreCauchy_boundary {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∃ U L : ℂ → ℂ, ContinuousOn U {0}ᶜ ∧ ContinuousOn L {0}ᶜ ∧
      (∀ ζ, 0 < ζ.im → laguerreCauchy α n ζ = U ζ) ∧
      (∀ ζ, ζ.im < 0 → laguerreCauchy α n ζ = L ζ) ∧
      ∀ x : ℝ, 0 < x → U x = L x + (laguerreMonic α n).eval (x : ℂ) *
        ((x : ℂ) ^ (α : ℂ) * exp (-(x : ℂ))) := by
  obtain ⟨K, hK⟩ := exists_isCauchyDensity_laguerre_high (by linarith : 1 < α + 2)
    (laguerreMonic α n)
  obtain ⟨U₂, L₂, hU₂, hL₂, h1, h2, h3, -⟩ := exists_cauchyTransform_boundary hK
  set M₀ := ∫ s in Ioi (0 : ℝ), polyLag α (laguerreMonic α n) s
  set M₁ := ∫ s in Ioi (0 : ℝ), polyLag (α + 1) (laguerreMonic α n) s
  refine ⟨fun ζ ↦
      (ζ ^ 2)⁻¹ * U₂ ζ - (2 * π * I)⁻¹ * (ζ ^ 2)⁻¹ * (M₁ + ζ * M₀),
    fun ζ ↦ (ζ ^ 2)⁻¹ * L₂ ζ - (2 * π * I)⁻¹ * (ζ ^ 2)⁻¹ * (M₁ + ζ * M₀),
    ?_, ?_, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, fun x hx ↦ ?_⟩
  · refine ((continuousOn_pow 2 |>.inv₀ fun z hz ↦ pow_ne_zero 2 hz).mul
      hU₂.continuousOn).sub ?_
    exact (continuousOn_const.mul
      (continuousOn_pow 2 |>.inv₀ fun z hz ↦ pow_ne_zero 2 hz)).mul
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
  · refine ((continuousOn_pow 2 |>.inv₀ fun z hz ↦ pow_ne_zero 2 hz).mul
      hL₂.continuousOn).sub ?_
    exact (continuousOn_const.mul
      (continuousOn_pow 2 |>.inv₀ fun z hz ↦ pow_ne_zero 2 hz)).mul
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
  · rw [laguerreCauchy, cauchyTransform_laguerre_shift2 hα _ (Or.inl hζ.ne'), h1 ζ hζ]
  · rw [laguerreCauchy, cauchyTransform_laguerre_shift2 hα _ (Or.inl hζ.ne), h2 ζ hζ]
  · have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have hsp := h3 x
    have hw : laguerreWeight (α + 2) (laguerreMonic α n) x =
        ((x : ℂ) ^ 2) * ((laguerreMonic α n).eval (x : ℂ) *
          ((x : ℂ) ^ (α : ℂ) * exp (-(x : ℂ)))) := by
      simp only [laguerreWeight, hx, ↓reduceIte, polyLag, Real.rpow_add hx, Real.rpow_two,
        ofReal_cpow hx.le, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_pow]
      ring
    rw [hw] at hsp
    have hsub : U₂ x = L₂ x + ((x : ℂ) ^ 2) * ((laguerreMonic α n).eval (x : ℂ) *
        ((x : ℂ) ^ (α : ℂ) * exp (-(x : ℂ)))) := by linear_combination hsp
    dsimp only
    rw [hsub]
    field_simp; ring

private theorem continuousAt_fin_two {a b c d : ℂ → ℂ} {z : ℂ}
    (ha : ContinuousAt a z) (hb : ContinuousAt b z)
    (hc : ContinuousAt c z) (hd : ContinuousAt d z) :
    ContinuousAt (fun w ↦ !![a w, b w; c w, d w]) z := by
  refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j
  exacts [ha, hb, hc, hd]

/-- **Jump relation (Remark 3.3).** For every `α > -1` and `k : ℕ`, `laguerreY α k` satisfies
`Y_+ = Y_- !![1, ζ^α e^(-ζ); 0, 1]` on the single outward ray `Σ₁ = (0, +∞)`. -/
theorem laguerreY_hasJump {α : ℝ} (hα : -1 < α) (k : ℕ) :
    (laguerreJumpData α).HasJump (laguerreY α k) := by
  have hπ := Real.pi_pos
  intro j z hz _
  fin_cases j
  change z ∈ (Ray.ofAngle 0).carrier at hz
  obtain ⟨h0, harg⟩ := (Ray.mem_carrier_ofAngle ⟨by linarith, hπ.le⟩).1 hz
  obtain ⟨hre0, him0⟩ := arg_eq_zero_iff.1 harg
  have hx : 0 < z.re := hre0.lt_of_ne fun h ↦ h0 (Complex.ext h.symm him0)
  have hz_eq : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him0])
  have hz_mem : z ∈ ({0}ᶜ : Set ℂ) := h0
  cases k with
  | zero =>
    obtain ⟨U, L, hU, hL, h1, h2, h3⟩ := exists_laguerreCauchy_boundary hα 0
    have hUc : ContinuousAt (fun w ↦ !![1, U w; 0, 1]) z :=
      continuousAt_fin_two continuousAt_const
        (hU.continuousAt (isOpen_compl_singleton.mem_nhds hz_mem))
        continuousAt_const continuousAt_const
    have hLc : ContinuousAt (fun w ↦ !![1, L w; 0, 1]) z :=
      continuousAt_fin_two continuousAt_const
        (hL.continuousAt (isOpen_compl_singleton.mem_nhds hz_mem))
        continuousAt_const continuousAt_const
    refine exists_boundaryValues (M := fun w ↦ !![1, L w; 0, 1])
      (M' := fun w ↦ !![1, U w; 0, 1]) ?_ ?_ (hLc.tendsto.mono_left nhdsWithin_le_nhds)
      (hUc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simp [laguerreY, h2 w (mem_right_zero.1 hw)]
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simp [laguerreY, h1 w (mem_left_zero.1 hw)]
    · rw [hz_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [laguerreJumpData, Matrix.mul_apply, Fin.sum_univ_two, h3 z.re hx, add_comm]
  | succ k =>
    obtain ⟨U, L, hU, hL, h1, h2, h3⟩ := exists_laguerreCauchy_boundary hα (k + 1)
    obtain ⟨U', L', hU', hL', h1', h2', h3'⟩ := exists_laguerreCauchy_boundary hα k
    set c := -(2 * π * I) / laguerreNorm α k with hc
    have hP : ∀ n, ContinuousAt (fun w ↦ (laguerreMonic α n).eval w) z := fun n ↦
      (Polynomial.differentiable (𝕜 := ℂ) (laguerreMonic α n)).continuous.continuousAt
    have hUc : ContinuousAt (fun w ↦ !![(laguerreMonic α (k + 1)).eval w, U w;
        c * (laguerreMonic α k).eval w, c * U' w]) z :=
      continuousAt_fin_two (hP (k + 1))
        (hU.continuousAt (isOpen_compl_singleton.mem_nhds hz_mem))
        (continuousAt_const.mul (hP k))
        (continuousAt_const.mul (hU'.continuousAt (isOpen_compl_singleton.mem_nhds hz_mem)))
    have hLc : ContinuousAt (fun w ↦ !![(laguerreMonic α (k + 1)).eval w, L w;
        c * (laguerreMonic α k).eval w, c * L' w]) z :=
      continuousAt_fin_two (hP (k + 1))
        (hL.continuousAt (isOpen_compl_singleton.mem_nhds hz_mem))
        (continuousAt_const.mul (hP k))
        (continuousAt_const.mul (hL'.continuousAt (isOpen_compl_singleton.mem_nhds hz_mem)))
    refine exists_boundaryValues
      (M := fun w ↦ !![(laguerreMonic α (k + 1)).eval w, L w;
        c * (laguerreMonic α k).eval w, c * L' w])
      (M' := fun w ↦ !![(laguerreMonic α (k + 1)).eval w, U w;
        c * (laguerreMonic α k).eval w, c * U' w])
      ?_ ?_ (hLc.tendsto.mono_left nhdsWithin_le_nhds)
      (hUc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simp [laguerreY, h2 w (mem_right_zero.1 hw), h2' w (mem_right_zero.1 hw), hc]
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simp [laguerreY, h1 w (mem_left_zero.1 hw), h1' w (mem_left_zero.1 hw), hc]
    · rw [hz_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [laguerreJumpData, Matrix.mul_apply, Fin.sum_univ_two, h3 z.re hx, h3' z.re hx] <;>
        ring

/-! ### Asymptotics of `laguerreY α k` at infinity (Remark 3.3) -/

/-- Uniform bound for `cauchyTransform (laguerreWeight β p)` on `ℂ \ [0, ∞)` when `β > 1`. -/
private theorem exists_norm_cauchyTransform_laguerre_high_le
    {β : ℝ} (hβ : 1 < β) (p : ℂ[X]) :
    ∃ K : ℝ, ∀ ζ : ℂ, ζ.im ≠ 0 ∨ ζ.re < 0 →
      ‖cauchyTransform (laguerreWeight β p) ζ‖ ≤ K := by
  obtain ⟨K, hK⟩ := exists_isCauchyDensity_laguerre_high hβ p
  obtain ⟨U, L, hU, hL, h1, h2, -, h6⟩ := exists_cauchyTransform_boundary hK
  refine ⟨4 * K, fun ζ hζ ↦ ?_⟩
  rcases hζ with him | hre
  · rcases lt_or_gt_of_ne him with h | h
    · rw [h2 ζ h]; exact (h6 ζ).2
    · rw [h1 ζ h]; exact (h6 ζ).1
  · rcases lt_trichotomy ζ.im 0 with h | him0 | h
    · rw [h2 ζ h]; exact (h6 ζ).2
    · have hcont : ContinuousAt (cauchyTransform (laguerreWeight β p)) ζ :=
        (hasDerivAt_cauchyTransform_laguerre (by linarith) p (Or.inr hre)).continuousAt
      have ht : Tendsto (fun t : ℝ ↦ ζ + (t : ℂ) * I) (𝓝[>] 0) (𝓝 ζ) := by
        have : Continuous fun t : ℝ ↦ ζ + (t : ℂ) * I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have hval : Tendsto
          (fun t : ℝ ↦ cauchyTransform (laguerreWeight β p) (ζ + (t : ℂ) * I))
          (𝓝[>] 0) (𝓝 (cauchyTransform (laguerreWeight β p) ζ)) := hcont.tendsto.comp ht
      have hlim : Tendsto (fun t : ℝ ↦ U (ζ + (t : ℂ) * I)) (𝓝[>] 0) (𝓝 (U ζ)) :=
        hU.continuousAt.tendsto.comp ht
      have heq : cauchyTransform (laguerreWeight β p) ζ = U ζ := by
        refine tendsto_nhds_unique (hval.congr' ?_) hlim
        filter_upwards [self_mem_nhdsWithin] with t ht
        have : 0 < (ζ + (t : ℂ) * I).im := by simp [him0]; exact ht
        exact h1 _ this
      rw [heq]; exact (h6 ζ).1
    · rw [h1 ζ h]; exact (h6 ζ).1

/-- Exact Cauchy-transform expansion for `laguerreWeight α p` valid on all of `ℂ \ [0, ∞)`. -/
private theorem laguerreCauchy_expansion {α : ℝ} (hα : -1 < α) (n M : ℕ)
    {ζ : ℂ} (hζ : ζ.im ≠ 0 ∨ ζ.re < 0) :
    laguerreCauchy α n ζ =
      -(2 * π * I)⁻¹ * ∑ j ∈ Finset.range M,
        (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ j * polyLag α (laguerreMonic α n) s) *
          (ζ ^ (j + 1))⁻¹ +
      (ζ ^ M)⁻¹ * cauchyTransform (laguerreWeight (α + M) (laguerreMonic α n)) ζ := by
  have h0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  obtain ⟨δ, hδ, hdist⟩ := dist_nonneg_of_mem_compl hζ
  have hi : ∀ m : ℕ, IntegrableOn
      (fun s : ℝ ↦ polyLag (α + m) (laguerreMonic α n) s / (s - ζ)) (Ioi 0) := by
    intro m
    have hp := integrableOn_polyLag (α := α + m) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (laguerreMonic α n)
    refine hp.norm.mul_const δ⁻¹ |>.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun s hs ↦ ?_))
    · have hm : Measurable fun s : ℝ ↦ ((s : ℂ) - ζ)⁻¹ := by fun_prop
      exact (hp.aestronglyMeasurable.mul hm.aestronglyMeasurable).congr
        (.of_forall fun s ↦ by simp only [Pi.mul_apply, div_eq_mul_inv])
    · rw [norm_div, div_eq_mul_inv]
      gcongr
      exact hdist s (le_of_lt hs)
  have hct : ∀ m : ℕ, cauchyTransform (laguerreWeight (α + m) (laguerreMonic α n)) ζ =
      (2 * π * I)⁻¹ * ∫ s in Ioi (0 : ℝ),
        polyLag (α + m) (laguerreMonic α n) s / (s - ζ) := fun m ↦ by
    rw [cauchyTransform, ← integral_indicator measurableSet_Ioi]
    congr 2; funext s
    by_cases hs : 0 < s <;> simp [laguerreWeight, indicator, hs]
  induction M with
  | zero => simp [laguerreCauchy]
  | succ M ih =>
    have hstep : cauchyTransform (laguerreWeight (α + (M + 1 : ℕ)) (laguerreMonic α n)) ζ =
        ζ * cauchyTransform (laguerreWeight (α + M) (laguerreMonic α n)) ζ +
        (2 * π * I)⁻¹ *
          ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ M * polyLag α (laguerreMonic α n) s := by
      rw [hct (M + 1), hct M]
      have e : ∀ s ∈ Ioi (0 : ℝ),
          polyLag (α + (M + 1 : ℕ)) (laguerreMonic α n) s / (s - ζ) =
          ζ * (polyLag (α + M) (laguerreMonic α n) s / (s - ζ)) +
          (s : ℂ) ^ M * polyLag α (laguerreMonic α n) s := by
        intro s hs
        have hs : 0 < s := hs
        have hne : (s : ℂ) - ζ ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hdist s hs.le))
        have h1 : s ^ (α + (M : ℝ)) = s ^ α * s ^ M := by rw [Real.rpow_add hs]; norm_cast
        have h2 : s ^ (α + ((M + 1 : ℕ) : ℝ)) = s ^ α * s ^ (M + 1) := by
          rw [Real.rpow_add hs]; norm_cast
        simp only [polyLag, h1, h2, ofReal_mul, ofReal_pow]
        field_simp; ring
      have hiM : IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ M * polyLag α (laguerreMonic α n) s)
          (Ioi 0) := by
        simpa only [← polyLag_X_pow_mul] using
          integrableOn_polyLag hα (X ^ M * laguerreMonic α n)
      rw [setIntegral_congr_fun measurableSet_Ioi e,
        integral_add ((hi M).const_mul ζ) hiM, integral_const_mul]
      ring
    rw [ih, hstep, Finset.sum_range_succ]
    field_simp; ring

/-- Asymptotics of `laguerreCauchy α n` at infinity on `ℂ \ [0, ∞)` for all `α > -1`. -/
theorem laguerreCauchy_isBigO {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (fun ζ : ℂ ↦ laguerreCauchy α n ζ * ζ ^ (n + 1) -
        (-laguerreNorm α n / (2 * π * I) * (1 + (n + 1 : ℂ) * ((n : ℂ) + α + 1) * ζ⁻¹)))
      =O[cobounded ℂ ⊓ 𝓟 (laguerreJumpData α).contourᶜ] fun ζ ↦ (ζ ^ 2)⁻¹ := by
  obtain ⟨K, hK⟩ := exists_norm_cauchyTransform_laguerre_high_le
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n] : 1 < α + ((n + 3 : ℕ) : ℝ))
    (laguerreMonic α n)
  set m₂ := ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (n + 2) * polyLag α (laguerreMonic α n) s
  refine IsBigO.of_bound (‖(2 * π * I : ℂ)⁻¹ * m₂‖ + K) ?_
  rw [eventually_inf_principal]
  filter_upwards [eventually_ne_cobounded 0] with ζ h0 hζ
  have hmem := mem_laguerre_contour_compl.1 hζ
  have h1 := laguerreCauchy_expansion hα n (n + 3) hmem
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero fun j hj ↦ by
      rw [integral_pow_mul_laguerreMonic_of_lt hα (Finset.mem_range.1 hj), zero_mul],
    integral_pow_mul_laguerreMonic_self hα, integral_pow_mul_laguerreMonic_add_one hα] at h1
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have e : laguerreCauchy α n ζ * ζ ^ (n + 1) -
      (-laguerreNorm α n / (2 * π * I) * (1 + (n + 1 : ℂ) * ((n : ℂ) + α + 1) * ζ⁻¹)) =
      (-((2 * π * I : ℂ)⁻¹ * m₂) +
        cauchyTransform (laguerreWeight (α + (n + 3 : ℕ)) (laguerreMonic α n)) ζ) *
          (ζ ^ 2)⁻¹ := by
    rw [h1]
    simp only [m₂]
    field_simp
    ring
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_neg]
  exact add_le_add le_rfl (hK ζ hmem)

/-- **Asymptotics at infinity (Remark 3.3).** For every `α > -1` and `k : ℕ`, uniformly on
`ℂ \ [0, ∞)` as `ζ → ∞`,
`Y_k^(α)(ζ) ζ^(-k σ₃) = I + Y_{k,1}^(α) ζ⁻¹ + O(‖ζ‖⁻²)`. -/
theorem laguerreY_isBigO {α : ℝ} (hα : -1 < α) (k : ℕ) :
    (fun ζ ↦ laguerreY α k ζ * (hermiteRight k ζ)⁻¹ - (1 + ζ⁻¹ • laguerreYOne α k))
      =O[cobounded ℂ ⊓ 𝓟 (laguerreJumpData α).contourᶜ]
      fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
  have e2 : ∀ ζ : ℂ, ‖(ζ ^ 2)⁻¹‖ = ‖ζ‖ ^ (-2 : ℝ) := fun ζ ↦ by
    rw [Real.rpow_neg (norm_nonneg ζ), Real.rpow_ofNat, norm_inv, norm_pow]
  set l := cobounded ℂ ⊓ 𝓟 (laguerreJumpData α).contourᶜ
  have h0 : ∀ᶠ ζ : ℂ in l, ζ ≠ 0 := (eventually_ne_cobounded 0).filter_mono inf_le_left
  have hinv : (fun ζ : ℂ ↦ ζ⁻¹) =O[l] fun _ ↦ (1 : ℂ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono
      (inf_le_left : l ≤ _)] with ζ h
    rw [norm_inv, norm_one, mul_one]; exact inv_le_one_of_one_le₀ h
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have hP : ∀ n, _ =O[l] _ := fun n ↦
    ((laguerreMonic_isBigO α n).mono (inf_le_left : l ≤ _)).norm_right
  have hP' : ∀ n, _ =O[l] _ := fun n ↦
    (((laguerreMonic_isBigO α n).mono (inf_le_left : l ≤ _)).mul hinv).norm_right
  have hC : ∀ n, _ =O[l] _ := fun n ↦ (laguerreCauchy_isBigO hα n).norm_right
  have hC' : ∀ n, _ =O[l] _ := fun n ↦
    ((laguerreCauchy_isBigO hα n).mul hinv).norm_right
  have hsq : ∀ c : ℂ,
      (fun ζ : ℂ ↦ c * (ζ ^ 2)⁻¹) =O[l] fun ζ ↦ ‖(ζ ^ 2)⁻¹‖ :=
    fun c ↦ ((isBigO_refl _ _).const_mul_left c).norm_right
  simp only [mul_one, e2] at hP hP' hC hC' hsq
  refine isBigO_matrix fun i j ↦ ?_
  cases k with
  | zero =>
    match i, j with
    | 0, 0 =>
      refine (isBigO_zero _ _).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [laguerreY, laguerreYOne]
    | 0, 1 =>
      refine ((hC' 0).add (hsq (I * laguerreNorm α 0 / (2 * π) * (α + 1)))).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [laguerreY, laguerreYOne]
      field_simp; ring_nf; simp only [I_sq]; ring
    | 1, 0 =>
      refine (isBigO_zero _ _).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [laguerreY, laguerreYOne]
    | 1, 1 =>
      refine (isBigO_zero _ _).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [laguerreY, laguerreYOne]
  | succ k =>
    have hn := laguerreNorm_ne_zero hα k
    match i, j with
    | 0, 0 =>
      refine (hP (k + 1)).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [laguerreY, laguerreYOne]; ring
    | 0, 1 =>
      refine ((hC' (k + 1)).add (hsq (I * laguerreNorm α (k + 1) / (2 * π) *
        ((k + 2 : ℂ) * ((k + 1 : ℂ) + α + 1))))).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [laguerreY, laguerreYOne]
      field_simp; ring_nf; simp only [I_sq]; ring
    | 1, 0 =>
      refine (((hP' k).const_mul_left (-(2 * π * I) / laguerreNorm α k)).add
        (hsq (-(2 * π * I) / laguerreNorm α k * (-(k : ℂ) * ((k : ℂ) + α))))).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [laguerreY, laguerreYOne]
      field_simp; ring
    | 1, 1 =>
      refine ((hC k).const_mul_left (-(2 * π * I) / laguerreNorm α k)).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [laguerreY, laguerreYOne]
      field_simp; ring

end RiemannHilbert

