module

public import LocalParametrices.Model.PearceyAsymptotics
public import LocalParametrices.RiemannHilbert.RealAxis
public import LocalParametrices.Model.PainleveIISymmetry

/-!
# Chapter 15: the Lax pair and the symmetries of the Pearcey parametrix

* `pearceyPsi_hasDerivAt`, `pearceyPsi_hasDerivAt_param`: the two equations
  `∂ Ψ / ∂ ζ = 𝒜 Ψ` and `∂ Ψ / ∂ ρ = ℬ Ψ`.
* `pearcey_zero_curvature`: the compatibility condition.
* `pearceyPsi_neg`: the parity symmetry.
* `conj_pearceyPsi`: the Schwarz reflection symmetry.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-! ### The Lax pair -/

/-- The matrix `𝒜` of the equation in `ζ`. -/
noncomputable def pearceyA (ρ ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; ρ / 2 + ρ ^ 3 / 54, 0, 1; ζ, ρ / 2 - ρ ^ 3 / 54, 0]

/-- The matrix `ℬ` of the equation in `ρ`. -/
noncomputable def pearceyB (ρ ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-ρ / 12 + ρ ^ 3 / 108, 0, 1 / 2;
    ζ / 2, ρ / 6, 0;
    5 * ρ ^ 2 / 72 - ρ ^ 6 / 5832, ζ / 2, -ρ / 12 - ρ ^ 3 / 108]

theorem trace_pearceyA (ρ ζ : ℂ) : (pearceyA ρ ζ).trace = 0 := by
  simp [pearceyA, Matrix.trace_fin_three]

theorem trace_pearceyB (ρ ζ : ℂ) : (pearceyB ρ ζ).trace = 0 := by
  simp [pearceyB, Matrix.trace_fin_three]; ring

/-- The fourth derivative. -/
theorem pearceyD_four (j : Fin 6) (ρ ζ : ℂ) :
    pearceyD 4 j ρ ζ = ρ * pearceyD 2 j ρ ζ + ζ * pearceyD 1 j ρ ζ + pearceyD 0 j ρ ζ := by
  have h1 := hasDerivAt_pearceyD 3 j ρ ζ
  have h2 := ((hasDerivAt_pearceyD 1 j ρ ζ).const_mul ρ).add
    ((hasDerivAt_id ζ).mul (hasDerivAt_pearceyD 0 j ρ ζ))
  have e : pearceyD 3 j ρ = fun ζ ↦ ρ * pearceyD 1 j ρ ζ + ζ * pearceyD 0 j ρ ζ :=
    funext (pearceyD_three j ρ)
  rw [e] at h1
  refine (h1.unique h2).trans ?_
  simp only [id]; ring

set_option linter.flexible false in
theorem pearceyPiece_apply (k : Fin 6) (ρ ζ : ℂ) (m j : Fin 3) :
    pearceyPiece k ρ ζ m j = pearceyScale ρ * (pearceySign k j *
      (pearceyD m (pearceyIdx k j) ρ ζ -
        if m = 2 then pearceyC ρ * pearceyD 0 (pearceyIdx k j) ρ ζ else 0)) := by
  rw [pearceyPiece, pearceyC0_inv, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three,
    ← pearceyScale, smul_eq_mul]
  fin_cases m <;> simp [pearceyPhi]
  exact Or.inl (by ring)

theorem hasDerivAt_pearceyPiece (k : Fin 6) (ρ ζ : ℂ) :
    HasDerivAt (pearceyPiece k ρ) (pearceyA ρ ζ * pearceyPiece k ρ ζ) ζ := by
  refine hasDerivAt_matrix fun m j ↦ ?_
  have h : ∀ n, HasDerivAt (pearceyD n (pearceyIdx k j) ρ) (pearceyD (n + 1) (pearceyIdx k j) ρ ζ)
    ζ := fun n ↦ hasDerivAt_pearceyD n _ ρ ζ
  have h3 := pearceyD_three (pearceyIdx k j) ρ ζ
  simp only [pearceyPiece_apply]
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [pearceyPiece_apply]
  fin_cases m
  · refine (((h 0).const_mul (pearceySign k j)).const_mul (pearceyScale ρ)).congr_deriv
      ?_ |>.congr_of_eventuallyEq (.of_forall fun z ↦ by simp)
    simp [pearceyA]
  · refine (((h 1).const_mul (pearceySign k j)).const_mul (pearceyScale ρ)).congr_deriv
      ?_ |>.congr_of_eventuallyEq (.of_forall fun z ↦ by simp)
    simp [pearceyA, pearceyC]; ring
  · refine ((((h 2).sub ((h 0).const_mul (pearceyC ρ))).const_mul (pearceySign k j)).const_mul
      (pearceyScale ρ)).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun z ↦ by simp)
    simp [pearceyA, pearceyC, h3]; ring

/-- **The equation in `ζ`.** -/
theorem pearceyPsi_hasDerivAt (ρ : ℂ) {ζ : ℂ} (h : ζ ∈ (pearceyRHP ρ).contourᶜ) :
    HasDerivAt (pearceyPsi ρ) (pearceyA ρ ζ * pearceyPsi ρ ζ) ζ :=
  (pearceyPsi_isSectorial ρ).hasDerivAt pearceyAngle_isSectorAngles (fun _ ↦ rfl)
    (fun k z ↦ hasDerivAt_pearceyPiece k ρ z) h

theorem hasDerivAt_pearceyScale (ρ : ℂ) :
    HasDerivAt pearceyScale (-(ρ / 3) * pearceyScale ρ) ρ := by
  have h1 : HasDerivAt (fun ρ : ℂ ↦ -ρ ^ 2 / 6) (-(ρ / 3)) ρ := by
    refine ((hasDerivAt_pow 2 ρ).neg.div_const 6).congr_deriv ?_
    norm_num; ring
  refine ((h1.cexp.div_const _).neg).congr_deriv ?_
  rw [pearceyScale]; ring

theorem hasDerivAt_pearceyC (ρ : ℂ) : HasDerivAt pearceyC (1 / 2 + ρ ^ 2 / 18) ρ := by
  refine (((hasDerivAt_id ρ).div_const 2).add
    ((hasDerivAt_pow 3 ρ).div_const 54)).congr_deriv ?_
  norm_num; ring

theorem hasDerivAt_pearceyPiece_param (k : Fin 6) (ρ ζ : ℂ) :
    HasDerivAt (fun ρ ↦ pearceyPiece k ρ ζ) (pearceyB ρ ζ * pearceyPiece k ρ ζ) ρ := by
  refine hasDerivAt_matrix fun m j ↦ ?_
  have h : ∀ n, HasDerivAt (fun ρ ↦ pearceyD n (pearceyIdx k j) ρ ζ)
    (1 / 2 * pearceyD (n + 2) (pearceyIdx k j) ρ ζ) ρ := fun n ↦ hasDerivAt_pearceyD_param n _ ρ ζ
  have h3 := pearceyD_three (pearceyIdx k j) ρ ζ
  have h4 := pearceyD_four (pearceyIdx k j) ρ ζ
  have hs := hasDerivAt_pearceyScale ρ
  simp only [pearceyPiece_apply]
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [pearceyPiece_apply]
  fin_cases m
  · refine (hs.mul ((h 0).const_mul (pearceySign k j))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun z ↦ by simp)
    simp [pearceyB, pearceyC]; ring
  · refine (hs.mul ((h 1).const_mul (pearceySign k j))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun z ↦ by simp)
    simp [pearceyB, pearceyC, h3]; ring
  · refine (hs.mul (((h 2).sub ((hasDerivAt_pearceyC ρ).mul (h 0))).const_mul
      (pearceySign k j))).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun z ↦ by simp)
    simp [pearceyB, pearceyC, h4]; ring

/-- **The equation in `ρ`.** -/
theorem pearceyPsi_hasDerivAt_param (ρ : ℂ) {ζ : ℂ} (h : ζ ∈ (pearceyRHP ρ).contourᶜ) :
    HasDerivAt (fun ρ ↦ pearceyPsi ρ ζ) (pearceyB ρ ζ * pearceyPsi ρ ζ) ρ := by
  obtain ⟨h0, k, hk⟩ := pearceyAngle_isSectorAngles.exists_sector (D := (pearceyRHP ρ).toJumpData)
    (fun _ ↦ rfl) h
  have e : ∀ ρ, pearceyPsi ρ ζ = pearceyPiece k ρ ζ := fun ρ ↦
    pearceyPsi_isSectorial ρ k ζ h0 hk
  simp only [e]
  exact hasDerivAt_pearceyPiece_param k ρ ζ

/-- **The zero-curvature condition** `∂_ρ 𝒜 - ∂_ζ ℬ + [𝒜, ℬ] = 0`. -/
theorem pearcey_zero_curvature (ρ ζ : ℂ) : ∃ A' B' : Matrix (Fin 3) (Fin 3) ℂ,
    HasDerivAt (fun ρ ↦ pearceyA ρ ζ) A' ρ ∧ HasDerivAt (pearceyB ρ) B' ζ ∧
      A' - B' + (pearceyA ρ ζ * pearceyB ρ ζ - pearceyB ρ ζ * pearceyA ρ ζ) = 0 := by
  refine ⟨!![0, 0, 0; 1 / 2 + ρ ^ 2 / 18, 0, 0; 0, 1 / 2 - ρ ^ 2 / 18, 0],
    !![0, 0, 0; 1 / 2, 0, 0; 0, 1 / 2, 0], hasDerivAt_matrix fun m j ↦ ?_,
    hasDerivAt_matrix fun m j ↦ ?_, ?_⟩
  · have h1 : HasDerivAt (fun ρ : ℂ ↦ ρ / 2 - ρ ^ 3 / 54) (1 / 2 - ρ ^ 2 / 18) ρ := by
      refine (((hasDerivAt_id ρ).div_const 2).sub
        ((hasDerivAt_pow 3 ρ).div_const 54)).congr_deriv ?_
      norm_num; ring
    have h2 := hasDerivAt_pearceyC ρ
    fin_cases m <;> fin_cases j <;> simp only [pearceyA] <;>
      first | exact hasDerivAt_const _ _ | exact h1 | exact h2
  · have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ / 2) (1 / 2) ζ := (hasDerivAt_id ζ).div_const 2
    fin_cases m <;> fin_cases j <;> simp only [pearceyB] <;>
      first | exact hasDerivAt_const _ _ | exact h1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pearceyA, pearceyB] <;> ring

/-! ### The symmetries -/

/-- The contour `-Γ j`, up to orientation. -/
def pearceyNegIdx : Fin 6 → Fin 6 := ![0, 3, 4, 1, 2, 5]

/-- The orientation of `-Γ j`. -/
def pearceyNegSign : Fin 6 → ℂ := ![1, -1, -1, -1, -1, 1]

theorem pearceyD_neg (m : ℕ) (j : Fin 6) (ρ ζ : ℂ) :
    pearceyD m j ρ (-ζ) = (-1) ^ m * pearceyNegSign j * pearceyD m (pearceyNegIdx j) ρ ζ := by
  have h : ∀ u, quarticAxis m ρ (I * -ζ) u = (-1) ^ (m + 1) * quarticAxis m ρ (I * ζ) (-u) :=
    fun u ↦ by simpa using quarticAxis_neg m ρ (I * ζ) (-u)
  rw [pearceyD, pearceyD, h, h]
  fin_cases j <;> simp [pearceyNegSign, pearceyNegIdx, pearceyStart, pearceyEnd] <;> ring

/-- The matrix `S_par`. -/
def pearceySpar : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, -1; 0, -1, 0]

set_option linter.flexible false in
theorem pearceyPiece_neg (k : Fin 6) (ρ ζ : ℂ) :
    pearceyPiece (k + 3) ρ (-ζ) =
      Matrix.diagonal ![1, -1, 1] * pearceyPiece k ρ ζ * pearceySpar := by
  ext m j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.diagonal_mul, pearceyPiece_apply, pearceyD_neg]
  fin_cases k <;> fin_cases j <;> fin_cases m <;>
    simp [pearceySign, pearceyIdx, pearceyNegSign, pearceyNegIdx, pearceySpar] <;>
    first | exact Or.inl (by ring) | ring

/-- **The parity symmetry.** -/
theorem pearceyPsi_neg (ρ : ℂ) {ζ : ℂ} (h : ζ ∈ (pearceyRHP ρ).contourᶜ) :
    pearceyPsi ρ (-ζ) = Matrix.diagonal ![1, -1, 1] * pearceyPsi ρ ζ * pearceySpar := by
  have hπ := Real.pi_pos
  obtain ⟨h0, k, hk⟩ := pearceyAngle_isSectorAngles.exists_sector (D := (pearceyRHP ρ).toJumpData)
    (fun _ ↦ rfl) h
  rw [pearceyPsi_isSectorial ρ k ζ h0 hk, ← pearceyPiece_neg]
  refine pearceyPsi_isSectorial ρ (k + 3) (-ζ) (neg_ne_zero.2 h0) ?_
  obtain ⟨h1, h2⟩ := hk
  fin_cases k
  · change arg ζ < -(3 * π / 4) at h2; change -π < arg ζ at h1
    rw [arg_neg_of_nonpos h0 (by linarith)]
    change _ ∈ Ioo 0 (π / 4)
    constructor <;> linarith
  · change arg ζ < -(π / 4) at h2; change -(3 * π / 4) < arg ζ at h1
    rw [arg_neg_of_nonpos h0 (by linarith)]
    change _ ∈ Ioo (π / 4) (3 * π / 4)
    constructor <;> linarith
  · change arg ζ < 0 at h2; change -(π / 4) < arg ζ at h1
    rw [arg_neg_of_nonpos h0 (by linarith)]
    change _ ∈ Ioo (3 * π / 4) π
    constructor <;> linarith
  · change arg ζ < π / 4 at h2; change 0 < arg ζ at h1
    rw [arg_neg_of_pos (by linarith)]
    change _ ∈ Ioo (-π) (-(3 * π / 4))
    constructor <;> linarith
  · change arg ζ < 3 * π / 4 at h2; change π / 4 < arg ζ at h1
    rw [arg_neg_of_pos (by linarith)]
    change _ ∈ Ioo (-(3 * π / 4)) (-(π / 4))
    constructor <;> linarith
  · change arg ζ < π at h2; change 3 * π / 4 < arg ζ at h1
    rw [arg_neg_of_pos (by linarith)]
    change _ ∈ Ioo (-(π / 4)) 0
    constructor <;> linarith

/-- The reflection of `Γ j` at the imaginary axis, up to orientation. -/
def pearceyConjIdx : Fin 6 → Fin 6 := ![0, 2, 1, 4, 3, 5]

/-- The orientation of the reflected contours. -/
def pearceyConjSign : Fin 6 → ℂ := ![1, -1, -1, -1, -1, -1]

theorem conj_pearceyD (m : ℕ) (j : Fin 6) (ρ ζ : ℂ) :
    conj (pearceyD m j ρ (conj ζ)) =
      pearceyConjSign j * pearceyD m (pearceyConjIdx j) (conj ρ) ζ := by
  have h : ∀ u, conj (quarticAxis m ρ (I * conj ζ) u) =
      (-1) ^ (m + 1) * quarticAxis m (conj ρ) (I * ζ) (-conj u) := fun u ↦ by
    have := quarticAxis_neg m (conj ρ) (I * ζ) (-conj u)
    rw [neg_neg] at this
    rw [conj_quarticAxis, map_mul, conj_I, conj_conj, neg_mul, this]
  have hm : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have key : ∀ X Y : ℂ, (-I) ^ m * ((-1) ^ (m + 1) * X - (-1) ^ (m + 1) * Y) =
      I ^ m * (Y - X) := fun X Y ↦ by
    rw [neg_pow, pow_succ]; linear_combination I ^ m * (Y - X) * hm
  rw [pearceyD, pearceyD, map_mul, map_sub, map_pow, conj_I, h, h, key]
  fin_cases j <;> simp [pearceyConjSign, pearceyConjIdx, pearceyStart, pearceyEnd] <;> ring

theorem conj_pearceyScale (ρ : ℂ) : conj (pearceyScale ρ) = pearceyScale (conj ρ) := by
  simp [pearceyScale, ← exp_conj, map_ofNat]

set_option linter.flexible false in
/-- **The Schwarz reflection symmetry**, for complex `ρ`. -/
theorem conj_pearceyPsi (ρ : ℂ) {ζ : ℂ} (h : ζ ∈ (pearceyRHP ρ).contourᶜ) :
    (pearceyPsi ρ (conj ζ)).map conj =
      pearceyPsi (conj ρ) ζ * Matrix.diagonal ![1, -1, -1] := by
  have hπ := Real.pi_pos
  obtain ⟨h0, k, hk⟩ := pearceyAngle_isSectorAngles.exists_sector (D := (pearceyRHP ρ).toJumpData)
    (fun _ ↦ rfl) h
  have hk' : arg (conj ζ) ∈ Ioo (sectorLo pearceyAngle (5 - k)) (pearceyAngle (5 - k)) := by
    obtain ⟨h1, h2⟩ := hk
    have h3 : arg ζ < π := lt_of_lt_of_le h2 (pearceyAngle_isSectorAngles.mem k).2
    rw [arg_conj, ite_eq_right h3.ne]
    fin_cases k
    · change arg ζ < -(3 * π / 4) at h2; change -π < arg ζ at h1
      change _ ∈ Ioo (3 * π / 4) π
      constructor <;> linarith
    · change arg ζ < -(π / 4) at h2; change -(3 * π / 4) < arg ζ at h1
      change _ ∈ Ioo (π / 4) (3 * π / 4)
      constructor <;> linarith
    · change arg ζ < 0 at h2; change -(π / 4) < arg ζ at h1
      change _ ∈ Ioo 0 (π / 4)
      constructor <;> linarith
    · change arg ζ < π / 4 at h2; change 0 < arg ζ at h1
      change _ ∈ Ioo (-(π / 4)) 0
      constructor <;> linarith
    · change arg ζ < 3 * π / 4 at h2; change π / 4 < arg ζ at h1
      change _ ∈ Ioo (-(3 * π / 4)) (-(π / 4))
      constructor <;> linarith
    · change arg ζ < π at h2; change 3 * π / 4 < arg ζ at h1
      change _ ∈ Ioo (-π) (-(3 * π / 4))
      constructor <;> linarith
  rw [pearceyPsi_isSectorial (conj ρ) k ζ h0 hk,
    pearceyPsi_isSectorial ρ (5 - k) (conj ζ) ((map_ne_zero _).2 h0) hk']
  have hC : conj (pearceyC ρ) = pearceyC (conj ρ) := by simp [pearceyC, map_ofNat]
  beta_reduce
  ext m j
  rw [Matrix.map_apply, Matrix.mul_diagonal, pearceyPiece_apply, pearceyPiece_apply, map_mul,
    conj_pearceyScale, map_mul, map_sub, conj_pearceyD, apply_ite conj, map_mul, conj_pearceyD, hC,
    map_zero]
  fin_cases k <;> fin_cases j <;> fin_cases m <;>
    simp [pearceySign, pearceyIdx, pearceyConjSign, pearceyConjIdx] <;>
    first | exact Or.inl (by ring) | ring

/-- The Schwarz reflection symmetry for real `ρ`. -/
theorem conj_pearceyPsi_of_real (ρ : ℝ) {ζ : ℂ} (h : ζ ∈ (pearceyRHP ρ).contourᶜ) :
    (pearceyPsi ρ (conj ζ)).map conj = pearceyPsi ρ ζ * Matrix.diagonal ![1, -1, -1] := by
  simpa using conj_pearceyPsi (ρ : ℂ) h

end RiemannHilbert
