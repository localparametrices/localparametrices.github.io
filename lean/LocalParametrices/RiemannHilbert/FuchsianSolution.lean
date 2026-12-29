module

public import LocalParametrices.RiemannHilbert.StarEquation
public import LocalParametrices.RiemannHilbert.Fuchsian

/-!
# Solutions of linear matrix equations: comparison, determinant and powers

* `exists_eq_mul_const`: two solutions of `Y' = A Y` on a connected open set differ by a constant
  right factor.
* `det_eq_of_trace_eq_zero`: for traceless `A` the determinant is constant.
* `hasDerivAt_mul_powDiag`: multiplying a local form by the powers `(z - c) ^ a`.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Matrix.Norms.Operator

namespace RiemannHilbert

section Comparison

variable {n : Type*} [Fintype n] [DecidableEq n] {A Y Y' : ℂ → Matrix n n ℂ} {U : Set ℂ}

/-- Two solutions of a linear equation differ by a constant right factor. -/
theorem exists_eq_mul_const (hU : IsOpen U) (hc : IsPreconnected U)
    (hY : ∀ z ∈ U, HasDerivAt Y (A z * Y z) z) (hd : ∀ z ∈ U, (Y z).det ≠ 0)
    (hY' : ∀ z ∈ U, HasDerivAt Y' (A z * Y' z) z) :
    ∃ C : Matrix n n ℂ, ∀ z ∈ U, Y' z = Y z * C := by
  have hu : ∀ z ∈ U, IsUnit (Y z).det := fun z hz ↦ (hd z hz).isUnit
  have h1 : ∀ z ∈ U, HasDerivAt (fun z ↦ (Y z)⁻¹ * Y' z) 0 z := by
    intro z hz
    have h2 : HasDerivAt (fun z ↦ (Y z)⁻¹ * Y' z) _ z :=
      (((hY z hz).differentiableAt.matrix_inv_of_ne (hd z hz)).mul
        (hY' z hz).differentiableAt).hasDerivAt
    have h3 := (hY z hz).mul h2
    have h4 : (fun z ↦ Y z * ((Y z)⁻¹ * Y' z)) =ᶠ[𝓝 z] Y' := by
      filter_upwards [hU.mem_nhds hz] with w hw
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hu w hw), Matrix.one_mul]
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hY' z hz)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Y z), Matrix.mul_nonsing_inv _ (hu z hz),
      Matrix.one_mul, add_eq_left] at h5
    have h6 := congrArg ((Y z)⁻¹ * ·) h5
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hu z hz), Matrix.one_mul,
      Matrix.mul_zero] at h6
    rwa [h6] at h2
  obtain ⟨C, hC⟩ := hU.exists_is_const_of_deriv_eq_zero hc
    (fun z hz ↦ (h1 z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ (h1 z hz).deriv
  refine ⟨C, fun z hz ↦ ?_⟩
  rw [← hC z hz, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hu z hz), Matrix.one_mul]

end Comparison

section TwoByTwo

variable {A Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}

theorem _root_.HasDerivAt.matrix_apply {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {F' : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ} (h : HasDerivAt F F' z) (i j : Fin 2) :
    HasDerivAt (fun z ↦ F z i j) (F' i j) z :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt z h

/-- Liouville's formula for two by two matrices. -/
theorem hasDerivAt_det {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (h : HasDerivAt F (B * F z) z) :
    HasDerivAt (fun z ↦ (F z).det) (B.trace * (F z).det) z := by
  simp only [Matrix.det_fin_two]
  refine (((h.matrix_apply 0 0).mul (h.matrix_apply 1 1)).sub
    ((h.matrix_apply 0 1).mul (h.matrix_apply 1 0))).congr_deriv ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  ring

/-- The determinant of a solution of a traceless equation is constant. -/
theorem exists_det_eq (hU : IsOpen U) (hc : IsPreconnected U)
    (hY : ∀ z ∈ U, HasDerivAt Y (A z * Y z) z) (ht : ∀ z ∈ U, (A z).trace = 0) :
    ∃ d : ℂ, ∀ z ∈ U, (Y z).det = d := by
  have h1 : ∀ z ∈ U, HasDerivAt (fun z ↦ (Y z).det) 0 z := fun z hz ↦ by
    simpa [ht z hz] using hasDerivAt_det (hY z hz)
  exact hU.exists_is_const_of_deriv_eq_zero hc
    (fun z hz ↦ (h1 z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ (h1 z hz).deriv

/-- The matrix `diag (x, -x)`. -/
def diagPM (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![x, 0; 0, -x]

/-- The powers `exp (x L)`, `exp (-x L)` for a branch `L` of the logarithm. -/
noncomputable def expDiag (x L : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (x * L), 0; 0, exp (-x * L)]

theorem det_expDiag (x L : ℂ) : (expDiag x L).det = 1 := by
  rw [expDiag, Matrix.det_fin_two_of, ← exp_add]; simp

theorem expDiag_add (x L M : ℂ) : expDiag x (L + M) = expDiag x L * expDiag x M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [expDiag, mul_add, exp_add]

theorem expDiag_zero (x : ℂ) : expDiag x 0 = 1 := by
  simp [expDiag, Matrix.one_fin_two]

theorem hasDerivAt_expDiag {x : ℂ} {L : ℂ → ℂ} {l z : ℂ} (h : HasDerivAt L l z) :
    HasDerivAt (fun z ↦ expDiag x (L z)) (l • (diagPM x * expDiag x (L z))) z := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · refine ((h.const_mul x).cexp).congr_deriv ?_
    simp [diagPM, expDiag]; ring
  · refine (hasDerivAt_const z (0 : ℂ)).congr_deriv ?_
    simp [diagPM, expDiag]
  · refine (hasDerivAt_const z (0 : ℂ)).congr_deriv ?_
    simp [diagPM, expDiag]
  · refine ((h.const_mul (-x)).cexp).congr_deriv ?_
    simp [diagPM, expDiag]; ring

/-- **From the local form to a solution**: if `K' = l (R K - K diag (x, -x)) + S K` and `L' = l`,
then `K exp (L diag (x, -x)) C` solves `Y' = (l R + S) Y`. -/
theorem hasDerivAt_localForm {K : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {R S C : Matrix (Fin 2) (Fin 2) ℂ}
    {x l z : ℂ} {L : ℂ → ℂ} (hK : HasDerivAt K (l • (R * K z - K z * diagPM x) + S * K z) z)
    (hL : HasDerivAt L l z) :
    HasDerivAt (fun z ↦ K z * expDiag x (L z) * C)
      ((l • R + S) * (K z * expDiag x (L z) * C)) z := by
  refine ((hK.mul (hasDerivAt_expDiag (x := x) hL)).mul_const C).congr_deriv ?_
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub]
  abel

end TwoByTwo

end RiemannHilbert
