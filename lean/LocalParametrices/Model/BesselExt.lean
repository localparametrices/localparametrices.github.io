module

public import LocalParametrices.Model.BesselHankel
public import LocalParametrices.RiemannHilbert.Gauge
public import LocalParametrices.RiemannHilbert.RealAxis

/-!
# Chapter 2 (extensions): ODE, monodromy, symmetries, gauge freedom, and `Ψ₂(α)`

Additional results for the Bessel local parametrix (`Model/Bessel.lean`, `Model/BesselHankel.lean`):

* `hasDerivAt_besselPsi` (and `hasDerivAt_besselPsiHankel`): the traceless matrix ODE
  `Ψ'(ζ; α) = besselA α ζ * Ψ(ζ; α)` (eq. 2.3.2).
* `besselJump_monodromy`, `besselJump_monodromy_inv`, `trace_besselJump_monodromy`: exact
  monodromy product `J₁ J₂ J₃`, its inverse, determinant, trace, and eigenvalues (Remark 2.3).
* `besselPsi_conj`: Schwarz reflection symmetry `Ψ(ζ; α) = σ₃ conj(Ψ(conj ζ; α)) σ₃` for
  real `α > -1` (Remark 2.2(ii)).
* `besselLeftGauge_existsUnique`, `besselLeft_conj_lowerTri`, `besselWeakRHP_lowerTri_isSolution`:
  general left-gauge freedom and the one-parameter lower-triangular family when `Ψ₁(α)` is
  omitted (Remark 2.4, eq. 2.2.12).
* `besselPsiTwo`, `bessel_expansion_two`: the second asymptotic coefficient `Ψ₂(α)` and the full
  three-term uniform asymptotic expansion at infinity with `O(‖ζ‖^(-3/2))` error
  (eqs. 2.3.3–2.3.4).
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics MeasureTheory
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

variable {α : ℝ}

/-! ### Matrix differential equation (2.3.2) -/

/-- The traceless coefficient matrix `A(ζ; α)` of the Bessel ODE (2.3.2). -/
noncomputable def besselA (α : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (2 * π * I * ζ); 2 * π * I * (1 + (α : ℂ) ^ 2 / (4 * ζ)), 0]

theorem trace_besselA (α : ℝ) (ζ : ℂ) : (besselA α ζ).trace = 0 := by
  simp [besselA, Matrix.trace_fin_two]

/-- Modified Bessel ODE in Euler form for `I_α`: `(w I_α'(w))' = ((w² + α²) / w) I_α(w)`. -/
theorem hasDerivAt_besselITheta (α : ℝ) {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt (besselITheta α) ((w ^ 2 + (α : ℂ) ^ 2) / w * besselI α w) w := by
  have h0 := slitPlane_ne_zero hw
  obtain ⟨h1, h2⟩ := besselSystem_I (α : ℂ) w hw
  have h3 := (h1.const_mul (α : ℂ)).add ((hasDerivAt_id w).mul h2)
  have heq : besselITheta α =ᶠ[𝓝 w]
      fun z ↦ (α : ℂ) * besselI α z + z * besselI (α + 1) z := by
    filter_upwards [isOpen_slitPlane.mem_nhds hw] with z hz using besselITheta_eq α hz
  refine (h3.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- Modified Bessel ODE in Euler form for `K_α`: `(w K_α'(w))' = ((w² + α²) / w) K_α(w)`. -/
theorem hasDerivAt_besselKTheta (α : ℝ) {w : ℂ} (hw : w ∈ besselSector) :
    HasDerivAt (besselKTheta α) ((w ^ 2 + (α : ℂ) ^ 2) / w * besselK α w) w := by
  have h0 := ne_zero_of_mem_besselSector hw
  obtain ⟨h1, h2⟩ := besselSystem_K (abs_nonneg α) w hw
  rw [besselK_abs] at h1 h2
  have h2' : HasDerivAt (besselK (|α| + 1))
      (-(besselK α w + ((|α| : ℝ) + 1) / w * besselK (|α| + 1) w)) w := by
    have := h2.neg
    refine (this.congr_of_eventuallyEq (.of_forall fun z ↦ (neg_neg _).symm)).congr_deriv ?_
    ring
  have h3 := (h1.const_mul ((|α| : ℝ) : ℂ)).sub ((hasDerivAt_id w).mul h2')
  have heq : besselKTheta α =ᶠ[𝓝 w]
      fun z ↦ ((|α| : ℝ) : ℂ) * besselK α z - z * besselK (|α| + 1) z := by
    filter_upwards [isOpen_besselSector.mem_nhds hw] with z hz using besselKTheta_eq α hz
  have habs : ((|α| : ℝ) : ℂ) ^ 2 = (α : ℂ) ^ 2 := by
    rw [← ofReal_pow, sq_abs, ofReal_pow]
  refine (h3.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [id]
  field_simp
  linear_combination besselK α w * habs

private theorem hasDerivAt_two_sqrt {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    HasDerivAt (fun z : ℂ ↦ 2 * z ^ (1 / 2 : ℂ)) (2 / (2 * ζ ^ (1 / 2 : ℂ))) ζ := by
  have h0 := slitPlane_ne_zero hζ
  have h1 := ((hasDerivAt_id ζ).cpow_const (c := (1 / 2 : ℂ)) hζ).const_mul 2
  refine h1.congr_deriv ?_
  have hs : ζ ^ (1 / 2 - 1 : ℂ) = (ζ ^ (1 / 2 : ℂ))⁻¹ := by
    rw [show (1 / 2 - 1 : ℂ) = -(1 / 2) by ring, cpow_neg]
  simp only [id, hs]
  have hw := sqrt_ne_zero' h0
  field_simp

private theorem two_sqrt_sq (ζ : ℂ) : (2 * ζ ^ (1 / 2 : ℂ)) ^ 2 = 4 * ζ := by
  rw [mul_pow, sqrt_sq]; ring

private theorem hasDerivAt_besselMatOne_comp (α : ℝ) {ζ : ℂ} (hζ : ζ ∈ slitPlane)
    (hw : 2 * ζ ^ (1 / 2 : ℂ) ∈ besselSector) :
    HasDerivAt (fun z ↦ besselMatOne α (2 * z ^ (1 / 2 : ℂ)))
      (besselA α ζ * besselMatOne α (2 * ζ ^ (1 / 2 : ℂ))) ζ := by
  have h0 := slitPlane_ne_zero hζ
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have hs0 : ζ ^ (1 / 2 : ℂ) ≠ 0 := sqrt_ne_zero' h0
  have hw0 := ne_zero_of_mem_besselSector hw
  have hws := mem_slitPlane_of_mem_besselSector hw
  have dw := hasDerivAt_two_sqrt hζ
  have hsq : (ζ ^ (1 / 2 : ℂ)) ^ 2 = ζ := sqrt_sq ζ
  have dI : HasDerivAt (besselI α) (besselITheta α (2 * ζ ^ (1 / 2 : ℂ)) /
      (2 * ζ ^ (1 / 2 : ℂ))) (2 * ζ ^ (1 / 2 : ℂ)) := by
    have h := (differentiableOn_besselI α).differentiableAt (isOpen_slitPlane.mem_nhds hws)
    refine h.hasDerivAt.congr_deriv ?_
    rw [besselITheta]; field_simp
  have dK : HasDerivAt (besselK α) (besselKTheta α (2 * ζ ^ (1 / 2 : ℂ)) /
      (2 * ζ ^ (1 / 2 : ℂ))) (2 * ζ ^ (1 / 2 : ℂ)) := by
    have h := (differentiableOn_besselK α).differentiableAt (isOpen_besselSector.mem_nhds hw)
    refine h.hasDerivAt.congr_deriv ?_
    rw [besselKTheta]; field_simp
  have dIT := hasDerivAt_besselITheta α hws
  have dKT := hasDerivAt_besselKTheta α hw
  refine hasDerivAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    refine (dI.comp ζ dw).congr_deriv ?_
    simp only [besselA, besselMatOne, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, zero_add]
    field_simp
    rw [hsq]; ring
  | 0, 1 =>
    refine ((dK.comp ζ dw).const_mul (I / π)).congr_deriv ?_
    simp only [besselA, besselMatOne, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, zero_add]
    field_simp
    ring_nf; simp only [I_sq, hsq]; ring
  | 1, 0 =>
    refine ((dIT.comp ζ dw).const_mul (π * I)).congr_deriv ?_
    simp only [besselA, besselMatOne, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero]
    field_simp
    ring_nf; simp only [hsq]; ring
  | 1, 1 =>
    refine (dKT.comp ζ dw).neg.congr_deriv ?_
    simp only [besselA, besselMatOne, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero]
    field_simp
    ring_nf; simp only [I_sq, hsq]; ring

private theorem hasDerivAt_besselMatTwo_comp (α : ℝ) {ζ : ℂ} (hζ : ζ ∈ slitPlane)
    (hw : 2 * ζ ^ (1 / 2 : ℂ) ∈ besselSector)
    (hw' : -(2 * ζ ^ (1 / 2 : ℂ)) ∈ besselSector) :
    HasDerivAt (fun z ↦ besselMatTwo α (2 * z ^ (1 / 2 : ℂ)))
      (besselA α ζ * besselMatTwo α (2 * ζ ^ (1 / 2 : ℂ))) ζ := by
  have h0 := slitPlane_ne_zero hζ
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have hs0 : ζ ^ (1 / 2 : ℂ) ≠ 0 := sqrt_ne_zero' h0
  have hw0 := ne_zero_of_mem_besselSector hw
  have dw := hasDerivAt_two_sqrt hζ
  have hsq : (ζ ^ (1 / 2 : ℂ)) ^ 2 = ζ := sqrt_sq ζ
  have dK : ∀ {u : ℂ}, u ∈ besselSector →
      HasDerivAt (besselK α) (besselKTheta α u / u) u := fun hu ↦ by
    have h := (differentiableOn_besselK α).differentiableAt (isOpen_besselSector.mem_nhds hu)
    refine h.hasDerivAt.congr_deriv ?_
    have := ne_zero_of_mem_besselSector hu
    rw [besselKTheta]; field_simp
  have dKn := (dK hw').comp ζ dw.neg
  have dKp := (dK hw).comp ζ dw
  have dKTn := (hasDerivAt_besselKTheta α hw').comp ζ dw.neg
  have dKTp := (hasDerivAt_besselKTheta α hw).comp ζ dw
  refine hasDerivAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    refine (dKn.const_mul (I / π)).neg.congr_deriv ?_
    simp only [besselA, besselMatTwo, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, zero_add]
    field_simp
    ring_nf; simp only [I_sq, hsq]; ring
  | 0, 1 =>
    refine (dKp.const_mul (I / π)).congr_deriv ?_
    simp only [besselA, besselMatTwo, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, zero_add]
    field_simp
    ring_nf; simp only [I_sq, hsq]; ring
  | 1, 0 =>
    refine dKTn.congr_deriv ?_
    simp only [besselA, besselMatTwo, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero]
    field_simp
    ring_nf; simp only [I_sq, hsq]; ring
  | 1, 1 =>
    refine dKTp.neg.congr_deriv ?_
    simp only [besselA, besselMatTwo, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero]
    field_simp
    ring_nf; simp only [I_sq, hsq]; ring

private theorem besselMatThree_eq_besselMatTwo_mul (α : ℝ) (w : ℂ) :
    besselMatThree α w = besselMatTwo α w * !![-1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [besselMatThree, besselMatTwo, Matrix.mul_apply]

/-- **Matrix ODE (2.3.2).** For every real `α` and every `ζ ∈ ℂ \ Σ`,
`(besselPsi α)'(ζ) = besselA α ζ * besselPsi α ζ`. -/
theorem hasDerivAt_besselPsi (α : ℝ) {ζ : ℂ} (hζ : ζ ∈ (besselRHP α).contourᶜ) :
    HasDerivAt (besselPsi α) (besselA α ζ * besselPsi α ζ) ζ := by
  have hπ := Real.pi_pos
  obtain ⟨h0, h1, h2, h3⟩ := notMem_bessel_contour.1 hζ
  have h5 := neg_pi_lt_arg ζ
  have h6 : arg ζ < π := lt_of_le_of_ne (arg_le_pi ζ) h2
  have hs : ζ ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨h2, h0⟩
  rcases lt_or_gt_of_ne h3 with h | h
  · have hm := mem_besselUpper (neg_w_mem_upper h0 h.le)
    rw [neg_neg] at hm
    have hd := (hasDerivAt_besselMatTwo_comp α hs hm.2.2 hm.2.1).mul_const !![-1, 0; 0, 1]
    rw [besselPsi_three h]
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_arg_mem (by linarith) h0 ⟨h5, h⟩] with w hw
      rw [besselPsi_three hw.2.2, besselMatThree_eq_besselMatTwo_mul]
    · rw [besselMatThree_eq_besselMatTwo_mul, Matrix.mul_assoc]
  · rcases lt_or_gt_of_ne h1 with h' | h'
    · rw [besselPsi_one ⟨h, h'⟩]
      refine (hasDerivAt_besselMatOne_comp α hs
        (mem_besselSector_of_re_pos (re_w_pos h0 h2))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_arg_mem (by linarith) h0 ⟨h, h'⟩] with w hw
      exact besselPsi_one hw.2
    · have hm := mem_besselUpper (w_mem_upper h0 h'.le)
      rw [besselPsi_two h']
      refine (hasDerivAt_besselMatTwo_comp α hs hm.2.1 hm.2.2).congr_of_eventuallyEq ?_
      filter_upwards [eventually_arg_mem le_rfl h0 ⟨h', h6⟩] with w hw
      exact besselPsi_two hw.2.1

/-- Matrix ODE (2.3.2) for the Hankel-function form `besselPsiHankel α`. -/
theorem hasDerivAt_besselPsiHankel (α : ℝ) {ζ : ℂ} (hζ : ζ ∈ (besselRHP α).contourᶜ) :
    HasDerivAt (besselPsiHankel α) (besselA α ζ * besselPsiHankel α ζ) ζ := by
  rw [besselPsiHankel_eq]
  exact hasDerivAt_besselPsi α hζ

/-! ### Monodromy around `ζ = 0` (Remark 2.3) -/

/-- **Monodromy product (2.2.10).** `J₁ J₂ J₃ = !![e^(-iπα), -1; 0, e^(iπα)]`. -/
theorem besselJump_monodromy (α : ℝ) :
    besselJump α 0 * besselJump α 1 * besselJump α 2 =
      !![exp (-(π * α * I)), -1; 0, exp (π * α * I)] := by
  have he := exp_mul_exp_neg (π * α * I)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [besselJump, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -he

theorem det_besselJump_monodromy (α : ℝ) :
    (besselJump α 0 * besselJump α 1 * besselJump α 2).det = 1 := by
  rw [besselJump_monodromy, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero, ← exp_add]
  simp

/-- **Inverse monodromy product (2.2.10).**
`(J₁ J₂ J₃)⁻¹ = !![e^(iπα), 1; 0, e^(-iπα)]`. -/
theorem besselJump_monodromy_inv (α : ℝ) :
    (besselJump α 0 * besselJump α 1 * besselJump α 2)⁻¹ =
      !![exp (π * α * I), 1; 0, exp (-(π * α * I))] := by
  rw [inv_eq_of_det_one (det_besselJump_monodromy α), besselJump_monodromy]
  simp

/-- The trace of the monodromy matrix `J₁ J₂ J₃` is `2 cos(πα)`. -/
theorem trace_besselJump_monodromy (α : ℝ) :
    (besselJump α 0 * besselJump α 1 * besselJump α 2).trace = 2 * cos (π * α) := by
  rw [besselJump_monodromy, Matrix.trace_fin_two, cos]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring_nf

/-- Eigenvalues of `J₁ J₂ J₃`: `det(J₁ J₂ J₃ - e^(±iπα) I) = 0`. -/
theorem det_besselJump_monodromy_sub_eigenvalues (α : ℝ) :
    (besselJump α 0 * besselJump α 1 * besselJump α 2 - exp (-(π * α * I)) • 1).det = 0 ∧
    (besselJump α 0 * besselJump α 1 * besselJump α 2 - exp (π * α * I) • 1).det = 0 := by
  rw [besselJump_monodromy]
  constructor <;> simp [Matrix.det_fin_two]

/-! ### Schwarz reflection symmetry (Remark 2.2(ii)) -/

private def besselRefl : Fin 3 → Fin 3 := ![2, 1, 0]

private theorem besselRefl_surjective : Function.Surjective besselRefl := by
  intro k
  fin_cases k
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

private theorem bessel_conj_mem {ζ : ℂ} (hζ : ζ ∈ (besselRHP α).contourᶜ) :
    conj ζ ∈ (besselRHP α).contourᶜ := by
  obtain ⟨h0, h1, h2, h3⟩ := notMem_bessel_contour.1 hζ
  have h0' : conj ζ ≠ 0 := by simpa using h0
  have harg : arg (conj ζ) = -arg ζ := by rw [arg_conj, ite_eq_right h2]
  refine notMem_bessel_contour.2 ⟨h0', ?_, ?_, ?_⟩
  · rw [harg]; intro h; exact h3 (by linarith)
  · rw [harg]; linarith [neg_pi_lt_arg ζ]
  · rw [harg]; intro h; exact h1 (by linarith)

private theorem besselOmega_conj {ζ : ℂ} (hζ : ζ ∈ besselOmega) :
    conj ζ ∈ besselOmega := by
  obtain ⟨h0, h1⟩ := hζ
  have hπ := Real.pi_pos
  have h2 : arg ζ ≠ π := by linarith [(abs_lt.1 h1).2]
  refine ⟨by simpa using h0, ?_⟩
  rw [arg_conj, ite_eq_right h2, abs_neg]
  exact h1

private theorem bessel_sigma3_sq :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem bessel_conj_cpow_real {ζ : ℂ} (hζ : ζ ∈ (besselRHP α).contourᶜ)
    (a : ℝ) : conj ((conj ζ) ^ (a : ℂ)) = ζ ^ (a : ℂ) := by
  obtain ⟨-, -, h2, -⟩ := notMem_bessel_contour.1 hζ
  have h1 := cpow_conj ζ (a : ℂ) h2
  rw [conj_ofReal] at h1
  exact h1.symm

private theorem bessel_conj_two_pi_sqrt {ζ : ℂ} (hζ : ζ ∈ (besselRHP α).contourᶜ)
    (a : ℝ) :
    conj ((2 * π * (conj ζ) ^ (1 / 2 : ℂ)) ^ (a : ℂ)) =
      (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (a : ℂ) := by
  obtain ⟨h0, -, h2, -⟩ := notMem_bessel_contour.1 hζ
  have hre : 0 < (2 * π * ζ ^ (1 / 2 : ℂ)).re := by
    have hre' := re_w_pos h0 h2
    rw [show (2 * π * ζ ^ (1 / 2 : ℂ)) = (π : ℂ) * (2 * ζ ^ (1 / 2 : ℂ)) by ring,
      re_ofReal_mul]
    exact mul_pos Real.pi_pos hre'
  have harg : arg (2 * π * ζ ^ (1 / 2 : ℂ)) ≠ π :=
    (mem_slitPlane_iff_arg.1 (.inl hre)).1
  have h1 := cpow_conj (2 * π * ζ ^ (1 / 2 : ℂ)) (a : ℂ) harg
  rw [conj_ofReal] at h1
  have hsq : conj (ζ ^ (2⁻¹ : ℂ)) = (conj ζ) ^ (2⁻¹ : ℂ) := by
    have h := bessel_conj_cpow_real hζ (1 / 2)
    simpa [one_div] using (congrArg conj h).symm
  have hmap : conj (2 * π * ζ ^ (1 / 2 : ℂ)) = 2 * π * (conj ζ) ^ (1 / 2 : ℂ) := by
    simp [map_ofNat, one_div, hsq]
  rw [hmap] at h1
  exact h1.symm

private theorem besselLeft_conj {ζ : ℂ} (hζ : ζ ∈ (besselRHP α).contourᶜ) :
    !![1, 0; 0, -1] * (besselLeft (conj ζ)).map conj * !![1, 0; 0, -1] = besselLeft ζ := by
  have hm : conj ((2 * π * (conj ζ) ^ (2⁻¹ : ℂ)) ^ (-1 / 2 : ℂ)) =
      (2 * π * ζ ^ (2⁻¹ : ℂ)) ^ (-1 / 2 : ℂ) := by
    simpa [one_div] using bessel_conj_two_pi_sqrt hζ (-1 / 2)
  have hp : conj ((2 * π * (conj ζ) ^ (2⁻¹ : ℂ)) ^ (2⁻¹ : ℂ)) =
      (2 * π * ζ ^ (2⁻¹ : ℂ)) ^ (2⁻¹ : ℂ) := by
    simpa [one_div] using bessel_conj_two_pi_sqrt hζ (1 / 2)
  rw [Matrix.eta_fin_two (Matrix.map _ _)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [besselLeft_eq]
  · exact hm
  · exact hm
  · exact hp
  · exact hp

private theorem besselRight_conj {ζ : ℂ} (hζ : ζ ∈ (besselRHP α).contourᶜ) :
    !![1, 0; 0, -1] * (besselRight (conj ζ)).map conj * !![1, 0; 0, -1] = besselRight ζ := by
  have h12 : conj ((conj ζ) ^ (2⁻¹ : ℂ)) = ζ ^ (2⁻¹ : ℂ) := by
    simpa [one_div] using bessel_conj_cpow_real hζ (1 / 2)
  rw [Matrix.eta_fin_two (Matrix.map _ _)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [besselRight, ← exp_conj, map_ofNat, h12]

private theorem besselPsiOne_conj (α : ℝ) :
    !![1, 0; 0, -1] * (besselPsiOne α).map conj * !![1, 0; 0, -1] = besselPsiOne α := by
  rw [Matrix.eta_fin_two (Matrix.map _ _)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [besselPsiOne, map_ofNat]

private theorem besselExpansion_conj {ζ : ℂ} (hζ : ζ ∈ (besselRHP α).contourᶜ) :
    !![1, 0; 0, -1] * ((besselRHP α).expansion (conj ζ)).map conj * !![1, 0; 0, -1] =
      (besselRHP α).expansion ζ := by
  have hm : conj ((conj ζ) ^ (-1 / 2 : ℂ)) = ζ ^ (-1 / 2 : ℂ) := by
    simpa using bessel_conj_cpow_real hζ (-1 / 2)
  have h1 := besselPsiOne_conj α
  have hS := bessel_sigma3_sq
  change !![1, 0; 0, -1] * (1 + (conj ζ) ^ (-1 / 2 : ℂ) • besselPsiOne α).map conj *
      !![1, 0; 0, -1] = 1 + ζ ^ (-1 / 2 : ℂ) • besselPsiOne α
  have hmap : (1 + (conj ζ) ^ (-1 / 2 : ℂ) • besselPsiOne α).map conj =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        conj ((conj ζ) ^ (-1 / 2 : ℂ)) • (besselPsiOne α).map conj := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmap, hm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS, Matrix.mul_smul,
    Matrix.smul_mul, h1]

private theorem besselLocal_conj {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : besselLocal α Ψ) :
    besselLocal α fun z ↦ !![1, 0; 0, -1] * (Ψ (conj z)).map conj * !![1, 0; 0, -1] := by
  set S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hc : ∀ (s : Set ℂ), (∀ z ∈ s, conj z ∈ s) →
      Tendsto (fun z : ℂ ↦ conj z) (𝓝[s] 0) (𝓝[s] 0) := fun s hs ↦
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using (continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with w hw using hs w hw⟩
  have hnorm : ∀ (s : Set ℂ) (g : ℝ → ℝ), (∀ z ∈ s, conj z ∈ s) →
      (Ψ =O[𝓝[s] 0] fun z ↦ g ‖z‖) →
      (fun z ↦ S * (Ψ (conj z)).map conj * S) =O[𝓝[s] 0] fun z ↦ g ‖z‖ := by
    intro s g hs hO
    have h1 : (fun z ↦ (Ψ (conj z)).map conj) =O[𝓝[s] 0] fun z ↦ g ‖z‖ := by
      refine isBigO_matrix fun i j ↦ ?_
      have h2 := (isBigO_entry (g := fun z ↦ g ‖z‖)
        ((hO.comp_tendsto (hc s hs)).congr_right fun z ↦ by simp) i j).norm_left
      exact (h2.congr_left fun z ↦ (norm_conj _).symm).of_norm_left
    exact isBigO_const_mul_right (L := S) (R := S) h1
  have hcs : ∀ z ∈ (besselJumpData α).contourᶜ, conj z ∈ (besselJumpData α).contourᶜ :=
    fun _ h ↦ bessel_conj_mem h
  have hdiff : ∀ z ∈ (besselJumpData α).contourᶜ \ besselOmega,
      conj z ∈ (besselJumpData α).contourᶜ \ besselOmega := by
    rintro z ⟨h1, h2⟩
    refine ⟨bessel_conj_mem h1, fun h3 ↦ h2 ?_⟩
    simpa using besselOmega_conj h3
  refine ⟨fun h ↦ hnorm _ (fun r ↦ r ^ (α / 2)) hcs (hΨ.1 h),
    fun h ↦ hnorm _ Real.log hcs (hΨ.2.1 h), fun h ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hΨ.2.2 h
  have hent : ∀ (j : Fin 2) (g : ℝ → ℝ),
      (∀ i, (fun z ↦ Ψ z i j) =O[𝓝[besselOmega] 0] fun z ↦ g ‖z‖) →
      ∀ i, (fun z ↦ (S * (Ψ (conj z)).map conj * S) i j) =O[𝓝[besselOmega] 0]
        fun z ↦ g ‖z‖ := by
    intro j g hg i
    have hO : (fun z ↦ conj (Ψ (conj z) i j)) =O[𝓝[besselOmega] 0] fun z ↦ g ‖z‖ := by
      have h' : (fun z ↦ Ψ (conj z) i j) =O[𝓝[besselOmega] 0] fun z ↦ g ‖z‖ :=
        ((hg i).comp_tendsto (hc besselOmega fun _ h ↦ besselOmega_conj h)).congr_right
          fun z ↦ by simp
      exact (h'.norm_left.congr_left fun z ↦ (norm_conj _).symm).of_norm_left
    have heq : ∀ z, (S * (Ψ (conj z)).map conj * S) i j =
        if i = j then conj (Ψ (conj z) i j) else -conj (Ψ (conj z) i j) := by
      intro z
      rw [Matrix.eta_fin_two (Matrix.map _ _)]
      fin_cases i <;> fin_cases j <;> simp [S]
    refine (by split_ifs; exact hO; exact hO.neg_left :
      (fun z ↦ if i = j then conj (Ψ (conj z) i j) else -conj (Ψ (conj z) i j))
        =O[𝓝[besselOmega] 0] fun z ↦ g ‖z‖).congr_left fun z ↦ (heq z).symm
  exact ⟨hent 0 (fun r ↦ r ^ (α / 2)) h1, hent 1 (fun r ↦ r ^ (-α / 2)) h2,
    hnorm _ (fun r ↦ r ^ (-α / 2)) hdiff h3⟩

/-- **Schwarz reflection symmetry (Remark 2.2(ii)).** For real `α > -1` and `ζ ∈ ℂ \ Σ`,
`Ψ(ζ; α) = σ₃ conj(Ψ(conj ζ; α)) σ₃`. -/
theorem besselPsi_conj (hα : -1 < α) {ζ : ℂ} (hζ : ζ ∈ (besselRHP α).contourᶜ) :
    besselPsi α ζ = !![1, 0; 0, -1] * (besselPsi α (conj ζ)).map conj * !![1, 0; 0, -1] := by
  set S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hS : S * S = 1 := bessel_sigma3_sq
  have hopen : IsOpen (besselRHP α).contourᶜ :=
    ((besselJumpData α).isPiecewiseLinear bessel_disjoint).isClosed.isOpen_compl
  have hsol : (besselRHP α).IsSolution fun z ↦ S * (besselPsi α (conj z)).map conj * S := by
    refine ⟨?_, ?_, besselLocal_conj (bessel_localBehavior hα), ?_⟩
    · refine (DifferentiableOn.const_mul (fun z hz ↦ ?_) S).mul_const S
      refine ModelRHP.differentiableWithinAt_matrix fun i j ↦ ?_
      have h1 : DifferentiableAt ℂ (fun w ↦ besselPsi α w i j) (conj z) :=
        ((LinearMap.toContinuousLinearMap
          (Matrix.entryLinearMap ℂ ℂ i j)).differentiable _).comp _
            ((besselPsi_isSolution hα).differentiableOn.differentiableAt
              (hopen.mem_nhds (bessel_conj_mem hz)))
      have h2 := h1.conj_conj
      rw [conj_conj] at h2
      exact h2.differentiableWithinAt
    · refine (besselPsi_isSolution hα).hasJump.comp_conj besselRefl besselRefl_surjective
        (fun k ↦ by simp [besselRHP, besselJumpData]) (fun k ↦ ?_) hS (fun k z ↦ ?_)
      · fin_cases k <;> simp [besselRHP, besselJumpData, Ray.dir_ofAngle, besselRefl,
          besselAngle, ← exp_conj, exp_pi_mul_I, map_ofNat]
      · rw [Matrix.eta_fin_two (Matrix.map _ _)]
        ext i j
        fin_cases k <;> fin_cases i <;> fin_cases j <;>
          simp [besselRHP, besselJumpData, besselRefl, besselJump, S, ← exp_conj]
    · have ht : Tendsto (fun z : ℂ ↦ conj z)
          (besselRHP α).atInfinity (besselRHP α).atInfinity :=
        tendsto_conj_cobounded.inf
          (tendsto_principal_principal.2 fun _ h ↦ bessel_conj_mem h)
      have h0 := (besselPsi_isSolution hα).isBigO.comp_tendsto ht
      have h0' : (fun z ↦ ((besselLeft (conj z))⁻¹ * besselPsi α (conj z) *
          (besselRight (conj z))⁻¹ - (besselRHP α).expansion (conj z)).map conj)
            =O[(besselRHP α).atInfinity] fun z ↦ ‖z‖ ^ (-(besselRHP α).decay) := by
        refine isBigO_matrix fun i j ↦ ?_
        have h1 := (isBigO_entry (g := fun z ↦ ‖z‖ ^ (-(besselRHP α).decay))
          (h0.congr_right fun z ↦ by simp) i j).norm_left
        exact (h1.congr_left fun z ↦ (norm_conj _).symm).of_norm_left
      refine (isBigO_const_mul_right (L := S) (R := S) h0').congr' ?_ .rfl
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      have hL := besselLeft_conj (α := α) hz
      have hR := besselRight_conj (α := α) hz
      have hE := besselExpansion_conj (α := α) hz
      have hinvS : S⁻¹ = S := Matrix.inv_eq_right_inv hS
      have hLinv : (besselLeft z)⁻¹ = S * ((besselLeft (conj z))⁻¹).map conj * S := by
        rw [← hL, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinvS, map_conj_inv, Matrix.mul_assoc]
      have hRinv : (besselRight z)⁻¹ = S * ((besselRight (conj z))⁻¹).map conj * S := by
        rw [← hR, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinvS, map_conj_inv, Matrix.mul_assoc]
      symm
      change (besselLeft z)⁻¹ * (S * (besselPsi α (conj z)).map conj * S) *
          (besselRight z)⁻¹ - (besselRHP α).expansion z = _
      rw [hLinv, hRinv, ← hE, Matrix.map_sub _ (map_sub _), map_conj_mul, map_conj_mul,
        Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S S, hS, Matrix.one_mul, ← Matrix.mul_assoc S S, hS,
        Matrix.one_mul]
  exact bessel_unique hα (besselPsi_isSolution hα) hsol ζ hζ

/-- Equivalent form of Schwarz reflection: `Ψ(conj ζ; α) = σ₃ conj(Ψ(ζ; α)) σ₃`. -/
theorem besselPsi_conj' (hα : -1 < α) {ζ : ℂ} (hζ : ζ ∈ (besselRHP α).contourᶜ) :
    besselPsi α (conj ζ) = !![1, 0; 0, -1] * (besselPsi α ζ).map conj * !![1, 0; 0, -1] := by
  simpa using besselPsi_conj hα (bessel_conj_mem hζ)

/-! ### Left-gauge freedom (Remark 2.4) -/

private theorem besselLocal_const_mul_left (L : Matrix (Fin 2) (Fin 2) ℂ)
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : besselLocal α Ψ) :
    besselLocal α fun z ↦ L * Ψ z := by
  have hm : ∀ (s : Set ℂ) (g : ℂ → ℝ), (Ψ =O[𝓝[s] 0] g) →
      (fun z ↦ L * Ψ z) =O[𝓝[s] 0] g := fun s g h ↦ by
    simpa [Matrix.mul_one] using isBigO_const_mul_right (L := L) (R := 1) h
  refine ⟨fun h ↦ hm _ _ (hΨ.1 h), fun h ↦ hm _ _ (hΨ.2.1 h), fun h ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hΨ.2.2 h
  have hcol : ∀ (j : Fin 2) (g : ℂ → ℝ),
      (∀ i, (fun z ↦ Ψ z i j) =O[𝓝[besselOmega] 0] g) →
      ∀ i, (fun z ↦ (L * Ψ z) i j) =O[𝓝[besselOmega] 0] g := by
    intro j g hg i
    have hsum := ((hg 0).const_mul_left (L i 0)).add ((hg 1).const_mul_left (L i 1))
    refine hsum.congr_left fun z ↦ ?_
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hcol 0 _ h1, hcol 1 _ h2, hm _ _ h3⟩

/-- The Bessel model RHP with left factor multiplied on the left by a constant matrix `L`. -/
noncomputable def besselLeftGaugeRHP (α : ℝ) (L : Matrix (Fin 2) (Fin 2) ℂ) :
    ModelRHP (Fin 2) (Fin 3) where
  toJumpData := besselJumpData α
  localBehavior := besselLocal α
  leftFactor ζ := L * besselLeft ζ
  rightFactor := besselRight
  expansion ζ := 1 + ζ ^ (-1 / 2 : ℂ) • besselPsiOne α
  decay := 1

/-- **Left-gauge freedom (Remark 2.4).** For real `α > -1` and any invertible constant matrix `L`,
`ζ ↦ L * besselPsi α ζ` is the unique solution with `leftFactor ζ = L * besselLeft ζ`. -/
theorem besselLeftGauge_existsUnique (hα : -1 < α) {L L' : Matrix (Fin 2) (Fin 2) ℂ}
    (hLL' : L' * L = 1) (hLL'' : L * L' = 1) :
    (besselLeftGaugeRHP α L).IsSolution (fun ζ ↦ L * besselPsi α ζ) ∧
    ∀ Ψ, (besselLeftGaugeRHP α L).IsSolution Ψ →
      ∀ ζ ∈ (besselRHP α).contourᶜ, Ψ ζ = L * besselPsi α ζ := by
  have hlocL : (besselLeftGaugeRHP α L).localBehavior (fun z ↦ L * besselPsi α z * 1) := by
    change besselLocal α _
    simpa [Matrix.mul_one] using besselLocal_const_mul_left L (bessel_localBehavior hα)
  have hsol : (besselLeftGaugeRHP α L).IsSolution (fun ζ ↦ L * besselPsi α ζ) := by
    have h := (besselPsi_isSolution hα).const_gauge (M' := besselLeftGaugeRHP α L) rfl
      L L' 1 1 hLL' hLL'' (Matrix.mul_one 1)
      (fun _ _ ↦ by simp [besselLeftGaugeRHP, besselRHP]) (fun _ ↦ rfl)
      (fun _ ↦ by simp [besselLeftGaugeRHP, besselRHP]) (fun _ ↦ rfl) rfl hlocL
    simpa [Matrix.mul_one] using h
  refine ⟨hsol, fun Ψ hΨ ζ hζ ↦ ?_⟩
  have hlocL' : (besselRHP α).localBehavior (fun z ↦ L' * Ψ z * 1) := by
    change besselLocal α _
    simpa [Matrix.mul_one] using besselLocal_const_mul_left L' hΨ.localBehavior
  have hback : (besselRHP α).IsSolution (fun z ↦ L' * Ψ z) := by
    have h := hΨ.const_gauge (M' := besselRHP α) rfl L' L 1 1 hLL'' hLL' (Matrix.mul_one 1)
      (fun _ _ ↦ by simp [besselLeftGaugeRHP, besselRHP])
      (fun z ↦ by simp [besselLeftGaugeRHP, besselRHP, ← Matrix.mul_assoc, hLL'])
      (fun _ ↦ by simp [besselLeftGaugeRHP, besselRHP]) (fun _ ↦ rfl) rfl hlocL'
    simpa [Matrix.mul_one] using h
  have hu := bessel_unique hα hback (besselPsi_isSolution hα) ζ hζ
  calc Ψ ζ = (L * L') * Ψ ζ := by rw [hLL'', Matrix.one_mul]
    _ = L * (L' * Ψ ζ) := Matrix.mul_assoc L L' (Ψ ζ)
    _ = L * besselPsi α ζ := by rw [hu]

theorem besselLeftGauge_det (hα : -1 < α) (L : Matrix (Fin 2) (Fin 2) ℂ) {ζ : ℂ}
    (hζ : ζ ∈ (besselRHP α).contourᶜ) : (L * besselPsi α ζ).det = L.det := by
  rw [Matrix.det_mul, bessel_det_eq_one hα (besselPsi_isSolution hα) ζ hζ, mul_one]

/-- **Conjugation identity (2.2.12).** Conjugating `!![1, 0; c, 1]` by `besselLeft ζ` produces a
`O(ζ^(-1/2))` perturbation of the identity. -/
theorem besselLeft_conj_lowerTri (c : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (besselLeft ζ)⁻¹ * !![1, 0; c, 1] * besselLeft ζ =
      1 + (c / (4 * π) * ζ ^ (-1 / 2 : ℂ)) • !![-I, 1; 1, I] := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2p : (2 * π * ζ ^ (1 / 2 : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) (sqrt_ne_zero' hζ)
  have hm1 : (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) *
      (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
    rw [← cpow_add _ _ h2p]; norm_num
  have hm2 : (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) *
      (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) =
      (2 * (π : ℂ))⁻¹ * ζ ^ (-1 / 2 : ℂ) := by
    rw [← cpow_add _ _ h2p, show (-1 / 2 + -1 / 2 : ℂ) = -1 by ring, cpow_neg_one, mul_inv,
      ← cpow_neg]
    ring_nf
  rw [besselLeft_inv hζ, besselLeft_eq]
  generalize (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) = A at hm1 hm2 ⊢
  generalize (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = B at hm1 ⊢
  have hsq' : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by rw [sq, hsq]
  have hm2' : A ^ 2 = (2 * (π : ℂ))⁻¹ * ζ ^ (-1 / 2 : ℂ) := by rw [sq, hm2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring_nf; simp only [I_sq, hsq', hm2']; linear_combination hm1
  · ring_nf; simp only [I_sq, hsq', hm2']; ring
  · ring_nf; simp only [hsq', hm2']; ring
  · ring_nf; simp only [I_sq, hsq', hm2']; linear_combination hm1

/-- The weakened Bessel RHP omitting `Ψ₁(α)` (only requiring `1 + O(ζ^(-1/2))` at infinity). -/
noncomputable def besselWeakRHP (α : ℝ) : ModelRHP (Fin 2) (Fin 3) where
  toJumpData := besselJumpData α
  localBehavior := besselLocal α
  leftFactor := besselLeft
  rightFactor := besselRight
  expansion _ := 1
  decay := 1 / 2

/-- **Non-uniqueness without `Ψ₁(α)` (Remark 2.4).** For every `c : ℂ`,
`ζ ↦ !![1, 0; c, 1] * besselPsi α ζ` solves `besselWeakRHP α` and has unit determinant. -/
theorem besselWeakRHP_lowerTri_isSolution (hα : -1 < α) (c : ℂ) :
    (besselWeakRHP α).IsSolution (fun ζ ↦ !![1, 0; c, 1] * besselPsi α ζ) ∧
    ∀ ζ ∈ (besselWeakRHP α).contourᶜ, (!![1, 0; c, 1] * besselPsi α ζ).det = 1 := by
  set L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; c, 1]
  have hdetL : L.det = 1 := by simp [L, Matrix.det_fin_two]
  refine ⟨⟨?_, ?_, besselLocal_const_mul_left L (bessel_localBehavior hα), ?_⟩,
    fun ζ hζ ↦ ?_⟩
  · exact (besselPsi_isSolution hα).differentiableOn.const_mul L
  · change (besselJumpData α).HasJump _
    have h := (besselPsi_isSolution hα).hasJump.const_gauge (D' := besselJumpData α) rfl
      L 1 1 (Matrix.mul_one 1) (fun _ _ ↦ by simp [besselRHP])
    simpa [Matrix.mul_one] using h
  · have hl : (besselWeakRHP α).atInfinity ≤ cobounded ℂ := inf_le_left
    have hweak : (fun ζ ↦ (besselLeft ζ)⁻¹ * besselPsi α ζ * (besselRight ζ)⁻¹ - 1)
        =O[(besselWeakRHP α).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ)) := by
      have h1 : (fun ζ ↦ (besselLeft ζ)⁻¹ * besselPsi α ζ * (besselRight ζ)⁻¹ -
          (1 + ζ ^ (-1 / 2 : ℂ) • besselPsiOne α)) =O[(besselWeakRHP α).atInfinity]
            fun ζ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ)) :=
        (bessel_isBigO hα).trans (isLittleO_norm_rpow (by norm_num) hl).isBigO
      have h2 : (fun ζ : ℂ ↦ ζ ^ (-1 / 2 : ℂ) • besselPsiOne α)
          =O[(besselWeakRHP α).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ)) := by
        refine IsBigO.of_bound ‖besselPsiOne α‖ (.of_forall fun ζ ↦ ?_)
        rw [norm_smul, show (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
          norm_cpow_real, Real.norm_of_nonneg (by positivity), mul_comm]
      refine (h1.add h2).congr_left fun ζ ↦ ?_
      abel
    have hpert : (fun ζ : ℂ ↦ (c / (4 * π) * ζ ^ (-1 / 2 : ℂ)) •
        (!![-I, 1; 1, I] : Matrix (Fin 2) (Fin 2) ℂ)) =O[(besselWeakRHP α).atInfinity]
          fun ζ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ)) := by
      refine IsBigO.of_bound
        (‖c / (4 * π)‖ * ‖(!![-I, 1; 1, I] : Matrix (Fin 2) (Fin 2) ℂ)‖)
        (.of_forall fun ζ ↦ ?_)
      rw [norm_smul, norm_mul, show (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_real, Real.norm_of_nonneg (by positivity)]
      ring_nf; exact le_rfl
    have hbdd : (fun ζ ↦ (besselLeft ζ)⁻¹ * besselPsi α ζ * (besselRight ζ)⁻¹)
        =O[(besselWeakRHP α).atInfinity] fun _ ↦ (1 : ℝ) := by
      have hdec : (fun ζ : ℂ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ))) =O[(besselWeakRHP α).atInfinity]
          fun _ ↦ (1 : ℝ) := by
        have := isLittleO_norm_rpow (a := -(1 / 2)) (b := 0) (by norm_num) hl
        simpa using this.isBigO
      refine ((hweak.trans hdec).add (isBigO_const_const (1 : Matrix (Fin 2) (Fin 2) ℂ)
        one_ne_zero _)).congr_left fun ζ ↦ ?_
      abel
    have hprod := hpert.mul hbdd
    simp only [mul_one] at hprod
    refine (hweak.add hprod).congr' ?_ .rfl
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
    have h0 := (notMem_bessel_contour.1 hζ).1
    have hL0 : IsUnit (besselLeft ζ).det := by rw [det_besselLeft h0]; exact isUnit_one
    have hconj := besselLeft_conj_lowerTri c h0
    change _ = (besselLeft ζ)⁻¹ * (L * besselPsi α ζ) * (besselRight ζ)⁻¹ - 1
    have e : (besselLeft ζ)⁻¹ * (L * besselPsi α ζ) * (besselRight ζ)⁻¹ =
        ((besselLeft ζ)⁻¹ * L * besselLeft ζ) *
          ((besselLeft ζ)⁻¹ * besselPsi α ζ * (besselRight ζ)⁻¹) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (besselLeft ζ), Matrix.mul_nonsing_inv _ hL0, Matrix.one_mul]
    rw [e, hconj, Matrix.add_mul, Matrix.one_mul]
    abel
  · rw [besselLeftGauge_det hα L hζ, hdetL]

/-! ### Second asymptotic coefficient `Ψ₂(α)` (eqs. 2.3.3–2.3.4) -/

/-- The second asymptotic coefficient `Ψ₂(α)` of the Bessel parametrix (eq. 2.3.4). -/
noncomputable def besselPsiTwo (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 512 : ℂ) •
    !![16 * (α : ℂ) ^ 4 + 8 * (α : ℂ) ^ 2 - 3, -12 * I * (4 * (α : ℂ) ^ 2 - 1);
      12 * I * (4 * (α : ℂ) ^ 2 - 1), 16 * (α : ℂ) ^ 4 + 8 * (α : ℂ) ^ 2 - 3]

/-- Second Hankel asymptotic coefficient `a₂(ν) = (4ν² - 1)(4ν² - 9)/128` [DLMF 10.40.2]. -/
noncomputable def besselCoeffTwo (ν : ℝ) : ℂ :=
  (4 * (ν : ℂ) ^ 2 - 1) * (4 * (ν : ℂ) ^ 2 - 9) / 128

/-- Second derivative asymptotic coefficient `b₂(ν) = (4ν² - 1)(4ν² + 15) / 128`. -/
noncomputable def besselDerivCoeffTwo (ν : ℝ) : ℂ :=
  (4 * (ν : ℂ) ^ 2 - 1) * (4 * (ν : ℂ) ^ 2 + 15) / 128

theorem besselCoeffTwo_abs (α : ℝ) : besselCoeffTwo |α| = besselCoeffTwo α := by
  simp only [besselCoeffTwo, ← ofReal_pow, sq_abs]

theorem besselCoeffTwo_add_one (ν : ℝ) :
    besselCoeffTwo (ν + 1) - (ν : ℂ) * besselCoeff ν = besselDerivCoeffTwo ν := by
  simp only [besselCoeffTwo, besselCoeff, besselDerivCoeffTwo]; push_cast; ring

theorem besselCoeff_wronskian (ν : ℝ) :
    besselCoeff ν ^ 2 - besselCoeff ν = 2 * besselCoeffTwo ν := by
  simp only [besselCoeff, besselCoeffTwo]; ring

/-- Algebraic expression of `Ψ₂(α)` from `a₂(α)` and `b₂(α)` (via `w = 2 ζ^(1/2)`). -/
theorem besselPsiTwo_eq_coeffs (α : ℝ) :
    besselPsiTwo α = (1 / 8 : ℂ) •
      !![besselCoeffTwo α + besselDerivCoeffTwo α,
        I * (besselCoeffTwo α - besselDerivCoeffTwo α);
        I * (besselDerivCoeffTwo α - besselCoeffTwo α),
        besselCoeffTwo α + besselDerivCoeffTwo α] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [besselPsiTwo, besselCoeffTwo, besselDerivCoeffTwo] <;> ring

/-- Algebraic identities from Remark 2.4 for the optimal left gauge `c_* = iπ(4α² + 3)/8`. -/
theorem bessel_remark24_identities (α : ℝ) :
    let M₀ : Matrix (Fin 2) (Fin 2) ℂ := (Real.sqrt 2 : ℂ)⁻¹ • !![1, I; I, 1]
    let M₀' : Matrix (Fin 2) (Fin 2) ℂ := (Real.sqrt 2 : ℂ)⁻¹ • !![1, -I; -I, 1]
    let G : Matrix (Fin 2) (Fin 2) ℂ := ((4 * (α : ℂ) ^ 2 + 3) / 32) • !![1, I; I, -1]
    M₀ * (G + besselPsiOne α) * M₀' =
      (I * (4 * (α : ℂ) ^ 2 - 1) / 16) • !![0, 1; 0, 0] ∧
    M₀ * (G * besselPsiOne α + besselPsiTwo α) * M₀' =
      ((4 * (α : ℂ) ^ 2 - 1) * (4 * (α : ℂ) ^ 2 - 9) / 512) • !![1, 0; 0, -1] := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hI4 : (I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, I_sq]; norm_num
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [besselPsiOne, besselPsiTwo, Matrix.mul_apply, Fin.sum_univ_two] <;>
      · ring_nf
        simp only [I_sq, hI3, hI4, hsq]
        ring

/-! ### Three-term asymptotics of `K_α`, `I_α`, and `besselPsi α` -/

/-- Third-order Taylor estimate for `(1 + x)^b`, uniform in `besselSector`. -/
private theorem exists_one_add_cpow_taylor3 (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ besselSector,
    ‖(1 + x) ^ (b : ℂ) - 1 - b * x - b * (b - 1) / 2 * x ^ 2‖ ≤
      C * ‖x‖ ^ 3 * (1 + ‖x‖) ^ |b - 3| := by
  obtain ⟨C, hC0, hC⟩ := exists_one_add_cpow_taylor (b - 1)
  refine ⟨|b| * C, by positivity, fun x hx ↦ ?_⟩
  have hx0 := norm_nonneg x
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t : ℝ ↦ (1 + t * x) ^ (b : ℂ) - 1 - b * (t * x) -
        b * (b - 1) / 2 * (t * x) ^ 2)
      ((b : ℂ) * ((1 + t * x) ^ ((b - 1 : ℝ) : ℂ) - 1 - (b - 1 : ℝ) * (t * x)) * x)
      (Icc 0 1) t := by
    intro t ht
    have h1 : (1 + (t : ℂ) * x) ∈ slitPlane := by
      rcases ht.1.eq_or_lt with rfl | ht0
      · simp
      · exact (one_add_mem (smul_mem_besselSector hx ht0)).1
    have d0 : HasDerivAt (fun z : ℂ ↦ 1 + z * x) x (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const x).const_add 1
    have d1 : HasDerivAt (fun t : ℝ ↦ (1 + t * x) ^ (b : ℂ))
        ((b : ℂ) * (1 + t * x) ^ ((b : ℂ) - 1) * x) t := (d0.cpow_const h1).comp_ofReal
    have d2 : HasDerivAt (fun t : ℝ ↦ (b : ℂ) * (t * x)) (b * (1 * x)) t :=
      ((ofRealCLM.hasDerivAt (x := t)).mul_const x).const_mul _
    have d3 : HasDerivAt (fun t : ℝ ↦ (b : ℂ) * (b - 1) / 2 * (t * x) ^ 2)
        ((b : ℂ) * (b - 1) / 2 * (2 * (t * x) * (1 * x))) t := by
      have hsq := ((ofRealCLM.hasDerivAt (x := t)).mul_const x).fun_pow 2
      refine (hsq.const_mul _).congr_deriv ?_
      simp [ofRealCLM_apply]
    refine (((d1.sub_const 1).sub d2).sub d3).hasDerivWithinAt.congr_deriv ?_
    push_cast; ring
  have hbnd : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(b : ℂ) * ((1 + t * x) ^ ((b - 1 : ℝ) : ℂ) - 1 - (b - 1 : ℝ) * (t * x)) * x‖ ≤
        |b| * C * ‖x‖ ^ 3 * (1 + ‖x‖) ^ |b - 3| := by
    intro t ht
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp only [ofReal_zero, zero_mul, add_zero, one_cpow, sub_self, norm_zero, mul_zero,
        zero_mul]
      positivity
    · have htx := hC ((t : ℂ) * x) (smul_mem_besselSector hx ht0)
      rw [show (b - 1 : ℝ) - 2 = b - 3 by ring] at htx
      have hntx : ‖(t : ℂ) * x‖ ≤ ‖x‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le]
        nlinarith [ht.2]
      have h1 : ‖(1 + (t : ℂ) * x) ^ ((b - 1 : ℝ) : ℂ) - 1 -
          (b - 1 : ℝ) * ((t : ℂ) * x)‖ ≤
          C * ‖x‖ ^ 2 * (1 + ‖x‖) ^ |b - 3| := by
        refine htx.trans ?_
        have hsq : ‖(t : ℂ) * x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hntx 2
        have hpow : (1 + ‖(t : ℂ) * x‖) ^ |b - 3| ≤ (1 + ‖x‖) ^ |b - 3| := by gcongr
        gcongr
      calc _ ≤ |b| * (C * ‖x‖ ^ 2 * (1 + ‖x‖) ^ |b - 3|) * ‖x‖ := by gcongr
        _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbnd
  simp only [ofReal_zero, zero_mul, add_zero, one_cpow, sub_self, mul_zero, sub_zero,
    zero_pow two_ne_zero, ofReal_one, one_mul] at h
  exact h

/-- Three-term asymptotics of `besselLaplace a b w`, uniform in `besselSector`. -/
private theorem exists_besselLaplace_asymptotics3 {a : ℝ} (ha : -1 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ besselSector, 1 ≤ ‖w‖ →
      ‖(2 * w) ^ (-b : ℂ) * besselLaplace a b w -
        ((Real.Gamma (a + 1) : ℂ) + b * (Real.Gamma (a + 2) : ℂ) / (2 * w) +
          b * (b - 1) / 2 * (Real.Gamma (a + 3) : ℂ) / (2 * w) ^ 2)‖ ≤ C / ‖w‖ ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := exists_one_add_cpow_taylor3 b
  obtain ⟨D, hD0, hD⟩ := exists_one_add_rpow_le |b - 3|
  have ha3 : -1 < a + 3 := by linarith
  set A := ∫ p in Ioi (0 : ℝ), p ^ (a + 3) * Real.exp (-(1 / 2) * p)
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun p hp ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hp) _) (Real.exp_pos _).le
  refine ⟨C * D * A, by positivity, fun w hw hw1 ↦ ?_⟩
  have hw0 := ne_zero_of_mem_besselSector hw
  have h2w : (2 * w) ≠ 0 := mul_ne_zero two_ne_zero hw0
  have hS : 2 * w ∈ besselSector := by simpa using smul_mem_besselSector hw (r := 2) two_pos
  have hG : ∀ c : ℝ, -1 < c →
      IntegrableOn (fun p : ℝ ↦ ((Real.exp (-p) * p ^ c : ℝ) : ℂ)) (Ioi 0) ∧
      ∫ p in Ioi (0 : ℝ), ((Real.exp (-p) * p ^ c : ℝ) : ℂ) = Real.Gamma (c + 1) := by
    intro c hc
    have h1 := Real.GammaIntegral_convergent (s := c + 1) (by linarith)
    rw [add_sub_cancel_right] at h1
    refine ⟨h1.ofReal, ?_⟩
    rw [integral_complex_ofReal, Real.Gamma_eq_integral (by linarith), add_sub_cancel_right]
  obtain ⟨g1, g2⟩ := hG a ha
  obtain ⟨g3, g4⟩ := hG (a + 1) (by linarith)
  obtain ⟨g5, g6⟩ := hG (a + 2) (by linarith)
  rw [show a + 1 + 1 = a + 2 by ring] at g4
  rw [show a + 2 + 1 = a + 3 by ring] at g6
  have i1 := (integrableOn_besselLaplace ha b hw).const_mul ((2 * w) ^ (-b : ℂ))
  have i2 := g3.const_mul ((b : ℂ) / (2 * w))
  have i3 := g5.const_mul ((b : ℂ) * (b - 1) / 2 / (2 * w) ^ 2)
  have e : (2 * w) ^ (-b : ℂ) * besselLaplace a b w -
      ((Real.Gamma (a + 1) : ℂ) + b * (Real.Gamma (a + 2) : ℂ) / (2 * w) +
        b * (b - 1) / 2 * (Real.Gamma (a + 3) : ℂ) / (2 * w) ^ 2) =
      ∫ p in Ioi (0 : ℝ), ((Real.exp (-p) * p ^ a : ℝ) : ℂ) *
        ((1 + p / (2 * w)) ^ (b : ℂ) - 1 - b * (p / (2 * w)) -
          b * (b - 1) / 2 * (p / (2 * w)) ^ 2) := by
    have h12 := integral_add g1 i2
    have h123 := integral_add (g1.add i2) i3
    have hsub := integral_sub i1 ((g1.add i2).add i3)
    simp only [Pi.add_apply] at h12 h123 hsub
    rw [h123, h12, integral_const_mul, integral_const_mul, integral_const_mul, g2, g4, g6] at hsub
    rw [besselLaplace, show (b : ℂ) * (Real.Gamma (a + 2) : ℂ) / (2 * w) =
      b / (2 * w) * Real.Gamma (a + 2) by ring,
      show (b : ℂ) * (b - 1) / 2 * (Real.Gamma (a + 3) : ℂ) / (2 * w) ^ 2 =
        b * (b - 1) / 2 / (2 * w) ^ 2 * Real.Gamma (a + 3) by ring, ← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ ?_
    have hp : 0 < p := hp
    have h3 : (2 * w) ^ (-b : ℂ) * (2 * w) ^ (b : ℂ) = 1 := by
      rw [← cpow_add _ _ h2w]; simp
    have h4 : p ^ (a + 1) = p ^ a * p := Real.rpow_add_one hp.ne' a
    have h5 : p ^ (a + 2) = p ^ a * p ^ 2 := by rw [Real.rpow_add hp]; norm_cast
    simp only [two_mul_add_cpow hw hp, h4, h5, ofReal_mul, ofReal_pow]
    linear_combination ((Real.exp (-p) : ℝ) * (p ^ a : ℝ) : ℂ) *
      (1 + p / (2 * w)) ^ (b : ℂ) * h3
  rw [e, show C * D * A / ‖w‖ ^ 3 =
    ∫ p in Ioi (0 : ℝ), C * D * (‖w‖ ^ 3)⁻¹ * (p ^ (a + 3) * Real.exp (-(1 / 2) * p)) by
      rw [integral_const_mul]; ring]
  refine norm_integral_le_of_norm_le ((integrableOn_rpow_mul_exp_half ha3).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun p hp ↦ ?_))
  have hp : 0 < p := hp
  have hx : (p : ℂ) / (2 * w) ∈ besselSector := by
    rw [div_eq_mul_inv]; exact smul_mem_besselSector (inv_mem_besselSector hS) hp
  have hnx : ‖(p : ℂ) / (2 * w)‖ = p / (2 * ‖w‖) := by
    rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hp.le]; simp
  have hle : p / (2 * ‖w‖) ≤ p := div_le_self hp.le (by linarith)
  have hle3 : (p / (2 * ‖w‖)) ^ 3 ≤ p ^ 3 * (‖w‖ ^ 3)⁻¹ := by
    rw [div_pow, div_eq_mul_inv]
    gcongr
    have : 1 ≤ 2 ^ 3 := by norm_num
    nlinarith [pow_nonneg (norm_nonneg w) 3]
  have h1 := hC _ hx
  rw [hnx] at h1
  have hpa : 0 ≤ p ^ a := Real.rpow_nonneg hp.le a
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  have h6 : Real.exp (-p) * Real.exp (p / 2) = Real.exp (-(1 / 2) * p) := by
    rw [← Real.exp_add]; congr 1; ring
  have h7 : p ^ (a + 3) = p ^ a * p ^ 3 := by rw [Real.rpow_add hp]; norm_cast
  calc _ ≤ Real.exp (-p) * p ^ a *
        (C * (p ^ 3 * (‖w‖ ^ 3)⁻¹) * (D * Real.exp (p / 2))) := by
        gcongr
        refine h1.trans ?_
        gcongr
        exact (Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)).trans (hD p hp.le)
    _ = _ := by rw [← h6, h7]; ring

/-- Three-term asymptotics of `K_ν` for `ν ≥ 0`. -/
private theorem exists_besselK_asymptotics3 {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ besselSector, 1 ≤ ‖w‖ →
      ‖besselKHat ν w - (1 + besselCoeff ν / w + besselCoeffTwo ν / w ^ 2)‖ ≤
        C / ‖w‖ ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := exists_besselLaplace_asymptotics3 (a := ν - 1 / 2) (by linarith)
    (ν - 1 / 2)
  have hG : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨C / Real.Gamma (ν + 1 / 2), by positivity, fun w hw hw1 ↦ ?_⟩
  have h0 := ne_zero_of_mem_besselSector hw
  have h2 : (2 * w) ≠ 0 := mul_ne_zero two_ne_zero h0
  have h := hC w hw hw1
  have hG0 : (Real.Gamma (ν + 1 / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 hG.ne'
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have g1 : Real.Gamma (ν - 1 / 2 + 2) = (ν + 1 / 2) * Real.Gamma (ν + 1 / 2) := by
    rw [show ν - 1 / 2 + 2 = (ν + 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have g2 : Real.Gamma (ν - 1 / 2 + 3) =
      (ν + 3 / 2) * ((ν + 1 / 2) * Real.Gamma (ν + 1 / 2)) := by
    rw [show ν - 1 / 2 + 3 = (ν + 3 / 2) + 1 by ring, Real.Gamma_add_one (by linarith),
      show ν + 3 / 2 = (ν + 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
  rw [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, g1, g2] at h
  have p1 : (2 * w) ^ (1 / 2 : ℂ) * (2 * w) ^ (-ν : ℂ) =
      (2 * w) ^ (-((ν - 1 / 2 : ℝ) : ℂ)) := by
    rw [← cpow_add _ _ h2]; congr 1; push_cast; ring
  have he : exp w * exp (-w) = 1 := exp_mul_exp_neg w
  have e : besselKHat ν w - (1 + besselCoeff ν / w + besselCoeffTwo ν / w ^ 2) =
      ((2 * w) ^ (-((ν - 1 / 2 : ℝ) : ℂ)) * besselLaplace (ν - 1 / 2) (ν - 1 / 2) w -
        ((Real.Gamma (ν + 1 / 2) : ℂ) +
          ((ν - 1 / 2 : ℝ) : ℂ) *
            (((ν + 1 / 2) * Real.Gamma (ν + 1 / 2) : ℝ) : ℂ) / (2 * w) +
          ((ν - 1 / 2 : ℝ) : ℂ) * (((ν - 1 / 2 : ℝ) : ℂ) - 1) / 2 *
            (((ν + 3 / 2) * ((ν + 1 / 2) * Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) /
            (2 * w) ^ 2)) /
        Real.Gamma (ν + 1 / 2) := by
    rw [besselKHat, besselK_of_nonneg hν, ← p1, besselCoeff, besselCoeffTwo]
    push_cast
    generalize besselLaplace (ν - 1 / 2) (ν - 1 / 2) w = Z
    generalize (Real.Gamma (ν + 1 / 2) : ℂ) = G at *
    generalize (2 * w) ^ (1 / 2 : ℂ) = X at *
    generalize (2 * w) ^ (-ν : ℂ) = Y at *
    field_simp
    have hmul : X * exp w * Y * w ^ 2 * exp (-w) * Z = X * Y * w ^ 2 * Z := by
      calc X * exp w * Y * w ^ 2 * exp (-w) * Z = X * Y * w ^ 2 * Z * (exp w * exp (-w)) := by ring
        _ = X * Y * w ^ 2 * Z := by rw [he, mul_one]
    linear_combination 131072 * hmul
  rw [e, norm_div, norm_real, Real.norm_of_nonneg hG.le, div_right_comm C]
  exact div_le_div_of_nonneg_right h hG.le

private theorem combine3 {a₁ a₂ a₁' a₂' b₂ ν x y w : ℂ} {C C₁ : ℝ}
    (hw : 1 ≤ ‖w‖)
    (h1 : a₁' = a₁ + 1 / 2 + ν) (h2 : a₂' - ν * a₁ = b₂) (s : ℂ) (hs : s ^ 2 = 1)
    (hx : ‖x - (1 + s * a₁ / w + a₂ / w ^ 2)‖ ≤ C / ‖w‖ ^ 3)
    (hy : ‖y - (1 + s * a₁' / w + a₂' / w ^ 2)‖ ≤ C₁ / ‖w‖ ^ 3) :
    ‖y - s * ν / w * x - (1 + s * (a₁ + 1 / 2) / w + b₂ / w ^ 2)‖ ≤
      (C₁ + ‖ν‖ * (‖a₂‖ + C)) / ‖w‖ ^ 3 := by
  have hpos : 0 < ‖w‖ := by linarith
  have h0 := norm_pos_iff.1 hpos
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans hx
    by_contra! h
    exact absurd this (not_le.2 (div_neg_of_neg_of_pos h (by positivity)))
  have hsn : ‖s‖ = 1 := by
    have : ‖s‖ ^ 2 = 1 := by rw [← norm_pow, hs, norm_one]
    nlinarith [norm_nonneg s]
  have e : y - s * ν / w * x - (1 + s * (a₁ + 1 / 2) / w + b₂ / w ^ 2) =
      (y - (1 + s * a₁' / w + a₂' / w ^ 2)) -
      (s * ν * a₂ / w ^ 3 + s * ν / w * (x - (1 + s * a₁ / w + a₂ / w ^ 2))) := by
    rw [h1, ← h2]; field_simp; linear_combination -(2 * ν * a₁ * w) * hs
  have h3 : ‖s * ν * a₂ / w ^ 3‖ = ‖ν‖ * ‖a₂‖ / ‖w‖ ^ 3 := by
    rw [norm_div, norm_mul, norm_mul, hsn, one_mul, norm_pow]
  have h4 : ‖s * ν / w * (x - (1 + s * a₁ / w + a₂ / w ^ 2))‖ ≤
      ‖ν‖ * C / ‖w‖ ^ 3 := by
    rw [norm_mul, norm_div, norm_mul, hsn, one_mul]
    calc _ ≤ ‖ν‖ * (C / ‖w‖ ^ 3) := by gcongr; exact div_le_self (norm_nonneg _) hw
      _ = _ := by ring
  rw [e]
  calc _ ≤ C₁ / ‖w‖ ^ 3 +
        (‖ν‖ * ‖a₂‖ / ‖w‖ ^ 3 + ‖ν‖ * C / ‖w‖ ^ 3) :=
        (norm_sub_le _ _).trans
          (add_le_add hy ((norm_add_le _ _).trans (add_le_add h3.le h4)))
    _ = _ := by ring

/-- Three-term asymptotics of `K_α` and `w K_α'` for all real `α`. -/
private theorem exists_besselK_asymptotics3' (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ besselSector, 1 ≤ ‖w‖ →
      ‖(2 * w) ^ (1 / 2 : ℂ) * exp w * besselK α w / (Real.sqrt π : ℝ) -
        (1 + besselCoeff α / w + besselCoeffTwo α / w ^ 2)‖ ≤ C / ‖w‖ ^ 3 ∧
      ‖-((2 * w) ^ (1 / 2 : ℂ) * exp w * besselKTheta α w / (Real.sqrt π : ℝ)) / w -
        (1 + (besselCoeff α + 1 / 2) / w + besselDerivCoeffTwo α / w ^ 2)‖ ≤
        C / ‖w‖ ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := exists_besselK_asymptotics3 (abs_nonneg α)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_besselK_asymptotics3 (ν := |α| + 1) (by positivity)
  rw [besselKHat_abs, besselCoeff_abs, besselCoeffTwo_abs] at hC
  refine ⟨C + (C₁ + ‖((|α| : ℝ) : ℂ)‖ * (‖besselCoeffTwo α‖ + C)), by positivity,
    fun w hw h1 ↦ ⟨(hC w hw h1).trans ?_, ?_⟩⟩
  · gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h0 := ne_zero_of_mem_besselSector hw
    have h2 : besselCoeffTwo (|α| + 1) - ((|α| : ℝ) : ℂ) * besselCoeff α =
        besselDerivCoeffTwo α := by
      have := besselCoeffTwo_add_one |α|
      rw [besselCoeff_abs] at this
      rw [this]
      simp only [besselDerivCoeffTwo, ← ofReal_pow, sq_abs]
    have h := combine3 (s := 1) (ν := (|α| : ℝ)) (a₁ := besselCoeff α)
      (a₂ := besselCoeffTwo α)
      (a₁' := besselCoeff (|α| + 1)) (a₂' := besselCoeffTwo (|α| + 1))
      (b₂ := besselDerivCoeffTwo α) h1
      (by rw [besselCoeff_add_one, besselCoeff_abs]) h2 (by norm_num)
      (by simpa only [one_mul, besselKHat] using hC w hw h1)
      (by simpa only [one_mul, besselKHat] using hC₁ w hw h1)
    have e : -((2 * w) ^ (1 / 2 : ℂ) * exp w * besselKTheta α w / (Real.sqrt π : ℝ)) / w =
        (2 * w) ^ (1 / 2 : ℂ) * exp w * besselK (|α| + 1) w / (Real.sqrt π : ℝ) -
        1 * (|α| : ℝ) / w *
          ((2 * w) ^ (1 / 2 : ℂ) * exp w * besselK α w / (Real.sqrt π : ℝ)) := by
      rw [besselKTheta_eq α hw]
      have := sqrt_pi_ne_zero
      field_simp; ring
    rw [e]
    simp only [one_mul] at h ⊢
    exact h.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC0) (by positivity))

private theorem norm_inv_sq_sub_quad_le {x : ℂ} (h : ‖x‖ ≤ 1 / 2) :
    ‖((1 + x) ^ 2)⁻¹ - (1 - 2 * x + 3 * x ^ 2)‖ ≤ 24 * ‖x‖ ^ 3 := by
  have h1 : 1 / 2 ≤ ‖1 + x‖ := by
    have := norm_sub_le (1 + x) x
    rw [add_sub_cancel_right, norm_one] at this
    linarith
  have h0 : 1 + x ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : ((1 + x) ^ 2)⁻¹ - (1 - 2 * x + 3 * x ^ 2) = -x ^ 3 * (4 + 3 * x) / (1 + x) ^ 2 := by
    field_simp; ring
  have h2 : ‖4 + 3 * x‖ ≤ 6 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]; norm_num; linarith
  rw [e, norm_div, norm_mul, norm_neg, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
  have h3 : 1 / 4 ≤ ‖1 + x‖ ^ 2 := by nlinarith
  nlinarith [pow_nonneg (norm_nonneg x) 3,
    mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg x) 3),
    mul_le_mul_of_nonneg_left h3 (pow_nonneg (norm_nonneg x) 3)]

/-- Three-term comparison function for `I_ν / K_ν`. -/
private noncomputable def cmp3 (ν : ℝ) (w : ℂ) : ℂ :=
  (π : ℂ)⁻¹ * exp (2 * w) * (1 - 2 * besselCoeff ν / w + 2 * besselCoeff ν ^ 2 / w ^ 2)

private theorem hasDerivAt_cmp3 (ν : ℝ) {w : ℂ} (h : w ≠ 0) : HasDerivAt (cmp3 ν)
    (2 / π * exp (2 * w) * (1 - 2 * besselCoeff ν / w +
      (2 * besselCoeff ν ^ 2 + besselCoeff ν) / w ^ 2 - 2 * besselCoeff ν ^ 2 / w ^ 3)) w := by
  have h1 : HasDerivAt (fun w : ℂ ↦ exp (2 * w)) (exp (2 * w) * 2) w := by
    simpa using ((hasDerivAt_id w).const_mul 2).cexp
  have h2 : HasDerivAt (fun w : ℂ ↦ 1 - 2 * besselCoeff ν * w⁻¹ +
      2 * besselCoeff ν ^ 2 * (w ^ 2)⁻¹)
      (-(2 * besselCoeff ν * -(w ^ 2)⁻¹) +
        2 * besselCoeff ν ^ 2 * (-(2 * w) / (w ^ 2) ^ 2)) w := by
    have d1 := ((hasDerivAt_inv h).const_mul (2 * besselCoeff ν)).const_sub 1
    have d2 : HasDerivAt (fun w : ℂ ↦ 2 * besselCoeff ν ^ 2 * (w ^ 2)⁻¹)
        (2 * besselCoeff ν ^ 2 * (-(2 * w) / (w ^ 2) ^ 2)) w := by
      refine (((hasDerivAt_pow 2 w).inv (pow_ne_zero 2 h)).const_mul
        (2 * besselCoeff ν ^ 2)).congr_deriv ?_
      push_cast; field_simp
    exact d1.add d2
  have h3 := (h1.const_mul (π : ℂ)⁻¹).mul h2
  refine (h3.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)).congr_deriv ?_
  · simp [cmp3, div_eq_mul_inv]
  · field_simp; ring

private theorem hasDerivAt_ratio3 {ν : ℝ} (hν : 0 ≤ ν) {w : ℂ} (hw : w ∈ besselSector)
    (hK : besselK ν w ≠ 0) : HasDerivAt (fun w ↦ besselI ν w / besselK ν w)
      (2 / π * exp (2 * w) * (besselKHat ν w ^ 2)⁻¹) w := by
  have h0 := ne_zero_of_mem_besselSector hw
  obtain ⟨h1, -⟩ := besselSystem_I (ν : ℂ) w (mem_slitPlane_of_mem_besselSector hw)
  obtain ⟨h2, -⟩ := besselSystem_K hν w hw
  have hW := besselI_mul_besselK_wronskian hν hw
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine (h1.div h2 hK).congr_deriv ?_
  have e : besselKHat ν w ^ 2 = 2 * w * exp (2 * w) * besselK ν w ^ 2 / π := by
    rw [← besselKHat_sq h0]; field_simp
  have he := exp_ne_zero (2 * w)
  rw [e]
  field_simp
  field_simp at hW
  linear_combination hW

/-- Three-term asymptotics of `I_ν` for `ν ≥ 0` in `‖w‖ ≤ 2 re w`. -/
private theorem exists_besselI_asymptotics3 {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re →
      ‖besselIHat ν w - (1 - besselCoeff ν / w + besselCoeffTwo ν / w ^ 2)‖ ≤
        C / ‖w‖ ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := exists_besselK_asymptotics3 hν
  set a := besselCoeff ν
  set b := besselCoeffTwo ν
  set A := ‖a‖ + ‖b‖ + C with hA
  have hA0 : 0 ≤ A := by positivity
  set R := max 6 (2 * A)
  have hR6 : 6 ≤ R := le_max_left _ _
  have hRA : 2 * A ≤ R := le_max_right _ _
  have hsec_mem : ∀ {w : ℂ}, 0 < ‖w‖ → ‖w‖ ≤ 2 * w.re → w ∈ besselSector :=
    fun h0 h2 ↦ mem_besselSector_of_re_pos (by linarith)
  have hx : ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re → ∃ e : ℂ,
      besselKHat ν w = 1 + (a / w + b / w ^ 2 + e) ∧
      ‖e‖ ≤ C / ‖w‖ ^ 3 ∧ ‖a / w + b / w ^ 2 + e‖ ≤ A / ‖w‖ ∧
      A / ‖w‖ ≤ 1 / 2 := by
    intro w h1 h2
    have hpos : 0 < ‖w‖ := by linarith
    have hw1 : 1 ≤ ‖w‖ := by linarith
    refine ⟨besselKHat ν w - (1 + a / w + b / w ^ 2), by ring,
      hC w (hsec_mem hpos h2) hw1, ?_, ?_⟩
    · have h3 := hC w (hsec_mem hpos h2) hw1
      have h4 : C / ‖w‖ ^ 3 ≤ C / ‖w‖ :=
        div_le_div_of_nonneg_left hC0 hpos (by nlinarith [sq_nonneg ‖w‖])
      have h5 : ‖b‖ / ‖w‖ ^ 2 ≤ ‖b‖ / ‖w‖ :=
        div_le_div_of_nonneg_left (norm_nonneg _) hpos (by nlinarith)
      rw [hA, add_div, add_div]
      refine (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (h3.trans h4))
      · rw [norm_div]
      · rw [norm_div, norm_pow]; exact h5
    · rw [div_le_iff₀ hpos]; linarith
  have hKhat : ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re → besselKHat ν w ≠ 0 := by
    intro w h1 h2 h0
    obtain ⟨e, h3, -, h4, h5⟩ := hx w h1 h2
    rw [h0] at h3
    have : ‖a / w + b / w ^ 2 + e‖ = 1 := by
      rw [show a / w + b / w ^ 2 + e = -1 by linear_combination -h3]; simp
    linarith
  have hK : ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re → besselK ν w ≠ 0 :=
    fun w h1 h2 h0 ↦ hKhat w h1 h2 (by simp [besselKHat, h0])
  set D :=
    24 * A ^ 3 + 2 * C + 6 * ‖a‖ * ‖b‖ + 3 * ‖b‖ ^ 2 + 6 * A * C + 2 * ‖a‖ ^ 2
  have hD0 : 0 ≤ D := by positivity
  have hpi1 : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; exact Real.two_le_pi
  set f : ℂ → ℂ := fun w ↦ besselI ν w / besselK ν w - cmp3 ν w
  have hf : ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re →
      ∃ f' : ℂ, HasDerivAt f f' w ∧
      ‖f'‖ ≤ D * Real.exp (2 * w.re) / ‖w‖ ^ 3 := by
    intro w h1 h2
    have hpos : 0 < ‖w‖ := by linarith
    have hw1 : 1 ≤ ‖w‖ := by linarith
    have h0 := norm_pos_iff.1 hpos
    refine ⟨_, (hasDerivAt_ratio3 hν (hsec_mem hpos h2) (hK w h1 h2)).sub
      (hasDerivAt_cmp3 ν h0), ?_⟩
    obtain ⟨e, h3, h4, h5, h6⟩ := hx w h1 h2
    set x := a / w + b / w ^ 2 + e
    have h7 := norm_inv_sq_sub_quad_le (h5.trans h6)
    have hwr : 2 * b = a ^ 2 - a := (besselCoeff_wronskian ν).symm
    have hquad : 1 - 2 * x + 3 * x ^ 2 - (1 - 2 * a / w + (2 * a ^ 2 + a) / w ^ 2 -
        2 * a ^ 2 / w ^ 3) =
        (-2 * e) + (6 * a * b / w ^ 3) + (3 * b ^ 2 / w ^ 4) +
          (3 * e * (a / w + b / w ^ 2 + x)) + (2 * a ^ 2 / w ^ 3) := by
      simp only [x]
      field_simp
      linear_combination -(w ^ 2) * hwr
    have e1 : 2 / π * exp (2 * w) * (besselKHat ν w ^ 2)⁻¹ -
        2 / π * exp (2 * w) * (1 - 2 * a / w + (2 * a ^ 2 + a) / w ^ 2 - 2 * a ^ 2 / w ^ 3) =
        ((2 / π : ℝ) : ℂ) * exp (2 * w) * ((((1 + x) ^ 2)⁻¹ - (1 - 2 * x + 3 * x ^ 2)) +
          (1 - 2 * x + 3 * x ^ 2 - (1 - 2 * a / w + (2 * a ^ 2 + a) / w ^ 2 -
            2 * a ^ 2 / w ^ 3))) := by
      rw [h3]; push_cast; ring
    have hax : ‖a / w + b / w ^ 2 + x‖ ≤ 2 * A := by
      have h8 : ‖a / w + b / w ^ 2‖ ≤ A / ‖w‖ := by
        rw [hA, add_div, add_div]
        have h9 : ‖b‖ / ‖w‖ ^ 2 ≤ ‖b‖ / ‖w‖ :=
          div_le_div_of_nonneg_left (norm_nonneg _) hpos (by nlinarith)
        refine (norm_add_le _ _).trans ?_
        rw [norm_div, norm_div, norm_pow]
        have : 0 ≤ C / ‖w‖ := by positivity
        linarith
      have h9 : A / ‖w‖ ≤ A := div_le_self hA0 hw1
      calc ‖a / w + b / w ^ 2 + x‖ ≤ ‖a / w + b / w ^ 2‖ + ‖x‖ := norm_add_le _ _
        _ ≤ A / ‖w‖ + A / ‖w‖ := add_le_add h8 h5
        _ ≤ 2 * A := by linarith
    have h8 : ‖(((1 + x) ^ 2)⁻¹ - (1 - 2 * x + 3 * x ^ 2)) +
        (1 - 2 * x + 3 * x ^ 2 - (1 - 2 * a / w + (2 * a ^ 2 + a) / w ^ 2 -
          2 * a ^ 2 / w ^ 3))‖ ≤ D / ‖w‖ ^ 3 := by
      rw [hquad]
      have b0 : 24 * ‖x‖ ^ 3 ≤ 24 * A ^ 3 / ‖w‖ ^ 3 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h5 3
        rw [div_pow] at this
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left this (by norm_num)
      have b1 : ‖-2 * e‖ ≤ 2 * C / ‖w‖ ^ 3 := by
        rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by simp, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h4 (by norm_num)
      have b2 : ‖6 * a * b / w ^ 3‖ = 6 * ‖a‖ * ‖b‖ / ‖w‖ ^ 3 := by
        rw [norm_div, norm_mul, norm_mul, norm_pow]; norm_num
      have b3 : ‖3 * b ^ 2 / w ^ 4‖ ≤ 3 * ‖b‖ ^ 2 / ‖w‖ ^ 3 := by
        rw [norm_div, norm_mul, norm_pow, norm_pow, show ‖(3 : ℂ)‖ = 3 by simp]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by rw [pow_succ]; nlinarith [pow_nonneg (norm_nonneg w) 3])
      have b4 : ‖3 * e * (a / w + b / w ^ 2 + x)‖ ≤ 6 * A * C / ‖w‖ ^ 3 := by
        rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by simp]
        calc _ ≤ 3 * (C / ‖w‖ ^ 3) * (2 * A) := by gcongr
          _ = _ := by ring
      have b5 : ‖2 * a ^ 2 / w ^ 3‖ = 2 * ‖a‖ ^ 2 / ‖w‖ ^ 3 := by
        rw [norm_div, norm_mul, norm_pow, norm_pow]; norm_num
      have htri := (norm_add_le _ _).trans (add_le_add (h7.trans b0)
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2.le))
            b3)) b4)) b5.le)))
      refine htri.trans (le_of_eq ?_)
      simp only [D]; ring
    have h10 : ‖exp (2 * w)‖ = Real.exp (2 * w.re) := by rw [norm_exp]; simp
    rw [e1, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), h10]
    calc _ ≤ 1 * Real.exp (2 * w.re) * (D / ‖w‖ ^ 3) := by gcongr
      _ = _ := by ring
  obtain ⟨M₀, hM₀⟩ :
      ∃ M₀ : ℝ, ∀ w : ℂ, ‖w‖ = R → ‖w‖ ≤ 2 * w.re → ‖f w‖ ≤ M₀ := by
    have hc : IsCompact {w : ℂ | ‖w‖ = R ∧ ‖w‖ ≤ 2 * w.re} := by
      refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
        ((isClosed_eq continuous_norm continuous_const).inter
          (isClosed_le continuous_norm (continuous_const.mul continuous_re))) fun w hw ↦ ?_
      rw [mem_closedBall_zero_iff]; exact hw.1.le
    obtain ⟨M₀, h⟩ := hc.exists_bound_of_continuousOn (f := f) fun w hw ↦ by
      obtain ⟨f', h, -⟩ := hf w hw.1.ge hw.2
      exact h.continuousAt.continuousWithinAt
    exact ⟨M₀, fun w h1 h2 ↦ h w ⟨h1, h2⟩⟩
  set M := max (2 * D) (M₀ * R ^ 3)
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hMD : 2 * D ≤ M := le_max_left _ _
  have key : ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re →
      ‖f w‖ ≤ M * (Real.exp (2 * w.re) / ‖w‖ ^ 3) := by
    intro w h1 h2
    have hpos : 0 < ‖w‖ := by linarith
    set u : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w with hu
    set c := u.re with hcdef
    have hun : ‖u‖ = 1 := by
      rw [hu, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
    have huc : c = ‖w‖⁻¹ * w.re := by rw [hcdef, hu, re_ofReal_mul]
    have hc2 : 1 / 2 ≤ c := by rw [huc, ← div_eq_inv_mul, le_div_iff₀ hpos]; linarith
    have hwu : ((‖w‖ : ℝ) : ℂ) * u = w := by
      rw [hu, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hpos.ne']; simp
    have htn : ∀ t : ℝ, 0 < t → ‖(t : ℂ) * u‖ = t := fun t ht ↦ by
      rw [norm_mul, hun, norm_real, Real.norm_of_nonneg ht.le, mul_one]
    have htr : ∀ t : ℝ, ((t : ℂ) * u).re = t * c := fun t ↦ re_ofReal_mul _ _
    have hsec : ∀ t : ℝ, R ≤ t →
        R ≤ ‖(t : ℂ) * u‖ ∧ ‖(t : ℂ) * u‖ ≤ 2 * ((t : ℂ) * u).re := by
      intro t ht
      rw [htn t (by linarith), htr]; exact ⟨ht, by nlinarith⟩
    choose! f' hf1 hf2 using hf
    have hd : ∀ t : ℝ, R ≤ t →
        HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) * u)) (f' ((t : ℂ) * u) * u) t := fun t ht ↦ by
      have h3 : HasDerivAt (fun t : ℂ ↦ t * u) u (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).mul_const u
      exact ((hf1 _ (hsec t ht).1 (hsec t ht).2).comp (t : ℂ) h3).comp_ofReal
    have hB : ∀ t : ℝ, R ≤ t →
        HasDerivAt (fun t : ℝ ↦ M * (Real.exp (2 * (t * c)) / t ^ 3))
        (M * ((Real.exp (2 * (t * c)) * (2 * c) * t ^ 3 -
          Real.exp (2 * (t * c)) * (3 * t ^ 2)) / (t ^ 3) ^ 2)) t := fun t ht ↦ by
      have h0 : t ≠ 0 := by linarith
      have h3 : HasDerivAt (fun t : ℝ ↦ 2 * (t * c)) (2 * c) t := by
        simpa using ((hasDerivAt_id t).mul_const c).const_mul 2
      have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      exact (h3.exp.div h4 (by positivity)).const_mul M
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := R) (b := ‖w‖)
      (fun t ht ↦ (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t ht.1).hasDerivWithinAt) ?_
      (fun t ht ↦ (hB t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hB t ht.1).hasDerivWithinAt) ?_ (right_mem_Icc.2 h1)
    · rw [hwu] at h; rwa [← htr, hwu] at h
    · have hRpos : 0 < R := by linarith
      have h3 := hM₀ _ (htn R hRpos) (hsec R le_rfl).2
      refine h3.trans ?_
      have h4 : 1 ≤ Real.exp (2 * (R * c)) := Real.one_le_exp (by positivity)
      have h5 : M₀ * R ^ 3 ≤ M := le_max_right _ _
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    · intro t ht
      have ht6 : 6 ≤ t := by linarith [ht.1]
      have htp : 0 < t := by linarith
      have h3 := hf2 _ (hsec t ht.1).1 (hsec t ht.1).2
      rw [htn t htp, htr] at h3
      rw [norm_mul, hun, mul_one]
      refine h3.trans ?_
      have hE := Real.exp_pos (2 * (t * c))
      generalize Real.exp (2 * (t * c)) = E at hE ⊢
      have e2 : M * ((E * (2 * c) * t ^ 3 - E * (3 * t ^ 2)) / (t ^ 3) ^ 2) =
          (M * (2 * c - 3 / t)) * E / t ^ 3 := by field_simp
      rw [e2]
      have h6 : 3 / t ≤ 1 / 2 := by rw [div_le_iff₀ htp]; linarith
      have h7 : D ≤ M * (2 * c - 3 / t) := by nlinarith
      gcongr
  refine ⟨2 * ‖a‖ * ‖b‖ + 2 * ‖a‖ ^ 3 + 2 * ‖a‖ ^ 2 * ‖b‖ +
      (1 + 2 * ‖a‖ + 2 * ‖a‖ ^ 2) * C + π * M * (3 / 2), R, by positivity, by linarith,
    fun w h1 h2 ↦ ?_⟩
  have hpos : 0 < ‖w‖ := by linarith
  have hw1 : 1 ≤ ‖w‖ := by linarith
  have h0 := norm_pos_iff.1 hpos
  obtain ⟨e, h3, h4, h5, h6⟩ := hx w h1 h2
  have h7 := key w h1 h2
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hee : exp (2 * w) * exp (-(2 * w)) = 1 := exp_mul_exp_neg _
  set η : ℂ := π * exp (-(2 * w)) * f w
  have hη : ‖η‖ ≤ π * M / ‖w‖ ^ 3 := by
    have h8 : ‖exp (-(2 * w))‖ * Real.exp (2 * w.re) = 1 := by
      rw [norm_exp, ← Real.exp_add]; simp
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc _ ≤ π * ‖exp (-(2 * w))‖ * (M * (Real.exp (2 * w.re) / ‖w‖ ^ 3)) := by gcongr
      _ = π * M / ‖w‖ ^ 3 * (‖exp (-(2 * w))‖ * Real.exp (2 * w.re)) := by ring
      _ = _ := by rw [h8, mul_one]
  have e1 : π * exp (-(2 * w)) * (besselI ν w / besselK ν w) =
      1 - 2 * a / w + 2 * a ^ 2 / w ^ 2 + η := by
    simp only [η, f, cmp3]
    field_simp
    linear_combination (w ^ 2 - 2 * a * w + 2 * a ^ 2) * hee
  have hk : ‖besselKHat ν w‖ ≤ 3 / 2 := by
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; linarith
  have e2 : besselIHat ν w - (1 - a / w + b / w ^ 2) =
      (-2 * a * b / w ^ 3 + 2 * a ^ 3 / w ^ 3) + 2 * a ^ 2 * b / w ^ 4 +
      (1 - 2 * a / w + 2 * a ^ 2 / w ^ 2) * e + η * besselKHat ν w := by
    rw [besselIHat_eq h0 (hK w h1 h2), e1, add_mul]
    nth_rewrite 1 [h3]
    field_simp; ring
  have h9 : ‖1 - 2 * a / w + 2 * a ^ 2 / w ^ 2‖ ≤ 1 + 2 * ‖a‖ + 2 * ‖a‖ ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
    · rw [norm_one, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
      gcongr; exact div_le_self (by positivity) hw1
    · rw [norm_div, norm_mul, norm_pow, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]
      exact div_le_self (by positivity) (one_le_pow₀ hw1)
  have h10 : ‖2 * a ^ 2 * b / w ^ 4‖ ≤ 2 * ‖a‖ ^ 2 * ‖b‖ / ‖w‖ ^ 3 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [pow_succ]; nlinarith [pow_nonneg (norm_nonneg w) 3])
  rw [e2]
  have hpiM : 0 ≤ π * M / ‖w‖ ^ 3 := by positivity
  calc _ ≤ (2 * ‖a‖ * ‖b‖ / ‖w‖ ^ 3 + 2 * ‖a‖ ^ 3 / ‖w‖ ^ 3) +
        2 * ‖a‖ ^ 2 * ‖b‖ / ‖w‖ ^ 3 +
        (1 + 2 * ‖a‖ + 2 * ‖a‖ ^ 2) * (C / ‖w‖ ^ 3) +
        π * M / ‖w‖ ^ 3 * (3 / 2) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ?_ h10)) ?_)) ?_)
        · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_div, norm_mul, norm_mul, norm_neg, norm_pow]; norm_num
          · rw [norm_div, norm_mul, norm_pow, norm_pow]; norm_num
        · rw [norm_mul]; gcongr
        · rw [norm_mul]; gcongr
    _ = _ := by ring

private theorem exp_small3 {w : ℂ} (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2 * w.re) :
    ‖exp (-(2 * w))‖ ≤ 6 / ‖w‖ ^ 3 := by
  have hpos : 0 < ‖w‖ := by linarith
  have h3 := Real.pow_div_factorial_le_exp ‖w‖ hpos.le 3
  norm_num [Nat.factorial] at h3
  have h4 : ‖exp (-(2 * w))‖ ≤ (Real.exp ‖w‖)⁻¹ := by
    rw [norm_exp, ← Real.exp_neg]; apply Real.exp_le_exp.2; simp; linarith
  refine h4.trans ?_
  rw [show 6 / ‖w‖ ^ 3 = (‖w‖ ^ 3 / 6)⁻¹ by rw [inv_div]]
  exact inv_anti₀ (by positivity) h3

/-- Three-term asymptotics of `I_α` and `w I_α'` for `α > -1` in `‖w‖ ≤ 2 re w`. -/
private theorem exists_besselI_asymptotics3' {α : ℝ} (hα : -1 < α) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re →
      ‖(2 * w) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℝ) * exp (-w) * besselI α w -
        (1 - besselCoeff α / w + besselCoeffTwo α / w ^ 2)‖ ≤ C / ‖w‖ ^ 3 ∧
      ‖(2 * w) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℝ) * exp (-w) * besselITheta α w / w -
        (1 - (besselCoeff α + 1 / 2) / w + besselDerivCoeffTwo α / w ^ 2)‖ ≤
        C / ‖w‖ ^ 3 := by
  obtain ⟨c, hc, -⟩ := exists_besselI_eq hα
  obtain ⟨C, R, hC0, hR, hC⟩ := exists_besselI_asymptotics3 (abs_nonneg α)
  obtain ⟨C₁, R₁, hC₁0, hR₁, hC₁⟩ :=
    exists_besselI_asymptotics3 (ν := |α| + 1) (by positivity)
  obtain ⟨D, hD0, hD⟩ := exists_besselK_asymptotics3' α
  rw [besselCoeff_abs, besselCoeffTwo_abs] at hC
  set a := besselCoeff α
  set a₂ := besselCoeffTwo α
  set b₂ := besselDerivCoeffTwo α
  set B := max ‖a₂‖ ‖b₂‖
  set E := π * ‖c‖ * (6 * (1 + (‖a‖ + 1 / 2) + B + D)) with hE
  have hE0 : 0 ≤ E := by have := Real.pi_pos; positivity
  set C₂ := C₁ + ‖((|α| : ℝ) : ℂ)‖ * (‖a₂‖ + C)
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C + C₂ + E, max R R₁, by positivity, hR.trans (le_max_left _ _),
    fun w h1 h2 ↦ ?_⟩
  have hw1 : 1 ≤ ‖w‖ := hR.trans ((le_max_left _ _).trans h1)
  have hpos : 0 < ‖w‖ := by linarith
  have h0 := norm_pos_iff.1 hpos
  have hw : w ∈ besselSector := mem_besselSector_of_re_pos (by linarith)
  have b1 := hC w ((le_max_left _ _).trans h1) h2
  have b2 := hC₁ w ((le_max_right _ _).trans h1) h2
  obtain ⟨b3, b4⟩ := hD w hw hw1
  have hsp := sqrt_pi_ne_zero
  have hexp : exp (-w) = exp (-(2 * w)) * exp w := by rw [← exp_add]; ring_nf
  have small : ∀ (X p q : ℂ), ‖p‖ ≤ ‖a‖ + 1 / 2 → ‖q‖ ≤ B →
      ‖X - (1 + p / w + q / w ^ 2)‖ ≤ D / ‖w‖ ^ 3 → ∀ s : ℂ,
      ‖s‖ = 1 → ‖s * (π * c * exp (-(2 * w)) * X)‖ ≤ E / ‖w‖ ^ 3 := by
    intro X p q hp hq hX s hs
    have h3 : ‖X‖ ≤ 1 + (‖a‖ + 1 / 2) + B + D := by
      have h4 : D / ‖w‖ ^ 3 ≤ D := div_le_self hD0 (one_le_pow₀ hw1)
      have h5 : ‖1 + p / w + q / w ^ 2‖ ≤ 1 + (‖a‖ + 1 / 2) + B := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
        · rw [norm_one, norm_div]
          gcongr; exact (div_le_self (norm_nonneg _) hw1).trans hp
        · rw [norm_div, norm_pow]
          exact (div_le_self (norm_nonneg _) (one_le_pow₀ hw1)).trans hq
      calc ‖X‖ = ‖(1 + p / w + q / w ^ 2) + (X - (1 + p / w + q / w ^ 2))‖ := by
            congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add h5 (hX.trans h4))
    rw [norm_mul, hs, one_mul, norm_mul, norm_mul, norm_mul, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have := exp_small3 hw1 h2
    calc _ ≤ π * ‖c‖ * (6 / ‖w‖ ^ 3) * (1 + (‖a‖ + 1 / 2) + B + D) := by gcongr
      _ = _ := by rw [hE]; ring
  constructor
  · have e : (2 * w) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℝ) * exp (-w) * besselI α w -
        (1 - a / w + a₂ / w ^ 2) =
        (besselIHat |α| w - (1 - a / w + a₂ / w ^ 2)) + 1 * (π * c * exp (-(2 * w)) *
          ((2 * w) ^ (1 / 2 : ℂ) * exp w * besselK α w / (Real.sqrt π : ℝ))) := by
      rw [hc w hw, besselIHat, hexp, ← sqrt_pi_mul_self]
      field_simp; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add b1
      (small _ a a₂ (by linarith) (le_max_left _ _) b3 1 norm_one)).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have h2' : besselCoeffTwo (|α| + 1) - ((|α| : ℝ) : ℂ) * a = b₂ := by
      have := besselCoeffTwo_add_one |α|
      rw [besselCoeff_abs] at this
      rw [this]
      simp only [b₂, besselDerivCoeffTwo, ← ofReal_pow, sq_abs]
    have h := combine3 (s := -1) (ν := (|α| : ℝ)) (a₁ := a) (a₂ := a₂)
      (a₁' := besselCoeff (|α| + 1)) (a₂' := besselCoeffTwo (|α| + 1)) (b₂ := b₂)
      (x := besselIHat |α| w) hw1
      (by rw [besselCoeff_add_one, besselCoeff_abs]) h2' (by norm_num)
      (by convert b1 using 3; ring) (by convert b2 using 3; ring)
    have e : (2 * w) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℝ) * exp (-w) * besselITheta α w / w -
        (1 - (a + 1 / 2) / w + b₂ / w ^ 2) =
        (besselIHat (|α| + 1) w - -1 * (|α| : ℝ) / w * besselIHat |α| w -
          (1 + -1 * (a + 1 / 2) / w + b₂ / w ^ 2)) + -1 * (π * c * exp (-(2 * w)) *
          (-((2 * w) ^ (1 / 2 : ℂ) * exp w * besselKTheta α w / (Real.sqrt π : ℝ)) / w)) := by
      rw [besselITheta_eq_add hc hw, besselITheta_eq _ (mem_slitPlane_of_mem_besselSector hw),
        besselIHat, besselIHat, hexp, ← sqrt_pi_mul_self]
      push_cast; field_simp; ring
    rw [e]
    have hb : ‖a + 1 / 2‖ ≤ ‖a‖ + 1 / 2 := (norm_add_le _ _).trans (by norm_num)
    refine (norm_add_le _ _).trans ((add_le_add h
      (small _ (a + 1 / 2) b₂ hb (le_max_right _ _) b4 (-1) (by simp))).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Three-term rescaled entries of `M`. -/
private def BesselColumns3 (δ : ℝ) (a₁ a₂ b₁ b₂ w s : ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ e₁ e₂ e₃ e₄ : ℂ,
    (‖e₁‖ ≤ δ ∧ ‖e₂‖ ≤ δ ∧ ‖e₃‖ ≤ δ ∧ ‖e₄‖ ≤ δ) ∧
    s * (Real.sqrt π : ℂ) * exp (-w) * M 0 0 = 1 - a₁ / w + a₂ / w ^ 2 + e₁ ∧
    s * exp (-w) * M 1 0 = (Real.sqrt π : ℂ) * w * I * (1 - b₁ / w + b₂ / w ^ 2 + e₂) ∧
    s * (Real.sqrt π : ℂ) * exp w * M 0 1 = I * (1 + a₁ / w + a₂ / w ^ 2 + e₃) ∧
    s * exp w * M 1 1 = (Real.sqrt π : ℂ) * w * (1 + b₁ / w + b₂ / w ^ 2 + e₄)

private theorem sqrt_upper' {ζ : ℂ} (h : 0 < ζ.im) :
    ζ ^ (1 / 2 : ℂ) = I * (-ζ) ^ (1 / 2 : ℂ) := by
  rw [neg_cpow_of_im_pos h, show -((π : ℂ) * (1 / 2) * I) = -(π / 2 * I) by ring, exp_neg,
    exp_pi_div_two_mul_I, inv_I]
  linear_combination ζ ^ (1 / 2 : ℂ) * I_sq

private theorem sqrt_lower' {ζ : ℂ} (h : ζ.im < 0) :
    ζ ^ (1 / 2 : ℂ) = -(I * (-ζ) ^ (1 / 2 : ℂ)) := by
  have h1 := sqrt_upper' (ζ := -ζ) (by simpa using h)
  rw [neg_neg] at h1
  rw [h1]; linear_combination (ζ ^ (1 / 2 : ℂ)) * I_sq

private theorem exists_besselPsi_columns3 (hα : -1 < α) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧
    ∀ ζ ∈ (besselRHP α).contourᶜ, R ≤ ‖2 * ζ ^ (1 / 2 : ℂ)‖ →
      BesselColumns3 (C / ‖2 * ζ ^ (1 / 2 : ℂ)‖ ^ 3)
        (besselCoeff α) (besselCoeffTwo α) (besselCoeff α + 1 / 2) (besselDerivCoeffTwo α)
        (2 * ζ ^ (1 / 2 : ℂ)) ((2 * (2 * ζ ^ (1 / 2 : ℂ))) ^ (1 / 2 : ℂ))
        (besselPsi α ζ) := by
  obtain ⟨C, hC0, hC⟩ := exists_besselK_asymptotics3' α
  obtain ⟨D, R, hD0, hR, hD⟩ := exists_besselI_asymptotics3' hα
  refine ⟨C + D, R, by positivity, hR, fun ζ hζ hwR ↦ ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := notMem_bessel_contour.1 hζ
  have hre := re_w_pos h0 h2
  have hw0 : 2 * ζ ^ (1 / 2 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (sqrt_ne_zero' h0)
  have harg : arg (2 * ζ ^ (1 / 2 : ℂ)) = arg ζ / 2 := by
    have h := arg_ofReal_mul (r := 2) two_pos (ζ ^ (1 / 2 : ℂ))
    rw [ofReal_ofNat] at h
    rw [h, arg_sqrt h0]
  have hw1 := hR.trans hwR
  have hup : 2 * π / 3 < arg ζ → _ := fun h ↦ w_mem_upper h0 h.le
  have hlo : arg ζ < -(2 * π / 3) → _ := fun h ↦ neg_w_mem_upper h0 h.le
  have hpsi1 := fun h ↦ besselPsi_one (α := α) (ζ := ζ) h
  have hpsi2 := fun h ↦ besselPsi_two (α := α) (ζ := ζ) h
  have hpsi3 := fun h ↦ besselPsi_three (α := α) (ζ := ζ) h
  generalize 2 * ζ ^ (1 / 2 : ℂ) = w at *
  have hsp := sqrt_pi_ne_zero
  have hpp := sqrt_pi_mul_self
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hpos : 0 < ‖w‖ := by linarith
  have leC : C / ‖w‖ ^ 3 ≤ (C + D) / ‖w‖ ^ 3 := by gcongr; linarith
  have leD : D / ‖w‖ ^ 3 ≤ (C + D) / ‖w‖ ^ 3 := by gcongr; linarith
  obtain ⟨k1, k2⟩ := hC w (mem_besselSector_of_re_pos hre) hw1
  have c3 : (2 * w) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℂ) * exp w * (I / π * besselK α w) =
      I * (1 + besselCoeff α / w + besselCoeffTwo α / w ^ 2 +
        ((2 * w) ^ (1 / 2 : ℂ) * exp w * besselK α w / (Real.sqrt π : ℝ) -
        (1 + besselCoeff α / w + besselCoeffTwo α / w ^ 2))) := by
    rw [add_sub_cancel, ← hpp]; field_simp
  have c4 : (2 * w) ^ (1 / 2 : ℂ) * exp w * -besselKTheta α w = (Real.sqrt π : ℂ) * w *
      (1 + (besselCoeff α + 1 / 2) / w + besselDerivCoeffTwo α / w ^ 2 +
        (-((2 * w) ^ (1 / 2 : ℂ) * exp w * besselKTheta α w / (Real.sqrt π : ℝ)) / w -
          (1 + (besselCoeff α + 1 / 2) / w + besselDerivCoeffTwo α / w ^ 2))) := by
    rw [add_sub_cancel]; field_simp
  have col : ∀ t : ℂ, (2 * -w) ^ (1 / 2 : ℂ) = t → -w ∈ besselSector →
      ∃ e₁ e₂ : ℂ,
      (‖e₁‖ ≤ (C + D) / ‖w‖ ^ 3 ∧ ‖e₂‖ ≤ (C + D) / ‖w‖ ^ 3) ∧
      t * exp (-w) * besselK α (-w) =
        (Real.sqrt π : ℂ) * (1 - besselCoeff α / w + besselCoeffTwo α / w ^ 2 + e₁) ∧
      t * exp (-w) * besselKTheta α (-w) =
        (Real.sqrt π : ℂ) * w *
          (1 - (besselCoeff α + 1 / 2) / w + besselDerivCoeffTwo α / w ^ 2 + e₂) := by
    intro t ht hm
    obtain ⟨j1, j2⟩ := hC (-w) hm (by rwa [norm_neg])
    rw [norm_neg, ht] at j1 j2
    refine ⟨_, _, ⟨j1.trans leC, j2.trans leC⟩, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring
  rcases lt_or_gt_of_ne h3 with h | h
  · have hu := hlo h
    have hm := mem_besselUpper hu
    have ht : (2 * -w) ^ (1 / 2 : ℂ) = I * (2 * w) ^ (1 / 2 : ℂ) := by
      have h4 := sqrt_upper' (ζ := 2 * -w) (by have := hm.1; simp at this ⊢; linarith)
      rw [h4]; congr 3; ring
    obtain ⟨e₁, e₂, ⟨n1, n2⟩, q1, q2⟩ := col _ ht hm.2.1
    refine ⟨e₁, e₂, _, _, ⟨n1, n2, k1.trans leC, k2.trans leC⟩, ?_, ?_, ?_, ?_⟩
    · rw [hpsi3 h]
      change _ * (I / π * besselK α (-w)) = _
      have : (Real.sqrt π : ℂ) / π * (Real.sqrt π : ℂ) = 1 := by
        rw [div_mul_eq_mul_div, hpp, div_self hpi]
      linear_combination ((Real.sqrt π : ℂ) / π) * q1 +
        (1 - besselCoeff α / w + besselCoeffTwo α / w ^ 2 + e₁) * this
    · rw [hpsi3 h]
      change _ * -besselKTheta α (-w) = _
      linear_combination I * q2 -
        (2 * w) ^ (1 / 2 : ℂ) * exp (-w) * besselKTheta α (-w) * I_sq
    · rw [hpsi3 h]; exact c3
    · rw [hpsi3 h]; exact c4
  · rcases lt_or_gt_of_ne h1 with h' | h'
    · have hsec : ‖w‖ ≤ 2 * w.re := by
        refine norm_le_two_mul_re ?_
        rw [harg]; exact abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨j1, j2⟩ := hD w hwR hsec
      refine ⟨_, _, _, _, ⟨j1.trans leD, j2.trans leD, k1.trans leC, k2.trans leC⟩,
        ?_, ?_, ?_, ?_⟩
      · rw [hpsi1 ⟨h, h'⟩]
        change _ * besselI α w = _
        ring
      · rw [hpsi1 ⟨h, h'⟩, add_sub_cancel]
        change _ * (π * I * besselITheta α w) = _
        rw [← hpp]; field_simp
      · rw [hpsi1 ⟨h, h'⟩]; exact c3
      · rw [hpsi1 ⟨h, h'⟩]; exact c4
    · have hu := hup h'
      have hm := mem_besselUpper hu
      have ht : (2 * -w) ^ (1 / 2 : ℂ) = -(I * (2 * w) ^ (1 / 2 : ℂ)) := by
        have h4 := sqrt_lower' (ζ := 2 * -w) (by have := hm.1; simp at this ⊢; linarith)
        rw [h4]; congr 4; ring
      obtain ⟨e₁, e₂, ⟨n1, n2⟩, q1, q2⟩ := col _ ht hm.2.2
      refine ⟨e₁, e₂, _, _, ⟨n1, n2, k1.trans leC, k2.trans leC⟩, ?_, ?_, ?_, ?_⟩
      · rw [hpsi2 h']
        change _ * -(I / π * besselK α (-w)) = _
        have : (Real.sqrt π : ℂ) / π * (Real.sqrt π : ℂ) = 1 := by
          rw [div_mul_eq_mul_div, hpp, div_self hpi]
        linear_combination ((Real.sqrt π : ℂ) / π) * q1 +
          (1 - besselCoeff α / w + besselCoeffTwo α / w ^ 2 + e₁) * this
      · rw [hpsi2 h']
        change _ * besselKTheta α (-w) = _
        linear_combination I * q2 +
          (2 * w) ^ (1 / 2 : ℂ) * exp (-w) * besselKTheta α (-w) * I_sq
      · rw [hpsi2 h']; exact c3
      · rw [hpsi2 h']; exact c4

private theorem left_factor_entries' {ζ : ℂ} (h : ζ ≠ 0) :
    (Real.sqrt 2 : ℂ)⁻¹ * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
      (2 * (2 * ζ ^ (1 / 2 : ℂ))) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℂ) / 2 ∧
    (Real.sqrt 2 : ℂ)⁻¹ * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) =
      (2 * (2 * ζ ^ (1 / 2 : ℂ))) ^ (1 / 2 : ℂ) /
        (2 * (Real.sqrt π : ℂ) * (2 * ζ ^ (1 / 2 : ℂ))) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hw0 : 2 * ζ ^ (1 / 2 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (sqrt_ne_zero' h)
  have hP : (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) *
      (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
    rw [← cpow_add _ _ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) (sqrt_ne_zero' h))]; norm_num
  have hs := sqrt_two_mul_mul_self hw0
  have hreal : ∀ x : ℝ, 0 ≤ x → (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
    intro x hx; rw [Real.sqrt_eq_rpow, ofReal_cpow hx]; norm_num
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h20 : (Real.sqrt 2 : ℂ) ≠ 0 := by rintro h; simp [h] at h2
  have e1 : (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt π : ℂ) * (2 * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [show 2 * π * ζ ^ (1 / 2 : ℂ) = π * (2 * ζ ^ (1 / 2 : ℂ)) by ring,
      ofReal_mul_cpow' Real.pi_pos.le, hreal _ Real.pi_pos.le]
  have e2 : (2 * (2 * ζ ^ (1 / 2 : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt 2 : ℂ) * (2 * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) := by
    have := ofReal_mul_cpow' (r := 2) (by norm_num) (2 * ζ ^ (1 / 2 : ℂ)) (1 / 2)
    rw [hreal _ (by norm_num)] at this
    rw [← this]; norm_num
  have hsp := sqrt_pi_ne_zero
  rw [e1] at hP ⊢
  rw [e2] at hs ⊢
  generalize (2 * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = q at *
  generalize (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) = Pm at *
  generalize 2 * ζ ^ (1 / 2 : ℂ) = w at *
  have hq : q * q = w := by linear_combination hs / 2 - q * q * h2 / 2
  have hq0 : q ≠ 0 := by rintro rfl; apply hw0; rw [← hq]; ring
  constructor
  · field_simp; linear_combination -h2
  · have e3 : Pm = 1 / ((Real.sqrt π : ℂ) * q) := by
      rw [eq_div_iff (mul_ne_zero hsp hq0)]; exact hP
    rw [e3, ← hq]
    field_simp; linear_combination -h2

/-- **Three-term asymptotic expansion (2.3.3)–(2.3.4).** For real `α > -1`, uniformly off the
contour as `ζ → ∞`,
`(besselLeft ζ)⁻¹ * besselPsi α ζ * (besselRight ζ)⁻¹ =`
`1 + ζ^(-1/2) Ψ₁(α) + ζ⁻¹ Ψ₂(α) + O(‖ζ‖^(-3/2))`. -/
theorem bessel_expansion_two (hα : -1 < α) :
    (fun ζ ↦ (besselLeft ζ)⁻¹ * besselPsi α ζ * (besselRight ζ)⁻¹ -
      (1 + ζ ^ (-1 / 2 : ℂ) • besselPsiOne α + ζ⁻¹ • besselPsiTwo α))
        =O[(besselRHP α).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, R, hC0, hR, hC⟩ := exists_besselPsi_columns3 hα
  have hlarge : ∀ᶠ ζ in (besselRHP α).atInfinity, R ≤ ‖2 * ζ ^ (1 / 2 : ℂ)‖ := by
    have h1 : Tendsto (fun ζ : ℂ ↦ 2 * ‖ζ‖ ^ (1 / 2 : ℝ))
        (besselRHP α).atInfinity atTop :=
      (((tendsto_rpow_atTop (by norm_num)).comp tendsto_norm_cobounded_atTop).const_mul_atTop
        two_pos).mono_left inf_le_left
    filter_upwards [h1.eventually_ge_atTop R] with ζ h
    rwa [norm_two_sqrt]
  refine isBigO_matrix fun i j ↦ IsBigO.of_bound C ?_
  filter_upwards [hlarge, (mem_inf_of_right (mem_principal_self _) :
    (besselRHP α).contourᶜ ∈ (besselRHP α).atInfinity)] with ζ hζR hζ
  have h0 := (notMem_bessel_contour.1 hζ).1
  have hpos := norm_pos_iff.2 h0
  obtain ⟨e₁, e₂, e₃, e₄, ⟨n1, n2, n3, n4⟩, q1, q2, q3, q4⟩ := hC ζ hζ hζR
  have hδ : C / ‖2 * ζ ^ (1 / 2 : ℂ)‖ ^ 3 ≤
      C * ‖(‖ζ‖ ^ (-(3 / 2) : ℝ) : ℝ)‖ := by
    rw [norm_two_sqrt, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast (‖ζ‖ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hpos.le,
      Real.rpow_neg hpos.le, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have e32 : (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 := by norm_num
    rw [e32]
    exact inv_anti₀ (by positivity) (by nlinarith [Real.rpow_pos_of_pos hpos (3 / 2 : ℝ)])
  generalize C * ‖(‖ζ‖ ^ (-(3 / 2) : ℝ) : ℝ)‖ = δ at hδ ⊢
  replace n1 := n1.trans hδ
  replace n2 := n2.trans hδ
  replace n3 := n3.trans hδ
  replace n4 := n4.trans hδ
  have half : ∀ a b c : ℂ, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ‖c‖ ≤ 1 / 2 →
      ‖c * (a + b)‖ ≤ δ := by
    intro a b c ha hb hc
    rw [norm_mul]
    have := norm_add_le a b
    nlinarith [norm_nonneg (a + b), norm_nonneg c]
  obtain ⟨f1, f2⟩ := left_factor_entries' h0
  have hw0 : 2 * ζ ^ (1 / 2 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (sqrt_ne_zero' h0)
  have hsp := sqrt_pi_ne_zero
  have hz1 : ζ ^ (-1 / 2 : ℂ) = 2 / (2 * ζ ^ (1 / 2 : ℂ)) := by
    rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, cpow_neg]; field_simp
  have hz2 : ζ⁻¹ = 4 / (2 * ζ ^ (1 / 2 : ℂ)) ^ 2 := by
    rw [two_sqrt_sq]; field_simp
  rw [besselLeft_inv h0, besselRight_inv, f1, f2, hz1, hz2, besselPsiOne, besselPsiTwo]
  simp only [besselCoeff, besselCoeffTwo, besselDerivCoeffTwo] at q1 q2 q3 q4
  generalize (2 * (2 * ζ ^ (1 / 2 : ℂ))) ^ (1 / 2 : ℂ) = s at *
  generalize 2 * ζ ^ (1 / 2 : ℂ) = w at *
  generalize besselPsi α ζ = M at *
  generalize exp (-w) = E' at *
  generalize exp w = E at *
  generalize (Real.sqrt π : ℂ) = p at *
  generalize (α : ℂ) = A at *
  have g2 : s / (2 * p * w) * M 1 0 * E' =
      I / 2 * (1 - ((4 * A ^ 2 - 1) / 8 + 1 / 2) / w +
        (4 * A ^ 2 - 1) * (4 * A ^ 2 + 15) / 128 / w ^ 2 + e₂) := by
    rw [show s / (2 * p * w) * M 1 0 * E' = s * E' * M 1 0 / (2 * p * w) by ring, q2]
    field_simp
  have g4 : s / (2 * p * w) * M 1 1 * E =
      1 / 2 * (1 + ((4 * A ^ 2 - 1) / 8 + 1 / 2) / w +
        (4 * A ^ 2 - 1) * (4 * A ^ 2 + 15) / 128 / w ^ 2 + e₄) := by
    rw [show s / (2 * p * w) * M 1 1 * E = s * E * M 1 1 / (2 * p * w) by ring, q4]
    field_simp
  have n4' : ‖-e₄‖ ≤ δ := by rwa [norm_neg]
  have n1' : ‖-e₁‖ ≤ δ := by rwa [norm_neg]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne, mul_zero, add_zero, zero_add]
  · refine (le_of_eq (congrArg norm ?_)).trans (half e₁ e₂ (1 / 2) n1 n2 (by simp))
    linear_combination (1 / 2 : ℂ) * q1 - I * g2 -
      (1 - ((4 * A ^ 2 - 1) / 8 + 1 / 2) / w +
        (4 * A ^ 2 - 1) * (4 * A ^ 2 + 15) / 128 / w ^ 2 + e₂) / 2 * I_sq
  · refine (le_of_eq (congrArg norm ?_)).trans (half e₃ (-e₄) (I / 2) n3 n4' (by simp))
    linear_combination (1 / 2 : ℂ) * q3 - I * g4
  · refine (le_of_eq (congrArg norm ?_)).trans (half e₂ (-e₁) (I / 2) n2 n1' (by simp))
    linear_combination g2 - I / 2 * q1
  · refine (le_of_eq (congrArg norm ?_)).trans (half e₃ e₄ (1 / 2) n3 n4 (by simp))
    linear_combination g4 - I / 2 * q3 -
      (1 + (4 * A ^ 2 - 1) / 8 / w +
        (4 * A ^ 2 - 1) * (4 * A ^ 2 - 9) / 128 / w ^ 2 + e₃) / 2 * I_sq

end RiemannHilbert
