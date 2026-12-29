module

public import LocalParametrices.Model.PainleveILax
public import LocalParametrices.Model.PainleveITwoLax

/-!
# The KdV equation and the canonical Lax pair

For the second member of the Painlevé I hierarchy, with a family of solutions which is holomorphic
in `s` and in `t`:

* `pi2_lax_t`: `∂_t Ψ = C Ψ` with `C = -ζ/3 B + 1/3 ∂_s Ψ₁`.
* `hasDerivAt_pi2H_t`: `∂_t H = -(y²/2 + y''/12)`.
* `pi2_kdv`: **the KdV equation** `∂_t y + y y' + y'''/12 = 0`.
* `pi2_lax_canonical`, `pi2_lax_canonical_t`: the three equations of `[[1, 0], [i H, 1]] Ψ`, with
  matrices which only depend on `y`, its derivatives, `s` and `t`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-! ### The polynomial `P` and the canonical matrices -/

/-- `P = (ζ² + y ζ + 3/2 y² + y''/4 - 15 t) / 30`. -/
noncomputable def pi2P (t : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ζ : ℂ) : ℂ :=
  (ζ ^ 2 + pi2Y C s * ζ + (3 / 2 * pi2Y C s ^ 2 + deriv (deriv (pi2Y C)) s / 4 - 15 * t)) / 30

/-- The canonical matrix of the equation in `ζ`, in terms of `P`, `P₁ = ∂_s P`, `P₂ = ∂_s² P`. -/
noncomputable def pi2ACan (P P₁ P₂ y ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-P₁ / 2, I * P; -I * ((ζ - 2 * y) * P - P₂ / 2), P₁ / 2]

/-- The canonical matrix of the equation in `s`. -/
noncomputable def pi2BCan (y ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, I; -I * (ζ - 2 * y), 0]

/-- The canonical matrix of the equation in `t`, in terms of `y`, `y₁ = y'` and `y₂ = y''`. -/
noncomputable def pi2CCan (y y₁ y₂ ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![y₁ / 6, -(I / 3) * (ζ + y); I / 3 * (ζ ^ 2 - y * ζ - 2 * y ^ 2 - y₂ / 2), -y₁ / 6]

section

variable {t s : ℂ} {U : Set ℂ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
variable (h : IsPI2Family t U Ψ C) (hU : IsOpen U)
include h hU

theorem pi2P_eq (hs : s ∈ U) (ζ : ℂ) :
    pi2P t C s ζ = (ζ ^ 2 + pi2Y C s * ζ + pi2K t C s) / 30 := by
  rw [pi2P, pi2K_eq h hU hs]

theorem deriv_pi2P (hs : s ∈ U) (ζ : ℂ) : deriv (fun s ↦ pi2P t C s ζ) s =
    (deriv (pi2Y C) s * ζ + deriv (pi2K t C) s) / 30 := by
  have hn := hU.mem_nhds hs
  have dy := ((differentiableOn_pi2Y h hU).differentiableAt hn).hasDerivAt
  have dK := ((differentiableOn_pi2K h hU).differentiableAt hn).hasDerivAt
  refine ((((dy.mul_const ζ).const_add (ζ ^ 2)).add dK).div_const 30).congr_of_eventuallyEq
    ?_ |>.deriv
  filter_upwards [hn] with r hr using pi2P_eq h hU hr ζ

theorem iteratedDeriv_two_pi2P (hs : s ∈ U) (ζ : ℂ) : iteratedDeriv 2 (fun s ↦ pi2P t C s ζ) s =
    (deriv (deriv (pi2Y C)) s * ζ + deriv (deriv (pi2K t C)) s) / 30 := by
  have hn := hU.mem_nhds hs
  have dy := (((differentiableOn_pi2Y h hU).deriv hU).differentiableAt hn).hasDerivAt
  have dK := (((differentiableOn_pi2K h hU).deriv hU).differentiableAt hn).hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine ((dy.mul_const ζ).add dK).div_const 30 |>.congr_of_eventuallyEq ?_ |>.deriv
  filter_upwards [hn] with r hr using deriv_pi2P h hU hr ζ

/-- For real `s` and `t`, the functions `a₁`, `H` and `y` are real. -/
theorem pi2_real (ht : conj t = t) (hs : s ∈ U) (hs' : conj s = s) :
    conj (sqrtA C s) = sqrtA C s ∧ conj (sqrtH C s) = sqrtH C s ∧
      conj (pi2Y C s) = pi2Y C s := by
  obtain ⟨h1, h2, -⟩ := sqrt_real (pi2_isSqrtData t) pi2_isSqrtReflection (conj_pi2Poly ht hs')
    h hU hs (by norm_num)
  refine ⟨h1, h2, ?_⟩
  rw [pi2Y_eq, map_sub, map_mul, map_pow, h1, h2, map_ofNat]

/-- **The canonical Lax pair** of `[[1, 0], [i H, 1]] Ψ`. -/
theorem pi2_lax_canonical (hs : s ∈ U) {ζ : ℂ} (hζ : ζ ∈ (pi2RHP t s).contourᶜ) :
    HasDerivAt (fun ζ ↦ piG C s * Ψ s ζ)
      (pi2ACan (pi2P t C s ζ) (deriv (fun s ↦ pi2P t C s ζ) s)
        (iteratedDeriv 2 (fun s ↦ pi2P t C s ζ) s) (pi2Y C s) ζ * (piG C s * Ψ s ζ)) ζ ∧
    HasDerivAt (fun s ↦ piG C s * Ψ s ζ) (pi2BCan (pi2Y C s) ζ * (piG C s * Ψ s ζ)) s := by
  constructor
  · refine ((pi2_lax_zeta h hU hs ζ hζ).const_mul (piG C s)).congr_deriv ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    rw [Matrix.eta_fin_two (pi2A t C s ζ), pi2A_one_one h hU hs, pi2A_zero_zero h hU hs,
      pi2A_zero_one h hU hs, pi2A_one_zero h hU hs, deriv_pi2P h hU hs,
      iteratedDeriv_two_pi2P h hU hs, pi2P_eq h hU hs, piG, pi2ACan, ← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set P := (ζ ^ 2 + pi2Y C s * ζ + pi2K t C s) / 30
    refine ⟨⟨?_, by ring⟩, ?_, ?_⟩
    · linear_combination (-sqrtH C s * P) * I_sq
    · ring
    · linear_combination (sqrtH C s * P) * I_sq
  · have dG : HasDerivAt (piG C) !![0, 0; I * pi2Y C s, 0] s := by
      refine hasDerivAt_matrix fun i j ↦ ?_
      match i, j with
      | 0, 0 => exact hasDerivAt_const s _
      | 0, 1 => exact hasDerivAt_const s _
      | 1, 0 => exact (hasDerivAt_pi2H h hU hs).const_mul I
      | 1, 1 => exact hasDerivAt_const s _
    refine (dG.mul (IsSqrtFamily.lax_s (N := 2) h (pi2_isSqrtData t) hU hs ζ hζ)).congr_deriv ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul]
    congr 1
    have h6 := pi2Y_eq C s
    rw [sqrtB, piG, pi2BCan, ← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    refine ⟨⟨?_, by ring⟩, ?_, ?_⟩
    · linear_combination (-sqrtH C s) * I_sq
    · linear_combination (-I) * h6
    · linear_combination (sqrtH C s) * I_sq

/-- The derivative of `(Ψ₁)₂₁`. -/
theorem pi2_deriv_coeff_one_zero (hs : s ∈ U) : deriv (C 1) s 1 0 =
    -I * (pi2Y C s ^ 2 / 2 + deriv (deriv (pi2Y C)) s / 4 + sqrtH C s * deriv (pi2Y C) s +
      sqrtH C s ^ 2 * pi2Y C s) := by
  have h1 := pi2A_one_zero h hU hs 1
  have h2 := pi2A_one_zero h hU hs (-1)
  rw [pi2K_eq h hU hs] at h1 h2
  simp only [pi2A, sqrtB, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul] at h1 h2
  linear_combination (-15) * h1 + 15 * h2

end

/-! ### The equation in `t` -/

/-- A family of solutions which is holomorphic in `s ∈ U` for fixed `t`, and in `t ∈ V` for fixed
`s`, with the same coefficients at infinity. -/
structure IsPI2FamilyT (U V : Set ℂ) (Ψ : ℂ → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (C : ℂ → ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  family_s : ∀ t ∈ V, IsPI2Family t U (Ψ t) (C t)
  family_t : ∀ s ∈ U, IsSolutionFamily (fun t ↦ pi2RHP t s) (rayJumpData pi2Angle pi2Jump) V 4
    (fun t ↦ Ψ t s) fun k t ↦ C t k s

/-- The matrix of `∂_t Ψ = C Ψ`. -/
noncomputable def pi2C (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := (-(ζ / 3)) • sqrtB C s ζ + (1 / 3 : ℂ) • deriv (C 1) s

theorem pi2_isLaxProblem_t {V : Set ℂ} (hV : IsOpen V) (s : ℂ) :
    IsLaxProblem (fun t ↦ pi2RHP t s) (rayJumpData pi2Angle pi2Jump) pi2Jump V
      (fun t z ↦ sqrtQ (pi2Poly t s z) (pi2PolyZ t z) z) fun _ z ↦ sqrtQs (-(z / 3)) z :=
  isLaxProblem_sqrtGauge (p := fun t z ↦ pi2Poly t s z) (ps := fun _ z ↦ -(z / 3)) pi2Angle_sector
    (fun _ ↦ rfl) hV (fun _ ↦ rfl) (fun t _ ↦ (pi2_isSqrtData t).admissible s)
    (fun _ _ ↦ rfl) (pi2_isSqrtData 0).det_jump (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun t z ↦ (pi2_isSqrtData t).hasDerivAt s z)
    (fun t z ↦ ((((hasDerivAt_id t).div_const 3).mul_const z).const_sub
      (1 / 105 * z ^ 3) |>.add_const s).congr_deriv (by ring))
    (by unfold pi2Poly; fun_prop) (pi2_isSqrtData 0).last
    fun t _ k i j hij ↦ isBigO_exp_of_re_le inf_le_left ((pi2_isSqrtData t).decay s k i j hij)

theorem pi2Qt_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) :
    HasExpansion l N (coeffs [(-(1 / 3) : ℂ) • sqrtLead, (-(1 / 3) : ℂ) • !![0, I; 0, 0]])
      fun z ↦ (z ^ 2)⁻¹ • sqrtQs (-(z / 3)) z := by
  refine .of_list hl N 2 _ (.of_forall fun z hz ↦ ?_)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Finset.sum_range_succ, coeffs, sqrtQs, sqrtLead] <;> field_simp

theorem pi2C_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ)
    (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    HasExpansion l N (coeffs [(-(1 / 3) : ℂ) • sqrtLead, (-(1 / 3) : ℂ) • sqrtB₀ C s,
      (1 / 3 : ℂ) • deriv (C 1) s]) fun z ↦ (z ^ 2)⁻¹ • pi2C C s z := by
  refine .of_list hl N 2 _ (.of_forall fun z hz ↦ ?_)
  have e1 : z ^ 2 * (z ^ 1)⁻¹ = z := by field_simp
  have e2 : z ^ 2 * (z ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hz)
  simp only [pi2C, sqrtB_eq, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, coeffs_zero, coeffs_succ, zero_add, e1, e2]
  module

section

variable {U V : Set ℂ} {Ψ : ℂ → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℂ → ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {s t : ℂ}
variable (h : IsPI2FamilyT U V Ψ C) (hU : IsOpen U) (hV : IsOpen V) (hs : s ∈ U) (ht : t ∈ V)
include h hU hV hs ht

/-- **The equation in `t`**: `∂_t Ψ = C Ψ`. -/
theorem pi2_lax_t : ∀ ζ ∈ (pi2RHP t s).contourᶜ,
    HasDerivAt (fun t ↦ Ψ t s ζ) (pi2C (C t) s ζ * Ψ t s ζ) t := by
  have hR := pi2_isLaxProblem_t hV s
  have hf := h.family_t s hs
  have h0 : C t 0 s = 1 := hf.coeff_zero hR ht
  have h1 : deriv (fun t ↦ C t 0 s) t = 0 := hf.deriv_coeff_zero hR ht
  have hcomm := sqrt_commutator (C := C t) (s := s)
    ((h.family_s t ht).coeff_trace ((pi2_isSqrtData t).isLaxProblem hU) hs)
  refine hf.lax_s (d := 2) (P := pi2C (C t) s) hR (fun _ _ ↦ rfl) ht ?_
    (pi2C_expansion inf_le_left _ _ _) (pi2Qt_expansion inf_le_left _) (by norm_num) ?_
  · unfold pi2C; simp only [sqrtB_eq]; fun_prop
  · intro k hk
    have hs' : shiftCoeff^[2] (fun k ↦ deriv (fun t ↦ C t k s) t) k = 0 := by
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => exact h1
    rw [defectCoeff, hs', zero_add]
    match k with
    | 0 => simp only [mulCoeff_zero, coeffs_zero, h0, Matrix.one_mul, Matrix.mul_one, sub_self]
    | 1 =>
      simp only [mulCoeff_one, coeffs_zero, coeffs_succ, h0, ← hcomm, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      module
    | 2 =>
      rw [mulCoeff_two, mulCoeff_two,
        (IsSqrtFamily.hasDerivAt_coeff_one (N := 1) (h.family_s t ht) (pi2_isSqrtData t)
        hU hs).deriv]
      simp only [coeffs_zero, coeffs_succ, coeffs_nil, h0, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul]
      module

/-- `∂_t Ψ₁ = ((∂_s Ψ₁) Ψ₁ - ∂_s Ψ₂) / 3`. -/
theorem pi2_hasDerivAt_coeff_one_t :
    HasDerivAt (fun t ↦ C t 1 s) ((1 / 3 : ℂ) • pi2D (C t) s) t := by
  have hR := pi2_isLaxProblem_t hV s
  have hf := h.family_t s hs
  have h0 : C t 0 s = 1 := hf.coeff_zero hR ht
  refine (hf.differentiableAt_coeff hR ht (k := 1) (by norm_num)).hasDerivAt.congr_deriv ?_
  have h2 := hf.coeff_s (d := 2) (P := pi2C (C t) s) hR ht (pi2C_expansion inf_le_left _ _ _)
    (pi2Qt_expansion inf_le_left _) (pi2_lax_t h hU hV hs ht) 3 (by norm_num)
  have e : defectCoeff 2 (coeffs [(-(1 / 3) : ℂ) • sqrtLead, (-(1 / 3) : ℂ) • sqrtB₀ (C t) s,
      (1 / 3 : ℂ) • deriv (C t 1) s])
      (coeffs [(-(1 / 3) : ℂ) • sqrtLead, (-(1 / 3) : ℂ) • !![0, I; 0, 0]])
      (fun k ↦ C t k s) (fun k ↦ deriv (fun t ↦ C t k s) t) 3 = deriv (fun t ↦ C t 1 s) t +
        mulCoeff (fun k ↦ C t k s)
          (coeffs [(-(1 / 3) : ℂ) • sqrtLead, (-(1 / 3) : ℂ) • !![0, I; 0, 0]]) 3 -
        mulCoeff (coeffs [(-(1 / 3) : ℂ) • sqrtLead, (-(1 / 3) : ℂ) • sqrtB₀ (C t) s,
          (1 / 3 : ℂ) • deriv (C t 1) s]) (fun k ↦ C t k s) 3 := rfl
  rw [e, mulCoeff_three, mulCoeff_three, h0] at h2
  simp only [coeffs_zero, coeffs_succ, coeffs_nil, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_smul, Matrix.smul_mul, zero_add, add_zero] at h2
  rw [pi2D, (pi2_hasDerivAt_coeff_two (h.family_s t ht) hU hs).deriv, ← sub_eq_zero, ← h2]
  module

/-- `∂_t H = -(y²/2 + y''/12)`. -/
theorem hasDerivAt_pi2H_t : HasDerivAt (fun t ↦ sqrtH (C t) s)
    (-(pi2Y (C t) s ^ 2 / 2 + deriv (deriv (pi2Y (C t))) s / 12)) t := by
  refine ((hasDerivAt_entry (pi2_hasDerivAt_coeff_one_t h hU hV hs ht) 0 1).const_mul
    I).congr_deriv ?_
  have h1 := pi2K_eq (h.family_s t ht) hU hs
  rw [pi2K] at h1
  rw [Matrix.smul_apply, smul_eq_mul]
  linear_combination (-1 / 3) * h1

theorem hasDerivAt_pi2Y_t : HasDerivAt (fun t ↦ pi2Y (C t) s)
    (-(pi2Y (C t) s * deriv (pi2Y (C t)) s + iteratedDeriv 3 (pi2Y (C t)) s / 12)) t := by
  have h1 := hasDerivAt_entry (pi2_hasDerivAt_coeff_one_t h hU hV hs ht) 0 0
  have h2 := hasDerivAt_pi2H_t h hU hV hs ht
  refine (((h1.const_mul 2).sub (h2.pow 2)).congr_of_eventuallyEq
    (.of_forall fun t ↦ pi2Y_eq (C t) s)).congr_deriv ?_
  rw [Matrix.smul_apply, smul_eq_mul, pi2D_zero_zero (h.family_s t ht) hU hs,
    deriv_pi2K (h.family_s t ht) hU hs, pi2K_eq (h.family_s t ht) hU hs]
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq]
  push_cast; ring

/-- **The KdV equation** `∂_t y + y ∂_s y + ∂_s³ y / 12 = 0`. -/
theorem pi2_kdv : deriv (fun t ↦ pi2Y (C t) s) t + pi2Y (C t) s * deriv (pi2Y (C t)) s +
    iteratedDeriv 3 (pi2Y (C t)) s / 12 = 0 := by
  rw [(hasDerivAt_pi2Y_t h hU hV hs ht).deriv]; ring

/-- **The canonical equation in `t`** of `[[1, 0], [i H, 1]] Ψ`. -/
theorem pi2_lax_canonical_t {ζ : ℂ} (hζ : ζ ∈ (pi2RHP t s).contourᶜ) :
    HasDerivAt (fun t ↦ piG (C t) s * Ψ t s ζ)
      (pi2CCan (pi2Y (C t) s) (deriv (pi2Y (C t)) s) (iteratedDeriv 2 (pi2Y (C t)) s) ζ *
        (piG (C t) s * Ψ t s ζ)) t := by
  have h' := h.family_s t ht
  have dG : HasDerivAt (fun t ↦ piG (C t) s)
      !![0, 0; I * -(pi2Y (C t) s ^ 2 / 2 + deriv (deriv (pi2Y (C t))) s / 12), 0] t := by
    refine hasDerivAt_matrix fun i j ↦ ?_
    match i, j with
    | 0, 0 => exact hasDerivAt_const t _
    | 0, 1 => exact hasDerivAt_const t _
    | 1, 0 => exact (hasDerivAt_pi2H_t h hU hV hs ht).const_mul I
    | 1, 1 => exact hasDerivAt_const t _
  refine (dG.mul (pi2_lax_t h hU hV hs ht ζ hζ)).congr_deriv ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul]
  congr 1
  have h6 := pi2Y_eq (C t) s
  have e1 := pi2_deriv_coeff_zero_one h' hU hs
  have e2 := pi2_deriv_coeff_zero_zero h' hU hs
  have e3 := pi2_deriv_coeff_one_one h' hU hs
  have e4 := pi2_deriv_coeff_one_zero h' hU hs
  rw [pi2C, Matrix.eta_fin_two (deriv (C t 1) s), e1, e3, e2, e4, sqrtB, piG, pi2CCan,
    iteratedDeriv_succ, iteratedDeriv_one, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨⟨?_, by ring⟩, ?_, ?_⟩
  · linear_combination (sqrtH (C t) s * (ζ + pi2Y (C t) s) / 3) * I_sq
  · linear_combination (I * ζ / 3) * h6
  · linear_combination (-sqrtH (C t) s * (ζ + pi2Y (C t) s) / 3) * I_sq

end

end RiemannHilbert
