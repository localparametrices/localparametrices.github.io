module

public import LocalParametrices.Model.SqrtSymmetry

/-!
# The second member of the Painlevé I hierarchy

The model problem with the four Airy jumps on the rays `arg ζ = 0, ±6π/7, π` and the phase
`θ = ζ ^ (7/2) / 105 - t ζ ^ (3/2) / 3 + s ζ ^ (1/2)`. This file proves

* `pi2_isSqrtData`, `pi2_det_eq_one`, `pi2_unique`: determinant one and uniqueness.
* `pi2_schwarz`: the symmetry for real `s`, `t`.
* `pi2_lax_zeta`: `∂_ζ Ψ = A Ψ` with a polynomial `A` of degree three.

The equation for `y`, the Hamiltonian and the KdV equation are in `Model/PainleveITwoLax.lean` and
`Model/PainleveITwoKdV.lean`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-! ### The model problem -/

/-- The angles of the four rays. -/
noncomputable def pi2Angle : Fin 4 → ℝ := ![-(6 * π / 7), 0, 6 * π / 7, π]

/-- The jump matrices, in the order `J₄, J₁, J₂, J₃`. -/
def pi2Jump : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; -1, 1], !![1, 1; 0, 1], !![1, 0; -1, 1], !![0, -1; 1, 0]]

/-- The polynomial in `θ = ζ ^ (1/2) (ζ³/105 - t ζ/3 + s)`. -/
noncomputable def pi2Poly (t s ζ : ℂ) : ℂ := 1 / 105 * ζ ^ 3 - t / 3 * ζ + s

/-- The derivative of `pi2Poly` in `ζ`. -/
noncomputable def pi2PolyZ (t ζ : ℂ) : ℂ := 1 / 35 * ζ ^ 2 - t / 3

/-- **The model problem** of the second member of the Painlevé I hierarchy. -/
noncomputable def pi2RHP (t s : ℂ) : ModelRHP (Fin 2) (Fin 4) :=
  sqrtRHP pi2Angle pi2Jump (pi2Poly t) s

variable {t s : ℂ}

/-- The phase is `ζ ^ (7/2) / 105 - t ζ ^ (3/2) / 3 + s ζ ^ (1/2)`. -/
theorem sqrtPhase_pi2Poly {ζ : ℂ} (h : ζ ≠ 0) (t s : ℂ) : sqrtPhase (pi2Poly t) s ζ =
    1 / 105 * ζ ^ (7 / 2 : ℂ) - t / 3 * ζ ^ (3 / 2 : ℂ) + s * ζ ^ (1 / 2 : ℂ) := by
  have e : ζ ^ (7 / 2 : ℂ) = ζ ^ (1 / 2 : ℂ) * ζ ^ 3 := by
    rw [← cpow_natCast, ← cpow_add _ _ h]; norm_num
  have e' : ζ ^ (3 / 2 : ℂ) = ζ ^ (1 / 2 : ℂ) * ζ := by
    nth_rewrite 3 [← cpow_one ζ]
    rw [← cpow_add _ _ h]; norm_num
  rw [sqrtPhase, pi2Poly, e, e']; ring

theorem pi2Angle_sector : IsSectorAngles pi2Angle where
  strictMono := by
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> simp [pi2Angle, Fin.succ, Fin.castSucc] <;> linarith [Real.pi_pos]
  neg_pi_lt := by simp [pi2Angle]; linarith [Real.pi_pos]
  last := rfl

private theorem pi2_decay {φ : ℝ} (hφ : φ ∈ Ioo (-π) π) {a : ℂ}
    (ha : (a * (1 / 105) * exp ((7 / 2 * φ : ℝ) * I)).re < 0) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle φ).carrier),
      (a * sqrtPhase (pi2Poly t) s w).re ≤ -‖w‖ := by
  refine sqrtPhase_re_le hφ (m := 3) (by norm_num) (c := 1 / 105) ?_
    (by convert ha using 5; norm_num)
  have hn := tendsto_norm_cobounded_atTop (E := ℂ)
  have h1 : (fun z : ℂ ↦ -(t / 3) * z) =o[cobounded ℂ] fun z ↦ ‖z‖ ^ 3 := by
    refine IsLittleO.const_mul_left ?_ _
    have h2 := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (show 1 < 3 by norm_num)).comp_tendsto hn
    refine (IsBigO.of_bound 1 (.of_forall fun z ↦ ?_)).trans_isLittleO h2
    simp
  have h2 : (fun _ : ℂ ↦ s) =o[cobounded ℂ] fun z ↦ ‖z‖ ^ 3 :=
    isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
      ((tendsto_pow_atTop three_ne_zero).comp hn)))
  refine (h1.add h2).congr_left fun z ↦ ?_
  rw [pi2Poly]; ring

/-- The conditions on the data. -/
theorem pi2_isSqrtData (t : ℂ) :
    IsSqrtData pi2Angle pi2Jump (pi2Poly t) fun _ ζ ↦ pi2PolyZ t ζ where
  sector := pi2Angle_sector
  det_jump k := by fin_cases k <;> simp [pi2Jump, Matrix.det_fin_two]
  last := rfl
  cyclic := by
    change 1 * !![1, 0; -1, 1] * !![1, 1; 0, 1] * !![1, 0; -1, 1] * !![0, -1; 1, 0] = 1
    simp [Matrix.one_fin_two]
  hasDerivAt s z := by
    refine ((((hasDerivAt_pow 3 z).const_mul (1 / 105)).sub
      ((hasDerivAt_id z).const_mul (t / 3))).add_const s).congr_deriv ?_
    rw [pi2PolyZ]; push_cast; ring
  hasDerivAt_param s z := (hasDerivAt_id s).const_add _
  continuous := by unfold pi2Poly; fun_prop
  decay s k i j hij := by
    have hπ := Real.pi_pos
    have e1 : exp ((7 / 2 * (6 * π / 7) : ℝ) * I) = -1 := by
      rw [show (7 / 2 * (6 * π / 7) : ℝ) = π + 2 * π by ring]
      push_cast
      rw [add_mul, exp_add, exp_two_pi_mul_I, exp_pi_mul_I, mul_one]
    have e2 : exp ((7 / 2 * -(6 * π / 7) : ℝ) * I) = -1 := by
      rw [mul_neg, ofReal_neg, neg_mul, exp_neg, e1]; norm_num
    match k with
    | 0 =>
      exact damped_lower (pi2_decay (φ := -(6 * π / 7)) ⟨by linarith, by linarith⟩
        (by rw [e2]; norm_num)) i j hij
    | 1 =>
      exact damped_upper (pi2_decay (φ := 0) ⟨by linarith, by linarith⟩ (by norm_num)) i j hij
    | 2 =>
      exact damped_lower (pi2_decay (φ := 6 * π / 7) ⟨by linarith, by linarith⟩
        (by rw [e1]; norm_num)) i j hij

/-- Every solution has determinant one. -/
theorem pi2_det_eq_one {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : (pi2RHP t s).IsSolution Ψ) :
    ∀ ζ ∈ (pi2RHP t s).contourᶜ, (Ψ ζ).det = 1 :=
  ((pi2_isSqrtData t).admissible s).det_eq_one hΨ

/-- The problem has at most one solution. -/
theorem pi2_unique {Ψ Ψ' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : (pi2RHP t s).IsSolution Ψ)
    (hΨ' : (pi2RHP t s).IsSolution Ψ') : ∀ ζ ∈ (pi2RHP t s).contourᶜ, Ψ ζ = Ψ' ζ :=
  ((pi2_isSqrtData t).admissible s).unique hΨ hΨ'

/-! ### Real parameters -/

theorem pi2_isSqrtReflection : IsSqrtReflection pi2Angle pi2Jump ![2, 1, 0, 3] where
  angle j := by fin_cases j <;> simp [pi2Angle]
  last := rfl
  jump k := by
    fin_cases k
    · change pauli₃ * (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ *
        !![1, 0; -1, 1] = 1
      rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]; simp
    · change pauli₃ * (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ *
        !![1, 1; 0, 1] = 1
      rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]; simp
    · change pauli₃ * (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ *
        !![1, 0; -1, 1] = 1
      rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]; simp
    · change pauli₃ * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ *
        !![0, -1; 1, 0] = 1
      rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]; simp

theorem conj_pi2Poly (ht : conj t = t) (hs : conj s = s) (z : ℂ) :
    conj (pi2Poly t s (conj z)) = pi2Poly t s z := by
  simp [pi2Poly, ht, hs, map_ofNat]

/-- **Schwarz symmetry** for real `s` and `t`. -/
theorem pi2_schwarz (ht : conj t = t) (hs : conj s = s) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (pi2RHP t s).IsSolution Ψ) {ζ : ℂ} (hζ : ζ ∈ (pi2RHP t s).contourᶜ) :
    pauli₃ * (Ψ (conj ζ)).map conj * pauli₃ = Ψ ζ :=
  sqrt_schwarz (pi2_isSqrtData t) pi2_isSqrtReflection (conj_pi2Poly ht hs) hΨ hζ

/-! ### Families of solutions -/

variable {U : Set ℂ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- A family of solutions for fixed `t`, with an expansion to the order `ζ⁻³`. -/
abbrev IsPI2Family (t : ℂ) (U : Set ℂ) (Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsSqrtFamily pi2Angle pi2Jump (pi2Poly t) U 4 Ψ C

/-- **The function** `y = ∂_s H = 2 a₁ + b₁²`. -/
noncomputable def pi2Y (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ :=
  2 * sqrtA C s + C 1 s 0 1 ^ 2

theorem pi2Y_eq (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    pi2Y C s = 2 * sqrtA C s - sqrtH C s ^ 2 := by
  rw [pi2Y, sqrtH]; linear_combination C 1 s 0 1 ^ 2 * I_sq

/-- The matrix `(∂_s Ψ₁) Ψ₁ - ∂_s Ψ₂`. -/
noncomputable def pi2D (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := deriv (C 1) s * C 1 s - deriv (C 2) s

/-- The matrix `A` of `∂_ζ Ψ = A Ψ`. -/
noncomputable def pi2A (t : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (ζ ^ 2 / 30 - t / 2) • sqrtB C s ζ - (ζ / 30) • deriv (C 1) s + (1 / 30 : ℂ) • pi2D C s +
    !![0, 0; -(I * s / 2), 0]

theorem pi2Q_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) (t s : ℂ) :
    HasExpansion l N (coeffs [(1 / 30 : ℂ) • sqrtLead, (1 / 30 : ℂ) • !![0, I; 0, 0],
      (-(t / 2)) • sqrtLead, (-(t / 2)) • !![0, I; 0, 0] + !![0, 0; -(I * s / 2), 0],
      !![-(1 / 4), I * s / 2; 0, 1 / 4]])
      fun z ↦ (z ^ 3)⁻¹ • sqrtQ (pi2Poly t s z) (pi2PolyZ t z) z := by
  refine .of_list hl N 3 _ (.of_forall fun z hz ↦ ?_)
  have e1 : z ^ 3 * (z ^ 1)⁻¹ = z ^ 2 := by field_simp
  have e2 : z ^ 3 * (z ^ 2)⁻¹ = z := by field_simp
  have e3 : z ^ 3 * (z ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hz)
  have e4 : z ^ 3 * (z ^ 4)⁻¹ = z⁻¹ := by field_simp
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    coeffs_zero, coeffs_succ, zero_add, e1, e2, e3, e4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sqrtQ, sqrtLead, pi2Poly, pi2PolyZ] <;> field_simp <;> ring

theorem pi2A_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) :
    HasExpansion l N (coeffs [(1 / 30 : ℂ) • sqrtLead, (1 / 30 : ℂ) • sqrtB₀ C s,
      (-(t / 2)) • sqrtLead - (1 / 30 : ℂ) • deriv (C 1) s,
      (-(t / 2)) • sqrtB₀ C s + (1 / 30 : ℂ) • pi2D C s + !![0, 0; -(I * s / 2), 0]])
      fun z ↦ (z ^ 3)⁻¹ • pi2A t C s z := by
  refine .of_list hl N 3 _ (.of_forall fun z hz ↦ ?_)
  have e1 : z ^ 3 * (z ^ 1)⁻¹ = z ^ 2 := by field_simp
  have e2 : z ^ 3 * (z ^ 2)⁻¹ = z := by field_simp
  have e3 : z ^ 3 * (z ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hz)
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    coeffs_zero, coeffs_succ, zero_add, e1, e2, e3, pi2A, sqrtB_eq]
  module

section

variable (h : IsPI2Family t U Ψ C) (hU : IsOpen U) (hs : s ∈ U)
include h hU hs

/-- The derivative of `Ψ₂`. -/
theorem pi2_hasDerivAt_coeff_two : HasDerivAt (C 2) (sqrtLead * C 3 s + sqrtB₀ C s * C 2 s -
    (C 2 s * !![0, I; 0, 0] + C 3 s * sqrtLead)) s := by
  have hD := pi2_isSqrtData t
  have hR := hD.isLaxProblem hU
  have h0 : C 0 s = 1 := h.coeff_zero hR hs
  refine (h.differentiableAt_coeff hR hs (k := 2) (by norm_num)).hasDerivAt.congr_deriv ?_
  have h2 := h.coeff_s (d := 1) (P := sqrtB C s) hR hs (sqrtB_expansion inf_le_left _)
    (sqrtQs_expansion inf_le_left _) (IsSqrtFamily.lax_s (N := 2) h hD hU hs) 3 (by norm_num)
  have e : defectCoeff 1 (coeff₃ sqrtLead (sqrtB₀ C s) 0) (coeff₃ sqrtLead !![0, I; 0, 0] 0)
      (fun k ↦ C k s) (fun k ↦ deriv (C k) s) 3 = deriv (C 2) s +
        mulCoeff (fun k ↦ C k s) (coeff₃ sqrtLead !![0, I; 0, 0] 0) 3 -
        mulCoeff (coeff₃ sqrtLead (sqrtB₀ C s) 0) (fun k ↦ C k s) 3 := rfl
  rw [e, mulCoeff_three, mulCoeff_three, h0] at h2
  simp only [coeff₃, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at h2
  rw [← sub_eq_zero, ← h2]
  abel

/-- **The Lax equation in `ζ`**: `∂_ζ Ψ = A Ψ`. -/
theorem pi2_lax_zeta : ∀ ζ ∈ (pi2RHP t s).contourᶜ, HasDerivAt (Ψ s) (pi2A t C s ζ * Ψ s ζ) ζ := by
  have hD := pi2_isSqrtData t
  have hR := hD.isLaxProblem hU
  have h0 : C 0 s = 1 := h.coeff_zero hR hs
  have hcomm := sqrt_commutator (h.coeff_trace hR hs)
  refine IsSqrtFamily.lax_zeta h hD hU hs (d := 3) (P := pi2A t C s) ?_
    (pi2A_expansion inf_le_left _) (pi2Q_expansion inf_le_left _ t s) (by norm_num) ?_
  · unfold pi2A; simp only [sqrtB_eq]; fun_prop
  · intro k hk
    rw [defectCoeff_le (by omega)]
    match k with
    | 0 => simp only [mulCoeff_zero, coeffs_zero, h0, Matrix.one_mul, Matrix.mul_one, sub_self]
    | 1 =>
      simp only [mulCoeff_one, coeffs_zero, coeffs_succ, h0, ← hcomm, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      module
    | 2 =>
      rw [(IsSqrtFamily.hasDerivAt_coeff_one (N := 1) h hD hU hs).deriv]
      simp only [mulCoeff_two, coeffs_zero, coeffs_succ, h0, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul]
      module
    | 3 =>
      rw [pi2D, (pi2_hasDerivAt_coeff_two h hU hs).deriv]
      simp only [mulCoeff_three, coeffs_zero, coeffs_succ, h0, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.sub_mul, ← hcomm]
      module

end

end RiemannHilbert
