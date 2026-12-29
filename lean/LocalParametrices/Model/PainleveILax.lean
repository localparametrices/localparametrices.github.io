module

public import LocalParametrices.Model.PainleveI

/-!
# The Lax pair and the Painlevé I equation

For a family of solutions of the Painlevé I model problem which is holomorphic in `s`, with an
expansion `Ψ R⁻¹ = 1 + Ψ₁ / ζ + Ψ₂ / ζ² + O(ζ⁻³)` which is locally uniform in `s`, write
`Ψ₁ = [[a₁, b₁], [c₁, -a₁]]`, `H = i b₁` and `y = -H'`. This file proves

* `pi_lax_s`, `pi_lax_zeta`: `∂_s Ψ = B Ψ` and `∂_ζ Ψ = A Ψ` with `A = 2ζ B + A₀`;
* `piY_eq`: `2 a₁ = H² - y`;
* `pi_hamiltonian`: `H = (y')² / 2 - 2 y³ - s y`;
* `pi_equation`: **the first Painlevé equation** `y'' = 6 y² + s`;
* `pi_lax_canonical`: the canonical Lax pair of `[[1, 0], [i H, 1]] Ψ`, in terms of `y` and `y'`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {q : PIStokes} {s : ℂ} {U : Set ℂ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- A family of solutions, with an expansion to the order `ζ⁻²`. -/
abbrev IsPIFamily (q : PIStokes) (U : Set ℂ) (Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsSqrtFamily piAngle (piJump q) piPoly U 3 Ψ C

/-- **The Painlevé I function** `y = -H'`. -/
noncomputable def piY (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ := -deriv (sqrtH C) s

/-- The matrix `A₀`, in terms of the derivative of `Ψ₁`. -/
noncomputable def piA₀ (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![-2 * deriv (C 1) s 0 0, -2 * deriv (C 1) s 0 1;
    -(I / 2) * s - 2 * deriv (C 1) s 1 0, 2 * deriv (C 1) s 0 0]

/-- The matrix `A` of `∂_ζ Ψ = A Ψ`. -/
noncomputable def piA (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := (2 * ζ) • sqrtB C s ζ + piA₀ C s

section

variable (hq : q.IsCyclic) (h : IsPIFamily q U Ψ C) (hU : IsOpen U) (hs : s ∈ U)
include hq h hU hs

/-- **The Lax equation in `s`.** -/
theorem pi_lax_s : ∀ ζ ∈ (piRHP q s).contourᶜ,
    HasDerivAt (fun s ↦ Ψ s ζ) (sqrtB C s ζ * Ψ s ζ) s :=
  IsSqrtFamily.lax_s (N := 1) h (pi_isSqrtData hq) hU hs

theorem hasDerivAt_piH : HasDerivAt (sqrtH C) (-piY C s) s := by
  rw [piY, neg_neg]
  exact (IsSqrtFamily.hasDerivAt_H (N := 0) h (pi_isSqrtData hq) hU hs).differentiableAt.hasDerivAt

/-- `y = H² - 2 a₁`. -/
theorem piY_eq : piY C s = sqrtH C s ^ 2 - 2 * sqrtA C s := by
  rw [piY, (IsSqrtFamily.hasDerivAt_H (N := 0) h (pi_isSqrtData hq) hU hs).deriv]
  ring

/-- `y` is holomorphic. -/
theorem differentiableAt_piY : DifferentiableAt ℂ (piY C) s := by
  have h1 := (hasDerivAt_piH hq h hU hs).differentiableAt
  have h2 := IsSqrtFamily.differentiableAt_A (N := 0) h (pi_isSqrtData hq) hU hs
  refine ((h1.pow 2).sub (h2.const_mul 2)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hs] with t ht using piY_eq hq h hU ht

/-- `y'` is holomorphic. -/
theorem differentiableAt_deriv_piY : DifferentiableAt ℂ (deriv (piY C)) s :=
  DifferentiableOn.differentiableAt (s := U)
    (DifferentiableOn.deriv (fun _ ht ↦ (differentiableAt_piY hq h hU ht).differentiableWithinAt)
      hU) (hU.mem_nhds hs)

/-- `b₁' = i y`. -/
theorem deriv_coeff_zero_one : deriv (C 1) s 0 1 = I * piY C s := by
  have hd := (IsSqrtFamily.hasDerivAt_coeff_one (N := 0) h (pi_isSqrtData hq) hU
    hs).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (sqrtH C) (I * deriv (C 1) s 0 1) s := (hasDerivAt_entry hd 0 1).const_mul I
  have h2 := h1.unique (hasDerivAt_piH hq h hU hs)
  linear_combination (-I) * h2 + deriv (C 1) s 0 1 * I_sq

/-- `2 a₁' = -2 H y - y'`. -/
theorem deriv_coeff_zero_zero :
    deriv (C 1) s 0 0 = -(sqrtH C s * piY C s) - deriv (piY C) s / 2 := by
  have hd := (IsSqrtFamily.hasDerivAt_coeff_one (N := 0) h (pi_isSqrtData hq) hU
    hs).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (sqrtA C) (deriv (C 1) s 0 0) s := hasDerivAt_entry hd 0 0
  have h2 := hasDerivAt_piH hq h hU hs
  have h3 : HasDerivAt (piY C) (2 * sqrtH C s * -piY C s - 2 * deriv (C 1) s 0 0) s := by
    refine (((h2.pow 2).sub (h1.const_mul 2)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hU.mem_nhds hs] with t ht using piY_eq hq h hU ht
    · push_cast; ring
  rw [h3.deriv]; ring

end

/-! ### The equation in `ζ` -/

theorem piQ_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) (s : ℂ) :
    HasExpansion l N (coeffs [(2 : ℂ) • sqrtLead, (2 : ℂ) • !![0, I; 0, 0],
      !![0, 0; -(I / 2) * s, 0], !![-(1 / 4), I * s / 2; 0, 1 / 4]])
      fun z ↦ (z ^ 2)⁻¹ • sqrtQ (piPoly s z) (8 / 5 * z) z := by
  refine .of_list hl N 2 _ (.of_forall fun z hz ↦ ?_)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Finset.sum_range_succ, coeffs, sqrtQ, sqrtLead, piPoly] <;> field_simp <;> ring

theorem piA_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) :
    HasExpansion l N (coeffs [(2 : ℂ) • sqrtLead, (2 : ℂ) • sqrtB₀ C s, piA₀ C s])
      fun z ↦ (z ^ 2)⁻¹ • piA C s z := by
  refine .of_list hl N 2 _ (.of_forall fun z hz ↦ ?_)
  have e1 : z ^ 2 * (z ^ 1)⁻¹ = z := by field_simp
  have e2 : z ^ 2 * (z ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hz)
  simp only [piA, sqrtB_eq, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, coeffs_zero, coeffs_succ, zero_add, e1, e2]
  module

/-- **The Lax equation in `ζ`**: `∂_ζ Ψ = A Ψ`. -/
theorem pi_lax_zeta (hq : q.IsCyclic) (h : IsPIFamily q U Ψ C) (hU : IsOpen U) (hs : s ∈ U) :
    ∀ ζ ∈ (piRHP q s).contourᶜ, HasDerivAt (Ψ s) (piA C s ζ * Ψ s ζ) ζ := by
  have hD := pi_isSqrtData hq
  have hR := hD.isLaxProblem hU
  have h0 : C 0 s = 1 := h.coeff_zero hR hs
  have h1 := h.coeff_trace hR hs
  have hcomm := sqrt_commutator h1
  have hA₀ : piA₀ C s = !![0, 0; -(I / 2) * s, 0] - (2 : ℂ) • deriv (C 1) s := by
    have hd := (IsSqrtFamily.hasDerivAt_coeff_one (N := 0) h hD hU hs).differentiableAt.hasDerivAt
    have h2 : deriv (C 1) s 1 1 = -deriv (C 1) s 0 0 := by
      refine (hasDerivAt_entry hd 1 1).unique
        ((hasDerivAt_entry hd 0 0).neg.congr_of_eventuallyEq ?_)
      filter_upwards [hU.mem_nhds hs] with t ht using h.coeff_trace hR ht
    ext i j
    fin_cases i <;> fin_cases j <;> simp [piA₀, h2]
  refine IsSqrtFamily.lax_zeta h hD hU hs (d := 2) (P := piA C s) ?_
    (piA_expansion inf_le_left _) (piQ_expansion inf_le_left _ s) (by norm_num) ?_
  · unfold piA; simp only [sqrtB_eq]; fun_prop
  · intro k hk
    rw [defectCoeff_le (by omega)]
    match k with
    | 0 =>
      simp only [mulCoeff_zero, coeffs_zero, h0, Matrix.one_mul, Matrix.mul_one, sub_self]
    | 1 =>
      simp only [mulCoeff_one, coeffs_zero, coeffs_succ, h0, ← hcomm, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      module
    | 2 =>
      rw [hA₀, (IsSqrtFamily.hasDerivAt_coeff_one (N := 0) h hD hU hs).deriv]
      simp only [mulCoeff_two, coeffs_zero, coeffs_succ, h0, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul]
      module

/-! ### The Hamiltonian and the equation -/

section

variable (hq : q.IsCyclic) (h : IsPIFamily q U Ψ C) (hU : IsOpen U) (hs : s ∈ U)
include hq h hU hs

/-- The entries of `A` in the first row, and the diagonal. -/
theorem piA_eq (ζ : ℂ) : piA C s ζ =
    !![-2 * sqrtH C s * (ζ - piY C s) + deriv (piY C) s, 2 * I * (ζ - piY C s);
      -2 * I * ζ * (ζ - sqrtH C s ^ 2 + piY C s) + piA₀ C s 1 0,
      2 * sqrtH C s * (ζ - piY C s) - deriv (piY C) s] := by
  have h1 := piY_eq hq h hU hs
  have h2 := deriv_coeff_zero_one hq h hU hs
  have h3 := deriv_coeff_zero_zero hq h hU hs
  rw [← Matrix.ext_iff]
  simp only [piA, piA₀, sqrtB, h2, h3, Fin.forall_fin_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul]
  refine ⟨⟨by ring, by ring⟩, ?_, by ring⟩
  linear_combination (2 * I * ζ) * h1

/-- The two relations contained in the trace of `A²`. -/
theorem piA_trace :
    2 * I * piA₀ C s 1 0 = 4 * sqrtH C s ^ 2 * piY C s + 4 * sqrtH C s * deriv (piY C) s +
      4 * piY C s ^ 2 + 2 * s ∧
    2 * sqrtH C s = 4 * sqrtH C s ^ 2 * piY C s ^ 2 + 4 * sqrtH C s * piY C s * deriv (piY C) s +
      deriv (piY C) s ^ 2 - 2 * I * piA₀ C s 1 0 * piY C s := by
  have hD := pi_isSqrtData hq
  have := (hD.isLaxProblem hU).neBot hs
  have hl : cobounded ℂ ⊓ 𝓟 (rayJumpData piAngle (piJump q)).contourᶜ ≤ cobounded ℂ := inf_le_left
  have h1 := IsSqrtFamily.tendsto_trace_sq (N := 0) h hD hU hs (d := 2)
    (pi_lax_zeta hq h hU hs) ((piQ_expansion hl 1 s).tendsto hl)
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ ⊓ 𝓟 (rayJumpData piAngle (piJump q)).contourᶜ)
      (𝓝 0) := tendsto_inv₀_cobounded.mono_left hl
  have h2 := h1.add ((hinv.const_mul (s ^ 2 / 2)).add ((hinv.pow 2).const_mul (1 / 8)))
  set H := sqrtH C s with hH
  set y := piY C s
  set y' := deriv (piY C) s
  set κ := piA₀ C s 1 0
  have key := coeff_of_tendsto hl 1 (coeffs
    [2 * (4 * H ^ 2 * y ^ 2 + 4 * H * y * y' + y' ^ 2 - 2 * I * κ * y),
      2 * (2 * I * κ - 4 * H ^ 2 * y - 4 * H * y' - 4 * y ^ 2 - 2 * s)]) (h2.congr' ?_)
  · have e : -2 * (C 1 s * (2 : ℂ) • sqrtLead).trace = 4 * H := by
      simp [Matrix.trace_fin_two, sqrtLead, Matrix.mul_apply, hH, sqrtH]; ring
    rw [coeffs_zero, coeffs_zero, e] at key
    have k2 : 2 * (2 * I * κ - 4 * H ^ 2 * y - 4 * H * y' - 4 * y ^ 2 - 2 * s) = 0 :=
      key.2 1 one_pos le_rfl
    constructor
    · linear_combination k2 / 2
    · linear_combination -key.1 / 2
  · filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl]
      with z hz0
    have hz : z ≠ 0 := norm_pos_iff.1 hz0
    rw [piA_eq hq h hU hs, mul_inv_cancel₀ (pow_ne_zero 2 hz), one_mul, Finset.sum_range_succ,
      Finset.sum_range_one, coeffs_zero, coeffs_succ, coeffs_zero]
    simp only [sqrtQ, piPoly, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp
    ring_nf
    simp only [I_sq]
    ring

/-- **The Hamiltonian**: `H = (y')² / 2 - 2 y³ - s y`. -/
theorem pi_hamiltonian :
    sqrtH C s = deriv (piY C) s ^ 2 / 2 - 2 * piY C s ^ 3 - s * piY C s := by
  obtain ⟨h1, h2⟩ := piA_trace hq h hU hs
  linear_combination h2 / 2 - piY C s / 2 * h1

/-- **The first Painlevé equation** `y'' = 6 y² + s`. -/
theorem pi_equation : deriv (deriv (piY C)) s = 6 * piY C s ^ 2 + s := by
  have hD := pi_isSqrtData hq
  have hR := hD.isLaxProblem hU
  have := hR.neBot hs
  have hl : cobounded ℂ ⊓ 𝓟 (rayJumpData piAngle (piJump q)).contourᶜ ≤ cobounded ℂ := inf_le_left
  have hB : Differentiable ℂ (sqrtB C s) := by rw [funext (sqrtB_eq C s)]; fun_prop
  have h1 := h.compatibility hR hs (A := piA C) (B := sqrtB C s)
    (fun t ht ↦ pi_lax_zeta hq h hU ht) (pi_lax_s hq h hU hs) hB
  obtain ⟨z, hz⟩ := h1.exists
  have hB' : deriv (sqrtB C s) z 0 0 = 0 := by
    have h2 : HasDerivAt (fun z ↦ sqrtB C s z 0 0) 0 z := hasDerivAt_const z _
    exact (hasDerivAt_entry (hB z).hasDerivAt 0 0).unique h2
  have h2 := hasDerivAt_entry hz 0 0
  have dH := hasDerivAt_piH hq h hU hs
  have dy := (differentiableAt_piY hq h hU hs).hasDerivAt
  have dy' := (differentiableAt_deriv_piY hq h hU hs).hasDerivAt
  have h3 := (((dH.const_mul (-2)).mul (dy.const_sub z)).add dy').congr_of_eventuallyEq
    (f₁ := fun t ↦ piA C t z 0 0) (by
      filter_upwards [hU.mem_nhds hs] with t ht
      rw [piA_eq hq h hU ht]; rfl)
  have h4 := h3.unique h2
  obtain ⟨h5, -⟩ := piA_trace hq h hU hs
  have h6 := piY_eq hq h hU hs
  rw [Matrix.sub_apply, Matrix.add_apply, hB', piA_eq hq h hU hs] at h4
  simp only [sqrtB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h4
  linear_combination h4 + h5 / 2 - 2 * I ^ 2 * (z - piY C s) * h6 +
    2 * piY C s * (sqrtH C s ^ 2 - z - piY C s) * I_sq

/-! ### The canonical Lax pair -/

/-- The gauge matrix `[[1, 0], [i H, 1]]`. -/
noncomputable def piG (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; I * sqrtH C s, 1]

omit hq h hU hs in
theorem det_piG (s : ℂ) : (piG C s).det = 1 := by simp [piG, Matrix.det_fin_two]

/-- The canonical matrix of the equation in `ζ`, in terms of `y`, `v = y'` and `s`. -/
noncomputable def piACan (y v s ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![v, 2 * I * (ζ - y); -2 * I * (ζ ^ 2 + y * ζ + y ^ 2 + s / 2), -v]

/-- The canonical matrix of the equation in `s`. -/
noncomputable def piBCan (y ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, I; -I * (ζ + 2 * y), 0]

/-- **The canonical Lax pair** of `[[1, 0], [i H, 1]] Ψ`. -/
theorem pi_lax_canonical {ζ : ℂ} (hζ : ζ ∈ (piRHP q s).contourᶜ) :
    HasDerivAt (fun ζ ↦ piG C s * Ψ s ζ)
      (piACan (piY C s) (deriv (piY C) s) s ζ * (piG C s * Ψ s ζ)) ζ ∧
    HasDerivAt (fun s ↦ piG C s * Ψ s ζ) (piBCan (piY C s) ζ * (piG C s * Ψ s ζ)) s := by
  constructor
  · refine ((pi_lax_zeta hq h hU hs ζ hζ).const_mul (piG C s)).congr_deriv ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    obtain ⟨h5, -⟩ := piA_trace hq h hU hs
    rw [piA_eq hq h hU hs, piG, piACan, ← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨⟨?_, by ring⟩, ?_, ?_⟩
    · linear_combination (-2 * sqrtH C s * (ζ - piY C s)) * I_sq
    · linear_combination (-I / 2) * h5 + piA₀ C s 1 0 * I_sq
    · linear_combination (2 * sqrtH C s * (ζ - piY C s)) * I_sq
  · have dG : HasDerivAt (piG C) !![0, 0; I * -piY C s, 0] s := by
      refine hasDerivAt_matrix fun i j ↦ ?_
      match i, j with
      | 0, 0 => exact hasDerivAt_const s _
      | 0, 1 => exact hasDerivAt_const s _
      | 1, 0 => exact (hasDerivAt_piH hq h hU hs).const_mul I
      | 1, 1 => exact hasDerivAt_const s _
    refine (dG.mul (pi_lax_s hq h hU hs ζ hζ)).congr_deriv ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul]
    congr 1
    have h6 := piY_eq hq h hU hs
    rw [sqrtB, piG, piBCan, ← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    refine ⟨⟨?_, by ring⟩, ?_, ?_⟩
    · linear_combination (-sqrtH C s) * I_sq
    · linear_combination I * h6
    · linear_combination (sqrtH C s) * I_sq

end

end RiemannHilbert
