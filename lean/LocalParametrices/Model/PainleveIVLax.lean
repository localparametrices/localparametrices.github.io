module

public import LocalParametrices.Model.PainleveIV
public import LocalParametrices.Model.PainleveIIHomogeneous

/-!
# The Lax pair of the Painlevé IV model problem

For a family of solutions of the model problem which is holomorphic in `s`, with an expansion
`Ψ R⁻¹ = 1 + Ψ₁ / ξ + Ψ₂ / ξ² + O(ξ⁻³)` which is locally uniform in `s`, this file proves

* `piv_lax_xi`, `piv_lax_s`: `∂_ξ Ψ = A Ψ` and `∂_s Ψ = B Ψ` with
  `A = -iξ σ₃ + A₀ + A₋₁ / ξ`, `B = -iξ σ₃ + B₀`, explicit in terms of `Ψ₁` and `Ψ₂`;
* `piv_integral`, `piv_integral'`: `z² + u v = ν²` and `b c = 2i (z + κ)`;
* `hasDerivAt_pivb`, …: the five equations `b' = 2i (s b - u)`, `c' = -2i (s c - v)`,
  `z' = b v - c u`, `u' = -2 b z`, `v' = 2 c z`;
* `piv_p_eq`: `p₁₁ = -2i (q₁₂ p₂₁ + p₁₂ q₂₁ + s p₁₂ p₂₁)`, from one more term of the expansion.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {q : PIVParam} {s : ℂ} {U : Set ℂ} {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-! ### The functions of `s` -/

/-- `b = (A₀)₁₂ = 2i p₁₂`. -/
noncomputable def pivb (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ := 2 * I * C 1 s 0 1

/-- `c = (A₀)₂₁ = -2i p₂₁`. -/
noncomputable def pivc (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ := -2 * I * C 1 s 1 0

/-- `z = (A₋₁)₁₁ = -κ - 2i p₁₂ p₂₁`. -/
noncomputable def pivz (κ : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ :=
  -κ - 2 * I * C 1 s 0 1 * C 1 s 1 0

/-- `u = (A₋₁)₁₂ = 2i (s p₁₂ + q₁₂ + p₁₁ p₁₂)`. -/
noncomputable def pivu (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ :=
  2 * I * (s * C 1 s 0 1 + C 2 s 0 1 + C 1 s 0 0 * C 1 s 0 1)

/-- `v = (A₋₁)₂₁ = -2i (s p₂₁ + q₂₁ - p₁₁ p₂₁)`. -/
noncomputable def pivv (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ :=
  -2 * I * (s * C 1 s 1 0 + C 2 s 1 0 - C 1 s 0 0 * C 1 s 1 0)

/-- The leading coefficient `-i σ₃` of `A` and `B`. -/
noncomputable def pivLead : Matrix (Fin 2) (Fin 2) ℂ := !![-I, 0; 0, I]

/-- The constant term of `B`. -/
noncomputable def pivB₀ (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := !![0, pivb C s; pivc C s, 0]

/-- The constant term of `A`. -/
noncomputable def pivA₀ (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := !![-I * s, pivb C s; pivc C s, I * s]

/-- The residue `A₋₁` of `A` at the origin. -/
noncomputable def pivRes (κ : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := !![pivz κ C s, pivu C s; pivv C s, -pivz κ C s]

/-- The matrix `A` of `∂_ξ Ψ = A Ψ`. -/
noncomputable def pivA (κ : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ξ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := ξ • pivLead + pivA₀ C s + ξ⁻¹ • pivRes κ C s

/-- The matrix `B` of `∂_s Ψ = B Ψ`. -/
noncomputable def pivB (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ξ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := ξ • pivLead + pivB₀ C s

/-- A family of solutions, with an expansion with `N + 3` terms. The chapter has `N = 0`. -/
structure IsPIVFamily (q : PIVParam) (U : Set ℂ) (N : ℕ) (Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  isOpen : IsOpen U
  isData : q.IsData
  /-- In the resonant case, `ν = 0` or `re ν ≥ 1/2`. -/
  pole : q.c₀ = 0 ∨ q.ν = 0 ∨ 1 ≤ 2 * q.ν.re
  family : IsSolutionFamily (pivRHP q) (pivJumpData q) U (N + 3) Ψ C

namespace IsPIVFamily

theorem isLaxProblem (h : IsPIVFamily q U N Ψ C) :
    IsLaxProblem (pivRHP q) (pivJumpData q) q.jump U (pivQ q.κ) fun _ ↦ pivQs :=
  piv_isLaxProblem h.isData.det h.isOpen

theorem coeff_zero (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) : C 0 s = 1 :=
  h.family.coeff_zero h.isLaxProblem hs

theorem coeff_trace (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) : C 1 s 1 1 = -C 1 s 0 0 :=
  h.family.coeff_trace (N := N + 1) h.isLaxProblem hs

end IsPIVFamily

/-- `q₁₁ + q₂₂ = p₁₁² + p₁₂ p₂₁`. -/
theorem piv_trace_two (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    C 2 s 0 0 + C 2 s 1 1 = C 1 s 0 0 ^ 2 + C 1 s 0 1 * C 1 s 1 0 := by
  have h1 := h.family.coeff_det h.isLaxProblem hs 2 (by omega)
  have e : mulCoeff (fun k ↦ C k s) (fun k ↦ (C k s).adjugate) 2 = C 0 s * (C 2 s).adjugate +
      (C 1 s * (C 1 s).adjugate + C 2 s * (C 0 s).adjugate) := by
    simp [mulCoeff, Finset.Nat.antidiagonal_succ]
  rw [e, h.coeff_zero hs, Matrix.adjugate_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_adjugate, Matrix.det_fin_two, h.coeff_trace hs, Matrix.adjugate_fin_two] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp at h2
  linear_combination h2

/-! ### The Lax pair -/

theorem pivQ_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) (κ s : ℂ) :
    HasExpansion l N (coeff₃ pivLead (s • pivLead) !![-κ, 0; 0, κ])
      fun z ↦ (z ^ 1)⁻¹ • pivQ κ s z := by
  refine .of_laurent hl N (.of_forall fun z ↦ ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pivQ, pivLead] <;> ring

theorem pivQs_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) :
    HasExpansion l N (coeff₃ pivLead 0 0) fun z ↦ (z ^ 1)⁻¹ • pivQs z := by
  refine .of_laurent hl N (.of_forall fun z ↦ ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pivQs, pivLead] <;> ring

private theorem piv_commutator (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    C 1 s * pivLead - pivLead * C 1 s = pivB₀ C s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pivLead, pivB₀, pivb, pivc, Matrix.mul_apply, Matrix.vecMul, dotProduct] <;> ring

private theorem pivA₀_eq (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    pivA₀ C s = s • pivLead + pivB₀ C s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pivLead, pivB₀, pivA₀] <;> ring

/-- The residue as the coefficient of `1 / ξ`. -/
private theorem pivRes_eq (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) : pivRes q.κ C s =
    !![-q.κ, 0; 0, q.κ] + (C 1 s * (s • pivLead) + C 2 s * pivLead) -
      (pivLead * C 2 s + pivA₀ C s * C 1 s) := by
  have h1 := h.coeff_trace hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pivLead, pivRes, pivA₀, pivb, pivc, pivz, pivu, pivv, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, h1] <;> ring

private theorem piv_lax_aux (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    (pivRes q.κ C s).det = -q.ν ^ 2 ∧
    ∀ ξ ∈ (pivJumpData q).contourᶜ, HasDerivAt (Ψ s) (pivA q.κ C s ξ * Ψ s ξ) ξ := by
  have hR := h.isLaxProblem
  have hθ := millerAngle_isSectorAngles
  have hpl := (pivJumpData q).isPiecewiseLinear (hR.disjoint hs)
  have hb : (pivJumpData q).basePoints = {0} := basePoints_of_angles (pivRay q)
  have h0Γ : (0 : ℂ) ∈ (pivJumpData q).contour := hpl.subset (by rw [hb]; rfl)
  obtain ⟨X, hX1, hX2, hX⟩ := exists_logResidue hθ (pivRay q) (det_pivConn h.isData.det) h.pole
    (h.family.isSolution s hs).localBehavior (h.family.det_eq_one hR hs)
  have h0 := h.coeff_zero hs
  have hP : ∀ N, HasExpansion (cobounded ℂ ⊓ 𝓟 (pivJumpData q).contourᶜ) N
      (coeff₃ pivLead (pivA₀ C s) X)
      fun z ↦ (z ^ 1)⁻¹ • (z • pivLead + pivA₀ C s + z⁻¹ • X) := fun N ↦
    .of_laurent inf_le_left N (.of_forall fun z ↦ rfl)
  have hlax : ∀ ξ ∈ (pivJumpData q).contourᶜ,
      HasDerivAt (Ψ s) ((ξ • pivLead + pivA₀ C s + ξ⁻¹ • X) * Ψ s ξ) ξ := by
    refine h.family.lax_z (d := 1) hR hs (P := fun ξ ↦ ξ • pivLead + pivA₀ C s + ξ⁻¹ • X) ?_ ?_
      (hP _) (pivQ_expansion inf_le_left _ q.κ s) (by omega) ?_
    · rw [hb]
      intro ξ hξ
      have : DifferentiableAt ℂ (fun ξ : ℂ ↦ ξ⁻¹) ξ := differentiableAt_inv hξ
      exact ((((differentiableAt_id.smul_const _).add_const _).add
        (this.smul_const X))).differentiableWithinAt
    · intro w hw
      obtain rfl : w = 0 := by rwa [hb] at hw
      have : (𝓝[(pivJumpData q).contourᶜ] (0 : ℂ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (hpl.dense_compl 0)
      have h2 : ContinuousAt (fun ξ : ℂ ↦ ξ • pivLead + pivA₀ C s) 0 := by fun_prop
      refine .of_isBigO_one h0Γ ((hX.sub
        ((h2.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ)).congr_left fun z ↦ ?_)
      abel
    · intro k hk
      match k with
      | 0 => rw [defectCoeff_zero, h0]; simp [coeff₃]
      | 1 =>
        rw [defectCoeff_one, h0]
        simp only [coeff₃, derivCoeff, Matrix.one_mul, Matrix.mul_one, pivA₀_eq, ← piv_commutator]
        abel
  have hres : X = pivRes q.κ C s := by
    have h2 := h.family.coeff_z (d := 1) hR hs (hP _) (pivQ_expansion inf_le_left _ q.κ s) hlax 2
      (by omega)
    rw [defectCoeff_two, h0] at h2
    simp only [coeff₃, derivCoeff, Matrix.one_mul, Matrix.mul_one, CharP.cast_eq_zero, neg_zero,
      zero_smul, zero_add] at h2
    rw [pivRes_eq h hs, ← sub_eq_zero, ← neg_eq_zero, ← h2]
    abel
  rw [← hres]
  refine ⟨hX2, fun ξ hξ ↦ ?_⟩
  rw [pivA, ← hres]
  exact hlax ξ hξ

/-- **The Lax equation in `ξ`**: `∂_ξ Ψ = A Ψ`. -/
theorem piv_lax_xi (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    ∀ ξ ∈ (pivJumpData q).contourᶜ, HasDerivAt (Ψ s) (pivA q.κ C s ξ * Ψ s ξ) ξ :=
  (piv_lax_aux h hs).2

/-- **The Lax equation in `s`**: `∂_s Ψ = B Ψ`. -/
theorem piv_lax_s (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    ∀ ξ ∈ (pivJumpData q).contourᶜ, HasDerivAt (fun s ↦ Ψ s ξ) (pivB C s ξ * Ψ s ξ) s := by
  have hR := h.isLaxProblem
  have h0 := h.coeff_zero hs
  refine h.family.lax_s (d := 1) (p := coeff₃ pivLead (pivB₀ C s) 0) hR (fun _ _ ↦ rfl) hs
    (P := pivB C s) ?_
    (.of_laurent inf_le_left _ (.of_forall fun z ↦ by rw [pivB, smul_zero, add_zero]))
    (pivQs_expansion inf_le_left _) (by omega) ?_
  · unfold pivB; fun_prop
  · intro k hk
    match k with
    | 0 => rw [defectCoeff_zero, h0]; simp [coeff₃]
    | 1 =>
      rw [defectCoeff_one, h0, h.family.deriv_coeff_zero hR hs]
      simp only [coeff₃, Matrix.one_mul, Matrix.mul_one, ← piv_commutator]
      abel

/-! ### The two integrals -/

/-- `z² + u v = ν²`, that is `det A₋₁ = -ν²`. -/
theorem piv_integral (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    pivz q.κ C s ^ 2 + pivu C s * pivv C s = q.ν ^ 2 := by
  have h1 := (piv_lax_aux h hs).1
  rw [pivRes, Matrix.det_fin_two_of] at h1
  linear_combination -h1

/-- `b c = 2i (z + κ)`. -/
theorem piv_integral' (κ : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    pivb C s * pivc C s = 2 * I * (pivz κ C s + κ) := by
  rw [pivb, pivc, pivz]; ring

/-! ### The equations in `s` -/

/-- `Ψ₁' = i [Ψ₂, σ₃]`-type equation: `Ψ₁' = L Ψ₂ - Ψ₂ L + B₀ Ψ₁` with `L = -i σ₃`. -/
theorem hasDerivAt_pivPsiOne (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    HasDerivAt (C 1) (pivLead * C 2 s - C 2 s * pivLead + pivB₀ C s * C 1 s) s := by
  have hR := h.isLaxProblem
  have h2 := h.family.coeff_s (d := 1) (P := pivB C s) (p := coeff₃ pivLead (pivB₀ C s) 0) hR hs
    (.of_laurent inf_le_left _ (.of_forall fun z ↦ by rw [pivB, smul_zero, add_zero]))
    (pivQs_expansion inf_le_left _) (piv_lax_s h hs) 2 (by omega)
  rw [defectCoeff_two, h.coeff_zero hs] at h2
  simp only [coeff₃, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h2
  refine (h.family.differentiableAt_coeff hR hs (k := 1) (by omega)).hasDerivAt.congr_deriv ?_
  rw [← sub_eq_zero, ← h2]
  abel

/-- `p₁₁' = 2i p₁₂ p₂₁`. -/
theorem hasDerivAt_pivp (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    HasDerivAt (fun s ↦ C 1 s 0 0) (2 * I * C 1 s 0 1 * C 1 s 1 0) s := by
  refine (hasDerivAt_entry (hasDerivAt_pivPsiOne h hs) 0 0).congr_deriv ?_
  simp [pivLead, pivB₀, pivb, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  ring

/-- `b' = 2i (s b - u)`. -/
theorem hasDerivAt_pivb (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    HasDerivAt (pivb C) (2 * I * (s * pivb C s - pivu C s)) s := by
  refine ((hasDerivAt_entry (hasDerivAt_pivPsiOne h hs) 0 1).const_mul (2 * I)).congr_deriv ?_
  simp [pivLead, pivB₀, pivb, pivu, Matrix.mul_apply, Matrix.vecMul, dotProduct, h.coeff_trace hs]
  ring

/-- `c' = -2i (s c - v)`. -/
theorem hasDerivAt_pivc (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    HasDerivAt (pivc C) (-2 * I * (s * pivc C s - pivv C s)) s := by
  refine ((hasDerivAt_entry (hasDerivAt_pivPsiOne h hs) 1 0).const_mul (-2 * I)).congr_deriv ?_
  simp [pivLead, pivB₀, pivc, pivv, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  ring

/-- `A₋₁' = B₀ A₋₁ - A₋₁ B₀`. -/
theorem hasDerivAt_pivRes (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    HasDerivAt (pivRes q.κ C) (pivB₀ C s * pivRes q.κ C s - pivRes q.κ C s * pivB₀ C s) s :=
  (h.family.compatibility_pole h.isLaxProblem hs (fun _ hs ↦ piv_lax_xi h hs) (piv_lax_s h hs)
    (by rw [pivA₀_eq]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        abel)).2

/-- `z' = b v - c u`. -/
theorem hasDerivAt_pivz (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    HasDerivAt (pivz q.κ C) (pivb C s * pivv C s - pivc C s * pivu C s) s := by
  refine (hasDerivAt_entry (hasDerivAt_pivRes h hs) 0 0).congr_deriv ?_
  simp [pivB₀, pivRes]; ring

/-- `u' = -2 b z`. -/
theorem hasDerivAt_pivu (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    HasDerivAt (pivu C) (-2 * pivb C s * pivz q.κ C s) s := by
  refine (hasDerivAt_entry (hasDerivAt_pivRes h hs) 0 1).congr_deriv ?_
  simp [pivB₀, pivRes]; ring

/-- `v' = 2 c z`. -/
theorem hasDerivAt_pivv (h : IsPIVFamily q U N Ψ C) (hs : s ∈ U) :
    HasDerivAt (pivv C) (2 * pivc C s * pivz q.κ C s) s := by
  refine (hasDerivAt_entry (hasDerivAt_pivRes h hs) 1 0).congr_deriv ?_
  simp [pivB₀, pivRes]; ring

/-- `p₁₁ = -2i (q₁₂ p₂₁ + p₁₂ q₂₁ + s p₁₂ p₂₁)`, if the expansion has one more term. -/
theorem piv_p_eq (h : IsPIVFamily q U (N + 1) Ψ C) (hs : s ∈ U) :
    C 1 s 0 0 = -2 * I * (C 2 s 0 1 * C 1 s 1 0 + C 1 s 0 1 * C 2 s 1 0 +
      s * C 1 s 0 1 * C 1 s 1 0) := by
  have hR := h.isLaxProblem
  have h2 := h.family.coeff_z (d := 1) (P := pivA q.κ C s)
    (p := coeff₃ pivLead (pivA₀ C s) (pivRes q.κ C s)) hR hs
    (.of_laurent inf_le_left _ (.of_forall fun z ↦ rfl)) (pivQ_expansion inf_le_left _ q.κ s)
    (piv_lax_xi h hs) 3 (by omega)
  have e : ∀ {p r c c' : ℕ → Matrix (Fin 2) (Fin 2) ℂ}, defectCoeff 1 p r c c' 3 =
      c' 2 + (c 0 * r 3 + (c 1 * r 2 + (c 2 * r 1 + c 3 * r 0))) -
        (p 0 * c 3 + (p 1 * c 2 + (p 2 * c 1 + p 3 * c 0))) := by
    intro p r c c'
    simp [defectCoeff, mulCoeff, shiftCoeff, Finset.Nat.antidiagonal_succ]
  rw [e, h.coeff_zero hs] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp [coeff₃, derivCoeff, pivLead, pivA₀, pivRes, pivb, pivz, pivu, Matrix.mul_apply,
    Matrix.vecMul, dotProduct] at h3
  linear_combination -h3

end RiemannHilbert
