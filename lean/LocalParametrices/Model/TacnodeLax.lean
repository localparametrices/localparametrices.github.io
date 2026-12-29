module

public import LocalParametrices.Model.Tacnode

/-!
# The Lax pair of the tacnode problem

The parameters `s₁, s₂, τ` move along a holomorphic curve `t ↦ (s₁ t, s₂ t, τ t)`, with derivatives
`g₁, g₂, g₃`. This covers the partial derivatives in `s₁`, in `s₂` and in `τ`.

* `IsTacFamily`: a holomorphic family of solutions, with an expansion at infinity.
* `IsTacFamily.lax_z`: `∂_ζ Ψ = (ζ L + U₀) Ψ` with `U₀ = Q₀ + [Ψ₁, L]`.
* `IsTacFamily.lax_t`: `∂_t Ψ = (ζ P + V₀) Ψ` with `V₀ = P₀ + [Ψ₁, P]`.
* `IsTacFamily.coeff_two`: the relations between the entries of `Ψ₁`, from the order `ζ⁻¹`.
* `IsTacFamily.hasDerivAt_U`: the compatibility condition `U₀' = P + [V₀, U₀]`.

Two more relations, from the traces of `U²` and of `U⁴`, are in `Model/TacnodeTrace.lean`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The coefficients of the right factor -/

/-- The coefficient of `ζ` in `∂_ζ R R⁻¹`. -/
noncomputable def tacL (r₁ r₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; I * r₁, 0, 0, 0; 0, -(I * r₂), 0, 0]

/-- The constant coefficient of `∂_ζ R R⁻¹`. -/
noncomputable def tacQ₀ (r₁ r₂ : ℝ) (s₁ s₂ l : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![l, 0, I * r₁, 0; 0, -l, 0, I * r₂; -(I * s₁), 0, l, 0; 0, -(I * s₂), 0, -l]

/-- The coefficient of `ζ⁻¹` in `∂_ζ R R⁻¹`. -/
noncomputable def tacQ₁ (s₁ s₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-(1 / 4), 0, -(I * s₁), 0; 0, -(1 / 4), 0, I * s₂; 0, 0, 1 / 4, 0; 0, 0, 0, 1 / 4]

/-- The coefficient of `ζ` in `∂_t R R⁻¹`. -/
noncomputable def tacPL (g₁ g₂ g : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![g, 0, 0, 0; 0, -g, 0, 0; -(2 * I * g₁), 0, g, 0; 0, -(2 * I * g₂), 0, -g]

/-- The constant coefficient of `∂_t R R⁻¹`. -/
noncomputable def tacP₀ (g₁ g₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, -(2 * I * g₁), 0; 0, 0, 0, 2 * I * g₂; 0, 0, 0, 0; 0, 0, 0, 0]

variable {φ₁ φ₂ r₁ r₂ : ℝ} {s₁ s₂ l τ g₁ g₂ g₃ : ℂ → ℂ} {t z : ℂ} {U : Set ℂ}

theorem tacRHP_localBehavior (a₁ a₂ a₃ b₁ b₂ b₃ : ℂ) :
    (tacRHP φ₁ φ₂ r₁ r₂ a₁ a₂ a₃).localBehavior = (tacRHP φ₁ φ₂ r₁ r₂ b₁ b₂ b₃).localBehavior := rfl

theorem tacQ_laurent (hz : z ≠ 0) :
    tacQ (tacP r₁ s₁) (tacP r₂ s₂) (fun _ _ ↦ 2 / 3 * r₁) (fun _ _ ↦ 2 / 3 * r₂) l t z =
      z • tacL r₁ r₂ + tacQ₀ r₁ r₂ (s₁ t) (s₂ t) (l t) + z⁻¹ • tacQ₁ (s₁ t) (s₂ t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tacQ, tacBlock, sqrtQ, tacP, pauli₃, tacL, tacQ₀, tacQ₁] <;> field_simp <;> ring

theorem tacQs_laurent :
    tacQs (fun t _ ↦ 2 * g₁ t) (fun t _ ↦ 2 * g₂ t) g₃ t z =
      z • tacPL (g₁ t) (g₂ t) (g₃ t) + tacP₀ (g₁ t) (g₂ t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tacQs, tacBlock, sqrtQs, pauli₃, tacPL, tacP₀] <;> ring

/-! ### The Lax pair -/

/-- A holomorphic family of solutions of the tacnode problem along the curve
`t ↦ (s₁ t, s₂ t, τ t)`, with an expansion with `N` terms at infinity. -/
abbrev IsTacFamily (φ₁ φ₂ r₁ r₂ : ℝ) (s₁ s₂ τ : ℂ → ℂ) (U : Set ℂ) (N : ℕ)
    (Ψ : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  IsSolutionFamily
    (fun t ↦ tacRHP φ₁ φ₂ r₁ r₂ (s₁ t) (s₂ t) ((r₁ ^ 2 + r₂ ^ 2) / 2 * τ t))
    (tacData φ₁ φ₂) U N Ψ C

/-- The conditions on the parameters. -/
structure IsTacCurve (φ₁ φ₂ r₁ r₂ : ℝ) (s₁ s₂ τ g₁ g₂ g₃ : ℂ → ℂ) (U : Set ℂ) : Prop where
  angles : IsTacAngles φ₁ φ₂
  pos₁ : 0 < r₁
  pos₂ : 0 < r₂
  isOpen : IsOpen U
  hasDerivAt₁ : ∀ t, HasDerivAt s₁ (g₁ t) t
  hasDerivAt₂ : ∀ t, HasDerivAt s₂ (g₂ t) t
  hasDerivAt₃ : ∀ t, HasDerivAt τ (g₃ t) t

variable (r₁ r₂ s₁ s₂ τ) in
/-- `Q₀` along the curve. -/
noncomputable def tacA (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  tacQ₀ r₁ r₂ (s₁ t) (s₂ t) ((r₁ ^ 2 + r₂ ^ 2) / 2 * τ t)

variable (r₁ r₂ g₁ g₂ g₃) in
/-- `P` along the curve. -/
noncomputable def tacB (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  tacPL (g₁ t) (g₂ t) ((r₁ ^ 2 + r₂ ^ 2) / 2 * g₃ t)

/-- The constant coefficient `U₀ = Q₀ + [Ψ₁, L]` of the equation in `ζ`. -/
noncomputable def tacU₀ (r₁ r₂ : ℝ) (s₁ s₂ τ : ℂ → ℂ) (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  tacA r₁ r₂ s₁ s₂ τ t + (C 1 t * tacL r₁ r₂ - tacL r₁ r₂ * C 1 t)

/-- The constant coefficient `V₀ = P₀ + [Ψ₁, P]` of the equation in `t`. -/
noncomputable def tacV₀ (r₁ r₂ : ℝ) (g₁ g₂ g₃ : ℂ → ℂ) (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  tacP₀ (g₁ t) (g₂ t) + (C 1 t * tacB r₁ r₂ g₁ g₂ g₃ t - tacB r₁ r₂ g₁ g₂ g₃ t * C 1 t)

theorem tacL_comm_tacB : tacB r₁ r₂ g₁ g₂ g₃ t * tacL r₁ r₂ =
    tacL r₁ r₂ * tacB r₁ r₂ g₁ g₂ g₃ t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tacB, tacPL, tacL] <;> ring

theorem tacB_comm_tacA : tacB r₁ r₂ g₁ g₂ g₃ t * tacA r₁ r₂ s₁ s₂ τ t -
    tacA r₁ r₂ s₁ s₂ τ t * tacB r₁ r₂ g₁ g₂ g₃ t =
      tacL r₁ r₂ * tacP₀ (g₁ t) (g₂ t) - tacP₀ (g₁ t) (g₂ t) * tacL r₁ r₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tacB, tacPL, tacL, tacA, tacQ₀, tacP₀] <;> ring

namespace IsTacFamily

variable {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ} {C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ}

theorem _root_.RiemannHilbert.IsTacCurve.isLaxProblem
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) :
    IsLaxProblem (fun t ↦ tacRHP φ₁ φ₂ r₁ r₂ (s₁ t) (s₂ t) ((r₁ ^ 2 + r₂ ^ 2) / 2 * τ t))
      (tacData φ₁ φ₂) tacJump U
      (tacQ (tacP r₁ s₁) (tacP r₂ s₂) (fun _ _ ↦ 2 / 3 * r₁) (fun _ _ ↦ 2 / 3 * r₂)
        fun t ↦ (r₁ ^ 2 + r₂ ^ 2) / 2 * τ t)
      (tacQs (fun t _ ↦ 2 * g₁ t) (fun t _ ↦ 2 * g₂ t) fun t ↦ (r₁ ^ 2 + r₂ ^ 2) / 2 * g₃ t) :=
  isLaxProblem_tac hD.angles hD.pos₁ hD.pos₂ hD.isOpen hD.hasDerivAt₁ hD.hasDerivAt₂
    (l := fun t ↦ (r₁ ^ 2 + r₂ ^ 2) / 2 * τ t) (g₃ := fun t ↦ (r₁ ^ 2 + r₂ ^ 2) / 2 * g₃ t)
    fun t ↦ (hD.hasDerivAt₃ t).const_mul _

theorem expansion_Q {F : Filter ℂ} (hF : F ≤ cobounded ℂ) (N : ℕ) (t : ℂ) :
    HasExpansion F N (coeff₃ (tacL r₁ r₂) (tacA r₁ r₂ s₁ s₂ τ t) (tacQ₁ (s₁ t) (s₂ t)))
      fun z ↦ (z ^ 1)⁻¹ • tacQ (tacP r₁ s₁) (tacP r₂ s₂) (fun _ _ ↦ 2 / 3 * r₁)
        (fun _ _ ↦ 2 / 3 * r₂) (fun t ↦ (r₁ ^ 2 + r₂ ^ 2) / 2 * τ t) t z := by
  refine .of_laurent hF N ?_
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono hF] with z hz
  exact tacQ_laurent hz

theorem expansion_Qs {F : Filter ℂ} (hF : F ≤ cobounded ℂ) (N : ℕ) (t : ℂ) :
    HasExpansion F N (coeff₃ (tacB r₁ r₂ g₁ g₂ g₃ t) (tacP₀ (g₁ t) (g₂ t)) 0)
      fun z ↦ (z ^ 1)⁻¹ • tacQs (fun t _ ↦ 2 * g₁ t) (fun t _ ↦ 2 * g₂ t)
        (fun t ↦ (r₁ ^ 2 + r₂ ^ 2) / 2 * g₃ t) t z :=
  .of_laurent hF N (.of_forall fun z ↦ by rw [tacQs_laurent, smul_zero, add_zero]; rfl)

theorem expansion_lin {F : Filter ℂ} (hF : F ≤ cobounded ℂ) (N : ℕ)
    (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    HasExpansion F N (coeff₃ A B 0) fun z ↦ (z ^ 1)⁻¹ • (z • A + B) :=
  .of_laurent hF N (.of_forall fun z ↦ by rw [smul_zero, add_zero])

/-- **The Lax equation in `ζ`.** -/
theorem lax_z (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 2) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    ∀ z ∈ (tacData φ₁ φ₂).contourᶜ,
      HasDerivAt (Ψ t) ((z • tacL r₁ r₂ + tacU₀ r₁ r₂ s₁ s₂ τ C t) * Ψ t z) z := by
  have hR := hD.isLaxProblem
  have h0 : C 0 t = 1 := h.coeff_zero hR ht
  have hb : (tacData φ₁ φ₂).basePoints = {0} :=
    basePoints_of_angles (θ := tacAngle φ₁ φ₂) fun _ ↦ rfl
  have hpl := (tacData φ₁ φ₂).isPiecewiseLinear hD.angles.sector.disjoint
  have hP : Differentiable ℂ fun z : ℂ ↦ z • tacL r₁ r₂ + tacU₀ r₁ r₂ s₁ s₂ τ C t := by fun_prop
  refine IsSolutionFamily.lax_z h hR ht (d := 1) hP.differentiableOn ?_
    (expansion_lin inf_le_left _ _ _) (expansion_Q inf_le_left _ t) (by omega) ?_
  · intro w hw
    obtain rfl : w = 0 := by rwa [hb] at hw
    have : (𝓝[(tacData φ₁ φ₂).contourᶜ] (0 : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hpl.dense_compl 0)
    exact .of_isBigO_one (hpl.subset hw)
      ((isBigO_logDeriv_tac hD.angles (h.isSolution t ht)).sub
        (((hP 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ))
  · intro k hk
    match k with
    | 0 => rw [defectCoeff_zero, h0]; simp [coeff₃]
    | 1 =>
      rw [defectCoeff_one, h0]
      simp only [coeff₃, Matrix.one_mul, Matrix.mul_one, tacU₀, derivCoeff]
      abel

/-- **The Lax equation in `t`.** -/
theorem lax_t (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 2) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    ∀ z ∈ (tacData φ₁ φ₂).contourᶜ, HasDerivAt (fun t ↦ Ψ t z)
      ((z • tacB r₁ r₂ g₁ g₂ g₃ t + tacV₀ r₁ r₂ g₁ g₂ g₃ C t) * Ψ t z) t := by
  have hR := hD.isLaxProblem
  have h0 : C 0 t = 1 := h.coeff_zero hR ht
  refine IsSolutionFamily.lax_s h hR (fun _ _ ↦ tacRHP_localBehavior _ _ _ _ _ _) ht (d := 1)
    (P := fun z : ℂ ↦ z • tacB r₁ r₂ g₁ g₂ g₃ t + tacV₀ r₁ r₂ g₁ g₂ g₃ C t) (by fun_prop)
    (expansion_lin inf_le_left _ _ _) (expansion_Qs inf_le_left _ t) (by omega) ?_
  intro k hk
  match k with
  | 0 => rw [defectCoeff_zero, h0]; simp [coeff₃]
  | 1 =>
    rw [defectCoeff_one, h0, h.deriv_coeff_zero hR ht]
    simp only [coeff₃, Matrix.one_mul, Matrix.mul_one, tacV₀]
    abel

/-- The relation of the order `ζ⁻¹`. -/
theorem coeff_two (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    tacQ₁ (s₁ t) (s₂ t) + C 1 t * tacA r₁ r₂ s₁ s₂ τ t +
      (C 2 t * tacL r₁ r₂ - tacL r₁ r₂ * C 2 t) - tacU₀ r₁ r₂ s₁ s₂ τ C t * C 1 t = 0 := by
  have hR := hD.isLaxProblem
  have h0 : C 0 t = 1 := h.coeff_zero hR ht
  have h2 := IsSolutionFamily.coeff_z h (d := 1) hR ht (expansion_lin inf_le_left _ _ _)
    (expansion_Q inf_le_left _ t) (lax_z h hD ht) 2 (by omega)
  rw [defectCoeff_two, h0] at h2
  simp only [coeff₃, Matrix.one_mul, Matrix.mul_one, derivCoeff] at h2
  rw [← h2]
  simp
  abel

/-- The relation of the order `ζ` in the compatibility condition. -/
theorem tacB_comm_tacU₀ : tacB r₁ r₂ g₁ g₂ g₃ t * tacU₀ r₁ r₂ s₁ s₂ τ C t -
      tacU₀ r₁ r₂ s₁ s₂ τ C t * tacB r₁ r₂ g₁ g₂ g₃ t +
      (tacV₀ r₁ r₂ g₁ g₂ g₃ C t * tacL r₁ r₂ - tacL r₁ r₂ * tacV₀ r₁ r₂ g₁ g₂ g₃ C t) = 0 := by
  have e1 := tacL_comm_tacB (r₁ := r₁) (r₂ := r₂) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) (t := t)
  have e2 := tacB_comm_tacA (r₁ := r₁) (r₂ := r₂) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) (t := t)
    (s₁ := s₁) (s₂ := s₂) (τ := τ)
  rw [tacU₀, tacV₀]
  generalize tacB r₁ r₂ g₁ g₂ g₃ t = B at *
  generalize tacA r₁ r₂ s₁ s₂ τ t = A at *
  generalize tacP₀ (g₁ t) (g₂ t) = P at *
  generalize tacL r₁ r₂ = L at *
  generalize C 1 t = M
  calc _ = (B * A - A * B) + (P * L - L * P) + (M * (B * L) - M * (L * B)) +
        ((L * B) * M - (B * L) * M) := by noncomm_ring
    _ = 0 := by rw [e1, e2]; abel

/-- **The compatibility condition** `U₀' = P + [V₀, U₀]`. -/
theorem hasDerivAt_U (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 2) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    HasDerivAt (tacU₀ r₁ r₂ s₁ s₂ τ C) (tacB r₁ r₂ g₁ g₂ g₃ t +
      (tacV₀ r₁ r₂ g₁ g₂ g₃ C t * tacU₀ r₁ r₂ s₁ s₂ τ C t -
        tacU₀ r₁ r₂ s₁ s₂ τ C t * tacV₀ r₁ r₂ g₁ g₂ g₃ C t)) t := by
  have hR := hD.isLaxProblem
  have hB : ∀ z, HasDerivAt (fun z ↦ z • tacB r₁ r₂ g₁ g₂ g₃ t + tacV₀ r₁ r₂ g₁ g₂ g₃ C t)
      (tacB r₁ r₂ g₁ g₂ g₃ t) z := fun z ↦ by
    have h1 : HasDerivAt (fun z : ℂ ↦ z • tacB r₁ r₂ g₁ g₂ g₃ t)
        ((1 : ℂ) • tacB r₁ r₂ g₁ g₂ g₃ t) z := (hasDerivAt_id' z).smul_const _
    exact (h1.add_const (tacV₀ r₁ r₂ g₁ g₂ g₃ C t)).congr_deriv (one_smul _ _)
  have h1 := h.compatibility hR ht (A := fun t z ↦ z • tacL r₁ r₂ + tacU₀ r₁ r₂ s₁ s₂ τ C t)
    (fun t ht ↦ lax_z h hD ht) (lax_t h hD ht) fun z ↦ (hB z).differentiableAt
  have := hR.neBot ht
  obtain ⟨z, hz⟩ := h1.exists
  rw [(hB z).deriv] at hz
  have h2 := (hz.sub_const (z • tacL r₁ r₂)).congr_of_eventuallyEq
    (f₁ := tacU₀ r₁ r₂ s₁ s₂ τ C) (.of_forall fun t ↦ by simp)
  refine h2.congr_deriv ?_
  have e1 := tacL_comm_tacB (r₁ := r₁) (r₂ := r₂) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) (t := t)
  have e3 := tacB_comm_tacU₀ (r₁ := r₁) (r₂ := r₂) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) (t := t)
    (s₁ := s₁) (s₂ := s₂) (τ := τ) (C := C)
  generalize tacB r₁ r₂ g₁ g₂ g₃ t = B at *
  generalize tacV₀ r₁ r₂ g₁ g₂ g₃ C t = V at *
  generalize tacU₀ r₁ r₂ s₁ s₂ τ C t = W at *
  generalize tacL r₁ r₂ = L at *
  have e4 : (z • B + V) * (z • L + W) - (z • L + W) * (z • B + V) =
      z ^ 2 • (B * L - L * B) + z • (B * W - W * B + (V * L - L * V)) + (V * W - W * V) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
      smul_smul, pow_two]
    abel
  rw [add_sub_assoc, e4, e1, e3, sub_self, smul_zero, smul_zero, zero_add, zero_add]

end IsTacFamily

end RiemannHilbert
