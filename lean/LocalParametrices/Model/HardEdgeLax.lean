module

public import LocalParametrices.Model.HardEdge
public import LocalParametrices.Model.TacnodeTrace

/-!
# The Lax pair of the hard-edge tacnode problem

The parameters `s₁, s₂, τ` move along a holomorphic curve, as for the tacnode problem.

* `htac_exists_residue`: `Ψ' Ψ⁻¹` has a simple pole at the origin, and its residue is conjugate to
  `ν diag (1, 1, -1, -1)`.
* `htac_residue_symm`: for `r₁ = r₂` and `s₁ = s₂` the residue is `ν S_J`.
* `IsHtacFamily`: a holomorphic family of solutions, with an expansion at infinity.
* `IsHtacFamily.lax_z`: `∂_ζ Ψ = (ζ L + U₀ + ζ⁻¹ X) Ψ`.
* `IsHtacFamily.lax_t`: `∂_t Ψ = (ζ P + V₀) Ψ`.
* `IsHtacFamily.compatibility`: `U₀' = P + [P, X] + [V₀, U₀]` and `X' = [V₀, X]`.
* `IsHtacFamily.trace_four`: a relation from the trace of the fourth power.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {φ₁ φ₂ r₁ r₂ : ℝ} {ν c : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ}

/-! ### The residue at the origin -/

theorem hasDerivAt_htacPow (ℓ : ℂ) : HasDerivAt (htacPow ν c)
    (tacBlock !![ν, c * exp (2 * ν * ℓ); 0, -ν] !![ν, c * exp (2 * ν * ℓ); 0, -ν] *
      htacPow ν c ℓ) ℓ := by
  rw [htacPow, tacBlock_mul]
  exact hasDerivAt_tacBlock (hasDerivAt_logPow ℓ) (hasDerivAt_logPow ℓ)

theorem tacBlock_smul_add (a : ℂ) (X Y X' Y' : Matrix (Fin 2) (Fin 2) ℂ) :
    a • tacBlock X Y + tacBlock X' Y' = tacBlock (a • X + X') (a • Y + Y') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tacBlock]

theorem tacBlock_diag (ν : ℂ) : tacBlock !![ν, 0; 0, -ν] !![ν, 0; 0, -ν] = ν • tacSC := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tacBlock, tacSC, pauli₃]

/-- **The residue at the origin.** -/
theorem htac_exists_residue (hφ : IsTacAngles φ₁ φ₂) (hA : A.det = 1)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) {s₁ s₂ l : ℂ} {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hΨ : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution Ψ) :
    ∃ T : Matrix (Fin 4) (Fin 4) ℂ, T.det = 1 ∧
      Tendsto (fun z ↦ Ψ z * (htacLocal φ₁ φ₂ ν c A z)⁻¹) (𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0) (𝓝 T) ∧
      (fun z ↦ deriv Ψ z * (Ψ z)⁻¹ - z⁻¹ • (T * (ν • tacSC) * T⁻¹))
        =O[𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
  have hpl := (htacData φ₁ φ₂ ν).isPiecewiseLinear hφ.sector.disjoint
  have hb : (htacData φ₁ φ₂ ν).basePoints = {0} :=
    basePoints_of_angles (θ := tacAngle φ₁ φ₂) fun _ ↦ rfl
  obtain ⟨Λ, h1, h2⟩ := logPow_pole_diag (S := (htacData φ₁ φ₂ ν).contourᶜ)
    (fun z hz ↦ (htac_mem_slitPlane hφ hz).1) hν
  obtain ⟨T, hT, h3, h4⟩ := HasLocalForm.exists_residue_tendsto (K := ν • tacSC)
    (Λ := fun z ↦ tacBlock (Λ z) (Λ z)) hΨ.localBehavior hpl.isClosed.isOpen_compl
    (hpl.subset (by rw [hb]; rfl)) hpl.dense_compl (.of_forall fun z ↦ det_htacLocal hA z)
    (by filter_upwards [self_mem_nhdsWithin] with z hz using htac_det_eq_one hφ hA hΨ z hz)
    (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h5 := hasDerivAt_sectorForm hφ.sector (D := htacData φ₁ φ₂ ν) (fun _ ↦ rfl)
        (hasDerivAt_htacPow (ν := ν) (c := c)) (fun k ↦ A * partialProd (htacJump ν) k) hz
      refine h5.congr_deriv ?_
      have e : z⁻¹ • tacBlock !![ν, c * exp (2 * ν * log z); 0, -ν]
          !![ν, c * exp (2 * ν * log z); 0, -ν] =
          (z - 0)⁻¹ • (ν • tacSC) + tacBlock (Λ z) (Λ z) := by
        rw [sub_zero, ← tacBlock_diag, tacBlock_smul_add, ← h1 z hz]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [tacBlock]
      rw [e]; rfl)
    (isBigO_tacBlock h2 h2)
  simp only [sub_zero] at h4
  exact ⟨T, hT, h3, h4⟩

/-- **The residue in the symmetric case** `r₁ = r₂`, `s₁ = s₂`. -/
theorem htac_residue_symm (hφ : IsTacAngles φ₁ φ₂) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) {r : ℝ} {s l : ℂ} {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hΨ : (htacRHP φ₁ φ₂ r r ν c A s s l).IsSolution Ψ) :
    (fun z ↦ deriv Ψ z * (Ψ z)⁻¹ - z⁻¹ • (ν • tacSJ))
      =O[𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
  obtain ⟨T, hT, h1, h2⟩ := htac_exists_residue hφ hA.det hν hΨ
  have hu : IsUnit T.det := by rw [hT]; exact isUnit_one
  have hpl := (htacData φ₁ φ₂ ν).isPiecewiseLinear hφ.sector.disjoint
  have : (𝓝[(htacData φ₁ φ₂ ν).contourᶜ] (0 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hpl.dense_compl 0)
  have hinv : (tacSC)⁻¹ = tacSC := Matrix.inv_eq_right_inv tacSC_mul_self
  have hinv' : (tacSJ)⁻¹ = tacSJ := Matrix.inv_eq_right_inv tacSJ_mul_self
  have h3 : T = tacSJ * T * tacSC := by
    have h4 := ((h1.comp (tendsto_neg_htac)).const_mul tacSJ).mul_const tacSC
    refine tendsto_nhds_unique h1 (h4.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h5 := htac_unique hφ hA.det (htac_isSolution_neg hφ hA hΨ) hΨ hz
    have h6 : (htacLocal φ₁ φ₂ ν c A z)⁻¹ =
        tacSJ * (htacLocal φ₁ φ₂ ν c A (-z))⁻¹ * tacSC := by
      have h7 := congrArg (fun X ↦ X⁻¹) (htacLocal_neg hφ hA hz)
      simp only [Matrix.mul_inv_rev, hinv, hinv'] at h7
      rw [h7, Matrix.mul_assoc, tacSC_mul_self, Matrix.mul_one]
    beta_reduce at h5
    rw [← h5, h6]
    simp only [Function.comp, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc tacSJ tacSJ, tacSJ_mul_self, Matrix.one_mul]
  have h4 : T * tacSC * T⁻¹ = tacSJ := by
    have h5 : T * tacSC = tacSJ * T := by
      nth_rw 1 [h3]
      rw [Matrix.mul_assoc, tacSC_mul_self, Matrix.mul_one]
    rw [h5, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rwa [Matrix.mul_smul, Matrix.smul_mul, h4] at h2

/-! ### The conditions for the Lax pair -/

theorem htacJump_support {k : Fin 10} {i j : Fin 4} (h4 : k ≠ 4) (h9 : k ≠ 9)
    (h : (htacJump ν k - 1) i j ≠ 0 ∨ ((htacJump ν k)⁻¹ - 1) i j ≠ 0) :
    (tacJump k - 1) i j ≠ 0 ∨ ((tacJump k)⁻¹ - 1) i j ≠ 0 := by
  have e : (htacJump ν k)⁻¹ - 1 = -(htacJump ν k - 1) := by
    have h : htacJump ν k * (1 - (htacJump ν k - 1)) = 1 := by
      ext i j
      fin_cases k <;> first
        | exact absurd rfl h4
        | exact absurd rfl h9
        | (fin_cases i <;> fin_cases j <;>
            simp [htacJump, htacJumpAux, Matrix.mul_apply, Fin.sum_univ_four])
    rw [Matrix.inv_eq_right_inv h]; abel
  rw [e, Matrix.neg_apply, neg_ne_zero, or_self] at h
  refine .inl fun h1 ↦ h ?_
  revert h1
  fin_cases k <;> first
    | exact absurd rfl h4
    | exact absurd rfl h9
    | (fin_cases i <;> fin_cases j <;> simp [htacJump, htacJumpAux, tacJump])

theorem htacJump_real : htacJump ν 4 = tacJump 4 ∧ htacJump ν 9 = tacJump 9 := by
  constructor <;> simp [htacJump, htacJumpAux, tacJump]

variable {s₁ s₂ τ g₁ g₂ g₃ : ℂ → ℂ} {t z : ℂ} {U : Set ℂ} {N : ℕ}

/-- The gauge conditions on the ten rays. -/
theorem exists_rayGauge_htac {l : ℂ → ℂ} (h : IsTacAngles φ₁ φ₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (t : ℂ) (N : ℝ) (k : Fin 10) : ∃ Rr Rl, RayGauge ((tacData φ₁ φ₂).ray k)
      (tacGauge (tacP r₁ s₁) (tacP r₂ s₂) l t) (htacJump ν k) 1 N Rr Rl := by
  by_cases h4 : k = 4
  · subst h4; rw [htacJump_real.1]; exact exists_rayGauge_tac h hr₁ hr₂ t N 4
  by_cases h9 : k = 9
  · subst h9; rw [htacJump_real.2]; exact exists_rayGauge_tac h hr₁ hr₂ t N 9
  obtain ⟨⟨h1, h2⟩, h3⟩ := tacAngle_off h h4 h9
  refine ⟨_, _, rayGauge_tacGauge (hasDerivAt_tacP r₁ s₁) (hasDerivAt_tacP r₂ s₂)
    (Ray.base_ofAngle _) ?_ N fun i j hij ↦
      tac_damped h hr₁ hr₂ h4 h9 i j (htacJump_support h4 h9 hij)⟩
  rw [Ray.dir_ofAngle, exp_ofReal_mul_I_im]
  exact fun h5 ↦ h3 ((Real.sin_eq_zero_iff_of_lt_of_lt h1 h2).1 h5)

/-- A holomorphic family of solutions of the hard-edge tacnode problem along the curve
`t ↦ (s₁ t, s₂ t, τ t)`, with an expansion with `N` terms at infinity. For `r₁ = r₂ = 1` the
parameter `τ` is the one of the chapter. -/
abbrev IsHtacFamily (φ₁ φ₂ r₁ r₂ : ℝ) (ν c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) (s₁ s₂ τ : ℂ → ℂ)
    (U : Set ℂ) (N : ℕ) (Ψ : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  IsSolutionFamily
    (fun t ↦ htacRHP φ₁ φ₂ r₁ r₂ ν c A (s₁ t) (s₂ t) ((r₁ ^ 2 + r₂ ^ 2) / 2 * τ t))
    (htacData φ₁ φ₂ ν) U N Ψ C

theorem htacRHP_rightFactor (a b l : ℂ) : (htacRHP φ₁ φ₂ r₁ r₂ ν c A a b l).rightFactor =
    (tacRHP φ₁ φ₂ r₁ r₂ a b l).rightFactor := rfl

theorem htacRHP_localBehavior (a₁ a₂ a₃ b₁ b₂ b₃ : ℂ) :
    (htacRHP φ₁ φ₂ r₁ r₂ ν c A a₁ a₂ a₃).localBehavior =
      (htacRHP φ₁ φ₂ r₁ r₂ ν c A b₁ b₂ b₃).localBehavior := rfl

theorem IsTacCurve.isLaxProblem_htac (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U)
    (hA : A.det = 1) :
    IsLaxProblem (fun t ↦ htacRHP φ₁ φ₂ r₁ r₂ ν c A (s₁ t) (s₂ t)
        ((r₁ ^ 2 + r₂ ^ 2) / 2 * τ t)) (htacData φ₁ φ₂ ν) (htacJump ν) U
      (tacQ (tacP r₁ s₁) (tacP r₂ s₂) (fun _ _ ↦ 2 / 3 * r₁) (fun _ _ ↦ 2 / 3 * r₂)
        fun t ↦ (r₁ ^ 2 + r₂ ^ 2) / 2 * τ t)
      (tacQs (fun t _ ↦ 2 * g₁ t) (fun t _ ↦ 2 * g₂ t) fun t ↦ (r₁ ^ 2 + r₂ ^ 2) / 2 * g₃ t) := by
  have h := hD.isLaxProblem
  have hφ := hD.angles
  refine ⟨hD.isOpen, fun _ ↦ rfl, fun t _ ↦ htac_admissible hφ hA _ _ _ _ _ _ _,
    .of_const (fun _ _ ↦ rfl) (det_htacJump ν), fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    JumpData.separated_of_base_zero (fun _ ↦ rfl) hφ.sector.disjoint 1, fun t _ N k ↦ ?_, ?_, ?_,
    ?_, ?_, fun t₀ ht₀ ↦ ?_⟩
  · simp only [htacRHP_rightFactor]
    rw [tacRHP_rightFactor (l := fun t ↦ (r₁ ^ 2 + r₂ ^ 2) / 2 * τ t)]
    exact exists_rayGauge_htac hφ hD.pos₁ hD.pos₂ t N k
  · simp only [htacRHP_rightFactor]; rw [htacData_contour]; exact h.det_rightFactor
  · simp only [htacRHP_rightFactor]; rw [htacData_contour]; exact h.hasDerivAt
  · simp only [htacRHP_rightFactor]; rw [htacData_contour]; exact h.hasDerivAt_param
  · simp only [htacRHP_rightFactor]; rw [htacData_contour]; exact h.continuousAt
  · simp only [htacRHP_rightFactor]; rw [htacData_contour]; exact h.ratio t₀ ht₀

namespace IsHtacFamily

variable {Ψ : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ} {C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ}

/-- **The Lax equation in `ζ`**, if `X` is the residue of `Ψ' Ψ⁻¹` at the origin. -/
theorem lax_z (h : IsHtacFamily φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ τ U (N + 2) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (hA : A.det = 1) (ht : t ∈ U)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : (fun z ↦ deriv (Ψ t) z * (Ψ t z)⁻¹ - z⁻¹ • X)
      =O[𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0] fun _ ↦ (1 : ℝ)) :
    ∀ z ∈ (htacData φ₁ φ₂ ν).contourᶜ,
      HasDerivAt (Ψ t) ((z • tacL r₁ r₂ + tacU₀ r₁ r₂ s₁ s₂ τ C t + z⁻¹ • X) * Ψ t z) z := by
  have hR := hD.isLaxProblem_htac (ν := ν) (c := c) hA
  have h0 : C 0 t = 1 := h.coeff_zero hR ht
  have hb : (htacData φ₁ φ₂ ν).basePoints = {0} :=
    basePoints_of_angles (θ := tacAngle φ₁ φ₂) fun _ ↦ rfl
  have hpl := (htacData φ₁ φ₂ ν).isPiecewiseLinear hD.angles.sector.disjoint
  refine IsSolutionFamily.lax_z h hR ht (d := 1)
    (P := fun z ↦ z • tacL r₁ r₂ + tacU₀ r₁ r₂ s₁ s₂ τ C t + z⁻¹ • X) ?_ ?_
    (.of_laurent inf_le_left _ (.of_forall fun z ↦ rfl)) (IsTacFamily.expansion_Q inf_le_left _ t)
    (by omega) ?_
  · rw [hb]
    intro z hz
    have : DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹) z := differentiableAt_inv hz
    exact ((((differentiableAt_id.smul_const _).add_const _).add
      (this.smul_const X))).differentiableWithinAt
  · intro w hw
    obtain rfl : w = 0 := by rwa [hb] at hw
    have : (𝓝[(htacData φ₁ φ₂ ν).contourᶜ] (0 : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hpl.dense_compl 0)
    have h2 : ContinuousAt (fun z : ℂ ↦ z • tacL r₁ r₂ + tacU₀ r₁ r₂ s₁ s₂ τ C t) 0 := by fun_prop
    refine .of_isBigO_one (hpl.subset hw) ((hX.sub
      ((h2.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ)).congr_left fun z ↦ ?_)
    abel
  · intro k hk
    match k with
    | 0 => rw [defectCoeff_zero, h0]; simp [coeff₃]
    | 1 =>
      rw [defectCoeff_one, h0]
      simp only [coeff₃, Matrix.one_mul, Matrix.mul_one, tacU₀, derivCoeff]
      abel

/-- The relation of the order `ζ⁻¹`. -/
theorem coeff_two (h : IsHtacFamily φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (hA : A.det = 1) (ht : t ∈ U)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : (fun z ↦ deriv (Ψ t) z * (Ψ t z)⁻¹ - z⁻¹ • X)
      =O[𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0] fun _ ↦ (1 : ℝ)) :
    tacQ₁ (s₁ t) (s₂ t) + C 1 t * tacA r₁ r₂ s₁ s₂ τ t +
      (C 2 t * tacL r₁ r₂ - tacL r₁ r₂ * C 2 t) - tacU₀ r₁ r₂ s₁ s₂ τ C t * C 1 t = X := by
  have hR := hD.isLaxProblem_htac (ν := ν) (c := c) hA
  have h0 : C 0 t = 1 := h.coeff_zero hR ht
  have h2 := IsSolutionFamily.coeff_z h (d := 1) hR ht
    (.of_laurent inf_le_left _ (.of_forall fun z ↦ rfl)) (IsTacFamily.expansion_Q inf_le_left _ t)
    (lax_z h hD hA ht hX) 2 (by omega)
  rw [defectCoeff_two, h0] at h2
  simp only [coeff₃, Matrix.one_mul, Matrix.mul_one, derivCoeff, CharP.cast_eq_zero, neg_zero,
    zero_smul, zero_add] at h2
  rw [← sub_eq_zero, ← h2]
  abel

/-- **The Lax equation in `t`.** -/
theorem lax_t (h : IsHtacFamily φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ τ U (N + 2) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (hA : A.det = 1) (ht : t ∈ U) :
    ∀ z ∈ (htacData φ₁ φ₂ ν).contourᶜ, HasDerivAt (fun t ↦ Ψ t z)
      ((z • tacB r₁ r₂ g₁ g₂ g₃ t + tacV₀ r₁ r₂ g₁ g₂ g₃ C t) * Ψ t z) t := by
  have hR := hD.isLaxProblem_htac (ν := ν) (c := c) hA
  have h0 : C 0 t = 1 := h.coeff_zero hR ht
  refine IsSolutionFamily.lax_s h hR (fun _ _ ↦ htacRHP_localBehavior _ _ _ _ _ _) ht (d := 1)
    (P := fun z : ℂ ↦ z • tacB r₁ r₂ g₁ g₂ g₃ t + tacV₀ r₁ r₂ g₁ g₂ g₃ C t) (by fun_prop)
    (IsTacFamily.expansion_lin inf_le_left _ _ _) (IsTacFamily.expansion_Qs inf_le_left _ t)
    (by omega) ?_
  intro k hk
  match k with
  | 0 => rw [defectCoeff_zero, h0]; simp [coeff₃]
  | 1 =>
    rw [defectCoeff_one, h0, h.deriv_coeff_zero hR ht]
    simp only [coeff₃, Matrix.one_mul, Matrix.mul_one, tacV₀]
    abel

/-- **The compatibility condition.** -/
theorem compatibility (h : IsHtacFamily φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ τ U (N + 2) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (hA : A.det = 1) (ht : t ∈ U)
    {X : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hX : ∀ t ∈ U, (fun z ↦ deriv (Ψ t) z * (Ψ t z)⁻¹ - z⁻¹ • X t)
      =O[𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0] fun _ ↦ (1 : ℝ)) :
    HasDerivAt (tacU₀ r₁ r₂ s₁ s₂ τ C) (tacB r₁ r₂ g₁ g₂ g₃ t +
        (tacB r₁ r₂ g₁ g₂ g₃ t * X t - X t * tacB r₁ r₂ g₁ g₂ g₃ t) +
        (tacV₀ r₁ r₂ g₁ g₂ g₃ C t * tacU₀ r₁ r₂ s₁ s₂ τ C t -
          tacU₀ r₁ r₂ s₁ s₂ τ C t * tacV₀ r₁ r₂ g₁ g₂ g₃ C t)) t ∧
      HasDerivAt X (tacV₀ r₁ r₂ g₁ g₂ g₃ C t * X t - X t * tacV₀ r₁ r₂ g₁ g₂ g₃ C t) t := by
  have hR := hD.isLaxProblem_htac (ν := ν) (c := c) hA
  have hB : ∀ z, HasDerivAt (fun z ↦ z • tacB r₁ r₂ g₁ g₂ g₃ t + tacV₀ r₁ r₂ g₁ g₂ g₃ C t)
      (tacB r₁ r₂ g₁ g₂ g₃ t) z := fun z ↦ by
    have h1 : HasDerivAt (fun z : ℂ ↦ z • tacB r₁ r₂ g₁ g₂ g₃ t)
        ((1 : ℂ) • tacB r₁ r₂ g₁ g₂ g₃ t) z := (hasDerivAt_id' z).smul_const _
    exact (h1.add_const (tacV₀ r₁ r₂ g₁ g₂ g₃ C t)).congr_deriv (one_smul _ _)
  have h1 := IsSolutionFamily.compatibility h hR ht
    (A := fun t z ↦ z • tacL r₁ r₂ + tacU₀ r₁ r₂ s₁ s₂ τ C t + z⁻¹ • X t)
    (fun t ht ↦ lax_z h hD hA ht (hX t ht)) (lax_t h hD hA ht) fun z ↦ (hB z).differentiableAt
  have := hR.neBot ht
  refine hasDerivAt_of_laurent (l := cobounded ℂ ⊓ 𝓟 (htacData φ₁ φ₂ ν).contourᶜ) inf_le_left ?_
  have hoff : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (htacData φ₁ φ₂ ν).contourᶜ, z ≠ 0 :=
    (eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left
  filter_upwards [h1, hoff] with z hz hz0
  rw [(hB z).deriv] at hz
  have h2 := hz.sub (hasDerivAt_const t (z • tacL r₁ r₂))
  refine (h2.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply]; abel
  rw [sub_zero]
  have e1 := tacL_comm_tacB (r₁ := r₁) (r₂ := r₂) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) (t := t)
  have e3 := IsTacFamily.tacB_comm_tacU₀ (r₁ := r₁) (r₂ := r₂) (s₁ := s₁) (s₂ := s₂) (τ := τ)
    (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) (C := C) (t := t)
  generalize tacB r₁ r₂ g₁ g₂ g₃ t = B at *
  generalize tacV₀ r₁ r₂ g₁ g₂ g₃ C t = V at *
  generalize tacU₀ r₁ r₂ s₁ s₂ τ C t = W at *
  generalize tacL r₁ r₂ = L at *
  have e4 : (z • B + V) * (z • L + W + z⁻¹ • X t) - (z • L + W + z⁻¹ • X t) * (z • B + V) =
      z ^ 2 • (B * L - L * B) + z • (B * W - W * B + (V * L - L * V)) +
        (z * z⁻¹) • (B * X t - X t * B) + (V * W - W * V) + z⁻¹ • (V * X t - X t * V) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  rw [add_sub_assoc, e4, e1, e3, sub_self, smul_zero, smul_zero, zero_add, zero_add,
    mul_inv_cancel₀ hz0, one_smul]
  abel

end IsHtacFamily

/-! ### The trace of the fourth power -/

/-- The constant term of the trace of the fourth power. -/
theorem trace_four_laurent {m : Type*} [Fintype m] [DecidableEq m] {F : Filter ℂ} [F.NeBot]
    (hl : F ≤ cobounded ℂ) {L W X A B M : Matrix m m ℂ} (hL2 : L * L = 0) {e : ℂ → Matrix m m ℂ}
    (he : Tendsto e F (𝓝 (-M))) (hcj : ∀ᶠ z in F, ∃ g : Matrix m m ℂ, IsUnit g.det ∧
      (z • L + W + z⁻¹ • X) * g = g * ((z • L + A + z⁻¹ • B) + (z ^ 2)⁻¹ • e z)) :
    ((W * W + (L * X + X * L)) * (W * W + (L * X + X * L))).trace +
      2 * ((L * W + W * L) * (W * X + X * W)).trace =
      ((A * A + (L * B + B * L)) * (A * A + (L * B + B * L))).trace +
        2 * ((L * A + A * L) * (A * B + B * A)).trace -
        4 * (M * (L * (L * A + A * L))).trace := by
  have h1 := (tendsto_trace_laurent (P := fun z ↦ z • L + W + z⁻¹ • X) hl hL2 he hcj).2
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) F (𝓝 0) := tendsto_inv₀_cobounded.mono_left hl
  have e2 := fun (A B : Matrix m m ℂ) {z : ℂ} (hz : z ≠ 0) ↦ laurent_sq (A := A) (B := B) hL2 hz
  have h2 := h1.add (((hinv.mul_const (2 * ((L * A + A * L) * (B * B)).trace +
      2 * ((A * A + (L * B + B * L)) * (A * B + B * A)).trace -
      (2 * ((L * W + W * L) * (X * X)).trace +
        2 * ((W * W + (L * X + X * L)) * (W * X + X * W)).trace))).add
    ((hinv.mul hinv).mul_const (((A * B + B * A) * (A * B + B * A)).trace +
      2 * ((A * A + (L * B + B * L)) * (B * B)).trace - (((W * X + X * W) * (W * X + X * W)).trace +
        2 * ((W * W + (L * X + X * L)) * (X * X)).trace)))).add
    ((((hinv.mul hinv).mul hinv).mul_const (2 * ((A * B + B * A) * (B * B)).trace -
        2 * ((W * X + X * W) * (X * X)).trace)).add
      (((hinv.mul hinv).mul (hinv.mul hinv)).mul_const
        ((B * B * (B * B)).trace - (X * X * (X * X)).trace))))
  simp only [zero_mul, add_zero] at h2
  have h3 := (coeff_of_tendsto hl 2 (coeffs [
    ((W * W + (L * X + X * L)) * (W * W + (L * X + X * L))).trace +
      2 * ((L * W + W * L) * (W * X + X * W)).trace -
      ((A * A + (L * B + B * L)) * (A * A + (L * B + B * L))).trace -
        2 * ((L * A + A * L) * (A * B + B * A)).trace,
    2 * ((L * W + W * L) * (W * W + (L * X + X * L))).trace -
      2 * ((L * A + A * L) * (A * A + (L * B + B * L))).trace,
    ((L * W + W * L) * (L * W + W * L)).trace -
      ((L * A + A * L) * (L * A + A * L)).trace]) (h2.congr' ?_)).1
  · simp only [coeffs_zero] at h3
    linear_combination h3
  · filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono hl] with z hz
    rw [e2 W X hz, e2 A B hz]
    generalize L * W + W * L = k₁
    generalize L * A + A * L = k₂
    generalize W * W + (L * X + X * L) = n₁
    generalize A * A + (L * B + B * L) = n₂
    generalize W * X + X * W = o₁
    generalize A * B + B * A = o₂
    generalize X * X = x₁
    generalize B * B = x₂
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm n₁ k₁, Matrix.trace_mul_comm o₁ k₁,
      Matrix.trace_mul_comm x₁ k₁, Matrix.trace_mul_comm o₁ n₁, Matrix.trace_mul_comm x₁ n₁,
      Matrix.trace_mul_comm x₁ o₁, Matrix.trace_mul_comm n₂ k₂, Matrix.trace_mul_comm o₂ k₂,
      Matrix.trace_mul_comm x₂ k₂, Matrix.trace_mul_comm o₂ n₂, Matrix.trace_mul_comm x₂ n₂,
      Matrix.trace_mul_comm x₂ o₂,
      Finset.sum_range_succ, Finset.sum_range_zero, coeffs, List.getD]
    simp
    field_simp
    ring

/-- **The trace identity** for the hard-edge tacnode problem. -/
theorem IsHtacFamily.trace_four {Ψ : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsHtacFamily φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (hA : A.det = 1) (ht : t ∈ U)
    {X L W A₀ B : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : (fun z ↦ deriv (Ψ t) z * (Ψ t z)⁻¹ - z⁻¹ • X)
      =O[𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0] fun _ ↦ (1 : ℝ))
    (hL : L = tacL r₁ r₂) (hW : W = tacU₀ r₁ r₂ s₁ s₂ τ C t) (hA₀ : A₀ = tacA r₁ r₂ s₁ s₂ τ t)
    (hB : B = tacQ₁ (s₁ t) (s₂ t)) :
    ((W * W + (L * X + X * L)) * (W * W + (L * X + X * L))).trace +
      2 * ((L * W + W * L) * (W * X + X * W)).trace =
      ((A₀ * A₀ + (L * B + B * L)) * (A₀ * A₀ + (L * B + B * L))).trace +
        2 * ((L * A₀ + A₀ * L) * (A₀ * B + B * A₀)).trace -
        4 * (C 1 t * (L * (L * A₀ + A₀ * L))).trace := by
  have hR := hD.isLaxProblem_htac (ν := ν) (c := c) hA
  have := hR.neBot ht
  obtain ⟨e, he, hconj⟩ := IsSolutionFamily.exists_conj h hR ht (lax_z h hD hA ht hX)
  refine trace_four_laurent inf_le_left (by rw [hL, tacL_mul_self]) he ?_
  filter_upwards [hconj, (eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left]
    with z ⟨g, hg, h1⟩ hz
  refine ⟨g, hg, ?_⟩
  rw [tacQ_laurent hz] at h1
  rw [hL, hW, hA₀, hB]
  exact h1

end RiemannHilbert
