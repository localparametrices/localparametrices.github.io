module

public import LocalParametrices.Model.PainleveIII

/-!
# The Lax pair of the hard-edge Painlevé III parametrix

* `IsPIIIFamily`: a holomorphic family of solutions, whose expansions at infinity and at the origin
  are locally uniform in `s`. Its existence is a hypothesis.
* `IsPIIIFamily.lax_s`, `IsPIIIFamily.lax_zeta`: `∂_s Ψ = B Ψ` and `∂_ζ Ψ = A Ψ` with
  `A = [[0, 0], [i, 0]] + A₁ / ζ + A₂ / ζ²` and `B = -A₂ / (s ζ)`, where `A₁` and `A₂` are given by
  the coefficient `Ψ₁` of `1 / ζ` at infinity.
* `IsPIIIFamily.det_A₂`, `IsPIIIFamily.trace_A₂`: `det A₂ = -s² / 4` and `tr A₂ = 0`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {α β s : ℂ} {E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ} {N : ℕ}
  {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {Q : ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- A holomorphic family of solutions of the model problem, `s ∈ U`. -/
structure IsPIIIFamily (α β : ℂ) (E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) (N : ℕ)
    (Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (Q : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  isOpen : IsOpen U
  ne_zero : ∀ s ∈ U, s ≠ 0
  isData : ∀ s ∈ U, IsPIIIData α β E s
  family : IsSolutionFamily (piiiRHP α β E) (piiiJumpData α) U (N + 2) Ψ C
  origin : ∀ s ∈ U, HasEssExpansion (piiiJumpData α) (piiiForm β E) Ψ Q s

/-- The leading term of `A`. -/
noncomputable def piiiLead : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; I, 0]

/-- The residue `A₁` of `A`. -/
noncomputable def piiiA₁ (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(1 / 4) + I * C 1 s 0 1, -I; -(2 * I * C 1 s 0 0), 1 / 4 - I * C 1 s 0 1]

/-- The coefficient `A₂` of `ζ ^ (-2)` in `A`. -/
noncomputable def piiiA₂ (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := -s • deriv (C 1) s

/-- The matrix `A` of `∂_ζ Ψ = A Ψ`. -/
noncomputable def piiiA (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := piiiLead + ζ⁻¹ • piiiA₁ C s + (ζ ^ 2)⁻¹ • piiiA₂ C s

/-- The matrix `B` of `∂_s Ψ = B Ψ`. -/
noncomputable def piiiB (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := -(s * ζ)⁻¹ • piiiA₂ C s

theorem piiiB_eq (hs : s ≠ 0) (ζ : ℂ) : piiiB C s ζ = ζ⁻¹ • deriv (C 1) s := by
  rw [piiiB, piiiA₂, smul_smul]
  congr 1
  rw [mul_inv]; field_simp

theorem sqrtQ_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) :
    HasExpansion l N (coeffs [piiiLead, !![-(1 / 4), -I; 0, 1 / 4]])
      fun z ↦ (z ^ 0)⁻¹ • sqrtQ (-2) 0 z := by
  refine .of_list hl N 0 _ (.of_forall fun z hz ↦ ?_)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Finset.sum_range_succ, coeffs, sqrtQ, piiiLead] <;> ring

theorem piiiA_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) :
    HasExpansion l N (coeffs [piiiLead, piiiA₁ C s, piiiA₂ C s])
      fun z ↦ (z ^ 0)⁻¹ • piiiA C s z := by
  refine .of_list hl N 0 _ (.of_forall fun z hz ↦ ?_)
  simp [Finset.sum_range_succ, coeffs, piiiA]

namespace IsPIIIFamily

variable (h : IsPIIIFamily α β E U N Ψ C Q)
include h

theorem isLaxProblem (hs : s ∈ U) : IsLaxProblem (piiiRHP α β E) (piiiJumpData α) (piiiJump α) U
    (fun _ ζ ↦ sqrtQ (-2) 0 ζ) fun _ ζ ↦ sqrtQs 0 ζ :=
  piii_isLaxProblem (h.isData s hs).det_E h.isOpen

theorem det_eq_one (hs : s ∈ U) : ∀ ζ ∈ (piiiJumpData α).contourᶜ, (Ψ s ζ).det = 1 :=
  h.family.det_eq_one (h.isLaxProblem hs) hs

theorem mem_nhds (hs : s ∈ U) : ∀ᶠ t in 𝓝 s, t ∈ U := h.isOpen.mem_nhds hs

theorem coeff_zero (hs : s ∈ U) : C 0 s = 1 :=
  h.family.coeff_zero (N := N + 1) (h.isLaxProblem hs) hs

theorem coeff_trace (hs : s ∈ U) : C 1 s 1 1 = -C 1 s 0 0 :=
  h.family.coeff_trace (h.isLaxProblem hs) hs

theorem differentiableAt_coeff (hs : s ∈ U) {k : ℕ} (hk : k < N + 2) :
    DifferentiableAt ℂ (C k) s :=
  h.family.differentiableAt_coeff (h.isLaxProblem hs) hs hk

/-- `Ψ R⁻¹` is bounded at infinity, and so is its inverse. -/
theorem isBigO_inv (hs : s ∈ U) :
    (fun ζ ↦ (Ψ s ζ * (sqrtGauge (fun _ _ ↦ -2) 0 ζ)⁻¹)⁻¹)
      =O[cobounded ℂ ⊓ 𝓟 (piiiJumpData α).contourᶜ] fun _ ↦ (1 : ℝ) := by
  have h1 := h.family.tendsto_one (h.isLaxProblem hs) hs
  refine (((ModelRHP.differentiable_adjugate.continuous.tendsto _).comp h1).isBigO_one ℝ).congr' ?_
    .rfl
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
  have h2 : (Ψ s ζ * (sqrtGauge (fun _ _ ↦ -2) 0 ζ)⁻¹).det = 1 := by
    rw [Matrix.det_mul, h.det_eq_one hs ζ hζ, Matrix.det_nonsing_inv,
      det_sqrtGauge (slitPlane_ne_zero (piii_mem_slitPlane hζ)), Ring.inverse_one, one_mul]
  rw [Matrix.inv_def, h2, Ring.inverse_one, one_smul]; rfl

omit h in
theorem hasDerivAt_data (s : ℂ) (i : Fin 2) :
    HasDerivAt (fun s ↦ (![-(s / 2), s / 2] : Fin 2 → ℂ) i) ((![-(1 / 2), 1 / 2] : Fin 2 → ℂ) i)
      s := by
  have h1 : HasDerivAt (fun s : ℂ ↦ s / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
  fin_cases i
  · exact h1.neg
  · exact h1

/-- **The equation in `s`**, and the relation between the expansions at infinity and at zero. -/
theorem lax_s_aux (hs : s ∈ U) :
    (∀ ζ ∈ (piiiJumpData α).contourᶜ,
      HasDerivAt (fun s ↦ Ψ s ζ) (ζ⁻¹ • deriv (C 1) s * Ψ s ζ) s) ∧
    deriv (C 1) s = Q s * Matrix.diagonal ![-(1 / 2), 1 / 2] * (Q s)⁻¹ := by
  have hR := h.isLaxProblem hs
  have hd : ∀ᶠ t in 𝓝 s, ∀ ζ ∈ (piiiJumpData α).contourᶜ,
      DifferentiableAt ℂ (fun t ↦ Ψ t ζ) t := by
    filter_upwards [h.mem_nhds hs] with t ht using h.family.differentiableAt t ht
  have hF : ∀ᶠ t in 𝓝 s, ∀ ζ, (piiiForm β E t ζ).det = 1 := by
    filter_upwards [h.mem_nhds hs] with t ht using det_piiiForm (h.isData t ht).det_E
  have hc : ∀ᶠ t in 𝓝 s, ∀ i, DifferentiableAt ℂ (fun s ↦ (![-(s / 2), s / 2] : Fin 2 → ℂ) i) t :=
    .of_forall fun t i ↦ (hasDerivAt_data t i).differentiableAt
  have h1 := h.det_eq_one hs
  have hzero := (h.origin s hs).isBigO_logDeriv_param piii_neBot piii_zero_mem hF hc
    (hasDerivAt_data s) hd h1
  have hb : (fun ζ : ℂ ↦ ‖ζ‖) =O[𝓝[(piiiJumpData α).contourᶜ] 0] fun _ ↦ (1 : ℝ) :=
    ((continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hinf : Tendsto (fun ζ ↦ ζ • (deriv (fun s ↦ Ψ s ζ) s * (Ψ s ζ)⁻¹))
      (cobounded ℂ ⊓ 𝓟 (piiiJumpData α).contourᶜ) (𝓝 (deriv (C 1) s)) := by
    have h2 := (h.family.expansion_s hR hs).mono (N' := 2) (by omega) inf_le_left
    have hne : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (piiiJumpData α).contourᶜ, z ≠ 0 := by
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      exact slitPlane_ne_zero (piii_mem_slitPlane hz)
    have h3 := (h2.unshift hne).tendsto (N := 0) inf_le_left
    have h4 := ((ModelRHP.differentiable_adjugate.continuous.tendsto _).comp
      (h.family.tendsto_one hR hs))
    have h5 := h3.mul h4
    rw [Matrix.adjugate_one, Matrix.mul_one] at h5
    refine h5.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    have hz1 : ((sqrtGauge (fun _ _ ↦ -2) 0) z).det = 1 :=
      det_sqrtGauge (slitPlane_ne_zero (piii_mem_slitPlane hz))
    have h6 := logDeriv_eq (z := s) (Ψ := fun s ↦ Ψ s z)
      (F := fun _ ↦ sqrtGauge (fun _ _ ↦ -2) 0 z) (Λ := 0)
      (h.family.differentiableAt s hs z hz).hasDerivAt
      (by rw [Matrix.zero_mul]; exact hasDerivAt_const _ _) hz1 (h1 z hz)
    have h7 : (Ψ s z * (sqrtGauge (fun _ _ ↦ -2) 0 z)⁻¹).det = 1 := by
      rw [Matrix.det_mul, h1 z hz, Matrix.det_nonsing_inv, hz1, Ring.inverse_one, one_mul]
    rw [h6, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      h.family.deriv_coeff_zero (N := N + 1) hR hs, sub_zero, Matrix.inv_def (Ψ s z * _), h7,
      Ring.inverse_one, one_smul, Matrix.smul_mul]
    rfl
  have key := hasDerivAt_param_of_smul piii_disjoint piii_basePoints (fun k _ ↦ det_piiiJump k)
    (by filter_upwards [h.mem_nhds hs] with t ht
        exact ⟨h.family.differentiableOn hR ht, h.family.hasJump hR ht⟩) h1 hd ?_
    ((h.origin s hs).exists_bound piii_neBot piii_zero_mem hF hc hd h1) ?_ hinf
  · refine ⟨key, ?_⟩
    have := piii_neBot (α := α)
    have h2 : Tendsto (fun ζ : ℂ ↦ ‖ζ‖) (𝓝[(piiiJumpData α).contourᶜ] 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    have h3 := hzero.trans_tendsto h2
    refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h3)
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have hu : IsUnit (Ψ s ζ).det := by rw [h1 ζ hζ]; exact isUnit_one
    have h0 : ζ ≠ 0 := slitPlane_ne_zero (piii_mem_slitPlane hζ)
    rw [(key ζ hζ).deriv, Matrix.mul_assoc (ζ⁻¹ • _), Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
      smul_smul, mul_inv_cancel₀ h0, one_smul]
  · refine HasUniformExpansion.exists_bound_mul_inv (R := fun _ ↦ sqrtGauge (fun _ _ ↦ -2) 0)
      (hR.neBot hs) (h.family.expansion s hs) h1 hd ?_ (.of_forall fun r ↦ ?_)
    · filter_upwards [(h.mem_nhds hs).prod_mk (mem_inf_of_right (mem_principal_self _))] with p hp
      exact ⟨det_sqrtGauge (slitPlane_ne_zero (piii_mem_slitPlane hp.2)), differentiableAt_const _⟩
    · refine ⟨‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖, .of_forall fun t z hz _ _ ↦ ?_⟩
      rw [Matrix.mul_nonsing_inv]
      rw [det_sqrtGauge (slitPlane_ne_zero (piii_mem_slitPlane hz))]; exact isUnit_one
  · exact ((hzero.trans hb).add (isBigO_const_const _ one_ne_zero _)).congr_left fun ζ ↦
      sub_add_cancel _ _

/-- **The equation in `s`**: `∂_s Ψ = B Ψ`. -/
theorem lax_s (hs : s ∈ U) : ∀ ζ ∈ (piiiJumpData α).contourᶜ,
    HasDerivAt (fun s ↦ Ψ s ζ) (piiiB C s ζ * Ψ s ζ) s := fun ζ hζ ↦ by
  rw [piiiB_eq (h.ne_zero s hs)]; exact (h.lax_s_aux hs).1 ζ hζ

theorem det_Q (hs : s ∈ U) : (Q s).det = 1 := by
  have := piii_neBot (α := α)
  refine (isBigO_conj_sub (Λ := fun _ ↦ 0) (Λ₀ := 0) nhdsWithin_le_nhds (h.origin s hs).isBigO ?_
    (by simp only [sub_self]; exact isBigO_zero _ _)).1
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Matrix.det_mul, h.det_eq_one hs z hz, Matrix.det_nonsing_inv,
    det_piiiForm (h.isData s hs).det_E, Ring.inverse_one, one_mul]

/-- `A₂ = Q (s/2 σ₃) Q⁻¹`. -/
theorem A₂_eq (hs : s ∈ U) :
    piiiA₂ C s = Q s * Matrix.diagonal ![s / 2, -(s / 2)] * (Q s)⁻¹ := by
  have e : (Matrix.diagonal ![s / 2, -(s / 2)] : Matrix (Fin 2) (Fin 2) ℂ) =
      -s • Matrix.diagonal ![-(1 / 2), 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [piiiA₂, (h.lax_s_aux hs).2, e, Matrix.mul_smul, Matrix.smul_mul]

/-- **The first invariant.** -/
theorem det_A₂ (hs : s ∈ U) : (piiiA₂ C s).det = -s ^ 2 / 4 := by
  rw [h.A₂_eq hs, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, h.det_Q hs,
    Ring.inverse_one, one_mul, mul_one, Matrix.det_diagonal, Fin.prod_univ_two]
  change s / 2 * -(s / 2) = _
  ring

theorem trace_A₂ (hs : s ∈ U) : (piiiA₂ C s).trace = 0 := by
  rw [h.A₂_eq hs, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    (by rw [h.det_Q hs]; exact isUnit_one), Matrix.one_mul, Matrix.trace_diagonal]
  simp

/-- **The equation in `ζ`**: `∂_ζ Ψ = A Ψ`. -/
theorem lax_zeta (hs : s ∈ U) : ∀ ζ ∈ (piiiJumpData α).contourᶜ,
    HasDerivAt (Ψ s) (piiiA C s ζ * Ψ s ζ) ζ := by
  have hR := h.isLaxProblem hs
  have h1 := h.det_eq_one hs
  have hd := h.family.differentiableOn hR hs
  have hj := h.family.hasJump hR hs
  refine hasDerivAt_of_smul piii_disjoint piii_basePoints (fun _ _ ↦ rfl) det_piiiJump hd hj h1
    (fun z hz ↦ ?_) ?_ ?_
  · unfold piiiA
    exact ((differentiableAt_const _).add ((differentiableAt_inv hz).smul_const _)).add
      (((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hz)).smul_const _)
  · have h2 := (h.isData s hs).isBigO_logDeriv piiiAngle_sector (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      det_piiiJump hd hj h1 (h.origin s hs).isBigO
    have h3 : Q s * Matrix.diagonal ![-(s / 2), s / 2] * (Q s)⁻¹ = -piiiA₂ C s := by
      have e : (Matrix.diagonal ![-(s / 2), s / 2] : Matrix (Fin 2) (Fin 2) ℂ) =
          -Matrix.diagonal ![s / 2, -(s / 2)] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [h.A₂_eq hs, e, Matrix.mul_neg, Matrix.neg_mul]
    rw [h3] at h2
    have h4 := (isBigO_refl (fun z : ℂ ↦ z⁻¹) (𝓝[(piiiJumpData α).contourᶜ] 0)).norm_right.smul h2
    have h5 : (fun z : ℂ ↦ ‖z⁻¹‖ • ‖z‖) =O[𝓝[(piiiJumpData α).contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
      refine .of_bound 1 (.of_forall fun z ↦ ?_)
      rw [norm_smul, norm_norm, norm_norm, norm_inv, norm_one, one_mul]
      exact inv_mul_le_one
    have hcont : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        (fun z : ℂ ↦ z • X) =O[𝓝[(piiiJumpData α).contourᶜ] 0] fun _ ↦ (1 : ℝ) := fun X ↦
      (((continuous_id.smul continuous_const).tendsto (0 : ℂ)).mono_left
        nhdsWithin_le_nhds).isBigO_one ℝ
    refine (((h4.trans h5).sub (hcont piiiLead)).sub (isBigO_const_const (piiiA₁ C s)
      one_ne_zero _)).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h0 : z ≠ 0 := slitPlane_ne_zero (piii_mem_slitPlane hz)
    have e1 : z⁻¹ * z ^ 2 = z := by field_simp
    have e2 : z * (z ^ 2)⁻¹ = z⁻¹ := by field_simp
    rw [piiiA, smul_add, smul_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul, e1, e2,
      mul_inv_cancel₀ h0, smul_neg, one_smul]
    abel
  · have h2 := HasExpansion.defect (d := 0) inf_le_left
      (piiiA_expansion (C := C) (s := s) inf_le_left (N + 2)) (sqrtQ_expansion inf_le_left (N + 2))
      (h.family.expansion s hs).hasExpansion (h.family.expansion_z hR hs)
    have h3 := (h2.mono (N' := 2) (by omega) inf_le_left).isBigO fun k hk ↦ ?_
    · have h4 := (isBigO_refl (fun z : ℂ ↦ z) _).norm_right.smul (h3.mul (h.isBigO_inv hs))
      have h5 : Tendsto (fun z : ℂ ↦ ‖z‖ • ((‖z‖ ^ 2)⁻¹ * (1 : ℝ)))
          (cobounded ℂ ⊓ 𝓟 (piiiJumpData α).contourᶜ) (𝓝 0) := by
        refine ((tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).mono_left
          inf_le_left).congr fun z ↦ ?_
        by_cases h0 : ‖z‖ = 0
        · simp [h0]
        · simp only [Function.comp_apply, smul_eq_mul, mul_one]; field_simp
      refine (h4.trans_tendsto h5).congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      have hΓo : IsOpen (piiiJumpData α).contourᶜ :=
        ((piiiJumpData α).isPiecewiseLinear piii_disjoint).isClosed.isOpen_compl
      have hz1 : ((sqrtGauge (fun _ _ ↦ -2) 0) z).det = 1 :=
        det_sqrtGauge (slitPlane_ne_zero (piii_mem_slitPlane hz))
      have h6 := logDeriv_eq (hd.differentiableAt (hΓo.mem_nhds hz)).hasDerivAt
        (hasDerivAt_sqrtGauge (p := fun _ _ ↦ -2) (pz := fun _ _ ↦ 0) (s := 0)
          (fun _ _ ↦ hasDerivAt_const _ _) (piii_mem_slitPlane hz)) hz1 (h1 z hz)
      have h7 : IsUnit (Ψ s z * (sqrtGauge (fun _ _ ↦ -2) 0 z)⁻¹).det := by
        rw [Matrix.det_mul, h1 z hz, Matrix.det_nonsing_inv, hz1, Ring.inverse_one, one_mul]
        exact isUnit_one
      have e : (piiiRHP α β E s).rightFactor = sqrtGauge (fun _ _ ↦ -2) 0 := rfl
      rw [h6, pow_zero, inv_one, one_smul, e, Matrix.sub_mul, Matrix.add_mul,
        Matrix.mul_assoc (piiiA C s z), Matrix.mul_nonsing_inv _ h7, Matrix.mul_one]
    · have h0 := h.coeff_zero hs
      have ht := h.coeff_trace hs
      match k with
      | 0 =>
        change shiftCoeff^[0] (derivCoeff fun k ↦ C k s) 0 + _ - _ = 0
        rw [mulCoeff_zero, mulCoeff_zero, h0, coeffs_zero, coeffs_zero, Matrix.one_mul,
          Matrix.mul_one, add_sub_cancel_right]
        rfl
      | 1 =>
        change shiftCoeff^[0] (derivCoeff fun k ↦ C k s) 1 + _ - _ = 0
        have e : shiftCoeff^[0] (derivCoeff fun k ↦ C k s) 1 = 0 := by simp [derivCoeff]
        rw [e, mulCoeff_one, mulCoeff_one, h0, coeffs_zero, coeffs_zero, coeffs_succ, coeffs_succ,
          coeffs_zero, coeffs_zero, Matrix.one_mul, Matrix.mul_one, piiiLead, piiiA₁]
        rw [Matrix.eta_fin_two (C 1 s), ht]
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring

end IsPIIIFamily

end RiemannHilbert
