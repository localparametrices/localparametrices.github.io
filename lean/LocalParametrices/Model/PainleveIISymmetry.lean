module

public import LocalParametrices.Model.PainleveII
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Symmetries of the Painlevé II model problems

* `pii_parity`: `Ψ(-ζ) = σ₁ Ψ(ζ) σ₁` for every solution.
* `pii_residue`: the residue of `Ψ' Ψ⁻¹` at the origin is `α σ₁`. The sign comes from the relation
  `s₁ + s₂ + s₃ + s₁ s₂ s₃ = -2i sin (πα)`, since the local form alone does not distinguish `α`
  from `-α`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-- The first Pauli matrix. -/
def pauli₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The second Pauli matrix. -/
def pauli₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- The third Pauli matrix. -/
def pauli₃ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem pauli₁_mul_self : pauli₁ * pauli₁ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli₁]

variable {α s₁ s₂ s₃ s : ℂ}

/-! ### The data under `ζ ↦ -ζ` -/

theorem piiRay_dir_add_three (k : Fin 6) :
    (Ray.ofAngle (piiAngle (k + 3))).dir = -(Ray.ofAngle (piiAngle k)).dir := by
  have h1 : ∀ x : ℝ, exp ((x + π : ℝ) * I) = -exp (x * I) := by
    intro x; push_cast; rw [add_mul, exp_add, exp_pi_mul_I, mul_neg_one]
  have h2 : ∀ x : ℝ, exp ((x - π : ℝ) * I) = -exp (x * I) := by
    intro x; push_cast; rw [sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one]
  simp only [Ray.dir_ofAngle]
  fin_cases k
  · rw [← h1]; congr 3; simp [piiAngle]; ring
  · rw [← h1]; congr 3; simp [piiAngle]; ring
  · rw [← h1]; congr 3; simp [piiAngle]; ring
  · rw [← h2]; congr 3; simp [piiAngle]; ring
  · rw [← h2]; congr 3; simp [piiAngle]; ring
  · rw [← h2]; congr 3; simp [piiAngle]; ring

theorem piiStokes_add_three (k : Fin 6) :
    piiStokes s₁ s₂ s₃ k = pauli₁ * piiStokes s₁ s₂ s₃ (k + 3) * pauli₁ := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [piiStokes, pauli₁]

theorem piiGauge_neg (ζ : ℂ) : piiGauge s ζ = pauli₁ * piiGauge s (-ζ) * pauli₁ := by
  have h : piiPhase s (-ζ) = -piiPhase s ζ := by simp only [piiPhase]; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [piiGauge, pauli₁, h]

theorem neg_mem_piiRHP_contour_compl {ζ : ℂ} (hζ : ζ ∈ (piiRHP α s₁ s₂ s₃ s).contourᶜ) :
    -ζ ∈ (piiRHP α s₁ s₂ s₃ s).contourᶜ := by
  intro h
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  refine hζ (mem_iUnion.2 ⟨k + 3, ?_⟩)
  have e : (ζ - (Ray.ofAngle (piiAngle (k + 3))).base) *
      conj (Ray.ofAngle (piiAngle (k + 3))).dir =
      (-ζ - (Ray.ofAngle (piiAngle k)).base) * conj (Ray.ofAngle (piiAngle k)).dir := by
    rw [piiRay_dir_add_three, map_neg]; simp
  change 0 ≤ ((ζ - (Ray.ofAngle (piiAngle (k + 3))).base) *
      conj (Ray.ofAngle (piiAngle (k + 3))).dir).re ∧ ((ζ - (Ray.ofAngle (piiAngle (k + 3))).base) *
      conj (Ray.ofAngle (piiAngle (k + 3))).dir).im = 0
  rw [e]
  exact hk

theorem arg_neg_of_nonpos {ζ : ℂ} (h0 : ζ ≠ 0) (h : arg ζ ≤ 0) : arg (-ζ) = arg ζ + π := by
  rw [arg_neg_eq_arg_add_pi_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl (arg_neg_iff.1 h)
  · obtain ⟨h1, h2⟩ := arg_eq_zero_iff.1 h
    refine Or.inr ⟨h2, h1.lt_of_ne fun h3 ↦ h0 (Complex.ext h3.symm h2)⟩

theorem arg_neg_of_pos {ζ : ℂ} (h : 0 < arg ζ) : arg (-ζ) = arg ζ - π := by
  rw [arg_neg_eq_arg_sub_pi_iff]
  rcases (arg_nonneg_iff.1 h.le).lt_or_eq with h1 | h1
  · exact Or.inl h1
  · refine Or.inr ⟨h1.symm, ?_⟩
    by_contra! h2
    exact h.ne' (arg_eq_zero_iff.2 ⟨h2, h1.symm⟩)

/-- The constant `exp (t α σ₃)`. -/
noncomputable def piiTwist (α t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (t * α), 0; 0, exp (-(t * α))]

/-- The connection matrices of `σ₁ Ψ(-ζ) σ₁`. -/
noncomputable def piiReflect (α : ℂ) (E : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin 7 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![-I • (piiTwist α (π * I) * E 3 * pauli₁), -I • (piiTwist α (π * I) * E 4 * pauli₁),
    -I • (piiTwist α (π * I) * E 5 * pauli₁), -I • (piiTwist α (π * I) * E 6 * pauli₁),
    -I • (piiTwist α (-(π * I)) * E 1 * pauli₁), -I • (piiTwist α (-(π * I)) * E 2 * pauli₁),
    -I • (piiTwist α (-(π * I)) * E 3 * pauli₁)]

theorem powDiag_neg_of_nonpos {ζ : ℂ} (h0 : ζ ≠ 0) (h : arg ζ ≤ 0) :
    powDiag ![α, -α] (-ζ) = powDiag ![α, -α] ζ * piiTwist α (π * I) := by
  have h1 : log (-ζ) = log ζ + π * I := by
    rw [log, log, norm_neg, arg_neg_of_nonpos h0 h]; push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [powDiag, piiTwist, cpow_def_of_ne_zero h0, cpow_def_of_ne_zero (neg_ne_zero.2 h0), h1,
      Matrix.mul_apply, Matrix.diagonal, ← exp_add] <;> congr 1 <;> ring

theorem powDiag_neg_of_pos {ζ : ℂ} (h0 : ζ ≠ 0) (h : 0 < arg ζ) :
    powDiag ![α, -α] (-ζ) = powDiag ![α, -α] ζ * piiTwist α (-(π * I)) := by
  have h1 : log (-ζ) = log ζ - π * I := by
    rw [log, log, norm_neg, arg_neg_of_pos h]; push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [powDiag, piiTwist, cpow_def_of_ne_zero h0, cpow_def_of_ne_zero (neg_ne_zero.2 h0), h1,
      Matrix.mul_apply, Matrix.diagonal, ← exp_add] <;> congr 1 <;> ring

theorem piiTwist_mul_closing (α : ℂ) : piiTwist α (-(π * I)) *
    Matrix.diagonal (fun i ↦ exp (2 * π * I * ![α, -α] i)) = piiTwist α (π * I) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piiTwist, Matrix.mul_apply, Matrix.diagonal, ← exp_add] <;>
    congr 1 <;> ring

theorem det_pauli₁ : pauli₁.det = -1 := by simp [pauli₁, Matrix.det_fin_two]

theorem det_piiTwist (t : ℂ) : (piiTwist α t).det = 1 := by
  simp [piiTwist, Matrix.det_fin_two, ← exp_add]

set_option linter.flexible false in
/-- The sectors of `-ζ` when `ζ` is in the lower half-plane. -/
theorem neg_mem_arc_of_nonpos {ζ : ℂ} (h0 : ζ ≠ 0) (h : arg ζ ≤ 0) {k : Fin 7}
    (hk : ζ ∈ arc piiAngle k) : (k = 0 ∧ -ζ ∈ arc piiAngle 3) ∨ (k = 1 ∧ -ζ ∈ arc piiAngle 4) ∨
      (k = 2 ∧ -ζ ∈ arc piiAngle 5) ∨ (k = 3 ∧ -ζ ∈ arc piiAngle 6) := by
  have hπ := Real.pi_pos
  have h1 := neg_pi_lt_arg ζ
  have i0 := hk 0
  have i1 := hk 1
  have i2 := hk 2
  have i3 := hk 3
  simp only [arc, mem_ofPred_eq, arg_neg_of_nonpos h0 h]
  fin_cases k <;> simp [piiAngle, Fin.forall_fin_succ, Fin.lt_def, Fin.le_def] at i0 i1 i2 i3 ⊢
  all_goals first
    | linarith
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)

set_option linter.flexible false in
/-- The sectors of `-ζ` when `ζ` is in the upper half-plane. -/
theorem neg_mem_arc_of_pos {ζ : ℂ} (h : 0 < arg ζ) {k : Fin 7}
    (hk : ζ ∈ arc piiAngle k) : (k = 3 ∧ -ζ ∈ arc piiAngle 0) ∨ (k = 4 ∧ -ζ ∈ arc piiAngle 1) ∨
      (k = 5 ∧ -ζ ∈ arc piiAngle 2) ∨ (k = 6 ∧ -ζ ∈ arc piiAngle 3) := by
  have hπ := Real.pi_pos
  have h1 := arg_le_pi ζ
  have i0 := hk 2
  have i1 := hk 3
  have i2 := hk 4
  have i3 := hk 5
  simp only [arc, mem_ofPred_eq, arg_neg_of_pos h]
  fin_cases k <;> simp [piiAngle, Fin.forall_fin_succ, Fin.lt_def, Fin.le_def] at i0 i1 i2 i3 ⊢
  all_goals first
    | linarith
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)

/-- The local form at the origin is preserved by `Ψ(ζ) ↦ σ₁ Ψ(-ζ) σ₁`. -/
theorem IsFuchsian.pii_reflect {Ψ H : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {E : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsFuchsian piiAngle (piiStokes s₁ s₂ s₃) ![α, -α] 0 Ψ H E) :
    IsFuchsian piiAngle (piiStokes s₁ s₂ s₃) ![α, -α] 0 (fun ζ ↦ pauli₁ * Ψ (-ζ) * pauli₁)
      (fun ζ ↦ I • (pauli₁ * H (-ζ))) (piiReflect α E) := by
  have hn : Tendsto (fun ζ : ℂ ↦ -ζ) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : ℂ)
  have hJ : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 6),
      X * piiStokes s₁ s₂ s₃ (k + 3) * pauli₁ = X * pauli₁ * piiStokes s₁ s₂ s₃ k := by
    intro X k
    rw [piiStokes_add_three k]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc pauli₁ pauli₁, pauli₁_mul_self, Matrix.one_mul]
  have hc : piiTwist α (-(π * I)) * E 0 = piiTwist α (π * I) * E 6 := by
    rw [h.closing, ← Matrix.mul_assoc, piiTwist_mul_closing]; rfl
  have key : ∀ (D : Matrix (Fin 2) (Fin 2) ℂ) (j k : Fin 6), k + 3 = j →
      -I • (D * E j.succ * pauli₁) =
        -I • (D * E j.castSucc * pauli₁) * piiStokes s₁ s₂ s₃ k := by
    rintro D _ k rfl
    rw [h.step, Matrix.smul_mul, ← Matrix.mul_assoc, hJ]
  refine ⟨?_, ?_, ?_, fun j ↦ ?_, ?_, ?_⟩
  · filter_upwards [hn.eventually h.differentiableAt] with ζ hζ
    exact ((hζ.comp ζ differentiable_neg.differentiableAt).const_mul pauli₁).const_smul I
  · rw [Matrix.det_smul, Matrix.det_mul, neg_zero, h.det_left, det_pauli₁]
    simp
  · change (-I • (piiTwist α (π * I) * E 3 * pauli₁)).det = 1
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, det_piiTwist,
      h.det_connection det_piiStokes, det_pauli₁]
    simp
  · match j with
    | 0 => exact key _ 3 0 rfl
    | 1 => exact key _ 4 1 rfl
    | 2 => exact key _ 5 2 rfl
    | 3 =>
      change -I • (piiTwist α (-(π * I)) * E 1 * pauli₁) =
        -I • (piiTwist α (π * I) * E 6 * pauli₁) * piiStokes s₁ s₂ s₃ 3
      rw [← hc]
      exact key _ 0 3 rfl
    | 4 => exact key _ 1 4 rfl
    | 5 => exact key _ 2 5 rfl
  · change -I • (piiTwist α (π * I) * E 3 * pauli₁) =
      Matrix.diagonal (fun i ↦ exp (2 * π * I * ![α, -α] i)) *
        (-I • (piiTwist α (-(π * I)) * E 3 * pauli₁))
    rw [Matrix.mul_smul, ← piiTwist_mul_closing]
    have e : piiTwist α (-(π * I)) * Matrix.diagonal (fun i ↦ exp (2 * π * I * ![α, -α] i)) =
        Matrix.diagonal (fun i ↦ exp (2 * π * I * ![α, -α] i)) * piiTwist α (-(π * I)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [piiTwist, mul_comm]
    rw [e]
    simp only [Matrix.mul_assoc]
  · have hn' : Tendsto (fun ζ : ℂ ↦ -ζ) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hn.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with ζ hζ using neg_ne_zero.2 hζ⟩
    filter_upwards [hn'.eventually h.eq, self_mem_nhdsWithin] with ζ hζ hζ0 k hk
    simp only [sub_zero] at hζ hk ⊢
    -- one computation for both half-planes
    have fin : ∀ (D : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 7), -ζ ∈ arc piiAngle j →
        powDiag ![α, -α] (-ζ) = powDiag ![α, -α] ζ * D →
        pauli₁ * Ψ (-ζ) * pauli₁ = I • (pauli₁ * H (-ζ)) * powDiag ![α, -α] ζ *
          (-I • (D * E j * pauli₁)) := by
      intro D j hj hD
      rw [hζ j hj, hD]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      simp
    rcases le_or_gt (arg ζ) 0 with ha | ha
    · have hD := powDiag_neg_of_nonpos (α := α) hζ0 ha
      rcases neg_mem_arc_of_nonpos hζ0 ha hk with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · exact fin _ 3 hj hD
      · exact fin _ 4 hj hD
      · exact fin _ 5 hj hD
      · exact fin _ 6 hj hD
    · have hD := powDiag_neg_of_pos (α := α) hζ0 ha
      rcases neg_mem_arc_of_pos ha hk with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · refine (fin _ 0 hj hD).trans ?_
        rw [hc]; rfl
      · exact fin _ 1 hj hD
      · exact fin _ 2 hj hD
      · exact fin _ 3 hj hD

/-- **Parity.** Every solution satisfies `Ψ(-ζ) = σ₁ Ψ(ζ) σ₁`. -/
theorem pii_parity (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (piiRHP α s₁ s₂ s₃ s).IsSolution Ψ) {ζ : ℂ} (hζ : ζ ∈ (piiRHP α s₁ s₂ s₃ s).contourᶜ) :
    Ψ (-ζ) = pauli₁ * Ψ ζ * pauli₁ := by
  have h1 : (piiRHP α s₁ s₂ s₃ s).IsSolution fun ζ ↦ pauli₁ * Ψ (-ζ) * pauli₁ := by
    obtain ⟨H, E, h⟩ := hΨ.localBehavior
    refine hΨ.comp_neg (R' := piiRHP α s₁ s₂ s₃ s) (fun k ↦ k + 3) (by decide) (fun k ↦ ?_)
      piiRay_dir_add_three (fun z hz ↦ neg_mem_piiRHP_contour_compl hz) pauli₁_mul_self
      (fun k _ ↦ piiStokes_add_three k) (fun z ↦ ?_) piiGauge_neg (fun z ↦ ?_) rfl
      ⟨_, _, h.pii_reflect⟩
    · exact neg_zero.symm
    · change 1 = pauli₁ * 1 * pauli₁; rw [Matrix.mul_one, pauli₁_mul_self]
    · change 1 = pauli₁ * 1 * pauli₁; rw [Matrix.mul_one, pauli₁_mul_self]
  rw [(pii_admissible hα).unique hΨ h1 ζ hζ]
  simp only [Matrix.mul_assoc]
  rw [pauli₁_mul_self, Matrix.mul_one, ← Matrix.mul_assoc, pauli₁_mul_self, Matrix.one_mul]

/-- The matrix `H 0` of the local form satisfies `σ₁ H(0) = H(0) σ₃`. -/
theorem pii_pauli₁_mul (hα : ∀ k : ℤ, 2 * α ≠ k)
    (hs : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    {Ψ H : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {E : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (piiRHP α s₁ s₂ s₃ s).IsSolution Ψ)
    (h : IsFuchsian piiAngle (piiStokes s₁ s₂ s₃) ![α, -α] 0 Ψ H E) :
    pauli₁ * H 0 = H 0 * pauli₃ := by
  obtain ⟨C, hC, hCa, hz⟩ := h.exists_mul_adjugate piiAngle_strictMono h.pii_reflect det_piiStokes
    (by simp) (nonresonant_pm (Or.inr hα))
  have hα0 : α ≠ 0 := fun h0 ↦ hα 0 (by simp [h0])
  -- `C` is diagonal
  have hC01 : C 0 1 = 0 := by
    by_contra h0
    have := hCa 0 1 h0
    change α = -α at this
    exact hα0 (by linear_combination this / 2)
  have hC10 : C 1 0 = 0 := by
    by_contra h0
    have := hCa 1 0 h0
    change -α = α at this
    exact hα0 (by linear_combination -this / 2)
  -- the relation at the origin
  have hΓ : (𝓝[offRays piiAngle 0] (0 : ℂ)).NeBot := by
    rw [← piiRHP_contour (α := α) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s := s)]
    exact mem_closure_iff_nhdsWithin_neBot.1 (piiRHP_isPiecewiseLinear.dense_compl 0)
  have h1 : H 0 * C * (I • (pauli₁ * H 0)).adjugate = 1 := by
    have hc1 : ContinuousAt (fun ζ ↦ H ζ * C * (I • (pauli₁ * H (-ζ))).adjugate) 0 :=
      ((h.differentiableAt.self_of_nhds.mul_const C).mul
        ((ModelRHP.differentiable_adjugate _).comp 0
          h.pii_reflect.differentiableAt.self_of_nhds)).continuousAt
    have hc2 := (hc1.tendsto.mono_left (nhdsWithin_le_nhds (s := offRays piiAngle 0))).congr'
      (hz.mono fun z hz ↦ hz.symm)
    rw [neg_zero] at hc2
    refine (tendsto_nhds_unique hc2 (tendsto_const_nhds.congr' ?_))
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [← piiRHP_contour (α := α) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s := s)] at hζ
    have h2 : pauli₁ * Ψ (-ζ) * pauli₁ = Ψ ζ := by
      rw [pii_parity (Or.inr hα) hΨ hζ]
      simp only [Matrix.mul_assoc]
      rw [pauli₁_mul_self, Matrix.mul_one, ← Matrix.mul_assoc, pauli₁_mul_self, Matrix.one_mul]
    rw [h2, Matrix.mul_adjugate, (pii_admissible (Or.inr hα)).det_eq_one hΨ ζ hζ, one_smul]
  have hdet : (I • (pauli₁ * H 0)).det = 1 := by simpa using h.pii_reflect.det_left
  have h3 : H 0 * C = I • (pauli₁ * H 0) := by
    calc H 0 * C = H 0 * C * ((I • (pauli₁ * H 0)).adjugate * (I • (pauli₁ * H 0))) := by
          rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  -- `C² = -1`
  have h4 : C * C = -1 := by
    have h5 : H 0 * (C * C) = H 0 * (-1) := by
      rw [← Matrix.mul_assoc, h3, Matrix.smul_mul, Matrix.mul_assoc, h3, Matrix.mul_smul, smul_smul,
        ← Matrix.mul_assoc, pauli₁_mul_self, I_mul_I]
      simp
    have h6 : (H 0).adjugate * H 0 = 1 := by rw [Matrix.adjugate_mul, h.det_left, one_smul]
    calc C * C = (H 0).adjugate * H 0 * (C * C) := by rw [h6, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h5, ← Matrix.mul_assoc, h6, Matrix.one_mul]
  -- the trace of `C exp (iπα σ₃)` fixes the sign
  have hxy : exp (π * I * α) * exp (-(π * I * α)) = 1 := by rw [← exp_add]; simp
  have h7 : C 0 0 * exp (π * I * α) + C 1 1 * exp (-(π * I * α)) = -2 * Complex.sin (π * α) := by
    have e3 := h.det_connection det_piiStokes 3
    have e6 : E 6 = E 3 * piiStokes s₁ s₂ s₃ 3 * piiStokes s₁ s₂ s₃ 4 * piiStokes s₁ s₂ s₃ 5 := by
      rw [← show E 4 = E 3 * _ from h.step 3, ← show E 5 = E 4 * _ from h.step 4]; exact h.step 5
    rw [← hC 3, show piiReflect α E 3 = -I • (piiTwist α (π * I) * E 6 * pauli₁) from rfl, e6]
    rw [Matrix.det_fin_two] at e3
    rw [Matrix.eta_fin_two (E 3)]
    simp only [piiStokes, piiTwist, pauli₁, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, smul_eq_mul]
    linear_combination (-I * (E 3 0 0 * E 3 1 1 - E 3 0 1 * E 3 1 0) *
      (s₁ + s₂ + s₃ + s₁ * s₂ * s₃)) * hxy + (-I * (s₁ + s₂ + s₃ + s₁ * s₂ * s₃)) * e3 - I * hs +
      (2 * Complex.sin (π * α)) * I_sq
  have h8 : C 0 0 * C 0 0 = -1 := by
    have := congrFun (congrFun h4 0) 0
    simpa [Matrix.mul_apply, hC01] using this
  have h9 : C 1 1 * C 1 1 = -1 := by
    have := congrFun (congrFun h4 1) 1
    simpa [Matrix.mul_apply, hC10] using this
  have h10 : C 0 0 * C 1 1 = 1 := by
    have : C.det = 1 := by
      rw [← hC 0, Matrix.det_mul, Matrix.det_adjugate, h.det_right, h.pii_reflect.det_right]; simp
    simpa [Matrix.det_fin_two, hC01] using this
  have h11 : C 1 1 = -C 0 0 := by linear_combination C 1 1 * h8 - C 0 0 * h10
  have hsin : Complex.sin (π * α) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have h12 : α = k := mul_left_cancel₀ hπ (by linear_combination hk)
    exact hα (2 * k) (by push_cast; rw [h12])
  have hsin' : exp (π * I * α) - exp (-(π * I * α)) = 2 * I * Complex.sin (π * α) := by
    rw [Complex.sin, show -(π * α : ℂ) * I = -(π * I * α) by ring,
      show (π * α : ℂ) * I = π * I * α by ring]
    linear_combination (-exp (-(π * I * α)) + exp (π * I * α)) * I_sq
  have h12 : C 0 0 = I := by
    refine mul_right_cancel₀ hsin ?_
    rw [h11] at h7
    linear_combination (-I / 2) * h7 + (I / 2 * C 0 0) * hsin' +
      (C 0 0 * Complex.sin (π * α)) * I_sq
  have h13 : C = I • pauli₃ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli₃, hC01, hC10, h11, h12]
  rw [h13, Matrix.mul_smul] at h3
  exact (smul_right_injective _ I_ne_zero h3).symm

/-- **The residue at the origin** of `Ψ' Ψ⁻¹` is `α σ₁`. -/
theorem pii_residue (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hs : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : (piiRHP α s₁ s₂ s₃ s).IsSolution Ψ) :
    (fun ζ ↦ deriv Ψ ζ * (Ψ ζ)⁻¹ - (α / ζ) • pauli₁)
      =O[𝓝[(piiRHP α s₁ s₂ s₃ s).contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
  obtain ⟨H, E, h⟩ := hΨ.localBehavior
  have h1 := h.isBigO_logDeriv piiAngle_strictMono piiAngle_mem' det_piiStokes
  rw [piiRHP_contour]
  refine h1.congr_left fun ζ ↦ ?_
  have hd : Matrix.diagonal ![α, -α] = α • pauli₃ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli₃]
  have h2 : H 0 * Matrix.diagonal ![α, -α] * (H 0)⁻¹ = α • pauli₁ := by
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
    rcases hα with rfl | hα
    · simp
    · rw [← pii_pauli₁_mul hα hs hΨ h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
        (by rw [h.det_left]; exact isUnit_one), Matrix.mul_one]
  rw [h2, sub_zero, smul_smul, div_eq_inv_mul]

end RiemannHilbert
