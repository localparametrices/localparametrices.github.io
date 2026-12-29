module

public import LocalParametrices.RiemannHilbert.Fuchsian
public import LocalParametrices.RiemannHilbert.Isomonodromy
public import LocalParametrices.RiemannHilbert.Symmetry

/-!
# The Painlevé II model problems

The model problem of the inhomogeneous Painlevé II equation `u'' = s u + 2 u³ - α`, with parameter
`α`, and that of the homogeneous equation, `α = 0`. The contour consists of the six rays
`arg ζ = ±π/6, ±π/2, ±5π/6`, oriented outward. This file contains the data, uniqueness, and the
relations between the Stokes multipliers.

* `piiRHP α s₁ s₂ s₃ s`: the problem with `Ψ = H ζ ^ (α σ₃) E k` near the origin.
* `piiHomRHP s₁ s₂ s₃ s`: the problem with `Ψ` bounded near the origin.
* `pii_admissible`, `piiHom_admissible`: determinant one and uniqueness.
* `pii_cyclic_iff`: the product of the six jump matrices is one if and only if
  `s₁ + s₂ + s₃ + s₁ s₂ s₃ = 0`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-- The angles of the six rays, in increasing order: `Σ₄, Σ₅, Σ₆, Σ₁, Σ₂, Σ₃`. -/
noncomputable def piiAngle : Fin 6 → ℝ :=
  ![-(5 * π / 6), -(π / 2), -(π / 6), π / 6, π / 2, 5 * π / 6]

/-- The jump matrices, in the order `S₄, S₅, S₆, S₁, S₂, S₃`. -/
def piiStokes (s₁ s₂ s₃ : ℂ) : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, s₁; 0, 1], !![1, 0; s₂, 1], !![1, s₃; 0, 1],
    !![1, 0; s₁, 1], !![1, s₂; 0, 1], !![1, 0; s₃, 1]]

/-- The phase `4/3 ζ³ + s ζ`. -/
noncomputable def piiPhase (s ζ : ℂ) : ℂ := 4 / 3 * ζ ^ 3 + s * ζ

/-- The right factor `exp (-i θ σ₃)` at infinity. -/
noncomputable def piiGauge (s ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-I * piiPhase s ζ), 0; 0, exp (I * piiPhase s ζ)]

/-- **The Painlevé II model problem** with parameter `α`. -/
noncomputable def piiRHP (α s₁ s₂ s₃ s : ℂ) : ModelRHP (Fin 2) (Fin 6) where
  ray k := Ray.ofAngle (piiAngle k)
  jump k _ := piiStokes s₁ s₂ s₃ k
  localBehavior Ψ := ∃ H E, IsFuchsian piiAngle (piiStokes s₁ s₂ s₃) ![α, -α] 0 Ψ H E
  leftFactor _ := 1
  rightFactor := piiGauge s
  expansion _ := 1
  decay := 1

/-- **The homogeneous Painlevé II model problem**, with solutions bounded at the origin. -/
noncomputable def piiHomRHP (s₁ s₂ s₃ s : ℂ) : ModelRHP (Fin 2) (Fin 6) where
  ray k := Ray.ofAngle (piiAngle k)
  jump k _ := piiStokes s₁ s₂ s₃ k
  localBehavior Ψ := Ψ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor := piiGauge s
  expansion _ := 1
  decay := 1

variable {α s₁ s₂ s₃ s : ℂ}

theorem piiAngle_strictMono : StrictMono piiAngle := by
  refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
  fin_cases j <;> simp [piiAngle, Fin.succ, Fin.castSucc] <;> linarith [Real.pi_pos]

theorem piiAngle_mem (j : Fin 6) : piiAngle j ∈ Ioo (-π) π := by
  fin_cases j <;> constructor <;> simp [piiAngle] <;> linarith [Real.pi_pos]

theorem piiAngle_mem' (j : Fin 6) : piiAngle j ∈ Ioc (-π) π := Ioo_subset_Ioc_self (piiAngle_mem j)

theorem det_piiStokes (j : Fin 6) : (piiStokes s₁ s₂ s₃ j).det = 1 := by
  fin_cases j <;> simp [piiStokes, Matrix.det_fin_two]

theorem det_piiGauge (ζ : ℂ) : (piiGauge s ζ).det = 1 := by
  simp [piiGauge, Matrix.det_fin_two, ← exp_add]

theorem piiRHP_contour : (piiRHP α s₁ s₂ s₃ s).contourᶜ = offRays piiAngle 0 :=
  contour_compl_eq_offRays piiAngle_mem' fun _ ↦ rfl

theorem nonresonant_pm (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k) : Nonresonant ![α, -α] := by
  intro i j k hk
  match i, j with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 0, 1 =>
    change α - -α = k at hk
    change α = -α
    rcases hα with rfl | hα
    · simp
    · exact absurd (by linear_combination hk) (hα k)
  | 1, 0 =>
    change -α - α = k at hk
    change -α = α
    rcases hα with rfl | hα
    · simp
    · exact absurd (by push_cast; linear_combination -hk) (hα (-k))

theorem piiRHP_disjoint : Pairwise fun j k ↦
    Disjoint ((piiRHP α s₁ s₂ s₃ s).ray j).carrier ((piiRHP α s₁ s₂ s₃ s).ray k).carrier :=
  disjoint_of_angles (D := (piiRHP α s₁ s₂ s₃ s).toJumpData) piiAngle_strictMono piiAngle_mem'
    fun _ ↦ rfl

theorem piiRHP_isPiecewiseLinear :
    IsPiecewiseLinear (piiRHP α s₁ s₂ s₃ s).contour (piiRHP α s₁ s₂ s₃ s).basePoints :=
  (piiRHP α s₁ s₂ s₃ s).isPiecewiseLinear piiRHP_disjoint

theorem piiRHP_basePoints : (piiRHP α s₁ s₂ s₃ s).basePoints = {0} :=
  basePoints_of_angles fun _ ↦ rfl

theorem zero_mem_piiRHP_contour : (0 : ℂ) ∈ (piiRHP α s₁ s₂ s₃ s).contour :=
  piiRHP_isPiecewiseLinear.subset (by rw [piiRHP_basePoints]; rfl)

/-- The Painlevé II model problem has at most one solution, and its determinant is one, when `α = 0`
or `2α` is not an integer. -/
theorem pii_admissible (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k) : (piiRHP α s₁ s₂ s₃ s).Admissible where
  disjoint := piiRHP_disjoint
  det_jump k _ _ := det_piiStokes k
  det_factor := .of_forall fun z ↦ by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).det * (piiGauge s z).det = 1
    rw [det_piiGauge, Matrix.det_one, one_mul]
  tendsto_expansion := tendsto_const_nhds
  decay_pos := one_pos
  isLittleO_leftFactor := by
    have h := isLittleO_norm_rpow one_pos (l := (piiRHP α s₁ s₂ s₃ s).atInfinity) inf_le_left
    simp only [Real.rpow_zero] at h
    exact IsBigO.trans_isLittleO (isBigO_const_const (‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹‖) one_ne_zero _) h
  weak_det Ψ hΨ c hc := by
    obtain ⟨H, E, h⟩ := hΨ
    obtain rfl : c = 0 := by rwa [piiRHP_basePoints] at hc
    exact h.weak_det piiAngle_strictMono det_piiStokes (by simp) zero_mem_piiRHP_contour
      piiRHP_isPiecewiseLinear.dense_compl (by rw [piiRHP_contour])
  weak_mul_adjugate Ψ Ψ' hΨ hΨ' c hc := by
    obtain ⟨H, E, h⟩ := hΨ
    obtain ⟨H', E', h'⟩ := hΨ'
    obtain rfl : c = 0 := by rwa [piiRHP_basePoints] at hc
    exact h.weak_mul_adjugate piiAngle_strictMono h' det_piiStokes (by simp)
      (nonresonant_pm hα) zero_mem_piiRHP_contour piiRHP_isPiecewiseLinear.dense_compl
      (by rw [piiRHP_contour])

/-- The homogeneous problem has at most one solution, and its determinant is one. -/
theorem piiHom_admissible : (piiHomRHP s₁ s₂ s₃ s).Admissible :=
  .of_bounded (fun _ ↦ rfl) (piiRHP_disjoint (α := 0) (s := s))
    (fun Ψ h ↦ by
      have e : (piiHomRHP s₁ s₂ s₃ s).contourᶜ = offRays piiAngle 0 :=
        piiRHP_contour (α := 0) (s := s)
      rw [e]; exact h)
    (fun _ ↦ rfl) (fun k _ _ ↦ det_piiStokes k) (.of_forall det_piiGauge) tendsto_const_nhds one_pos

/-! ### The relations between the Stokes multipliers -/

/-- Once around the origin: the product `S₁ S₂ S₃ S₄ S₅ S₆` minus the identity. -/
theorem pii_cyclic_factor : piiStokes s₁ s₂ s₃ 3 * piiStokes s₁ s₂ s₃ 4 * piiStokes s₁ s₂ s₃ 5 *
    piiStokes s₁ s₂ s₃ 0 * piiStokes s₁ s₂ s₃ 1 * piiStokes s₁ s₂ s₃ 2 - 1 =
    (s₁ + s₂ + s₃ + s₁ * s₂ * s₃) •
      !![s₂, 1 + s₂ * s₃; 1 + s₁ * s₂, s₁ + s₃ + s₁ * s₂ * s₃] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [piiStokes] <;> ring

/-- The product of the jump matrices is one if and only if `s₁ + s₂ + s₃ + s₁ s₂ s₃ = 0`. -/
theorem pii_cyclic_iff : piiStokes s₁ s₂ s₃ 3 * piiStokes s₁ s₂ s₃ 4 * piiStokes s₁ s₂ s₃ 5 *
    piiStokes s₁ s₂ s₃ 0 * piiStokes s₁ s₂ s₃ 1 * piiStokes s₁ s₂ s₃ 2 = 1 ↔
    s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = 0 := by
  rw [← sub_eq_zero, pii_cyclic_factor, smul_eq_zero, or_iff_left]
  intro h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.zero_apply] at h0 h1
  simp [h0] at h1

/-- The trace of the monodromy matrix `S₁ ⋯ S₆` when `s₁ + s₂ + s₃ + s₁ s₂ s₃ = -2i sin (πα)`. -/
theorem pii_trace_monodromy (h : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α)) :
    (piiStokes s₁ s₂ s₃ 3 * piiStokes s₁ s₂ s₃ 4 * piiStokes s₁ s₂ s₃ 5 *
      piiStokes s₁ s₂ s₃ 0 * piiStokes s₁ s₂ s₃ 1 * piiStokes s₁ s₂ s₃ 2).trace =
    2 * Complex.cos (2 * π * α) := by
  rw [← sub_add_cancel (_ * _) (1 : Matrix (Fin 2) (Fin 2) ℂ), pii_cyclic_factor, h,
    show (2 * π * α : ℂ) = 2 * (π * α) by ring, Complex.cos_two_mul, Complex.cos_sq']
  simp only [Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.one_apply_eq, smul_eq_mul]
  linear_combination (-2 * I * Complex.sin (π * α)) * h +
    (4 * Complex.sin (π * α) ^ 2) * I_sq

end RiemannHilbert
