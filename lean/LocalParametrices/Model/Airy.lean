module

public import LocalParametrices.RiemannHilbert.Angle
public import LocalParametrices.SpecialFunctions.AiryExpansion

/-!
# Chapter 1: the Airy local parametrix

* `airyRHP`: the Airy model Riemann-Hilbert problem.
* `airyPsi`: the explicit solution in terms of `Ai` and `Ai'`.
* `airyPsi_isSolution`: existence.
* `airy_expansion`: the expansion at infinity to every order, with the coefficients `Ψ_k`.
* `airyRHP_admissible`: the data are admissible, hence every solution has determinant one
  (`airy_det_eq_one`) and the solution is unique (`airy_unique`).
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The model problem -/

/-- The angles of the four rays. -/
noncomputable def airyAngle : Fin 4 → ℝ := ![0, 2 * π / 3, π, -(2 * π / 3)]

/-- The four jump matrices. -/
def airyJump : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 1; 0, 1], !![1, 0; -1, 1], !![0, -1; 1, 0], !![1, 0; -1, 1]]

/-- Rays and jumps of the Airy problem. All rays are oriented outward. -/
noncomputable def airyJumpData : JumpData (Fin 2) (Fin 4) where
  ray k := Ray.ofAngle (airyAngle k)
  jump k _ := airyJump k

/-- `ζ^(-σ₃/4) N`, with `N = (1/√2) [[1, i], [i, 1]]`. -/
noncomputable def airyLeft (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ζ ^ (-1 / 4 : ℂ), 0; 0, ζ ^ (1 / 4 : ℂ)] *
    ((Real.sqrt 2 : ℂ)⁻¹ • !![1, I; I, 1])

/-- `exp (-(2/3) ζ^(3/2) σ₃)`. -/
noncomputable def airyRight (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ))), 0; 0, exp (2 / 3 * ζ ^ (3 / 2 : ℂ))]

/-- **The Airy model Riemann-Hilbert problem.** -/
noncomputable def airyRHP : ModelRHP (Fin 2) (Fin 4) where
  toJumpData := airyJumpData
  localBehavior Ψ := Ψ =O[𝓝[airyJumpData.contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor := airyLeft
  rightFactor := airyRight
  expansion _ := 1
  decay := 3 / 2

/-! ### The contour -/

theorem airyAngle_mem (k : Fin 4) : airyAngle k ∈ Ioc (-π) π := by
  have := Real.pi_pos
  fin_cases k <;> norm_num [airyAngle, mem_Ioc] <;> first | linarith | (constructor <;> linarith)

theorem airyAngle_injective : Function.Injective airyAngle := by
  have := Real.pi_pos
  intro j k h
  fin_cases j <;> fin_cases k <;> simp [airyAngle] at h ⊢ <;> linarith

theorem notMem_airy_contour {ζ : ℂ} : ζ ∈ airyJumpData.contourᶜ ↔
    ζ ≠ 0 ∧ arg ζ ≠ 0 ∧ arg ζ ≠ 2 * π / 3 ∧ arg ζ ≠ π ∧ arg ζ ≠ -(2 * π / 3) := by
  simp only [JumpData.contour, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · intro h
    have h' : ∀ k, ζ ≠ 0 ∧ arg ζ ≠ airyAngle k := fun k ↦
      not_or.1 (mt (Ray.mem_closedCarrier_ofAngle (airyAngle_mem k)).2 (h k))
    exact ⟨(h' 0).1, (h' 0).2, (h' 1).2, (h' 2).2, (h' 3).2⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ k hk
    rcases (Ray.mem_closedCarrier_ofAngle (airyAngle_mem k)).1 hk with h | h
    · exact h0 h
    · fin_cases k
      exacts [h1 h, h2 h, h3 h, h4 h]

theorem airy_disjoint : Pairwise fun j k ↦
    Disjoint (airyRHP.ray j).carrier (airyRHP.ray k).carrier := fun j k h ↦
  Ray.disjoint_ofAngle (airyAngle_mem j) (airyAngle_mem k) (airyAngle_injective.ne h)

theorem airy_basePoints {s : ℂ} (hs : s ∈ airyRHP.basePoints) : s = 0 := by
  obtain ⟨k, rfl⟩ := hs; rfl

/-! ### Admissibility -/

theorem airyLeft_eq (ζ : ℂ) : airyLeft ζ = !![(Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (-1 / 4 : ℂ),
    (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (-1 / 4 : ℂ) * I; (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (1 / 4 : ℂ) * I,
    (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (1 / 4 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [airyLeft, Matrix.mul_apply] <;> ring

theorem sqrt_two_inv_sq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem quarter_mul {ζ : ℂ} (h : ζ ≠ 0) : ζ ^ (-1 / 4 : ℂ) * ζ ^ (1 / 4 : ℂ) = 1 := by
  rw [← cpow_add _ _ h]; norm_num

theorem quarter_pow_four (ζ : ℂ) : (ζ ^ (1 / 4 : ℂ)) ^ 4 = ζ := by
  rw [← cpow_nat_mul]; norm_num

theorem quarter_ne_zero {ζ : ℂ} (h : ζ ≠ 0) : ζ ^ (1 / 4 : ℂ) ≠ 0 := by
  simp [cpow_eq_zero_iff, h]

theorem det_airyLeft {ζ : ℂ} (h : ζ ≠ 0) : (airyLeft ζ).det = 1 := by
  rw [airyLeft_eq, Matrix.det_fin_two_of]
  linear_combination 2 * ζ ^ (-1 / 4 : ℂ) * ζ ^ (1 / 4 : ℂ) * sqrt_two_inv_sq + quarter_mul h -
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (-1 / 4 : ℂ) * ζ ^ (1 / 4 : ℂ) * I_sq

theorem det_airyRight (ζ : ℂ) : (airyRight ζ).det = 1 := by
  rw [airyRight, Matrix.det_fin_two_of, ← exp_add]; simp

theorem airyLeft_inv {ζ : ℂ} (h : ζ ≠ 0) : (airyLeft ζ)⁻¹ =
    !![(Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (1 / 4 : ℂ), -((Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (-1 / 4 : ℂ) * I);
      -((Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (1 / 4 : ℂ) * I), (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (-1 / 4 : ℂ)] := by
  rw [inv_eq_of_det_one (det_airyLeft h), airyLeft_eq]; simp

theorem airyRight_inv (ζ : ℂ) : (airyRight ζ)⁻¹ =
    !![exp (2 / 3 * ζ ^ (3 / 2 : ℂ)), 0; 0, exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ)))] := by
  rw [inv_eq_of_det_one (det_airyRight ζ), airyRight]; simp

/-- Powers of `ζ` are controlled by powers of `‖ζ‖` near infinity. -/
theorem isBigO_quarter {a : ℝ} (ha : a ≤ 1 / 4) {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (c : ℂ) :
    (fun ζ : ℂ ↦ c * ζ ^ (a : ℂ)) =O[l] fun ζ ↦ ‖ζ‖ ^ (1 / 4 : ℝ) := by
  refine IsBigO.const_mul_left (IsBigO.of_bound 1 ?_) c
  filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono hl] with ζ hζ
  rw [norm_cpow_real, one_mul, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hζ ha

theorem isBigO_airyLeft {l : Filter ℂ} (hl : l ≤ cobounded ℂ) :
    (fun ζ ↦ airyLeft ζ) =O[l] (fun ζ ↦ ‖ζ‖ ^ (1 / 4 : ℝ)) ∧
    (fun ζ ↦ (airyLeft ζ)⁻¹) =O[l] (fun ζ ↦ ‖ζ‖ ^ (1 / 4 : ℝ)) := by
  have h1 := isBigO_quarter (a := -1 / 4) (by norm_num) hl
  have h2 := isBigO_quarter (a := 1 / 4) le_rfl hl
  push_cast at h1 h2
  constructor
  · refine isBigO_matrix fun i j ↦ ?_
    simp only [airyLeft_eq]
    fin_cases i <;> fin_cases j
    · simpa using h1 (Real.sqrt 2 : ℂ)⁻¹
    · simpa [mul_right_comm] using h1 ((Real.sqrt 2 : ℂ)⁻¹ * I)
    · simpa [mul_right_comm] using h2 ((Real.sqrt 2 : ℂ)⁻¹ * I)
    · simpa using h2 (Real.sqrt 2 : ℂ)⁻¹
  · refine isBigO_matrix fun i j ↦ ?_
    have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := by
      filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl]
        with ζ hζ using norm_pos_iff.1 hζ
    have e : (fun ζ ↦ (airyLeft ζ)⁻¹ i j) =ᶠ[l] fun ζ ↦
        !![(Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (1 / 4 : ℂ), -((Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (-1 / 4 : ℂ) * I);
          -((Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (1 / 4 : ℂ) * I),
          (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (-1 / 4 : ℂ)] i j := by
      filter_upwards [h0] with ζ hζ
      rw [airyLeft_inv hζ]
    refine IsBigO.congr' ?_ e.symm .rfl
    fin_cases i <;> fin_cases j
    · simpa using h2 (Real.sqrt 2 : ℂ)⁻¹
    · simpa [mul_right_comm] using h1 (-((Real.sqrt 2 : ℂ)⁻¹ * I))
    · simpa [mul_right_comm] using h2 (-((Real.sqrt 2 : ℂ)⁻¹ * I))
    · simpa using h1 (Real.sqrt 2 : ℂ)⁻¹

theorem airyRHP_admissible : airyRHP.Admissible where
  disjoint := airy_disjoint
  det_jump := by
    intro k z _
    change (airyJump k).det = 1
    fin_cases k <;> simp [airyJump, Matrix.det_fin_two]
  det_factor := by
    refine eventually_inf_principal.2 (.of_forall fun ζ hζ ↦ ?_)
    change (airyLeft ζ).det * (airyRight ζ).det = 1
    rw [det_airyLeft (notMem_airy_contour.1 hζ).1, det_airyRight, one_mul]
  tendsto_expansion := tendsto_const_nhds
  decay_pos := by norm_num [airyRHP]
  isLittleO_leftFactor := by
    have hl : airyRHP.atInfinity ≤ cobounded ℂ := inf_le_left
    obtain ⟨h1, h2⟩ := isBigO_airyLeft hl
    refine (h1.norm_left.mul h2.norm_left).trans_isLittleO ?_
    have hpos : ∀ᶠ ζ : ℂ in airyRHP.atInfinity, 0 < ‖ζ‖ :=
      (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl
    have h4 := isLittleO_norm_rpow (show (1 / 2 : ℝ) < 3 / 2 by norm_num) hl
    refine h4.congr' ?_ .rfl
    filter_upwards [hpos] with ζ hζ
    rw [← Real.rpow_add hζ]; norm_num
  weak_det := by
    intro Ψ hΨ s hs
    rw [airy_basePoints hs]
    have hd := (airyJumpData.isPiecewiseLinear airy_disjoint)
    have : (𝓝[airyRHP.contourᶜ] (0 : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hd.dense_compl 0)
    refine HasWeakSingularity.of_isBigO_one (hd.subset ⟨0, rfl⟩) ?_
    have h := isBigO_entry (g := fun _ ↦ 1) hΨ
    simp only [Matrix.det_fin_two]
    have h3 := ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
    simp only [mul_one] at h3
    exact h3
  weak_mul_adjugate := by
    intro Ψ Ψ' hΨ hΨ' s hs
    rw [airy_basePoints hs]
    have hd := (airyJumpData.isPiecewiseLinear airy_disjoint)
    have : (𝓝[airyRHP.contourᶜ] (0 : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hd.dense_compl 0)
    refine HasWeakSingularity.of_isBigO_one (hd.subset ⟨0, rfl⟩) ?_
    have h' := isBigO_entry (g := fun _ ↦ 1) hΨ'
    have h2 : (fun z ↦ (Ψ' z).adjugate) =O[𝓝[airyJumpData.contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
      refine isBigO_matrix fun i j ↦ ?_
      simp only [Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j
      exacts [h' 1 1, (h' 0 1).neg_left, (h' 1 0).neg_left, h' 0 0]
    have h3 := IsBigO.mul hΨ h2
    simp only [mul_one] at h3
    exact h3

/-- Every solution of the Airy problem has determinant one. -/
theorem airy_det_eq_one {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : airyRHP.IsSolution Ψ) :
    ∀ ζ ∈ airyRHP.contourᶜ, (Ψ ζ).det = 1 := airyRHP_admissible.det_eq_one h

/-- The Airy problem has at most one solution. -/
theorem airy_unique {Ψ Ψ' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : airyRHP.IsSolution Ψ)
    (h' : airyRHP.IsSolution Ψ') : ∀ ζ ∈ airyRHP.contourᶜ, Ψ ζ = Ψ' ζ :=
  airyRHP_admissible.unique h h'

/-! ### The explicit solution -/

/-- The solutions `y₀ = Ai z`, `y₁ = ω Ai (ω z)`, `y₂ = ω² Ai (ω² z)` of Airy's equation. -/
noncomputable def airyY (j : ℕ) (z : ℂ) : ℂ := cubeRoot ^ j * airyAi (cubeRoot ^ j * z)

/-- The derivatives of `airyY j`. -/
noncomputable def airyY' (j : ℕ) (z : ℂ) : ℂ := cubeRoot ^ (2 * j) * deriv airyAi (cubeRoot ^ j * z)

theorem hasDerivAt_airyY (j : ℕ) (z : ℂ) : HasDerivAt (airyY j) (airyY' j z) z := by
  have h := ((hasDerivAt_airyAi (cubeRoot ^ j * z)).comp z
    ((hasDerivAt_id z).const_mul (cubeRoot ^ j))).const_mul (cubeRoot ^ j)
  refine h.congr_deriv ?_
  rw [airyY']; ring

theorem hasDerivAt_airyY' (j : ℕ) (z : ℂ) : HasDerivAt (airyY' j) (z * airyY j z) z := by
  have h := ((hasDerivAt_deriv_airyAi (cubeRoot ^ j * z)).comp z
    ((hasDerivAt_id z).const_mul (cubeRoot ^ j))).const_mul (cubeRoot ^ (2 * j))
  refine h.congr_deriv ?_
  have h3 : cubeRoot ^ (3 * j) = 1 := by rw [pow_mul, cubeRoot_pow_three, one_pow]
  rw [airyY]
  linear_combination z * cubeRoot ^ j * airyAi (cubeRoot ^ j * z) * h3

theorem airyY_sum (z : ℂ) : airyY 0 z + airyY 1 z + airyY 2 z = 0 := by
  simpa [airyY] using airyAi_connection z

theorem airyY'_sum (z : ℂ) : airyY' 0 z + airyY' 1 z + airyY' 2 z = 0 := by
  have h := deriv_airyAi_connection z
  have h4 : cubeRoot ^ 4 = cubeRoot := by linear_combination cubeRoot * cubeRoot_pow_three
  simpa [airyY', h4] using h

/-- The matrix with columns `a • (y_j, -i y_j')` and `b • (y_k, -i y_k')`, times `√(2π)`. -/
noncomputable def airyMat (a : ℂ) (j : ℕ) (b : ℂ) (k : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt (2 * π) : ℂ) * (a * airyY j z), (Real.sqrt (2 * π) : ℂ) * (b * airyY k z);
    (Real.sqrt (2 * π) : ℂ) * (-I * (a * airyY' j z)),
    (Real.sqrt (2 * π) : ℂ) * (-I * (b * airyY' k z))]

theorem differentiable_airyMat (a : ℂ) (j : ℕ) (b : ℂ) (k : ℕ) :
    Differentiable ℂ (airyMat a j b k) := by
  have h : ∀ j, Differentiable ℂ (airyY j) := fun j z ↦ (hasDerivAt_airyY j z).differentiableAt
  have h' : ∀ j, Differentiable ℂ (airyY' j) := fun j z ↦ (hasDerivAt_airyY' j z).differentiableAt
  intro z
  rw [← differentiableWithinAt_univ]
  refine ModelRHP.differentiableWithinAt_matrix fun i l ↦ DifferentiableAt.differentiableWithinAt ?_
  match i, l with
  | 0, 0 => exact ((h j z).const_mul a).const_mul (Real.sqrt (2 * π) : ℂ)
  | 0, 1 => exact ((h k z).const_mul b).const_mul (Real.sqrt (2 * π) : ℂ)
  | 1, 0 => exact (((h' j z).const_mul a).const_mul (-I)).const_mul (Real.sqrt (2 * π) : ℂ)
  | 1, 1 => exact (((h' k z).const_mul b).const_mul (-I)).const_mul (Real.sqrt (2 * π) : ℂ)

/-- **The Airy parametrix.** With `Y a j b k = √(2π) [[a y_j, b y_k], [-i a y_j', -i b y_k']]` it is
`Y 1 0 (-1) 2` in `Ω₁`, `Y (-1) 1 (-1) 2` in `Ω₂`, `Y (-1) 2 1 1` in `Ω₃`, `Y 1 0 1 1` in `Ω₄`. -/
noncomputable def airyPsi (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if arg ζ < -(2 * π / 3) then airyMat (-1) 2 1 1 ζ
  else if arg ζ < 0 then airyMat 1 0 1 1 ζ
  else if arg ζ < 2 * π / 3 then airyMat 1 0 (-1) 2 ζ
  else airyMat (-1) 1 (-1) 2 ζ

theorem airyPsi_one {ζ : ℂ} (h : arg ζ ∈ Ioo 0 (2 * π / 3)) :
    airyPsi ζ = airyMat 1 0 (-1) 2 ζ := by
  have := Real.pi_pos
  rw [airyPsi, ite_eq_right (by linarith [h.1]), ite_eq_right (by linarith [h.1]), ite_eq_left h.2]

theorem airyPsi_two {ζ : ℂ} (h : 2 * π / 3 < arg ζ) : airyPsi ζ = airyMat (-1) 1 (-1) 2 ζ := by
  have := Real.pi_pos
  rw [airyPsi, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]

theorem airyPsi_three {ζ : ℂ} (h : arg ζ < -(2 * π / 3)) : airyPsi ζ = airyMat (-1) 2 1 1 ζ := by
  rw [airyPsi, ite_eq_left h]

theorem airyPsi_four {ζ : ℂ} (h : arg ζ ∈ Ioo (-(2 * π / 3)) 0) :
    airyPsi ζ = airyMat 1 0 1 1 ζ := by
  rw [airyPsi, ite_eq_right (by linarith [h.1]), ite_eq_left h.2]

theorem airy_differentiableOn : DifferentiableOn ℂ airyPsi airyRHP.contourᶜ := by
  have hπ := Real.pi_pos
  intro ζ hζ
  obtain ⟨h0, h1, h2, h3, h4⟩ := notMem_airy_contour.1 hζ
  have h5 := neg_pi_lt_arg ζ
  have h6 : arg ζ < π := lt_of_le_of_ne (arg_le_pi ζ) h3
  refine DifferentiableAt.differentiableWithinAt ?_
  have key : ∀ (a b : ℝ) (M : ℂ → Matrix (Fin 2) (Fin 2) ℂ), b ≤ π → arg ζ ∈ Ioo a b →
      Differentiable ℂ M → (∀ w, arg w ∈ Ioo a b → airyPsi w = M w) →
      DifferentiableAt ℂ airyPsi ζ := by
    intro a b M hb hab hM he
    refine (hM ζ).congr_of_eventuallyEq ?_
    filter_upwards [eventually_arg_mem hb h0 hab] with w hw using he w hw.2
  rcases lt_or_gt_of_ne h1 with h | h
  · rcases lt_or_gt_of_ne h4 with h' | h'
    · exact key (-π) (-(2 * π / 3)) _ (by linarith) ⟨h5, h'⟩ (differentiable_airyMat _ _ _ _)
        fun w hw ↦ airyPsi_three hw.2
    · exact key (-(2 * π / 3)) 0 _ (by linarith) ⟨h', h⟩ (differentiable_airyMat _ _ _ _)
        fun w hw ↦ airyPsi_four hw
  · rcases lt_or_gt_of_ne h2 with h' | h'
    · exact key 0 (2 * π / 3) _ (by linarith) ⟨h, h'⟩ (differentiable_airyMat _ _ _ _)
        fun w hw ↦ airyPsi_one hw
    · exact key (2 * π / 3) π _ le_rfl ⟨h', h6⟩ (differentiable_airyMat _ _ _ _)
        fun w hw ↦ airyPsi_two hw.1

theorem airy_hasJump : airyRHP.HasJump airyPsi := by
  have hπ := Real.pi_pos
  have hc : ∀ a j b k (z : ℂ) (s : Set ℂ),
      Tendsto (airyMat a j b k) (𝓝[s] z) (𝓝 (airyMat a j b k z)) := fun a j b k z s ↦
    ((differentiable_airyMat a j b k).continuous.tendsto z).mono_left nhdsWithin_le_nhds
  intro k z hz _
  have hs := airyY_sum z
  have hs' := airyY'_sum z
  fin_cases k
  · change z ∈ (Ray.ofAngle 0).carrier at hz
    have hθ : (0 : ℝ) ∈ Ioo (-π) π := ⟨by linarith, hπ⟩
    refine exists_boundaryValues (M := airyMat 1 0 1 1) (M' := airyMat 1 0 (-1) 2) ?_ ?_
      (hc _ _ _ _ _ _) (hc _ _ _ _ _ _) ?_
    · filter_upwards [Ray.eventually_right_ofAngle hθ (ε := 2 * π / 3) (by linarith) hz] with w hw
      exact airyPsi_four (by simpa using hw.2)
    · filter_upwards [Ray.eventually_left_ofAngle hθ (ε := 2 * π / 3) (by linarith) hz] with w hw
      exact airyPsi_one (by simpa using hw.2)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [airyMat, airyRHP, airyJumpData, airyJump]
      · linear_combination -(Real.sqrt 2 * Real.sqrt π : ℂ) * hs
      · linear_combination (Real.sqrt 2 * Real.sqrt π : ℂ) * I * hs'
  · change z ∈ (Ray.ofAngle (2 * π / 3)).carrier at hz
    have hθ : 2 * π / 3 ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
    refine exists_boundaryValues (M := airyMat 1 0 (-1) 2) (M' := airyMat (-1) 1 (-1) 2) ?_ ?_
      (hc _ _ _ _ _ _) (hc _ _ _ _ _ _) ?_
    · filter_upwards [Ray.eventually_right_ofAngle hθ (ε := 2 * π / 3) (by linarith) hz] with w hw
      exact airyPsi_one (by simpa using hw.2)
    · filter_upwards [Ray.eventually_left_ofAngle hθ (ε := 2 * π / 3) (by linarith) hz] with w hw
      exact airyPsi_two hw.2.1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [airyMat, airyRHP, airyJumpData, airyJump]
      · linear_combination -(Real.sqrt 2 * Real.sqrt π : ℂ) * hs
      · linear_combination (Real.sqrt 2 * Real.sqrt π : ℂ) * I * hs'
  · change z ∈ (Ray.ofAngle π).carrier at hz
    refine exists_boundaryValues (M := airyMat (-1) 1 (-1) 2) (M' := airyMat (-1) 2 1 1) ?_ ?_
      (hc _ _ _ _ _ _) (hc _ _ _ _ _ _) ?_
    · filter_upwards [Ray.eventually_right_pi (ε := π / 3) (by linarith) hz] with w hw
      exact airyPsi_two (by linarith [hw.2.1])
    · filter_upwards [Ray.eventually_left_pi (ε := π / 3) (by linarith) hz] with w hw
      exact airyPsi_three (by linarith [hw.2.2])
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [airyMat, airyRHP, airyJumpData, airyJump]
  · change z ∈ (Ray.ofAngle (-(2 * π / 3))).carrier at hz
    have hθ : -(2 * π / 3) ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
    refine exists_boundaryValues (M := airyMat (-1) 2 1 1) (M' := airyMat 1 0 1 1) ?_ ?_
      (hc _ _ _ _ _ _) (hc _ _ _ _ _ _) ?_
    · filter_upwards [Ray.eventually_right_ofAngle hθ (ε := 2 * π / 3) (by linarith) hz] with w hw
      exact airyPsi_three hw.2.2
    · filter_upwards [Ray.eventually_left_ofAngle hθ (ε := 2 * π / 3) (by linarith) hz] with w hw
      exact airyPsi_four (by simpa using hw.2)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [airyMat, airyRHP, airyJumpData, airyJump]
      · linear_combination (Real.sqrt 2 * Real.sqrt π : ℂ) * hs
      · linear_combination -(Real.sqrt 2 * Real.sqrt π : ℂ) * I * hs'

theorem airy_localBehavior : airyRHP.localBehavior airyPsi := by
  have h : ∀ a j b k, ∃ C, ∀ᶠ z in 𝓝[airyJumpData.contourᶜ] 0, ‖airyMat a j b k z‖ ≤ C := by
    intro a j b k
    have h1 := ((differentiable_airyMat a j b k).continuous.tendsto 0).norm
    exact ⟨_, (h1.eventually (Iic_mem_nhds (lt_add_one _))).filter_mono nhdsWithin_le_nhds⟩
  obtain ⟨C1, h1⟩ := h (-1) 2 1 1
  obtain ⟨C2, h2⟩ := h 1 0 1 1
  obtain ⟨C3, h3⟩ := h 1 0 (-1) 2
  obtain ⟨C4, h4⟩ := h (-1) 1 (-1) 2
  refine IsBigO.of_bound (max (max C1 C2) (max C3 C4)) ?_
  filter_upwards [h1, h2, h3, h4] with z h1 h2 h3 h4
  rw [norm_one, mul_one, airyPsi]
  split_ifs <;> simp [*]

/-! ### Asymptotics at infinity -/

/-- Uniform asymptotics of `Ai` and `Ai'` along the rotation `t = exp (iγ) ζ^(1/2)` of the
square root, as long as `|arg t| ≤ π / 3`, to every order. -/
theorem exists_airy_column (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℂ) (γ : ℝ), ζ ≠ 0 → |arg ζ / 2 + γ| ≤ π / 3 →
    ‖2 * (Real.sqrt π : ℂ) * (exp ((γ / 2 : ℝ) * I) * ζ ^ (1 / 4 : ℂ)) *
      exp (exp ((3 * γ : ℝ) * I) * (2 / 3 * ζ ^ (3 / 2 : ℂ))) *
      airyAi (exp ((2 * γ : ℝ) * I) * ζ) -
        invSum airyC M (exp ((3 * γ : ℝ) * I) * ζ ^ (3 / 2 : ℂ))‖ ≤
          C * ‖ζ‖ ^ (-(3 / 2 * (M + 1)) : ℝ) ∧
    ‖-(2 * (Real.sqrt π : ℂ) * (exp ((-γ / 2 : ℝ) * I) * ζ ^ (-1 / 4 : ℂ)) *
      exp (exp ((3 * γ : ℝ) * I) * (2 / 3 * ζ ^ (3 / 2 : ℂ))) *
      deriv airyAi (exp ((2 * γ : ℝ) * I) * ζ)) -
        invSum airyD M (exp ((3 * γ : ℝ) * I) * ζ ^ (3 / 2 : ℂ))‖ ≤
          C * ‖ζ‖ ^ (-(3 / 2 * (M + 1)) : ℝ) := by
  obtain ⟨C, -, hC⟩ := exists_airyAi_expansion M
  obtain ⟨D, -, hD⟩ := exists_deriv_airyAi_expansion M
  refine ⟨max 0 (max C D), le_max_left _ _, fun ζ γ h0 hγ ↦ ?_⟩
  have hπ := Real.pi_pos
  set s := ζ ^ (1 / 2 : ℂ) with hs
  have hs0 : s ≠ 0 := sqrt_ne_zero' h0
  have hmem : arg s + γ ∈ Ioc (-π) π := by
    rw [hs, arg_sqrt h0]
    constructor <;> linarith [abs_le.1 hγ]
  set t := exp (γ * I) * s with ht
  have ht0 : t ≠ 0 := mul_ne_zero (exp_ne_zero _) hs0
  have harg : |arg t| ≤ π / 3 := by rwa [ht, arg_exp_mul hs0 hmem, hs, arg_sqrt h0]
  have h2 := norm_le_two_mul_re harg
  have hnt : ‖t‖ = ‖s‖ := by rw [ht, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have htp : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hre : 0 < t.re := by linarith
  have hns : ∀ c : ℝ, c / ‖t‖ ^ (3 * (M + 1)) = c * ‖ζ‖ ^ (-(3 / 2 * (M + 1)) : ℝ) := by
    intro c
    rw [hnt, hs, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), div_eq_mul_inv,
      ← Real.rpow_neg (norm_nonneg _)]
    congr 2; push_cast; ring
  have t2 : t ^ 2 = exp ((2 * γ : ℝ) * I) * ζ := by
    rw [ht, mul_pow, hs, sqrt_sq, ← exp_natCast_mul]
    congr 2; push_cast; ring
  have t3' : t ^ 3 = exp ((3 * γ : ℝ) * I) * ζ ^ (3 / 2 : ℂ) := by
    have : s ^ 3 = ζ ^ (3 / 2 : ℂ) := by rw [hs, ← cpow_nat_mul]; norm_num
    rw [ht, mul_pow, this, ← exp_natCast_mul,
      show ((3 : ℕ) : ℂ) * (γ * I) = ((3 * γ : ℝ) : ℂ) * I by push_cast; ring]
  have t3 : 2 / 3 * t ^ 3 = exp ((3 * γ : ℝ) * I) * (2 / 3 * ζ ^ (3 / 2 : ℂ)) := by
    rw [t3']; ring
  have t1 : t ^ (1 / 2 : ℂ) = exp ((γ / 2 : ℝ) * I) * ζ ^ (1 / 4 : ℂ) := by
    rw [ht, exp_mul_cpow hs0 hmem, hs, sqrt_cpow h0]
    congr 2
    · push_cast; ring_nf
    · norm_num
  have t1' : t ^ (1 / 2 : ℂ) / t = exp ((-γ / 2 : ℝ) * I) * ζ ^ (-1 / 4 : ℂ) := by
    rw [show t ^ (1 / 2 : ℂ) / t = t ^ (1 / 2 - 1 : ℂ) by rw [cpow_sub _ _ ht0, cpow_one], ht,
      exp_mul_cpow hs0 hmem, hs, sqrt_cpow h0]
    congr 2
    · congr 1; push_cast; ring
    · norm_num
  have hpow : 0 ≤ ‖ζ‖ ^ (-(3 / 2 * (M + 1)) : ℝ) := by positivity
  constructor
  · have h := hC t hre h2
    rw [t2, t3, t3', t1, hns] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hpow)
  · have h := hD t hre h2
    rw [mul_div_assoc, t2, t3, t3', t1', hns] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hpow)

theorem exp_congr_int {x y : ℝ} (n : ℤ) (h : x = y + n * (2 * π)) :
    exp ((x : ℝ) * I) = exp ((y : ℝ) * I) :=
  exp_eq_exp_iff_exists_int.2 ⟨n, by rw [h]; push_cast; ring⟩

theorem neg_one_eq_exp : (-1 : ℂ) = exp ((π : ℝ) * I) := exp_pi_mul_I.symm

theorem I_eq_exp : I = exp ((π / 2 : ℝ) * I) := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

theorem cubeRoot_pow_eq_exp (j : ℕ) : cubeRoot ^ j = exp ((j * (2 * π / 3) : ℝ) * I) := by
  rw [cubeRoot_eq_exp, ← exp_natCast_mul]; congr 1; push_cast; ring

theorem sqrt_two_mul_sqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt (2 * π) : ℂ) =
    2 * (Real.sqrt π : ℂ) := by
  rw [Real.sqrt_mul (by norm_num), ofReal_mul, ← mul_assoc, ← ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The rescaled columns of `M` are given by the truncated series up to order `m`, with errors of
size `δ`. -/
def AiryColumns (m : ℕ) (δ : ℝ) (ζ : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ e₁ e₂ e₃ e₄ : ℂ,
    (‖e₁‖ ≤ δ ∧ ‖e₂‖ ≤ δ ∧ ‖e₃‖ ≤ δ ∧ ‖e₄‖ ≤ δ) ∧
    (Real.sqrt 2 : ℂ) * ζ ^ (1 / 4 : ℂ) * M 0 0 * exp (2 / 3 * ζ ^ (3 / 2 : ℂ)) =
      invSum airyC m (ζ ^ (3 / 2 : ℂ)) + e₁ ∧
    (Real.sqrt 2 : ℂ) * ζ ^ (-1 / 4 : ℂ) * M 1 0 * exp (2 / 3 * ζ ^ (3 / 2 : ℂ)) =
      I * (invSum airyD m (ζ ^ (3 / 2 : ℂ)) + e₂) ∧
    (Real.sqrt 2 : ℂ) * ζ ^ (1 / 4 : ℂ) * M 0 1 * exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ))) =
      I * (invSum airyC m (-ζ ^ (3 / 2 : ℂ)) + e₃) ∧
    (Real.sqrt 2 : ℂ) * ζ ^ (-1 / 4 : ℂ) * M 1 1 * exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ))) =
      invSum airyD m (-ζ ^ (3 / 2 : ℂ)) + e₄

/-- The column asymptotics, for all four sectors at once. -/
theorem exists_airyPsi_columns (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ airyRHP.contourᶜ,
    AiryColumns m (C * ‖ζ‖ ^ (-(3 / 2 * (m + 1)) : ℝ)) ζ (airyPsi ζ) := by
  obtain ⟨C, hC0, hC⟩ := exists_airy_column m
  refine ⟨C, hC0, fun ζ hζ ↦ ?_⟩
  have hπ := Real.pi_pos
  obtain ⟨h0, h1, h2, h3, h4⟩ := notMem_airy_contour.1 hζ
  have h5 := neg_pi_lt_arg ζ
  have h6 : arg ζ < π := lt_of_le_of_ne (arg_le_pi ζ) h3
  set δ := C * ‖ζ‖ ^ (-(3 / 2 * (m + 1)) : ℝ)
  have hsq := sqrt_two_mul_sqrt
  -- first column
  have col1 : ∀ (a : ℂ) (j : ℕ) (γ : ℝ), |arg ζ / 2 + γ| ≤ π / 3 →
      cubeRoot ^ j = exp ((2 * γ : ℝ) * I) → a * cubeRoot ^ j = exp ((γ / 2 : ℝ) * I) →
      a * cubeRoot ^ (2 * j) = exp ((-γ / 2 : ℝ) * I) → exp ((3 * γ : ℝ) * I) = 1 →
      ∃ e₁ e₂ : ℂ, (‖e₁‖ ≤ δ ∧ ‖e₂‖ ≤ δ) ∧
      (Real.sqrt 2 : ℂ) * ζ ^ (1 / 4 : ℂ) * ((Real.sqrt (2 * π) : ℂ) * (a * airyY j ζ)) *
        exp (2 / 3 * ζ ^ (3 / 2 : ℂ)) = invSum airyC m (ζ ^ (3 / 2 : ℂ)) + e₁ ∧
      (Real.sqrt 2 : ℂ) * ζ ^ (-1 / 4 : ℂ) * ((Real.sqrt (2 * π) : ℂ) * (-I * (a * airyY' j ζ))) *
        exp (2 / 3 * ζ ^ (3 / 2 : ℂ)) = I * (invSum airyD m (ζ ^ (3 / 2 : ℂ)) + e₂) := by
    intro a j γ hγ k1 k2 k3 k4
    obtain ⟨b1, b2⟩ := hC ζ γ h0 hγ
    refine ⟨_, _, ⟨b1, b2⟩, ?_, ?_⟩
    · rw [k4, ← k1, ← k2, airyY, one_mul, one_mul]
      linear_combination (ζ ^ (1 / 4 : ℂ) * (a * (cubeRoot ^ j * airyAi (cubeRoot ^ j * ζ))) *
        exp (2 / 3 * ζ ^ (3 / 2 : ℂ))) * hsq
    · rw [k4, ← k1, ← k3, airyY', one_mul, one_mul]
      linear_combination (-I * ζ ^ (-1 / 4 : ℂ) * (a * (cubeRoot ^ (2 * j) *
        deriv airyAi (cubeRoot ^ j * ζ))) * exp (2 / 3 * ζ ^ (3 / 2 : ℂ))) * hsq
  -- second column
  have col2 : ∀ (a : ℂ) (j : ℕ) (γ : ℝ), |arg ζ / 2 + γ| ≤ π / 3 →
      cubeRoot ^ j = exp ((2 * γ : ℝ) * I) → a * cubeRoot ^ j = I * exp ((γ / 2 : ℝ) * I) →
      a * cubeRoot ^ (2 * j) = -1 * (I * exp ((-γ / 2 : ℝ) * I)) → exp ((3 * γ : ℝ) * I) = -1 →
      ∃ e₁ e₂ : ℂ, (‖e₁‖ ≤ δ ∧ ‖e₂‖ ≤ δ) ∧
      (Real.sqrt 2 : ℂ) * ζ ^ (1 / 4 : ℂ) * ((Real.sqrt (2 * π) : ℂ) * (a * airyY j ζ)) *
        exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ))) = I * (invSum airyC m (-ζ ^ (3 / 2 : ℂ)) + e₁) ∧
      (Real.sqrt 2 : ℂ) * ζ ^ (-1 / 4 : ℂ) * ((Real.sqrt (2 * π) : ℂ) * (-I * (a * airyY' j ζ))) *
        exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ))) = invSum airyD m (-ζ ^ (3 / 2 : ℂ)) + e₂ := by
    intro a j γ hγ k1 k2 k3 k4
    obtain ⟨b1, b2⟩ := hC ζ γ h0 hγ
    refine ⟨_, _, ⟨b1, b2⟩, ?_, ?_⟩
    · rw [k4, ← k1, airyY, neg_one_mul, neg_one_mul]
      linear_combination (ζ ^ (1 / 4 : ℂ) * (a * (cubeRoot ^ j * airyAi (cubeRoot ^ j * ζ))) *
        exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ)))) * hsq + 2 * (Real.sqrt π : ℂ) * ζ ^ (1 / 4 : ℂ) *
        airyAi (cubeRoot ^ j * ζ) * exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ))) * k2
    · rw [k4, ← k1, airyY', neg_one_mul, neg_one_mul]
      linear_combination (-I * ζ ^ (-1 / 4 : ℂ) * (a * (cubeRoot ^ (2 * j) *
        deriv airyAi (cubeRoot ^ j * ζ))) * exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ)))) * hsq -
        2 * I * (Real.sqrt π : ℂ) * ζ ^ (-1 / 4 : ℂ) *
        deriv airyAi (cubeRoot ^ j * ζ) * exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ))) * k3 +
        2 * (Real.sqrt π : ℂ) * ζ ^ (-1 / 4 : ℂ) * exp ((-γ / 2 : ℝ) * I) *
        deriv airyAi (cubeRoot ^ j * ζ) * exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ))) * I_sq
  -- the four columns that occur
  have c10 : |arg ζ / 2| ≤ π / 3 → _ := fun h ↦ col1 1 0 0 (by simpa using h) (by simp) (by simp)
    (by simp) (by simp)
  have c11 : |arg ζ / 2 + -(2 * π / 3)| ≤ π / 3 → _ := fun h ↦ col1 (-1) 1 (-(2 * π / 3)) h
    (by rw [cubeRoot_pow_eq_exp]; exact exp_congr_int 1 (by push_cast; ring))
    (by rw [cubeRoot_pow_eq_exp, neg_one_eq_exp, ← exp_add, ← add_mul, ← ofReal_add]
        exact exp_congr_int 1 (by push_cast; ring))
    (by rw [cubeRoot_pow_eq_exp, neg_one_eq_exp, ← exp_add, ← add_mul, ← ofReal_add]
        exact exp_congr_int 1 (by push_cast; ring))
    (by rw [← exp_zero, ← zero_mul I, ← ofReal_zero]; exact exp_congr_int (-1) (by push_cast; ring))
  have c12 : |arg ζ / 2 + 2 * π / 3| ≤ π / 3 → _ := fun h ↦ col1 (-1) 2 (2 * π / 3) h
    (by rw [cubeRoot_pow_eq_exp]; exact exp_congr_int 0 (by push_cast; ring))
    (by rw [cubeRoot_pow_eq_exp, neg_one_eq_exp, ← exp_add, ← add_mul, ← ofReal_add]
        exact exp_congr_int 1 (by push_cast; ring))
    (by rw [cubeRoot_pow_eq_exp, neg_one_eq_exp, ← exp_add, ← add_mul, ← ofReal_add]
        exact exp_congr_int 2 (by push_cast; ring))
    (by rw [← exp_zero, ← zero_mul I, ← ofReal_zero]; exact exp_congr_int 1 (by push_cast; ring))
  have c22 : |arg ζ / 2 + -(π / 3)| ≤ π / 3 → _ := fun h ↦ col2 (-1) 2 (-(π / 3)) h
    (by rw [cubeRoot_pow_eq_exp]; exact exp_congr_int 1 (by push_cast; ring))
    (by rw [cubeRoot_pow_eq_exp, neg_one_eq_exp]
        nth_rewrite 3 [I_eq_exp]
        rw [← exp_add, ← exp_add, ← add_mul, ← add_mul, ← ofReal_add, ← ofReal_add]
        exact exp_congr_int 1 (by push_cast; ring))
    (by rw [cubeRoot_pow_eq_exp, neg_one_eq_exp]
        nth_rewrite 4 [I_eq_exp]
        rw [← exp_add, ← exp_add, ← exp_add, ← add_mul, ← add_mul, ← add_mul, ← ofReal_add,
          ← ofReal_add, ← ofReal_add]
        exact exp_congr_int 1 (by push_cast; ring))
    (by rw [neg_one_eq_exp]; exact exp_congr_int (-1) (by push_cast; ring))
  have c21 : |arg ζ / 2 + π / 3| ≤ π / 3 → _ := fun h ↦ col2 1 1 (π / 3) h
    (by rw [cubeRoot_pow_eq_exp]; exact exp_congr_int 0 (by push_cast; ring))
    (by rw [cubeRoot_pow_eq_exp, one_mul]
        nth_rewrite 2 [I_eq_exp]
        rw [← exp_add, ← add_mul, ← ofReal_add]
        exact exp_congr_int 0 (by push_cast; ring))
    (by rw [cubeRoot_pow_eq_exp, one_mul, neg_one_eq_exp]
        nth_rewrite 3 [I_eq_exp]
        rw [← exp_add, ← exp_add, ← add_mul, ← add_mul, ← ofReal_add,
          ← ofReal_add]
        exact exp_congr_int 0 (by push_cast; ring))
    (by rw [neg_one_eq_exp]; exact exp_congr_int 0 (by push_cast; ring))
  have fin : ∀ a j b k, airyPsi ζ = airyMat a j b k ζ →
      (∃ e₁ e₂ : ℂ, (‖e₁‖ ≤ δ ∧ ‖e₂‖ ≤ δ) ∧
      (Real.sqrt 2 : ℂ) * ζ ^ (1 / 4 : ℂ) * ((Real.sqrt (2 * π) : ℂ) * (a * airyY j ζ)) *
        exp (2 / 3 * ζ ^ (3 / 2 : ℂ)) = invSum airyC m (ζ ^ (3 / 2 : ℂ)) + e₁ ∧
      (Real.sqrt 2 : ℂ) * ζ ^ (-1 / 4 : ℂ) * ((Real.sqrt (2 * π) : ℂ) * (-I * (a * airyY' j ζ))) *
        exp (2 / 3 * ζ ^ (3 / 2 : ℂ)) = I * (invSum airyD m (ζ ^ (3 / 2 : ℂ)) + e₂)) →
      (∃ e₁ e₂ : ℂ, (‖e₁‖ ≤ δ ∧ ‖e₂‖ ≤ δ) ∧
      (Real.sqrt 2 : ℂ) * ζ ^ (1 / 4 : ℂ) * ((Real.sqrt (2 * π) : ℂ) * (b * airyY k ζ)) *
        exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ))) = I * (invSum airyC m (-ζ ^ (3 / 2 : ℂ)) + e₁) ∧
      (Real.sqrt 2 : ℂ) * ζ ^ (-1 / 4 : ℂ) * ((Real.sqrt (2 * π) : ℂ) * (-I * (b * airyY' k ζ))) *
        exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ))) = invSum airyD m (-ζ ^ (3 / 2 : ℂ)) + e₂) →
      AiryColumns m δ ζ (airyPsi ζ) := by
    rintro a j b k he ⟨e₁, e₂, ⟨n1, n2⟩, q1, q2⟩ ⟨e₃, e₄, ⟨n3, n4⟩, q3, q4⟩
    refine ⟨e₁, e₂, e₃, e₄, ⟨n1, n2, n3, n4⟩, ?_⟩
    rw [he]
    exact ⟨q1, q2, q3, q4⟩
  rcases lt_or_gt_of_ne h1 with h | h
  · rcases lt_or_gt_of_ne h4 with h' | h'
    · exact fin _ _ _ _ (airyPsi_three h') (c12 (abs_le.2 ⟨by linarith, by linarith⟩))
        (c21 (abs_le.2 ⟨by linarith, by linarith⟩))
    · exact fin _ _ _ _ (airyPsi_four ⟨h', h⟩) (c10 (abs_le.2 ⟨by linarith, by linarith⟩))
        (c21 (abs_le.2 ⟨by linarith, by linarith⟩))
  · rcases lt_or_gt_of_ne h2 with h' | h'
    · exact fin _ _ _ _ (airyPsi_one ⟨h, h'⟩) (c10 (abs_le.2 ⟨by linarith, by linarith⟩))
        (c22 (abs_le.2 ⟨by linarith, by linarith⟩))
    · exact fin _ _ _ _ (airyPsi_two h') (c11 (abs_le.2 ⟨by linarith, by linarith⟩))
        (c22 (abs_le.2 ⟨by linarith, by linarith⟩))

/-- The coefficient `Ψ_k` of `ζ^(-3k/2)` in the expansion at infinity. -/
noncomputable def airyPsiCoeff (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 * (3 / 2) ^ k : ℂ) • !![(-1) ^ k * ((airyU k : ℂ) + airyV k),
    I * ((airyU k : ℂ) - airyV k); -I * (-1) ^ k * ((airyU k : ℂ) - airyV k),
    (airyU k : ℂ) + airyV k]

theorem airyPsiCoeff_zero : airyPsiCoeff 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [airyPsiCoeff] <;> norm_num

theorem airyU_one : airyU 1 = 5 / 72 := by
  have h1 : Real.Gamma (3 * (1 : ℕ) + 1 / 2) = 5 / 2 * (3 / 2 * Real.Gamma ((1 : ℕ) + 1 / 2)) := by
    have e1 := Real.Gamma_add_one (s := 5 / 2) (by norm_num)
    have e2 := Real.Gamma_add_one (s := 3 / 2) (by norm_num)
    norm_num at e1 e2 ⊢
    rw [e1, e2]
  have h2 := (Gamma_half_pos 1).ne'
  rw [airyU, h1]
  generalize Real.Gamma ((1 : ℕ) + 1 / 2) = G at h2 ⊢
  field_simp; norm_num

theorem airyU_two : airyU 2 = 385 / 10368 := by
  have h1 : Real.Gamma (3 * (2 : ℕ) + 1 / 2) =
      11 / 2 * (9 / 2 * (7 / 2 * (5 / 2 * Real.Gamma ((2 : ℕ) + 1 / 2)))) := by
    have e : ∀ x : ℝ, x ≠ 0 → x * Real.Gamma x = Real.Gamma (x + 1) := fun x hx ↦
      (Real.Gamma_add_one hx).symm
    rw [show ((2 : ℕ) + 1 / 2 : ℝ) = 5 / 2 by norm_num, e _ (by norm_num),
      show (5 / 2 + 1 : ℝ) = 7 / 2 by norm_num, e _ (by norm_num),
      show (7 / 2 + 1 : ℝ) = 9 / 2 by norm_num, e _ (by norm_num),
      show (9 / 2 + 1 : ℝ) = 11 / 2 by norm_num, e _ (by norm_num)]
    norm_num
  have h2 := (Gamma_half_pos 2).ne'
  rw [airyU, h1]
  generalize Real.Gamma ((2 : ℕ) + 1 / 2) = G at h2 ⊢
  field_simp; norm_num [Nat.factorial]

/-- The coefficient `Ψ₁` of the chapter. -/
theorem airyPsiCoeff_one : airyPsiCoeff 1 = (1 / 48 : ℂ) • !![1, 6 * I; 6 * I, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [airyPsiCoeff, airyV, airyU_one] <;> ring

/-- The coefficient `Ψ₂` of the chapter. -/
theorem airyPsiCoeff_two :
    airyPsiCoeff 2 = (35 / 4608 : ℂ) • !![-1, 12 * I; -12 * I, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [airyPsiCoeff, airyV, airyU_two] <;> ring

/-- The entries of the truncated expansion. -/
private theorem sum_airyPsiCoeff (m : ℕ) (T : ℂ) :
    ∑ k ∈ Finset.range (m + 1), (T ^ k)⁻¹ • airyPsiCoeff k =
      !![1 / 2 * (invSum airyC m T + invSum airyD m T),
        I / 2 * (invSum airyC m (-T) - invSum airyD m (-T));
        I / 2 * (invSum airyD m T - invSum airyC m T),
        1 / 2 * (invSum airyC m (-T) + invSum airyD m (-T))] := by
  have e : ∀ k : ℕ, ((-T) ^ k)⁻¹ = (-1) ^ k * (T ^ k)⁻¹ := by
    intro k
    rw [neg_pow, mul_inv, ← inv_pow]; norm_num
  have e2 : ∀ k : ℕ, (-(3 / 2) : ℂ) ^ k = (-1) ^ k * (3 / 2) ^ k := fun k ↦ neg_pow _ _
  have e3 : ∀ k : ℕ, ((-1) ^ k * (-1) ^ k : ℂ) = 1 := fun k ↦ by rw [← mul_pow]; norm_num
  ext i j
  rw [Matrix.sum_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [invSum, e, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, airyPsiCoeff, Matrix.smul_apply, smul_eq_mul,
      airyC, airyD, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_div, ofReal_ofNat, e2] <;>
    refine Finset.sum_congr rfl fun k _ ↦ ?_
  · ring
  · linear_combination (-(T ^ k)⁻¹ * (3 / 2) ^ k * I / 2 * (airyU k - airyV k)) * e3 k
  · ring
  · linear_combination (-(T ^ k)⁻¹ * (3 / 2) ^ k / 2 * (airyU k + airyV k)) * e3 k

/-- **The expansion at infinity** to every order `m`: the error after the terms `Ψ_0, …, Ψ_m` is
`O(ζ^(-3(m+1)/2))`, uniformly off the contour. -/
theorem airy_expansion (m : ℕ) : (fun ζ ↦ (airyLeft ζ)⁻¹ * airyPsi ζ * (airyRight ζ)⁻¹ -
    ∑ k ∈ Finset.range (m + 1), ((ζ ^ (3 / 2 : ℂ)) ^ k)⁻¹ • airyPsiCoeff k)
    =O[airyRHP.atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(3 / 2 * (m + 1)) : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := exists_airyPsi_columns m
  refine isBigO_matrix fun i j ↦ IsBigO.of_bound C (eventually_inf_principal.2
    (.of_forall fun ζ hζ ↦ ?_))
  obtain ⟨e₁, e₂, e₃, e₄, ⟨n1, n2, n3, n4⟩, q1, q2, q3, q4⟩ := hC ζ hζ
  rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ ‖ζ‖ ^ (-(3 / 2 * (m + 1)) : ℝ) by positivity)]
  generalize C * ‖ζ‖ ^ (-(3 / 2 * (m + 1)) : ℝ) = δ at n1 n2 n3 n4 ⊢
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by rintro h; simp [h] at hs
  have hi : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by field_simp; rw [sq, hs]
  have h0 := (notMem_airy_contour.1 hζ).1
  have half : ∀ a b c : ℂ, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ‖c‖ ≤ 1 / 2 → ‖c * (a + b)‖ ≤ δ := by
    intro a b c ha hb hc
    rw [norm_mul]
    have := norm_add_le a b
    nlinarith [norm_nonneg (a + b), norm_nonneg c]
  have hn : ∀ x : ℂ, ‖-x‖ = ‖x‖ := norm_neg
  rw [airyLeft_inv h0, airyRight_inv, hi, sum_airyPsiCoeff]
  generalize invSum airyC m (ζ ^ (3 / 2 : ℂ)) = S₁ at q1 ⊢
  generalize invSum airyD m (ζ ^ (3 / 2 : ℂ)) = S₂ at q2 ⊢
  generalize invSum airyC m (-ζ ^ (3 / 2 : ℂ)) = S₃ at q3 ⊢
  generalize invSum airyD m (-ζ ^ (3 / 2 : ℂ)) = S₄ at q4 ⊢
  generalize ζ ^ (1 / 4 : ℂ) = A at q1 q3 ⊢
  generalize ζ ^ (-1 / 4 : ℂ) = B at q2 q4 ⊢
  generalize exp (2 / 3 * ζ ^ (3 / 2 : ℂ)) = E at q1 q2 ⊢
  generalize exp (-(2 / 3 * ζ ^ (3 / 2 : ℂ))) = E' at q3 q4 ⊢
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add]
  · refine (le_of_eq (congrArg norm ?_)).trans (half e₁ e₂ (1 / 2) n1 n2 (by simp))
    linear_combination (1 / 2 : ℂ) * q1 - I / 2 * q2 - (S₂ + e₂) / 2 * I_sq
  · refine (le_of_eq (congrArg norm ?_)).trans (half e₃ (-e₄) (I / 2) n3
      (by rwa [norm_neg]) (by simp))
    linear_combination (1 / 2 : ℂ) * q3 - I / 2 * q4
  · refine (le_of_eq (congrArg norm ?_)).trans (half e₂ (-e₁) (I / 2) n2
      (by rwa [norm_neg]) (by simp))
    linear_combination (1 / 2 : ℂ) * q2 - I / 2 * q1
  · refine (le_of_eq (congrArg norm ?_)).trans (half e₃ e₄ (1 / 2) n3 n4 (by simp))
    linear_combination (1 / 2 : ℂ) * q4 - I / 2 * q3 - (S₃ + e₃) / 2 * I_sq

theorem airy_isBigO : (fun ζ ↦ (airyLeft ζ)⁻¹ * airyPsi ζ * (airyRight ζ)⁻¹ - 1)
    =O[airyRHP.atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(3 / 2) : ℝ) := by
  have h := airy_expansion 0
  simpa [airyPsiCoeff_zero] using h

/-- **Existence.** The explicit Airy parametrix solves the Airy model Riemann-Hilbert problem. -/
theorem airyPsi_isSolution : airyRHP.IsSolution airyPsi where
  differentiableOn := airy_differentiableOn
  hasJump := airy_hasJump
  localBehavior := airy_localBehavior
  isBigO := airy_isBigO

/-- **Theorem (Chapter 1).** The Airy model problem has exactly one solution, `airyPsi`, and its
determinant is one. -/
theorem airy_existsUnique : airyRHP.IsSolution airyPsi ∧
    (∀ ζ ∈ airyRHP.contourᶜ, (airyPsi ζ).det = 1) ∧
    ∀ Ψ, airyRHP.IsSolution Ψ → ∀ ζ ∈ airyRHP.contourᶜ, Ψ ζ = airyPsi ζ :=
  ⟨airyPsi_isSolution, airy_det_eq_one airyPsi_isSolution,
    fun _ h ↦ airy_unique h airyPsi_isSolution⟩

end RiemannHilbert
