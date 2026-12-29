module

public import LocalParametrices.RiemannHilbert.Sectors
public import LocalParametrices.SpecialFunctions.ParabolicCylinder

/-!
# Chapter 10: the parabolic cylinder parametrix with complex parameters (Miller form)

The parameters are complex numbers `p`, `τp = τ₊`, `τm = τ₋` with `τ₊ τ₋ = exp (2πp) - 1`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The model problem -/

/-- The angles of the five rays, in increasing order. In the numbering of the chapter these are
`Σ₄, Σ₅, Σ₁, Σ₂, Σ₃`. -/
noncomputable def millerAngle : Fin 5 → ℝ := ![-(3 * π / 4), -(π / 4), π / 4, 3 * π / 4, π]

/-- Rays and jumps. The jumps are those of `Σ₄, Σ₅, Σ₁, Σ₂, Σ₃`, in this order. -/
noncomputable def millerJumpData (p τp τm : ℂ) : JumpData (Fin 2) (Fin 5) where
  ray k := Ray.ofAngle (millerAngle k)
  jump := ![fun ξ ↦ !![1, 0; -τp * exp (-(2 * π * p)) * exp (I * ξ ^ 2), 1],
    fun ξ ↦ !![1, τm * exp (-(I * ξ ^ 2)); 0, 1],
    fun ξ ↦ !![1, 0; τp * exp (I * ξ ^ 2), 1],
    fun ξ ↦ !![1, -τm * exp (-(2 * π * p)) * exp (-(I * ξ ^ 2)); 0, 1],
    fun _ ↦ !![exp (-(2 * π * p)), 0; 0, exp (2 * π * p)]]

/-- `ξ ^ (-i p σ₃)`. -/
noncomputable def millerRight (p ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ξ ^ (-(I * p)), 0; 0, ξ ^ (I * p)]

/-- **The model problem.** The chapter only asks for `P ξ^(i p σ₃) → 1` at infinity, that is, for a
solution in the sense of `ModelRHP.IsLimitSolution`. -/
noncomputable def millerRHP (p τp τm : ℂ) : ModelRHP (Fin 2) (Fin 5) where
  toJumpData := millerJumpData p τp τm
  localBehavior P := P =O[𝓝[(millerJumpData p τp τm).contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor := millerRight p
  expansion _ := 1
  decay := 1

variable {p τp τm r s ξ : ℂ}

theorem millerAngle_isSectorAngles : IsSectorAngles millerAngle where
  strictMono := by
    have := Real.pi_pos
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> simp [millerAngle] <;> linarith
  neg_pi_lt := by simp [millerAngle]; linarith [Real.pi_pos]
  last := rfl

theorem det_millerRight (h : ξ ≠ 0) : (millerRight p ξ).det = 1 := by
  rw [millerRight, Matrix.det_fin_two_of, ← cpow_add _ _ h]; simp

theorem millerRight_inv (h : ξ ≠ 0) :
    (millerRight p ξ)⁻¹ = !![ξ ^ (I * p), 0; 0, ξ ^ (-(I * p))] := by
  rw [inv_eq_of_det_one (det_millerRight h), millerRight]; simp

theorem millerRHP_admissible (p τp τm : ℂ) : (millerRHP p τp τm).Admissible := by
  refine .of_bounded (fun _ ↦ rfl) millerAngle_isSectorAngles.disjoint (fun _ h ↦ h) (fun _ ↦ rfl)
    (fun j z _ ↦ ?_) ?_ tendsto_const_nhds one_pos
  · change ((millerJumpData p τp τm).jump j z).det = 1
    fin_cases j <;> simp [millerJumpData, Matrix.det_fin_two, ← exp_add]
  · filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
    exact det_millerRight hz

/-! ### The connection coefficients -/

/-- The relations between the parameters and the coefficients `r`, `s` of the chapter, written
without division, so that they make sense for all values of `p`. -/
structure MillerCoeff (p τp τm r s : ℂ) : Prop where
  compat : τp * τm = exp (2 * π * p) - 1
  mul_eq : r * s = -2 * p
  r_minus : r * (Gamma (1 - I * p))⁻¹ * √π =
    exp (3 * π / 4 * I) * τm * exp (-(π * p / 2)) * 2 ^ (I * p)
  r_plus : r * τp = 2 * exp (π / 4 * I) * √π * exp (π * p / 2) * 2 ^ (I * p) * (Gamma (I * p))⁻¹
  s_plus : s * (Gamma (1 + I * p))⁻¹ * √π =
    exp (π / 4 * I) * τp * exp (-(π * p / 2)) * 2 ^ (-(I * p))
  s_minus : s * τm =
    2 * exp (3 * π / 4 * I) * √π * exp (π * p / 2) * 2 ^ (-(I * p)) * (Gamma (-(I * p)))⁻¹

/-! ### The explicit solution -/

/-- The first column, on the sheet determined by the angle `γ`. -/
noncomputable def millerU (p s : ℂ) (γ : ℝ) (ξ : ℂ) : Fin 2 → ℂ :=
  ![2 ^ (I * p / 2) * exp (γ * (I * p) * I) * weberH (I * p) (√2 * (exp (γ * I) * ξ)),
    I * s / 2 * (√2 * exp (γ * I)) * (2 ^ (I * p / 2) * exp (γ * (I * p) * I)) *
      weberH (1 + I * p) (√2 * (exp (γ * I) * ξ))]

/-- The second column, on the sheet determined by the angle `γ`. -/
noncomputable def millerV (p r : ℂ) (γ : ℝ) (ξ : ℂ) : Fin 2 → ℂ :=
  ![-(I * r / 2) * (√2 * exp (γ * I)) * (2 ^ (-(I * p / 2)) * exp (γ * -(I * p) * I)) *
      weberH (1 - I * p) (√2 * (exp (γ * I) * ξ)),
    2 ^ (-(I * p / 2)) * exp (γ * -(I * p) * I) * weberH (-(I * p)) (√2 * (exp (γ * I) * ξ))]

/-- The entire matrix with columns `millerU` and `millerV`. -/
noncomputable def millerMat (p r s : ℂ) (γ₁ γ₂ : ℝ) (ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![millerU p s γ₁ ξ 0, millerV p r γ₂ ξ 0; millerU p s γ₁ ξ 1, millerV p r γ₂ ξ 1]

/-- The sheets used in the sectors `S₋₂, S₋₁, S₀, S₁, S₂`. -/
noncomputable def millerSheet : Fin 5 → ℝ × ℝ :=
  ![(5 * π / 4, 3 * π / 4), (π / 4, 3 * π / 4), (π / 4, -(π / 4)), (-(3 * π / 4), -(π / 4)),
    (-(3 * π / 4), -(5 * π / 4))]

/-- A function given, in each of the five sectors, by a member `F γ₁ γ₂` of a family of functions
which depends on two sheets. -/
noncomputable def onSheets (F : ℝ → ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ξ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if arg ξ < -(3 * π / 4) then F (5 * π / 4) (3 * π / 4) ξ
  else if arg ξ < -(π / 4) then F (π / 4) (3 * π / 4) ξ
  else if arg ξ < π / 4 then F (π / 4) (-(π / 4)) ξ
  else if arg ξ < 3 * π / 4 then F (-(3 * π / 4)) (-(π / 4)) ξ
  else F (-(3 * π / 4)) (-(5 * π / 4)) ξ

theorem onSheets_isSectorial (F : ℝ → ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsSectorial millerAngle (onSheets F) fun k ↦ F (millerSheet k).1 (millerSheet k).2 := by
  have hπ := Real.pi_pos
  intro k z _ hz
  obtain ⟨h1, h2⟩ := hz
  fin_cases k
  · change arg z < -(3 * π / 4) at h2
    rw [onSheets, ite_eq_left h2]; rfl
  · change -(3 * π / 4) < arg z at h1
    change arg z < -(π / 4) at h2
    rw [onSheets, ite_eq_right (by linarith), ite_eq_left h2]; rfl
  · change -(π / 4) < arg z at h1
    change arg z < π / 4 at h2
    rw [onSheets, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]; rfl
  · change π / 4 < arg z at h1
    change arg z < 3 * π / 4 at h2
    rw [onSheets, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left h2]; rfl
  · change 3 * π / 4 < arg z at h1
    rw [onSheets, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]; rfl

/-- **The explicit solution**, sector by sector. -/
noncomputable def millerP (p r s ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  onSheets (millerMat p r s) ξ

theorem millerP_isSectorial (p r s : ℂ) : IsSectorial millerAngle (millerP p r s)
    fun k ↦ millerMat p r s (millerSheet k).1 (millerSheet k).2 :=
  onSheets_isSectorial _

/-- Complex conjugation exchanges the sheets. -/
theorem onSheets_conj (F G : ℝ → ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (h0 : ∀ k, arg ξ ≠ millerAngle k) :
    ∃ γ₁ γ₂ : ℝ, onSheets F ξ = F γ₁ γ₂ ξ ∧
      onSheets G ((starRingEnd ℂ) ξ) = G (-γ₂) (-γ₁) ((starRingEnd ℂ) ξ) := by
  have hπ := Real.pi_pos
  have n0 : arg ξ ≠ -(3 * π / 4) := h0 0
  have n1 : arg ξ ≠ -(π / 4) := h0 1
  have n2 : arg ξ ≠ π / 4 := h0 2
  have n3 : arg ξ ≠ 3 * π / 4 := h0 3
  have n4 : arg ξ ≠ π := h0 4
  simp only [onSheets, arg_conj, ite_eq_right n4]
  rcases lt_or_gt_of_ne n0 with h1 | h1
  · refine ⟨_, _, ite_eq_left h1, ?_⟩
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith)]
  rcases lt_or_gt_of_ne n1 with h2 | h2
  · refine ⟨_, _, (ite_eq_right (by linarith)).trans (ite_eq_left h2), ?_⟩
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_left (by linarith)]
  rcases lt_or_gt_of_ne n2 with h3 | h3
  · refine ⟨π / 4, -(π / 4), ?_, ?_⟩
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h3]
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith),
        neg_neg]
  rcases lt_or_gt_of_ne n3 with h4 | h4
  · refine ⟨-(3 * π / 4), -(π / 4), ?_, ?_⟩
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_left h4]
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), neg_neg, neg_neg]
  · refine ⟨-(3 * π / 4), -(5 * π / 4), ?_, ?_⟩
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith)]
    · rw [ite_eq_left (by linarith), neg_neg, neg_neg]

/-- The rotation by `π` shifts the sheets. -/
theorem onSheets_neg (F G : ℝ → ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (hξ : 0 < ξ.im)
    (h0 : ∀ k, arg ξ ≠ millerAngle k) : ∃ γ₁ γ₂ : ℝ,
      onSheets F ξ = F (γ₁ - π) (γ₂ - π) ξ ∧ onSheets G (-ξ) = G γ₁ γ₂ (-ξ) := by
  have hπ := Real.pi_pos
  have h1 : 0 ≤ arg ξ := arg_nonneg_iff.2 hξ.le
  have n1 : arg ξ ≠ π / 4 := h0 2
  have n2 : arg ξ ≠ 3 * π / 4 := h0 3
  have n3 : arg ξ ≠ 0 := fun h ↦ hξ.ne' (arg_eq_zero_iff.1 h).2
  have h1' : 0 < arg ξ := lt_of_le_of_ne h1 n3.symm
  simp only [onSheets, arg_neg_eq_arg_sub_pi_of_im_pos hξ]
  have e1 : 5 * π / 4 - π = π / 4 := by ring
  have e2 : 3 * π / 4 - π = -(π / 4) := by ring
  have e3 : π / 4 - π = -(3 * π / 4) := by ring
  have e4 : -(π / 4) - π = -(5 * π / 4) := by ring
  rcases lt_or_gt_of_ne n1 with h2 | h2
  · refine ⟨5 * π / 4, 3 * π / 4, ?_, ?_⟩
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2, e1, e2]
    · rw [ite_eq_left (by linarith)]
  rcases lt_or_gt_of_ne n2 with h3 | h3
  · refine ⟨π / 4, 3 * π / 4, ?_, ?_⟩
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_left h3, e3, e2]
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
  · have h4 := arg_le_pi ξ
    refine ⟨π / 4, -(π / 4), ?_, ?_⟩
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith), e3, e4]
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]

theorem differentiable_millerMat (p r s : ℂ) (γ₁ γ₂ : ℝ) :
    Differentiable ℂ (millerMat p r s γ₁ γ₂) := by
  have h : ∀ (a : ℂ) (γ : ℝ), Differentiable ℂ fun ξ ↦ weberH a (√2 * (exp (γ * I) * ξ)) :=
    fun a γ ↦ (differentiable_weberH a).comp (by fun_prop)
  intro z
  rw [← differentiableWithinAt_univ]
  refine ModelRHP.differentiableWithinAt_matrix fun i j ↦ DifferentiableAt.differentiableWithinAt ?_
  match i, j with
  | 0, 0 => exact ((h _ _) z).const_mul _
  | 0, 1 => exact ((h _ _) z).const_mul _
  | 1, 0 => exact ((h _ _) z).const_mul _
  | 1, 1 => exact ((h _ _) z).const_mul _

/-! ### The jumps -/

theorem sqrt_two_mul_self' : (√2 : ℂ) * √2 = 2 := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem exp_quarter_sq : exp (π / 4 * I) ^ 2 = I := by
  rw [← exp_natCast_mul]
  have e : ((2 : ℕ) : ℂ) * (π / 4 * I) = π / 2 * I := by push_cast; ring
  rw [e, exp_pi_div_two_mul_I]

theorem exp_angles : exp (((π / 4 : ℝ) : ℂ) * I) = exp (π / 4 * I) ∧
    exp ((-(π / 4) : ℝ) * I) = -I * exp (π / 4 * I) ∧
    exp ((3 * π / 4 : ℝ) * I) = I * exp (π / 4 * I) ∧
    exp ((-(3 * π / 4) : ℝ) * I) = -exp (π / 4 * I) ∧
    exp ((5 * π / 4 : ℝ) * I) = -exp (π / 4 * I) ∧
    exp ((-(5 * π / 4) : ℝ) * I) = I * exp (π / 4 * I) := by
  have h1 := exp_pi_div_two_mul_I
  have h2 : exp (-(π / 2 * I)) = -I := by rw [exp_neg, h1, inv_I]
  have h3 := exp_pi_mul_I
  have h4 : exp (-(π * I)) = -1 := by rw [exp_neg, h3]; norm_num
  refine ⟨by push_cast; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h2, ← exp_add]; congr 1; push_cast; ring
  · trans exp (π / 2 * I) * exp (π / 4 * I)
    · rw [← exp_add]; congr 1; push_cast; ring
    · rw [h1]
  · trans exp (-(π * I)) * exp (π / 4 * I)
    · rw [← exp_add]; congr 1; push_cast; ring
    · rw [h4]; ring
  · trans exp (π * I) * exp (π / 4 * I)
    · rw [← exp_add]; congr 1; push_cast; ring
    · rw [h3]; ring
  · trans -1 * (-I * exp (π / 4 * I))
    · rw [← h2, ← h4, ← exp_add, ← exp_add]; congr 1; push_cast; ring
    · ring

theorem exp_powers (p : ℂ) :
    exp (((π / 4 : ℝ) : ℂ) * (I * p) * I) = (exp (π * p / 4))⁻¹ ∧
    exp ((-(3 * π / 4) : ℝ) * (I * p) * I) = exp (π * p / 4) ^ 3 ∧
    exp ((5 * π / 4 : ℝ) * (I * p) * I) = (exp (π * p / 4) ^ 5)⁻¹ ∧
    exp ((-(π / 4) : ℝ) * -(I * p) * I) = (exp (π * p / 4))⁻¹ ∧
    exp ((3 * π / 4 : ℝ) * -(I * p) * I) = exp (π * p / 4) ^ 3 ∧
    exp ((-(5 * π / 4) : ℝ) * -(I * p) * I) = (exp (π * p / 4) ^ 5)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [← exp_natCast_mul, ← exp_neg]
    congr 1
    push_cast
  · linear_combination (π / 4 * p) * I_sq
  · linear_combination (-(3 * π / 4) * p) * I_sq
  · linear_combination (5 * π / 4 * p) * I_sq
  · linear_combination (π / 4 * p) * I_sq
  · linear_combination (-(3 * π / 4) * p) * I_sq
  · linear_combination (5 * π / 4 * p) * I_sq

theorem exp_connection (p : ℂ) :
    exp (π * (I * p) * I) = (exp (π * p / 4) ^ 4)⁻¹ ∧
    exp (π * (I * p - 1) / 2 * I) = -I * (exp (π * p / 4) ^ 2)⁻¹ ∧
    exp (π * (1 + I * p) * I) = -(exp (π * p / 4) ^ 4)⁻¹ ∧
    exp (π * (1 + I * p - 1) / 2 * I) = (exp (π * p / 4) ^ 2)⁻¹ ∧
    exp (π * (1 - I * p) * I) = -exp (π * p / 4) ^ 4 ∧
    exp (π * (1 - I * p - 1) / 2 * I) = exp (π * p / 4) ^ 2 ∧
    exp (π * -(I * p) * I) = exp (π * p / 4) ^ 4 ∧
    exp (π * (-(I * p) - 1) / 2 * I) = -I * exp (π * p / 4) ^ 2 := by
  have h2 : exp (-(π / 2 * I)) = -I := by rw [exp_neg, exp_pi_div_two_mul_I, inv_I]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [← exp_natCast_mul, ← exp_neg]; congr 1; push_cast; linear_combination π * p * I_sq
  · rw [← h2]; simp only [← exp_natCast_mul, ← exp_neg, ← exp_add]
    congr 1; push_cast; linear_combination π * p / 2 * I_sq
  · rw [← neg_one_mul, ← exp_pi_mul_I]; simp only [← exp_natCast_mul, ← exp_neg, ← exp_add]
    congr 1; push_cast; linear_combination π * p * I_sq
  · simp only [← exp_natCast_mul, ← exp_neg]
    congr 1; push_cast; linear_combination π * p / 2 * I_sq
  · rw [← neg_one_mul, ← exp_pi_mul_I]; simp only [← exp_natCast_mul, ← exp_add]
    congr 1; push_cast; linear_combination -π * p * I_sq
  · simp only [← exp_natCast_mul]; congr 1; push_cast; linear_combination -π * p / 2 * I_sq
  · simp only [← exp_natCast_mul]; congr 1; push_cast; linear_combination -π * p * I_sq
  · rw [← h2]; simp only [← exp_natCast_mul, ← exp_add]
    congr 1; push_cast; linear_combination -π * p / 2 * I_sq

theorem two_cpow_facts (p : ℂ) : (2 : ℂ) ^ (I * p) = (2 ^ (I * p / 2)) ^ 2 ∧
    (2 : ℂ) ^ (-(I * p / 2)) = (2 ^ (I * p / 2))⁻¹ ∧
    (2 : ℂ) ^ (-(I * p)) = ((2 ^ (I * p / 2)) ^ 2)⁻¹ := by
  have h : (2 : ℂ) ^ (I * p) = (2 ^ (I * p / 2)) ^ 2 := by
    rw [pow_two, ← cpow_add _ _ two_ne_zero]; ring_nf
  exact ⟨h, cpow_neg _ _, by rw [cpow_neg, h]⟩

theorem exp_coeff (p : ℂ) : exp (3 * π / 4 * I) = I * exp (π / 4 * I) ∧
    exp (-(π * p / 2)) = (exp (π * p / 4) ^ 2)⁻¹ ∧ exp (π * p / 2) = exp (π * p / 4) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← exp_angles.2.2.1]; congr 1; push_cast; ring
  · rw [← exp_natCast_mul, ← exp_neg]; congr 1; push_cast; ring
  · rw [← exp_natCast_mul]; congr 1; push_cast; ring

theorem millerU_jump (h : MillerCoeff p τp τm r s) (ξ : ℂ) (i : Fin 2) :
    millerU p s (-(3 * π / 4)) ξ i =
      millerU p s (π / 4) ξ i + τp * exp (I * ξ ^ 2) * millerV p r (-(π / 4)) ξ i := by
  obtain ⟨a1, a2, -, a4, -, -⟩ := exp_angles
  obtain ⟨b1, b2, -, b4, -, -⟩ := exp_powers p
  obtain ⟨c1, c2, c3, c4, -, -, -, -⟩ := exp_connection p
  obtain ⟨d1, d2, d3⟩ := two_cpow_facts p
  obtain ⟨e1, e2, e3⟩ := exp_coeff p
  have hr := h.r_plus
  have hs := h.s_plus
  have hω := exp_quarter_sq
  have h22 := sqrt_two_mul_self'
  rw [e3, d1] at hr
  rw [e2, d3] at hs
  have hT : (2 : ℂ) ^ (I * p / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hq := exp_ne_zero (π * p / 4)
  have x1 : (√2 : ℂ) * (-exp (π / 4 * I) * ξ) = -(√2 * (exp (π / 4 * I) * ξ)) := by ring
  have x2 : I * -(√2 * (exp (π / 4 * I) * ξ)) = √2 * (-I * exp (π / 4 * I) * ξ) := by ring
  have x3 : (-(√2 * (exp (π / 4 * I) * ξ))) ^ 2 / 2 = I * ξ ^ 2 := by
    linear_combination (exp (π / 4 * I) ^ 2 * ξ ^ 2 / 2) * h22 + ξ ^ 2 * hω
  have k1 := weberH_connection (I * p) (-(√2 * (exp (π / 4 * I) * ξ)))
  have k2 := weberH_connection (1 + I * p) (-(√2 * (exp (π / 4 * I) * ξ)))
  rw [x2, x3, neg_neg] at k1 k2
  rw [c1, c2] at k1
  rw [c3, c4, show 1 - (1 + I * p) = -(I * p) by ring] at k2
  simp only [millerU, millerV, a1, a2, a4, b1, b2, b4, d2, x1]
  set ω := exp (π / 4 * I)
  set q := exp (π * p / 4)
  set T := (2 : ℂ) ^ (I * p / 2)
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [k1]
    generalize (Gamma (I * p))⁻¹ = G at hr ⊢
    generalize weberH (1 - I * p) (√2 * (-I * ω * ξ)) = W
    field_simp
    linear_combination (-I ^ 2 * √2 * exp (I * ξ ^ 2) * W * ω) * hr -
      2 * √2 * √π * exp (I * ξ ^ 2) * W * q ^ 2 * T ^ 2 * G * (I ^ 2 * hω + I * I_sq)
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [k2]
    generalize (Gamma (1 + I * p))⁻¹ = G at hs ⊢
    generalize weberH (-(I * p)) (√2 * (-I * ω * ξ)) = W
    field_simp at hs ⊢
    linear_combination (-I * ω * √2 ^ 2 * exp (I * ξ ^ 2) * W) * hs -
      exp (I * ξ ^ 2) * W * τp * (I * ω ^ 2 * h22 + 2 * I * hω + 2 * I_sq)

theorem millerV_jump (h : MillerCoeff p τp τm r s) (ξ : ℂ) (i : Fin 2) :
    millerV p r (-(π / 4)) ξ i =
      millerV p r (3 * π / 4) ξ i + τm * exp (-(I * ξ ^ 2)) * millerU p s (π / 4) ξ i := by
  obtain ⟨a1, a2, a3, -, -, -⟩ := exp_angles
  obtain ⟨b1, -, -, b4, b5, -⟩ := exp_powers p
  obtain ⟨-, -, -, -, c5, c6, c7, c8⟩ := exp_connection p
  obtain ⟨d1, d2, d3⟩ := two_cpow_facts p
  obtain ⟨e1, e2, e3⟩ := exp_coeff p
  have hr := h.r_minus
  have hs := h.s_minus
  have hω := exp_quarter_sq
  have h22 := sqrt_two_mul_self'
  rw [e1, e2, d1] at hr
  rw [e1, e3, d3] at hs
  have hT : (2 : ℂ) ^ (I * p / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hq := exp_ne_zero (π * p / 4)
  have x1 : (√2 : ℂ) * (I * exp (π / 4 * I) * ξ) = -(√2 * (-I * exp (π / 4 * I) * ξ)) := by ring
  have x2 : I * (√2 * (-I * exp (π / 4 * I) * ξ)) = √2 * (exp (π / 4 * I) * ξ) := by
    linear_combination -√2 * exp (π / 4 * I) * ξ * I_sq
  have x3 : (√2 * (-I * exp (π / 4 * I) * ξ)) ^ 2 / 2 = -(I * ξ ^ 2) := by
    linear_combination (I ^ 2 * exp (π / 4 * I) ^ 2 * ξ ^ 2 / 2) * h22 + I ^ 2 * ξ ^ 2 * hω +
      I * ξ ^ 2 * I_sq
  have k1 := weberH_connection (1 - I * p) (√2 * (-I * exp (π / 4 * I) * ξ))
  have k2 := weberH_connection (-(I * p)) (√2 * (-I * exp (π / 4 * I) * ξ))
  rw [x2, x3] at k1 k2
  rw [c5, c6, show 1 - (1 - I * p) = I * p by ring] at k1
  rw [c7, c8, show 1 - -(I * p) = 1 + I * p by ring] at k2
  simp only [millerU, millerV, a1, a2, a3, b1, b4, b5, d2, x1]
  set ω := exp (π / 4 * I)
  set q := exp (π * p / 4)
  set T := (2 : ℂ) ^ (I * p / 2)
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [k1]
    generalize (Gamma (1 - I * p))⁻¹ = G at hr ⊢
    generalize weberH (I * p) (√2 * (ω * ξ)) = W
    field_simp at hr ⊢
    linear_combination (I ^ 2 * ω * √2 ^ 2 * exp (-(I * ξ ^ 2)) * W) * hr +
      exp (-(I * ξ ^ 2)) * W * τm * T ^ 2 *
        (I ^ 3 * ω ^ 2 * h22 + 2 * I ^ 3 * hω + 2 * (I ^ 2 - 1) * I_sq)
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [k2]
    generalize (Gamma (-(I * p)))⁻¹ = G at hs ⊢
    generalize weberH (1 + I * p) (√2 * (ω * ξ)) = W
    field_simp at hs ⊢
    linear_combination (-I * ω * √2 * exp (-(I * ξ ^ 2)) * W) * hs -
      2 * √2 * √π * q ^ 2 * G * exp (-(I * ξ ^ 2)) * W * (I ^ 2 * hω + I * I_sq)

theorem exp_period (p : ℂ) : exp (-(2 * π * p)) = (exp (π * p / 4) ^ 8)⁻¹ := by
  rw [← exp_natCast_mul, ← exp_neg]; congr 1; push_cast; ring

theorem millerU_period (p s ξ : ℂ) (i : Fin 2) :
    millerU p s (5 * π / 4) ξ i = exp (-(2 * π * p)) * millerU p s (-(3 * π / 4)) ξ i := by
  obtain ⟨-, -, -, a4, a5, -⟩ := exp_angles
  obtain ⟨-, b2, b3, -, -, -⟩ := exp_powers p
  have hq := exp_ne_zero (π * p / 4)
  simp only [millerU, a4, a5, b2, b3, exp_period]
  fin_cases i <;> simp <;> field_simp

theorem millerV_period (p r ξ : ℂ) (i : Fin 2) :
    millerV p r (-(5 * π / 4)) ξ i = exp (-(2 * π * p)) * millerV p r (3 * π / 4) ξ i := by
  obtain ⟨-, -, a3, -, -, a6⟩ := exp_angles
  obtain ⟨-, -, -, -, b5, b6⟩ := exp_powers p
  have hq := exp_ne_zero (π * p / 4)
  simp only [millerV, a3, a6, b5, b6, exp_period]
  fin_cases i <;> simp <;> field_simp

/-- **The jump relations** between the entire matrices of adjacent sectors, at every point. -/
theorem millerMat_jump (h : MillerCoeff p τp τm r s) (z : ℂ) :
    (∀ j : Fin 4, millerMat p r s (millerSheet j.succ).1 (millerSheet j.succ).2 z =
      millerMat p r s (millerSheet j.castSucc).1 (millerSheet j.castSucc).2 z *
        (millerJumpData p τp τm).jump j.castSucc z) ∧
    millerMat p r s (millerSheet 0).1 (millerSheet 0).2 z =
      millerMat p r s (millerSheet 4).1 (millerSheet 4).2 z *
        (millerJumpData p τp τm).jump 4 z := by
  have e3 : exp (-(2 * π * p)) * exp (2 * π * p) = 1 := by rw [← exp_add]; simp
  have e4 : ∀ z : ℂ, exp (I * z ^ 2) * exp (-(I * z ^ 2)) = 1 := fun z ↦ by rw [← exp_add]; simp
  have e5 := h.compat
  -- the two jumps which follow from the others
  have j4 : ∀ z i, millerU p s (π / 4) z i = millerU p s (5 * π / 4) z i +
      millerV p r (3 * π / 4) z i * (-τp * exp (-(2 * π * p)) * exp (I * z ^ 2)) := by
    intro z i
    rw [millerU_period, millerU_jump h, millerV_jump h]
    linear_combination -(millerU p s (π / 4) z i) * (exp (-(2 * π * p)) * τp * τm * e4 z +
      exp (-(2 * π * p)) * e5 + e3)
  have j2 : ∀ z i, millerV p r (-(5 * π / 4)) z i =
      millerU p s (-(3 * π / 4)) z i * (-τm * exp (-(2 * π * p)) * exp (-(I * z ^ 2))) +
        millerV p r (-(π / 4)) z i := by
    intro z i
    rw [millerV_period, millerU_jump h, millerV_jump h]
    linear_combination (millerV p r (3 * π / 4) z i + τm * exp (-(I * z ^ 2)) *
      millerU p s (π / 4) z i) * (exp (-(2 * π * p)) * τp * τm * e4 z +
        exp (-(2 * π * p)) * e5 + e3)
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j
    · change millerMat p r s (π / 4) (3 * π / 4) z = millerMat p r s (5 * π / 4) (3 * π / 4) z *
        !![1, 0; -τp * exp (-(2 * π * p)) * exp (I * z ^ 2), 1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [millerMat, j4 z, -neg_mul]
    · change millerMat p r s (π / 4) (-(π / 4)) z = millerMat p r s (π / 4) (3 * π / 4) z *
        !![1, τm * exp (-(I * z ^ 2)); 0, 1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [millerMat, millerV_jump h z] <;> ring
    · change millerMat p r s (-(3 * π / 4)) (-(π / 4)) z = millerMat p r s (π / 4) (-(π / 4)) z *
        !![1, 0; τp * exp (I * z ^ 2), 1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [millerMat, millerU_jump h z] <;> ring
    · change millerMat p r s (-(3 * π / 4)) (-(5 * π / 4)) z =
        millerMat p r s (-(3 * π / 4)) (-(π / 4)) z *
          !![1, -τm * exp (-(2 * π * p)) * exp (-(I * z ^ 2)); 0, 1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [millerMat, j2 z, -neg_mul]
  · change millerMat p r s (5 * π / 4) (3 * π / 4) z =
      millerMat p r s (-(3 * π / 4)) (-(5 * π / 4)) z *
        !![exp (-(2 * π * p)), 0; 0, exp (2 * π * p)]
    have j3 : ∀ i, millerV p r (3 * π / 4) z i =
        millerV p r (-(5 * π / 4)) z i * exp (2 * π * p) := fun i ↦ by
      rw [millerV_period]; linear_combination -(millerV p r (3 * π / 4) z i) * e3
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [millerMat, Matrix.mul_fin_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, millerU_period, j3] <;> ring

theorem millerP_hasJump (h : MillerCoeff p τp τm r s) :
    (millerJumpData p τp τm).HasJump (millerP p r s) := by
  have hc := fun k z ↦ (differentiable_millerMat p r s (millerSheet k).1
    (millerSheet k).2).continuous.continuousAt (x := z)
  exact (millerP_isSectorial p r s).hasJump millerAngle_isSectorAngles (fun _ ↦ rfl)
    (fun k z _ _ ↦ hc k z) (fun k z _ _ ↦ hc _ z) (fun z _ _ ↦ hc 0 z)
    (fun j z _ _ ↦ (millerMat_jump h z).1 j) fun z _ _ ↦ (millerMat_jump h z).2

end RiemannHilbert
