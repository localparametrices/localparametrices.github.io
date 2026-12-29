module

public import LocalParametrices.RiemannHilbert.EssentialForm
public import LocalParametrices.RiemannHilbert.Sectors
public import LocalParametrices.SpecialFunctions.PearceyIntegral

/-!
# Chapter 15: the Pearcey local parametrix, the problem and its solution

* `pearceyRHP ρ`: the Pearcey model Riemann-Hilbert problem, of size `3 × 3`. All six rays are
  oriented outward. The rays are listed by increasing angle.
* `pearceyRHP_admissible`: the data are admissible, so that solutions are unique, with determinant
  one.
* `pearceyPsi ρ`: the explicit solution in terms of the Pearcey integrals.
* `pearceyPsi_hasJump`, `pearceyPsi_isBigO`: the jumps, and the behaviour at the origin.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-! ### The model problem -/

/-- The angles of the six rays. -/
noncomputable def pearceyAngle : Fin 6 → ℝ := ![-(3 * π / 4), -(π / 4), 0, π / 4, 3 * π / 4, π]

/-- The six jump matrices, in the order of the angles. -/
def pearceyJump : Fin 6 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![1, 0, 0; 0, 1, 0; -1, 1, 1], !![1, 0, 0; 1, 1, -1; 0, 0, 1], !![0, 1, 0; -1, 0, 0; 0, 0, 1],
    !![1, 0, 0; 1, 1, 1; 0, 0, 1], !![1, 0, 0; 0, 1, 0; -1, -1, 1],
    !![0, 0, -1; 0, 1, 0; 1, 0, 0]]

/-- Rays and jumps of the Pearcey problem. -/
noncomputable def pearceyJumpData : JumpData (Fin 3) (Fin 6) where
  ray k := Ray.ofAngle (pearceyAngle k)
  jump k _ := pearceyJump k

/-- `diag (ζ ^ (-1 / 3), 1, ζ ^ (1 / 3))`. -/
noncomputable def pearceyP0 (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![ζ ^ (-1 / 3 : ℂ), 1, ζ ^ (1 / 3 : ℂ)]

/-- The phases `θ_k`, with `ω = exp (2 π i / 3)`. -/
noncomputable def pearceyPhase (k : ℕ) (ρ ζ : ℂ) : ℂ :=
  3 / 4 * cubeRoot ^ (2 * k) * ζ ^ (4 / 3 : ℂ) + ρ / 2 * cubeRoot ^ k * ζ ^ (2 / 3 : ℂ)

/-- The unitary matrix `L̂₊`. -/
noncomputable def pearceyLp : Matrix (Fin 3) (Fin 3) ℂ :=
  (I * √3)⁻¹ • !![-cubeRoot, cubeRoot ^ 2, 1; -1, 1, 1; -cubeRoot ^ 2, cubeRoot, 1]

/-- The unitary matrix `L̂₋`. -/
noncomputable def pearceyLm : Matrix (Fin 3) (Fin 3) ℂ :=
  (I * √3)⁻¹ • !![cubeRoot ^ 2, cubeRoot, 1; 1, 1, 1; cubeRoot, cubeRoot ^ 2, 1]

/-- The factor `P₀ L̂± D±` of the asymptotics. -/
noncomputable def pearceyRight (ρ ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if 0 < ζ.im then
    pearceyP0 ζ * pearceyLp * Matrix.diagonal
      ![exp (pearceyPhase 1 ρ ζ), exp (pearceyPhase 2 ρ ζ), exp (pearceyPhase 3 ρ ζ)]
  else
    pearceyP0 ζ * pearceyLm * Matrix.diagonal
      ![exp (pearceyPhase 2 ρ ζ), exp (pearceyPhase 1 ρ ζ), exp (pearceyPhase 3 ρ ζ)]

/-- The coefficient of `1 / ζ`. -/
noncomputable def pearceyM1 (ρ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -ρ / 6 + ρ ^ 3 / 54, 0;
    -5 / 36 - 5 * ρ ^ 2 / 72 + ρ ^ 6 / 5832, 0, ρ / 6 + ρ ^ 3 / 54;
    0, -5 / 36 + 5 * ρ ^ 2 / 72 - ρ ^ 6 / 5832, 0]

/-- **The Pearcey model Riemann-Hilbert problem.** The solution is bounded at the origin, and
`Ψ = (1 + M₁ / ζ + O(ζ⁻²)) P₀ L̂± D±` at infinity. -/
noncomputable def pearceyRHP (ρ : ℂ) : ModelRHP (Fin 3) (Fin 6) where
  toJumpData := pearceyJumpData
  localBehavior Ψ := Ψ =O[𝓝[pearceyJumpData.contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor := pearceyRight ρ
  expansion ζ := 1 + ζ⁻¹ • pearceyM1 ρ
  decay := 2

theorem pearceyAngle_isSectorAngles : IsSectorAngles pearceyAngle where
  strictMono := by
    have := Real.pi_pos
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> simp [pearceyAngle] <;> linarith
  neg_pi_lt := by simp [pearceyAngle]; linarith [Real.pi_pos]
  last := rfl

/-! ### Determinants -/

theorem sqrt_three_ne_zero : (√3 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'

theorem cubeRoot_eq : cubeRoot = -1 / 2 + √3 / 2 * I := by
  rw [cubeRoot]; push_cast; ring

theorem det_pearceyP0 {ζ : ℂ} (h : ζ ≠ 0) : (pearceyP0 ζ).det = 1 := by
  rw [pearceyP0, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_one]
  rw [← cpow_add _ _ h]; norm_num

theorem cubeRoot_sq_sub : cubeRoot ^ 2 - cubeRoot = -(I * √3) := by
  rw [cubeRoot_eq]
  linear_combination (3 / 4 : ℂ) * I_sq + 1 / 4 * I ^ 2 * sqrt_three_mul_self

theorem pearcey_scalar : (I * (√3 : ℂ))⁻¹ ^ 3 * (3 * -(I * √3)) = 1 := by
  have := sqrt_three_ne_zero
  have h : (I * (√3 : ℂ)) ^ 2 = -3 := by
    linear_combination (√3 : ℂ) ^ 2 * I_sq - sqrt_three_mul_self
  have h0 : I * (√3 : ℂ) ≠ 0 := mul_ne_zero I_ne_zero this
  generalize I * (√3 : ℂ) = a at *
  field_simp
  linear_combination -h

theorem det_pearceyLp : pearceyLp.det = 1 := by
  rw [pearceyLp, Matrix.det_smul, Matrix.det_fin_three, Fintype.card_fin]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.cons_val_fin_one]
  linear_combination pearcey_scalar + (I * (√3 : ℂ))⁻¹ ^ 3 * (3 * cubeRoot_sq_sub -
    cubeRoot * cubeRoot_pow_three)

theorem det_pearceyLm : pearceyLm.det = 1 := by
  rw [pearceyLm, Matrix.det_smul, Matrix.det_fin_three, Fintype.card_fin]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.cons_val_fin_one]
  linear_combination pearcey_scalar + (I * (√3 : ℂ))⁻¹ ^ 3 * (3 * cubeRoot_sq_sub -
    cubeRoot * cubeRoot_pow_three)

theorem pearceyPhase_sum (ρ ζ : ℂ) :
    pearceyPhase 1 ρ ζ + pearceyPhase 2 ρ ζ + pearceyPhase 3 ρ ζ = 0 := by
  unfold pearceyPhase
  linear_combination (3 / 4 * ζ ^ (4 / 3 : ℂ) + ρ / 2 * ζ ^ (2 / 3 : ℂ)) * cubeRoot_sq_add +
    (3 / 4 * ζ ^ (4 / 3 : ℂ) * (cubeRoot + cubeRoot ^ 3 + 1) + ρ / 2 * ζ ^ (2 / 3 : ℂ)) *
      cubeRoot_pow_three

theorem det_pearceyRight (ρ : ℂ) {ζ : ℂ} (h : ζ ≠ 0) : (pearceyRight ρ ζ).det = 1 := by
  have h1 := pearceyPhase_sum ρ ζ
  rw [pearceyRight]
  split_ifs
  · rw [Matrix.det_mul, Matrix.det_mul, det_pearceyP0 h, det_pearceyLp, Matrix.det_diagonal,
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, ← exp_add]
    rw [h1, exp_zero]
  · rw [Matrix.det_mul, Matrix.det_mul, det_pearceyP0 h, det_pearceyLm, Matrix.det_diagonal,
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, ← exp_add]
    rw [add_comm (pearceyPhase 2 ρ ζ), h1, exp_zero]

theorem det_pearceyJump (k : Fin 6) : (pearceyJump k).det = 1 := by
  fin_cases k <;> simp [pearceyJump, Matrix.det_fin_three]

theorem pearcey_basePoints (ρ : ℂ) : (pearceyRHP ρ).basePoints = {0} := by
  ext s
  constructor
  · rintro ⟨k, rfl⟩; rfl
  · rintro rfl; exact ⟨0, rfl⟩

theorem pearceyRHP_admissible (ρ : ℂ) : (pearceyRHP ρ).Admissible := by
  refine .of_isBigO_one_of_tendsto (F := fun _ ↦ 1) pearceyAngle_isSectorAngles.disjoint
    (pearcey_basePoints ρ) (fun k _ ↦ det_pearceyJump k) (fun _ ↦ rfl) ?_ ?_ two_pos
    (fun Ψ h ↦ by
      simp only [inv_one, mul_one]; exact h) (.of_forall fun _ ↦ Matrix.det_one)
  · filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
    exact det_pearceyRight ρ hz
  · have h1 : Tendsto (fun z : ℂ ↦ z⁻¹) (pearceyRHP ρ).atInfinity (𝓝 0) :=
      tendsto_inv₀_cobounded.mono_left inf_le_left
    have h2 := (h1.smul_const (pearceyM1 ρ)).const_add 1
    rw [zero_smul, add_zero] at h2
    exact h2

/-- The product of the jumps around the origin is one. -/
theorem pearceyJump_cyclic : pearceyJump 2 * pearceyJump 3 * pearceyJump 4 * pearceyJump 5 *
    pearceyJump 0 * pearceyJump 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pearceyJump, Matrix.mul_apply, Fin.sum_univ_three]

/-! ### The explicit solution -/

/-- `c(ρ) = ρ / 2 + ρ³ / 54`. -/
noncomputable def pearceyC (ρ : ℂ) : ℂ := ρ / 2 + ρ ^ 3 / 54

/-- The normalization matrix `C₀(ρ)`. -/
noncomputable def pearceyC0 (ρ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 1, 0; pearceyC ρ, 0, 1]

theorem pearceyC0_inv (ρ : ℂ) : (pearceyC0 ρ)⁻¹ = !![1, 0, 0; 0, 1, 0; -pearceyC ρ, 0, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pearceyC0, Matrix.mul_apply, Fin.sum_univ_three]

/-- The signs of the three columns, sector by sector. -/
def pearceySign : Fin 6 → Fin 3 → ℂ :=
  ![![1, -1, 1], ![1, 1, 1], ![1, 1, 1], ![-1, 1, 1], ![1, 1, 1], ![-1, -1, 1]]

/-- The contours of the three columns, sector by sector. -/
def pearceyIdx : Fin 6 → Fin 3 → Fin 6 :=
  ![![4, 5, 3], ![0, 2, 3], ![1, 2, 5], ![2, 1, 5], ![0, 1, 4], ![3, 5, 4]]

/-- The Wronskian matrix of three Pearcey integrals, for each sector. -/
noncomputable def pearceyPhi (k : Fin 6) (ρ ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  .of fun m j ↦ pearceySign k j * pearceyD m (pearceyIdx k j) ρ ζ

/-- The solution in the sector `k`, an entire function. -/
noncomputable def pearceyPiece (k : Fin 6) (ρ ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  -(exp (-ρ ^ 2 / 6) / √(2 * π)) • ((pearceyC0 ρ)⁻¹ * pearceyPhi k ρ ζ)

/-- **The explicit solution** of the Pearcey problem. -/
noncomputable def pearceyPsi (ρ ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if arg ζ < -(3 * π / 4) then pearceyPiece 0 ρ ζ
  else if arg ζ < -(π / 4) then pearceyPiece 1 ρ ζ
  else if arg ζ < 0 then pearceyPiece 2 ρ ζ
  else if arg ζ < π / 4 then pearceyPiece 3 ρ ζ
  else if arg ζ < 3 * π / 4 then pearceyPiece 4 ρ ζ
  else pearceyPiece 5 ρ ζ

theorem pearceyPsi_isSectorial (ρ : ℂ) :
    IsSectorial pearceyAngle (pearceyPsi ρ) fun k ↦ pearceyPiece k ρ := by
  have hπ := Real.pi_pos
  intro k z _ hz
  obtain ⟨h1, h2⟩ := hz
  fin_cases k
  · change arg z < -(3 * π / 4) at h2
    rw [pearceyPsi, ite_eq_left h2]; rfl
  · change -(3 * π / 4) < arg z at h1
    change arg z < -(π / 4) at h2
    rw [pearceyPsi, ite_eq_right (by linarith), ite_eq_left h2]; rfl
  · change -(π / 4) < arg z at h1
    change arg z < 0 at h2
    rw [pearceyPsi, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]; rfl
  · change 0 < arg z at h1
    change arg z < π / 4 at h2
    rw [pearceyPsi, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left h2]; rfl
  · change π / 4 < arg z at h1
    change arg z < 3 * π / 4 at h2
    rw [pearceyPsi, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]; rfl
  · change 3 * π / 4 < arg z at h1
    rw [pearceyPsi, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]; rfl

theorem differentiable_pearceyPhi (k : Fin 6) (ρ : ℂ) : Differentiable ℂ (pearceyPhi k ρ) :=
  fun z ↦ (ModelRHP.differentiableWithinAt_matrix (s := univ) fun (m j : Fin 3) ↦
    (((differentiable_pearceyD m _ ρ).const_mul
      (pearceySign k j)) z).differentiableWithinAt).differentiableAt univ_mem

theorem differentiable_pearceyPiece (k : Fin 6) (ρ : ℂ) : Differentiable ℂ (pearceyPiece k ρ) :=
  ((differentiable_pearceyPhi k ρ).const_mul (pearceyC0 ρ)⁻¹).const_smul
    (-(exp (-ρ ^ 2 / 6) / √(2 * π)))

theorem pearceyPhi_jump (ρ ζ : ℂ) (k : Fin 6) :
    pearceyPhi (k + 1) ρ ζ = pearceyPhi k ρ ζ * pearceyJump k := by
  ext m j
  obtain ⟨h1, h2, h3, h4⟩ := pearceyD_relations m ρ ζ
  have h5 : pearceyD m 4 ρ ζ = pearceyD m 1 ρ ζ - pearceyD m 2 ρ ζ + pearceyD m 3 ρ ζ := by
    linear_combination h1 - h2
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases k <;> fin_cases j <;>
    simp [pearceyPhi, pearceySign, pearceyIdx, pearceyJump, h1, h4, h5] <;> ring

theorem pearceyPiece_jump (ρ ζ : ℂ) (k : Fin 6) :
    pearceyPiece (k + 1) ρ ζ = pearceyPiece k ρ ζ * pearceyJump k := by
  rw [pearceyPiece, pearceyPiece, pearceyPhi_jump, Matrix.smul_mul, Matrix.mul_assoc]

theorem pearceyPsi_hasJump (ρ : ℂ) : (pearceyRHP ρ).HasJump (pearceyPsi ρ) := by
  refine (pearceyPsi_isSectorial ρ).hasJump pearceyAngle_isSectorAngles (fun _ ↦ rfl)
    (fun k z _ _ ↦ (differentiable_pearceyPiece k ρ z).continuousAt)
    (fun k z _ _ ↦ (differentiable_pearceyPiece _ ρ z).continuousAt)
    (fun z _ _ ↦ (differentiable_pearceyPiece _ ρ z).continuousAt) (fun j z _ _ ↦ ?_)
    fun z _ _ ↦ pearceyPiece_jump ρ z 5
  have := pearceyPiece_jump ρ z j.castSucc
  rwa [Fin.coeSucc_eq_succ] at this

theorem pearceyPsi_isBigO (ρ : ℂ) : (pearceyRHP ρ).localBehavior (pearceyPsi ρ) :=
  (pearceyPsi_isSectorial ρ).isBigO_one pearceyAngle_isSectorAngles (fun _ ↦ rfl)
    fun k ↦ (differentiable_pearceyPiece k ρ 0).continuousAt

theorem pearceyPsi_differentiableOn (ρ : ℂ) :
    DifferentiableOn ℂ (pearceyPsi ρ) (pearceyRHP ρ).contourᶜ :=
  (pearceyPsi_isSectorial ρ).differentiableOn pearceyAngle_isSectorAngles (fun _ ↦ rfl)
    fun k z _ _ ↦ differentiable_pearceyPiece k ρ z

end RiemannHilbert
