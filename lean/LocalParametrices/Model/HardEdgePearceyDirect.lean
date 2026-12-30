module

public import LocalParametrices.Model.LiteratureEquivA

/-!
# Chapter 8 (direct 6-ray formulation): Model RHP 8.1 (`[KMFW2011, RH problem 1.3]`)

Direct formalization of the 6-ray Hard-Edge Pearcey Model RHP 8.1 for `Φ_α(ζ; τ)` on the exact
outward rays `Σ_1, ..., Σ_6` at angles `0, ±π/4, ±3π/4, π`, together with its explicit solution
`kmfwPhi α τ`.

## Main definitions and results
* `kmfwExactAngle`, `kmfwDirectJump`, `kmfwDirectJumpData`: the exact 6-ray outward contour
  `0, ±π/4, ±3π/4, π` and jump matrices `J₁, ..., J₆` of Model RHP 8.1.
* `kmfwTheta`, `kmfwL`, `kmfwE`: the exact phase functions `θ_k(ζ; τ)`, leading asymptotic matrix
  `L_α(ζ)`, and exponential factor of (8.2.3)–(8.2.6).
* `kmfwRHPPos`, `kmfwRHP`, `kmfwStrongRHP`:
  - `kmfwRHPPos α τ`: verbatim Model RHP 8.1 with `Φ * diag(ζ^α, ...) = O(1)` at `0` (`α > 0`)
    and `((i/√3) L_α)⁻¹ Φ E_±⁻¹ = I + O(ζ^{-1/3})` at `∞`.
  - `kmfwRHP α τ`: same exact 6-ray contour, jumps, and `O(ζ^{-1/3})` asymptotics, with the sharp
    unified origin bound valid for all `α > -1` (equivalent to `kmfwRHPPos` for `α > 0`).
  - `kmfwStrongRHP α τ`: left-normalized version `Φ ((i/√3) L_α E_±)⁻¹ = kmfwC0 α τ + O(ζ⁻¹)`
    which pins down the solution uniquely for all `α > -1`.
* `kmfwPhi`: explicit solution `Φ_α(ζ; τ) = (kmfwM α τ ζ)⁻¹ᵀ` on the exact `±π/4` contour.
* `kmfwPhi_differentiableOn`, `kmfwPhi_hasJump`, `kmfwPhi_det`, `kmfwPhi_hasDerivAt`:
  analyticity, all 6 exact outward jumps, `det Φ_α = ζ^(-α)`, and the first-order ODE (8.3.3)
  for all real `α, τ`.
* `kmfwPhi_isBigO_left`, `kmfwPhi_isBigO`: both the left-normalized `O(ζ⁻¹)` and exact Model
  RHP 8.1 right-normalized `O(ζ^{-1/3})` asymptotics uniformly in all 6 sectors for all real `α, τ`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### Exact 6-ray contour (`0, ±π/4, ±3π/4, π`) and jump matrices -/

/-- The exact six outward ray angles of Model RHP 8.1 (`[KMFW2011, RH problem 1.3]`),
in strictly increasing order: `-3π/4, -π/4, 0, π/4, 3π/4, π`. -/
noncomputable def kmfwExactAngle : Fin 6 → ℝ :=
  ![-(3 * π / 4), -(π / 4), 0, π / 4, 3 * π / 4, π]

theorem kmfwExactAngle_isSectorAngles : IsSectorAngles kmfwExactAngle where
  strictMono := by
    have := Real.pi_pos
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> simp [kmfwExactAngle] <;> linarith
  neg_pi_lt := by simp [kmfwExactAngle]; linarith [Real.pi_pos]
  last := rfl

/-- Sector index `0..5` for `kmfwExactAngle`:
`0`: `(-π, -3π/4)` (`Ω₄`), `1`: `(-3π/4, -π/4)` (`Ω₅`), `2`: `(-π/4, 0)` (`Ω₆`),
`3`: `(0, π/4)` (`Ω₁`), `4`: `(π/4, 3π/4)` (`Ω₂`), `5`: `(3π/4, π)` (`Ω₃`). -/
noncomputable def kmfwExactSector (ζ : ℂ) : Fin 6 :=
  if arg ζ < -(3 * π / 4) then 0 else if arg ζ < -(π / 4) then 1
  else if arg ζ < 0 then 2 else if arg ζ < π / 4 then 3
  else if arg ζ < 3 * π / 4 then 4 else 5

theorem kmfwExactSector_eq (k : Fin 6) {ζ : ℂ}
    (h : arg ζ ∈ Ioo (sectorLo kmfwExactAngle k) (kmfwExactAngle k)) :
    kmfwExactSector ζ = k := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := h
  match k with
  | 0 => change arg ζ < -(3 * π / 4) at h2; rw [kmfwExactSector, ite_eq_left h2]
  | 1 =>
    change -(3 * π / 4) < arg ζ at h1; change arg ζ < -(π / 4) at h2
    rw [kmfwExactSector, ite_eq_right (by linarith), ite_eq_left h2]
  | 2 =>
    change -(π / 4) < arg ζ at h1; change arg ζ < 0 at h2
    rw [kmfwExactSector, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]
  | 3 =>
    change 0 < arg ζ at h1; change arg ζ < π / 4 at h2
    rw [kmfwExactSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left h2]
  | 4 =>
    change π / 4 < arg ζ at h1; change arg ζ < 3 * π / 4 at h2
    rw [kmfwExactSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]
  | 5 =>
    change 3 * π / 4 < arg ζ at h1
    rw [kmfwExactSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]

/-- The underlying 3-sector index (`0` on `(-π, -π/4)`, `1` on `(-π/4, π/4)`, `2` on `(π/4, π)`). -/
def kmfwExactHpIdx : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

/-- The exact outward 6-ray jump matrices `J₅, J₆, J₁, J₂, J₃, J₄` of Model RHP 8.1
in increasing angle order `-3π/4, -π/4, 0, π/4, 3π/4, π`. -/
noncomputable def kmfwDirectJump (α : ℝ) : Fin 6 → Matrix (Fin 3) (Fin 3) ℂ :=
  let e := exp (α * π * I)
  let eb := exp (-(α * π * I))
  ![!![1, 0, 0; 0, 1, -eb; 0, 0, 1],
    !![1, 0, 0; 1, 1, 0; 0, 0, 1],
    !![0, 1, 0; -1, 0, 0; 0, 0, 1],
    !![1, 0, 0; 1, 1, 0; 0, 0, 1],
    !![1, 0, 0; 0, 1, -e; 0, 0, 1],
    !![1, 0, 0; 0, 0, e; 0, -e, 0]]

theorem exp_sub_one_pi_I (α : ℝ) : exp (I * π * ((α : ℂ) - 1)) = -exp (α * π * I) := by
  rw [show I * π * ((α : ℂ) - 1) = α * π * I - π * I by ring, exp_sub,
    exp_pi_mul_I, div_neg, div_one]

theorem exp_neg_sub_one_pi_I (α : ℝ) :
    exp (-(I * π * ((α : ℂ) - 1))) = -exp (-(α * π * I)) := by
  rw [show -(I * π * ((α : ℂ) - 1)) = -(α * π * I) + π * I by ring, exp_add,
    exp_pi_mul_I]; ring

theorem kmfwDirectJump_eq_kmfwJumpOutward (α : ℝ) (k : Fin 6) :
    kmfwDirectJump α k = kmfwJumpOutward (α - 1) k := by
  have h1 := exp_sub_one_pi_I α
  have h2 := exp_neg_sub_one_pi_I α
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [kmfwDirectJump, kmfwJumpOutward, h1, h2]

theorem det_kmfwDirectJump_lt_five (α : ℝ) {k : Fin 6} (hk : k ≠ 5) :
    (kmfwDirectJump α k).det = 1 := by
  fin_cases k
  · simp [kmfwDirectJump, Matrix.det_fin_three]
  · simp [kmfwDirectJump, Matrix.det_fin_three]
  · simp [kmfwDirectJump, Matrix.det_fin_three]
  · simp [kmfwDirectJump, Matrix.det_fin_three]
  · simp [kmfwDirectJump, Matrix.det_fin_three]
  · exact absurd rfl hk

theorem det_kmfwDirectJump_five (α : ℝ) :
    (kmfwDirectJump α 5).det = exp (2 * α * π * I) := by
  change (!![(1 : ℂ), 0, 0; 0, 0, exp (α * π * I); 0, -exp (α * π * I), 0]).det = _
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, sub_zero, add_zero, one_mul,
    mul_neg, neg_neg, zero_sub, Matrix.head_cons, Matrix.tail_cons]
  rw [← exp_add]; congr 1; ring

/-- The exact 6-ray jump data of Model RHP 8.1 (`0, ±π/4, ±3π/4, π`, outward orientation). -/
noncomputable def kmfwDirectJumpData (α : ℝ) : JumpData (Fin 3) (Fin 6) where
  ray k := Ray.ofAngle (kmfwExactAngle k)
  jump k _ := kmfwDirectJump α k

theorem kmfwDirectJumpData_basePoints (α : ℝ) : (kmfwDirectJumpData α).basePoints = {0} := by
  ext s
  constructor
  · rintro ⟨k, rfl⟩; rfl
  · rintro rfl; exact ⟨0, rfl⟩

/-! ### Phase functions, leading matrix `L_α`, and Model RHP 8.1 -/

/-- The three phase functions `θ_k(ζ; τ) = (3/2) ω^(2k) ζ^(2/3) + ω^k τ ζ^(1/3)`
for `k = 1, 2, 3` (indexed by `k : Fin 3` as `k + 1`). -/
noncomputable def kmfwTheta (τ : ℂ) (k : Fin 3) (ζ : ℂ) : ℂ :=
  (3 / 2) * hepOmega ^ (2 * ((k : ℕ) + 1)) * ζ ^ (2 / 3 : ℂ) +
    hepOmega ^ ((k : ℕ) + 1) * τ * ζ ^ (1 / 3 : ℂ)

theorem kmfwTheta_eq_neg_hpTheta (τ : ℝ) (ζ : ℂ) :
    kmfwTheta τ 0 ζ = -hpTheta (-τ) 1 ζ ∧
    kmfwTheta τ 1 ζ = -hpTheta (-τ) 2 ζ ∧
    kmfwTheta τ 2 ζ = -hpTheta (-τ) 0 ζ := by
  have hω := hepOmega_pow_three
  have hω6 : hepOmega ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 + 3 by norm_num, pow_add, hω, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [kmfwTheta, hpTheta, Fin.val_zero, zero_add, Nat.mul_one, pow_one,
      Fin.val_one, ofReal_neg]
    ring
  · simp only [kmfwTheta, hpTheta, Fin.val_one, Nat.reduceAdd, Nat.reduceMul,
      Fin.val_two, ofReal_neg]
    ring
  · simp only [kmfwTheta, hpTheta, Fin.val_two, Nat.reduceAdd, Nat.reduceMul, hω6, hω,
      Fin.val_zero, mul_zero, pow_zero, ofReal_neg]
    ring

/-- The constant factor of `L_α(ζ)` in the upper half-plane `Im ζ > 0`. -/
noncomputable def kmfwLConstPos (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![hepOmega, hepOmega ^ 2, 1; 1, 1, 1; hepOmega ^ 2, hepOmega, 1] *
    Matrix.diagonal ![exp (α * π * I / 3), exp (-(α * π * I / 3)), 1]

/-- The constant factor of `L_α(ζ)` in the lower half-plane `Im ζ < 0`. -/
noncomputable def kmfwLConstNeg (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![hepOmega ^ 2, -hepOmega, 1; 1, -1, 1; hepOmega, -hepOmega ^ 2, 1] *
    Matrix.diagonal ![exp (-(α * π * I / 3)), exp (α * π * I / 3), 1]

/-- The leading asymptotic matrix `L_α(ζ)` of Model RHP 8.1 (`(8.2.4)`). -/
noncomputable def kmfwL (α : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ζ ^ (-(α : ℂ) / 3) • (hpD ζ * if 0 < ζ.im then kmfwLConstPos α else kmfwLConstNeg α)

/-- The diagonal exponential matrix of Model RHP 8.1 (`(8.2.5)`–`(8.2.6)`). -/
noncomputable def kmfwE (τ : ℂ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if 0 < ζ.im then
    Matrix.diagonal ![exp (kmfwTheta τ 0 ζ), exp (kmfwTheta τ 1 ζ), exp (kmfwTheta τ 2 ζ)]
  else
    Matrix.diagonal ![exp (kmfwTheta τ 1 ζ), exp (kmfwTheta τ 0 ζ), exp (kmfwTheta τ 2 ζ)]

theorem det_kmfwLConstPos (α : ℝ) :
    ((I / √3) • kmfwLConstPos α).det = 1 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h30 : ((√3 : ℝ) : ℂ) ≠ 0 := by intro h; rw [h] at h3; norm_num at h3
  have hω := hepOmega_pow_three
  have h4 : hepOmega - hepOmega ^ 2 = √3 * I := by
    rw [hepOmega_eq]; push_cast
    linear_combination (-1 / 4 * (√3 : ℂ) ^ 2) * I_sq + 1 / 4 * h3
  have hdiag : (Matrix.diagonal ![exp (α * π * I / 3), exp (-(α * π * I / 3)), (1 : ℂ)]).det = 1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    change exp (α * π * I / 3) * exp (-(α * π * I / 3)) * 1 = 1
    rw [mul_one, ← exp_add, add_neg_cancel, exp_zero]
  rw [Matrix.det_smul, Fintype.card_fin, kmfwLConstPos, Matrix.det_mul, hdiag, mul_one,
    Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  have hdetM : hepOmega * 1 * 1 - hepOmega * 1 * hepOmega - hepOmega ^ 2 * 1 * 1 +
      hepOmega ^ 2 * 1 * hepOmega ^ 2 + 1 * 1 * hepOmega - 1 * 1 * hepOmega ^ 2 =
      3 * (√3 * I) := by
    rw [← h4]
    linear_combination hepOmega * hω
  rw [hdetM, div_pow, pow_succ (I : ℂ) 2, I_sq, pow_succ ((√3 : ℝ) : ℂ) 2, h3]
  field_simp [h30]
  rw [I_sq]; ring

theorem det_kmfwLConstNeg (α : ℝ) :
    ((I / √3) • kmfwLConstNeg α).det = 1 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h30 : ((√3 : ℝ) : ℂ) ≠ 0 := by intro h; rw [h] at h3; norm_num at h3
  have hω := hepOmega_pow_three
  have h4 : hepOmega - hepOmega ^ 2 = √3 * I := by
    rw [hepOmega_eq]; push_cast
    linear_combination (-1 / 4 * (√3 : ℂ) ^ 2) * I_sq + 1 / 4 * h3
  have hdiag : (Matrix.diagonal ![exp (-(α * π * I / 3)), exp (α * π * I / 3), (1 : ℂ)]).det = 1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    change exp (-(α * π * I / 3)) * exp (α * π * I / 3) * 1 = 1
    rw [mul_one, ← exp_add, neg_add_cancel, exp_zero]
  rw [Matrix.det_smul, Fintype.card_fin, kmfwLConstNeg, Matrix.det_mul, hdiag, mul_one,
    Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  have hdetM : hepOmega ^ 2 * -1 * 1 - hepOmega ^ 2 * 1 * -hepOmega ^ 2 -
      -hepOmega * 1 * 1 + -hepOmega * 1 * hepOmega +
      1 * 1 * -hepOmega ^ 2 - 1 * -1 * hepOmega =
      3 * (√3 * I) := by
    rw [← h4]
    linear_combination hepOmega * hω
  rw [hdetM, div_pow, pow_succ (I : ℂ) 2, I_sq, pow_succ ((√3 : ℝ) : ℂ) 2, h3]
  field_simp [h30]
  rw [I_sq]; ring

theorem det_kmfwL (α : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ((I / √3) • kmfwL α ζ).det = ζ ^ (-(α : ℂ)) := by
  have hpow : (ζ ^ (-(α : ℂ) / 3)) ^ 3 = ζ ^ (-(α : ℂ)) := by
    rw [cpow_def_of_ne_zero hζ, cpow_def_of_ne_zero hζ, ← exp_natCast_mul]
    congr 1; push_cast; ring
  have hpull : (I / √3) • kmfwL α ζ =
      ζ ^ (-(α : ℂ) / 3) • (hpD ζ * ((I / √3) • if 0 < ζ.im then kmfwLConstPos α else kmfwLConstNeg α)) := by
    rw [kmfwL, Matrix.mul_smul, smul_smul, smul_smul, mul_comm]
  rw [hpull, Matrix.det_smul, Fintype.card_fin, hpow, Matrix.det_mul, det_hpD hζ, one_mul]
  split_ifs
  · rw [det_kmfwLConstPos, mul_one]
  · rw [det_kmfwLConstNeg, mul_one]

theorem det_kmfwE (τ : ℂ) (ζ : ℂ) : (kmfwE τ ζ).det = 1 := by
  have hsum : kmfwTheta τ 0 ζ + kmfwTheta τ 1 ζ + kmfwTheta τ 2 ζ = 0 := by
    have hω := hepOmega_pow_three
    have hω6 : hepOmega ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 + 3 by norm_num, pow_add, hω, one_mul]
    simp only [kmfwTheta, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.reduceAdd,
      Nat.mul_one, Nat.reduceMul, pow_one, hω, hω6]
    linear_combination (3 / 2 * ζ ^ (2 / 3 : ℂ) + τ * ζ ^ (1 / 3 : ℂ)) * hepOmega_sum +
      (3 / 2 * hepOmega * ζ ^ (2 / 3 : ℂ)) * hω
  rw [kmfwE]
  split_ifs
  · rw [Matrix.det_diagonal, Fin.prod_univ_three]
    change exp (kmfwTheta τ 0 ζ) * exp (kmfwTheta τ 1 ζ) * exp (kmfwTheta τ 2 ζ) = 1
    rw [← exp_add, ← exp_add, hsum, exp_zero]
  · rw [Matrix.det_diagonal, Fin.prod_univ_three]
    change exp (kmfwTheta τ 1 ζ) * exp (kmfwTheta τ 0 ζ) * exp (kmfwTheta τ 2 ζ) = 1
    rw [← exp_add, ← exp_add, show kmfwTheta τ 1 ζ + kmfwTheta τ 0 ζ + kmfwTheta τ 2 ζ =
        kmfwTheta τ 0 ζ + kmfwTheta τ 1 ζ + kmfwTheta τ 2 ζ by ring, hsum, exp_zero]

theorem kmfwE_inv (τ : ℂ) (ζ : ℂ) :
    (kmfwE τ ζ)⁻¹ =
      if 0 < ζ.im then
        Matrix.diagonal ![exp (-kmfwTheta τ 0 ζ), exp (-kmfwTheta τ 1 ζ), exp (-kmfwTheta τ 2 ζ)]
      else
        Matrix.diagonal ![exp (-kmfwTheta τ 1 ζ), exp (-kmfwTheta τ 0 ζ), exp (-kmfwTheta τ 2 ζ)] := by
  refine Matrix.inv_eq_left_inv ?_
  rw [kmfwE]
  split_ifs <;>
    · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext m
      fin_cases m <;> simp [← exp_add]

/-- The diagonal scaling matrix in condition (d) of Model RHP 8.1 (`α > 0`). -/
noncomputable def kmfwOriginDiag (α : ℝ) (k : Fin 6) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  match k with
  | 0 | 5 => Matrix.diagonal ![1, ζ ^ (α : ℂ), ζ ^ (α : ℂ)]
  | 1 | 4 => Matrix.diagonal ![1, ζ ^ (α : ℂ), 1]
  | 2 | 3 => Matrix.diagonal ![ζ ^ (α : ℂ), ζ ^ (α : ℂ), 1]

/-- Verbatim origin condition (d) of Model RHP 8.1 (`α > 0`). -/
def kmfwLocalBehaviorPos (α : ℝ) (Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ k : Fin 6,
    (fun ζ ↦ Φ ζ * kmfwOriginDiag α k ζ) =O[𝓝[sector (sectorLo kmfwExactAngle k)
      (kmfwExactAngle k)] 0] fun _ ↦ (1 : ℝ)

/-- Sharp singular-column weight near `ζ = 0` for all `α > -1`:
`‖ζ‖^(-α)` for `α > 0`, `1 + |log ‖ζ‖|` for `α = 0`, and `1` for `-1 < α < 0`. -/
noncomputable def kmfwOriginWeight (α : ℝ) (ζ : ℂ) : ℝ :=
  if 0 < α then ‖ζ‖ ^ (-α) else if α = 0 then 1 + |Real.log ‖ζ‖| else 1

/-- Sectorwise column bound for `Φ_α` near `ζ = 0` (`α > -1`). -/
noncomputable def kmfwColBound (α : ℝ) (k : Fin 6) (j : Fin 3) (ζ : ℂ) : ℝ :=
  match k, j with
  | 0, 1 | 0, 2 | 5, 1 | 5, 2 => kmfwOriginWeight α ζ
  | 1, 1 | 4, 1 => kmfwOriginWeight α ζ
  | 2, 0 | 2, 1 | 3, 0 | 3, 1 => kmfwOriginWeight α ζ
  | _, _ => 1

/-- Unified sharp origin condition for all `α > -1` (equivalent to `kmfwLocalBehaviorPos`
whenever `α > 0`). -/
def kmfwLocalBehavior (α : ℝ) (Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ k : Fin 6, ∀ i j : Fin 3,
    (fun ζ ↦ Φ ζ i j) =O[𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] 0]
      kmfwColBound α k j

theorem kmfwLocalBehaviorPos_iff {α : ℝ} (hα : 0 < α) (Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ) :
    kmfwLocalBehaviorPos α Φ ↔ kmfwLocalBehavior α Φ := by
  have hw : kmfwOriginWeight α = fun ζ ↦ ‖ζ‖ ^ (-α) :=
    funext fun ζ ↦ by simp [kmfwOriginWeight, hα]
  have hmul_iff : ∀ {l : Filter ℂ}, l ≤ 𝓝[≠] 0 → ∀ (f : ℂ → ℂ),
      ((fun ζ ↦ f ζ * ζ ^ (α : ℂ)) =O[l] fun _ ↦ (1 : ℝ)) ↔
      (f =O[l] fun ζ ↦ ‖ζ‖ ^ (-α)) := by
    intro l hl f
    have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := hl self_mem_nhdsWithin
    constructor
    · intro h
      have h1 := h.norm_left.mul (isBigO_refl (fun ζ : ℂ ↦ ‖ζ‖ ^ (-α)) l)
      rw [← isBigO_norm_left]
      refine h1.congr' ?_ ?_
      · filter_upwards [h0] with ζ hζ
        have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
        rw [norm_mul, norm_cpow_real, mul_assoc, ← Real.rpow_add hp, add_neg_cancel,
          Real.rpow_zero, mul_one]
      · filter_upwards [h0] with ζ _
        rw [one_mul]
    · intro h
      have h1 := h.norm_left.mul (isBigO_refl (fun ζ : ℂ ↦ ‖ζ‖ ^ α) l)
      rw [← isBigO_norm_left]
      refine h1.congr' ?_ ?_
      · filter_upwards [h0] with ζ hζ
        rw [norm_mul, norm_cpow_real]
      · filter_upwards [h0] with ζ hζ
        have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
        rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
  constructor
  · intro h k i j
    have hl := nhdsWithin_sector_le (sectorLo kmfwExactAngle k) (kmfwExactAngle k)
    have hij := isBigO_entry (h k) i j
    fin_cases k <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        kmfwOriginDiag, Matrix.mul_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, mul_one] at hij ⊢)
    all_goals first
      | (change _ =O[_] fun _ ↦ (1 : ℝ); exact hij)
      | (change _ =O[_] kmfwOriginWeight α; rw [hw]; exact (hmul_iff hl _).1 hij)
  · intro h k
    have hl := nhdsWithin_sector_le (sectorLo kmfwExactAngle k) (kmfwExactAngle k)
    refine isBigO_matrix fun i j ↦ ?_
    have hij := h k i j
    fin_cases k <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        kmfwOriginDiag, Matrix.mul_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, mul_one] at hij ⊢)
    all_goals first
      | (change _ =O[_] fun _ ↦ (1 : ℝ) at hij; exact hij)
      | (change _ =O[_] kmfwOriginWeight α at hij; rw [hw] at hij; exact (hmul_iff hl _).2 hij)

/-- **Verbatim Model RHP 8.1** (`[KMFW2011, RH problem 1.3]`, `α > 0`): exact 6 outward rays
`0, ±π/4, ±3π/4, π`, exact jumps `J₁..J₆`, exact right-side `O(ζ^(-1/3))` asymptotics, and
verbatim `Φ * diag(ζ^α, ...) = O(1)` origin bounds. -/
noncomputable def kmfwRHPPos (α : ℝ) (τ : ℂ) : ModelRHP (Fin 3) (Fin 6) where
  toJumpData := kmfwDirectJumpData α
  localBehavior := kmfwLocalBehaviorPos α
  leftFactor ζ := (I / √3) • kmfwL α ζ
  rightFactor := kmfwE τ
  expansion _ := 1
  decay := 1 / 3

/-- **Model RHP 8.1 with sharp unified origin condition** for all `α > -1` (equivalent to
`kmfwRHPPos` for all `α > 0`). -/
noncomputable def kmfwRHP (α : ℝ) (τ : ℂ) : ModelRHP (Fin 3) (Fin 6) where
  toJumpData := kmfwDirectJumpData α
  localBehavior := kmfwLocalBehavior α
  leftFactor ζ := (I / √3) • kmfwL α ζ
  rightFactor := kmfwE τ
  expansion _ := 1
  decay := 1 / 3

theorem kmfwRHPPos_isSolution_iff {α : ℝ} (hα : 0 < α) (τ : ℂ)
    (Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ) :
    (kmfwRHPPos α τ).IsSolution Φ ↔ (kmfwRHP α τ).IsSolution Φ :=
  ⟨fun h ↦ ⟨h.differentiableOn, h.hasJump, (kmfwLocalBehaviorPos_iff hα Φ).1 h.localBehavior,
      h.isBigO⟩,
   fun h ↦ ⟨h.differentiableOn, h.hasJump, (kmfwLocalBehaviorPos_iff hα Φ).2 h.localBehavior,
      h.isBigO⟩⟩

/-- The anti-diagonal sign matrix `J_anti = !![0, 0, 1; 0, -1, 0; 1, 0, 0]`. -/
def kmfwJAnti : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, -1, 0; 1, 0, 0]

theorem kmfwJAnti_sq : kmfwJAnti * kmfwJAnti = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kmfwJAnti, Matrix.mul_apply, Fin.sum_univ_three]

theorem kmfwJAnti_transpose : kmfwJAntiᵀ = kmfwJAnti := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kmfwJAnti]

theorem det_kmfwJAnti : kmfwJAnti.det = 1 := by
  simp [kmfwJAnti, Matrix.det_fin_three]

/-- The constant unit upper-triangular left normalization matrix `C_KMFW(α, τ)` of `Φ_α(ζ; τ)`. -/
noncomputable def kmfwC0 (α τ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let u := -hepD1 (-τ) (α - 1)
  let v := hepD2 (-τ) (α - 1)
  let w := (-τ : ℂ) / 3 - hepD1 (-τ) (α - 1)
  !![1, w, u * w - v; 0, 1, u; 0, 0, 1]

theorem det_kmfwC0 (α τ : ℝ) : (kmfwC0 α τ).det = 1 := by
  simp [kmfwC0, Matrix.det_fin_three]

theorem kmfwC0_eq_inv_transpose (α τ : ℝ) :
    (kmfwJAnti * hpC0 (α - 1) (-τ) * kmfwJAnti)⁻¹ᵀ = kmfwC0 α τ := by
  suffices h : (kmfwJAnti * hpC0 (α - 1) (-τ) * kmfwJAnti) * (kmfwC0 α τ)ᵀ = 1 by
    rw [Matrix.inv_eq_right_inv h, Matrix.transpose_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kmfwJAnti, hpC0, kmfwC0, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- **Left-normalized strong 6-ray Hard-Edge Pearcey RHP** (`α > -1`): replacing the right-side
`O(ζ^(-1/3))` condition by `Φ ((i/√3) L_α E_±)⁻¹ = C_KMFW + O(ζ⁻¹)` pins down `Φ_α` uniquely. -/
noncomputable def kmfwStrongRHP (α τ : ℝ) : ModelRHP (Fin 3) (Fin 6) where
  toJumpData := kmfwDirectJumpData α
  localBehavior := kmfwLocalBehavior α
  leftFactor _ := 1
  rightFactor ζ := (I / √3) • kmfwL α ζ * kmfwE τ ζ
  expansion _ := kmfwC0 α τ
  decay := 1

/-! ### The explicit 6-ray solution `kmfwPhi` -/

/-- Sectorwise logarithm branch matching `log ζ` on sector `k` and holomorphic across its
bounding rays. -/
noncomputable def kmfwLog (k : Fin 6) (ζ : ℂ) : ℂ := meijerLog (kmfwExactHpIdx k) ζ

/-- Sectorwise piece of the adjoint matrix `M_α(ζ; τ) = Φ_α(ζ; τ)⁻¹ᵀ`. -/
noncomputable def kmfwMPiece (α τ : ℝ) (k : Fin 6) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  exp (-(2 * π * I / 3) + (((α : ℂ) - 3) / 3) * kmfwLog k ζ) •
    (kmfwLeftMat (α - 1) (-τ) ζ * hpW (α - 1) (-τ) (kmfwExactHpIdx k) (kmfwLog k ζ) *
      kmfwT (α - 1) k)

/-- Sectorwise piece of `Φ_α(ζ; τ)`. -/
noncomputable def kmfwPhiPiece (α τ : ℝ) (k : Fin 6) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (kmfwMPiece α τ k ζ)⁻¹ᵀ

/-- The adjoint matrix `M_α(ζ; τ) = Φ_α(ζ; τ)⁻¹ᵀ` on the exact `±π/4` contour. -/
noncomputable def kmfwM (α τ : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (exp (-(2 * π * I / 3)) * ζ ^ (((α : ℂ) - 3) / 3)) •
    (kmfwLeftMat (α - 1) (-τ) ζ *
      hpW (α - 1) (-τ) (kmfwExactHpIdx (kmfwExactSector ζ)) (log ζ) *
      kmfwT (α - 1) (kmfwExactSector ζ))

/-- **The explicit direct 6-ray Hard-Edge Pearcey parametrix `Φ_α(ζ; τ)`** on the exact rays
`0, ±π/4, ±3π/4, π`. -/
noncomputable def kmfwPhi (α τ : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (kmfwM α τ ζ)⁻¹ᵀ

theorem kmfwLog_eq_log {k : Fin 6} {ζ : ℂ} (hζ : ζ ≠ 0)
    (hk : arg ζ ∈ Ioo (sectorLo kmfwExactAngle k) (kmfwExactAngle k)) :
    kmfwLog k ζ = log ζ := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := hk
  fin_cases k
  · change arg ζ < -(3 * π / 4) at h2
    change log (-ζ) - π * I = log ζ
    exact log_neg_of_neg (by linarith)
  · change arg ζ < -(π / 4) at h2
    change log (-ζ) - π * I = log ζ
    exact log_neg_of_neg (by linarith)
  · rfl
  · rfl
  · change π / 4 < arg ζ at h1
    change log (-ζ) + π * I = log ζ
    exact log_neg_of_pos hζ (by linarith)
  · change 3 * π / 4 < arg ζ at h1
    change log (-ζ) + π * I = log ζ
    exact log_neg_of_pos hζ (by linarith)

theorem kmfwM_isSectorial (α τ : ℝ) :
    IsSectorial kmfwExactAngle (kmfwM α τ) (kmfwMPiece α τ) := by
  intro k ζ hζ hk
  rw [kmfwM, kmfwMPiece, kmfwExactSector_eq k hk, kmfwLog_eq_log hζ hk, exp_add,
    cpow_def_of_ne_zero hζ, mul_comm (log ζ)]

theorem kmfwPhi_isSectorial (α τ : ℝ) :
    IsSectorial kmfwExactAngle (kmfwPhi α τ) (kmfwPhiPiece α τ) := fun k ζ hζ hk ↦ by
  rw [kmfwPhi, kmfwPhiPiece, kmfwM_isSectorial α τ k ζ hζ hk]

theorem det_hpW_all (α σ : ℝ) (s : Fin 3) (ℓ : ℂ) : (hpW α σ s ℓ).det = 1 := by
  have hj3 : hpJ3.det = 1 := det_hpJump α 0
  have hj1 : hpJ1.det = 1 := det_hpJump α 1
  fin_cases s
  · have h := congrArg Matrix.det (hpW_J3 α σ ℓ)
    rw [Matrix.det_mul, hj3, mul_one, det_hpW] at h
    exact h.symm
  · exact det_hpW α σ ℓ
  · change (hpW α σ 2 ℓ).det = 1
    rw [hpW_J1, Matrix.det_mul, det_hpW, hj1, mul_one]

theorem det_kmfwLeftMat (α σ : ℝ) (ζ : ℂ) : (kmfwLeftMat α σ ζ).det = ζ ^ 3 := by
  simp [kmfwLeftMat, Matrix.det_fin_three]; ring

theorem exp_kmfwLog_eq {k : Fin 6} {ζ : ℂ} (hζ : ζ ≠ 0) :
    exp (kmfwLog k ζ) = ζ := by
  fin_cases k
  · change exp (log (-ζ) - π * I) = ζ
    rw [exp_sub, exp_pi_mul_I, exp_log (neg_ne_zero.2 hζ)]; ring
  · change exp (log (-ζ) - π * I) = ζ
    rw [exp_sub, exp_pi_mul_I, exp_log (neg_ne_zero.2 hζ)]; ring
  · exact exp_log hζ
  · exact exp_log hζ
  · change exp (log (-ζ) + π * I) = ζ
    rw [exp_add, exp_pi_mul_I, exp_log (neg_ne_zero.2 hζ)]; ring
  · change exp (log (-ζ) + π * I) = ζ
    rw [exp_add, exp_pi_mul_I, exp_log (neg_ne_zero.2 hζ)]; ring

theorem det_kmfwMPiece (α τ : ℝ) (k : Fin 6) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (kmfwMPiece α τ k ζ).det = exp ((α : ℂ) * kmfwLog k ζ) := by
  rw [kmfwMPiece, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    det_kmfwLeftMat, det_hpW_all, det_kmfwT, mul_one, mul_one, ← exp_natCast_mul]
  have hζ3 : ζ ^ 3 = exp (3 * kmfwLog k ζ) := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, exp_natCast_mul, exp_kmfwLog_eq hζ]
  rw [hζ3, ← exp_add, show ((3 : ℕ) : ℂ) * (-(2 * π * I / 3) + (((α : ℂ) - 3) / 3) * kmfwLog k ζ) +
      3 * kmfwLog k ζ = (α : ℂ) * kmfwLog k ζ - 2 * π * I by push_cast; ring,
    exp_sub, exp_two_pi_mul_I, div_one]

/-- **Determinant identity (`det Φ_α(ζ; τ) = ζ^(-α)`):** holds off the 6-ray contour for all
real `α, τ`. -/
theorem kmfwPhi_det (α τ : ℝ) {ζ : ℂ} (hζ : ζ ∈ (kmfwDirectJumpData α).contourᶜ) :
    (kmfwPhi α τ ζ).det = ζ ^ (-(α : ℂ)) := by
  obtain ⟨hζ0, k, hk⟩ := kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hζ
  rw [kmfwPhi_isSectorial α τ k ζ hζ0 hk, kmfwPhiPiece, Matrix.det_transpose,
    Matrix.det_nonsing_inv, det_kmfwMPiece α τ k hζ0, kmfwLog_eq_log hζ0 hk,
    Ring.inverse_eq_inv', ← exp_neg, cpow_def_of_ne_zero hζ0]
  congr 1; ring

/-! ### Analyticity and all 6 exact outward jumps -/

theorem differentiableAt_inv_transpose {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {ζ : ℂ}
    (hM : DifferentiableAt ℂ M ζ) (hdet : (M ζ).det ≠ 0) :
    DifferentiableAt ℂ (fun w ↦ (M w)⁻¹ᵀ) ζ := by
  have h1 : DifferentiableAt ℂ (fun w ↦ ((M w).det)⁻¹ • (M w).adjugate) ζ :=
    ((ModelRHP.differentiable_det.differentiableAt.comp ζ hM).inv hdet).smul
      (ModelRHP.differentiable_adjugate.differentiableAt.comp ζ hM)
  have hinv : DifferentiableAt ℂ (fun w ↦ (M w)⁻¹) ζ :=
    h1.congr_of_eventuallyEq (.of_forall fun w ↦ by simp [Matrix.inv_def])
  let T : Matrix (Fin 3) (Fin 3) ℂ →L[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
  exact T.differentiableAt.comp ζ hinv

theorem hasDerivAt_kmfwLeftMat (α σ : ℝ) (ζ : ℂ) :
    HasDerivAt (kmfwLeftMat α σ) !![0, 0, 1; 0, -1, 0; 1, 0, 0] ζ := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    (try exact hasDerivAt_const ζ _) <;>
    (try exact hasDerivAt_id ζ) <;>
    exact (hasDerivAt_id ζ).neg

theorem differentiableAt_kmfwLeftMat (α σ : ℝ) (ζ : ℂ) :
    DifferentiableAt ℂ (kmfwLeftMat α σ) ζ :=
  (hasDerivAt_kmfwLeftMat α σ ζ).differentiableAt

theorem differentiableAt_kmfwMPiece (α τ : ℝ) (k : Fin 6) {ζ : ℂ}
    (hlog : DifferentiableAt ℂ (kmfwLog k) ζ) :
    DifferentiableAt ℂ (kmfwMPiece α τ k) ζ := by
  have hsc : DifferentiableAt ℂ
      (fun w ↦ exp (-(2 * π * I / 3) + (((α : ℂ) - 3) / 3) * kmfwLog k w)) ζ :=
    ((hlog.const_mul _).const_add _).cexp
  have hW : DifferentiableAt ℂ (fun w ↦ hpW (α - 1) (-τ) (kmfwExactHpIdx k) (kmfwLog k w)) ζ :=
    (differentiable_hpW (α - 1) (-τ) (kmfwExactHpIdx k) _).comp ζ hlog
  exact hsc.smul (((differentiableAt_kmfwLeftMat (α - 1) (-τ) ζ).mul hW).mul
    (differentiableAt_const _))

theorem differentiableAt_kmfwPhiPiece (α τ : ℝ) (k : Fin 6) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hlog : DifferentiableAt ℂ (kmfwLog k) ζ) :
    DifferentiableAt ℂ (kmfwPhiPiece α τ k) ζ :=
  differentiableAt_inv_transpose (differentiableAt_kmfwMPiece α τ k hlog)
    (by rw [det_kmfwMPiece α τ k hζ]; exact exp_ne_zero _)

theorem differentiableAt_kmfwLog_of_arg (k : Fin 6) {ζ : ℂ} (hζ : ζ ≠ 0)
    (harg : arg ζ ∈ Icc (sectorLo kmfwExactAngle k) (kmfwExactAngle k)) :
    DifferentiableAt ℂ (kmfwLog k) ζ := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := harg
  fin_cases k
  · change arg ζ ≤ -(3 * π / 4) at h2
    exact differentiableAt_meijerLog_zero (by linarith)
  · change arg ζ ≤ -(π / 4) at h2
    exact differentiableAt_meijerLog_zero (by linarith)
  · change arg ζ ≤ 0 at h2
    exact differentiableAt_meijerLog_one hζ (by linarith)
  · change arg ζ ≤ π / 4 at h2
    exact differentiableAt_meijerLog_one hζ (by linarith)
  · change π / 4 ≤ arg ζ at h1
    exact differentiableAt_meijerLog_two (by linarith)
  · change 3 * π / 4 ≤ arg ζ at h1
    exact differentiableAt_meijerLog_two (by linarith)

/-- **Analyticity of `Φ_α` off the exact 6-ray contour**, for all real `α, τ`. -/
theorem kmfwPhi_differentiableOn (α τ : ℝ) :
    DifferentiableOn ℂ (kmfwPhi α τ) (kmfwDirectJumpData α).contourᶜ :=
  (kmfwPhi_isSectorial α τ).differentiableOn kmfwExactAngle_isSectorAngles (fun _ ↦ rfl)
    fun k z hz hk ↦ differentiableAt_kmfwPhiPiece α τ k hz
      (differentiableAt_kmfwLog_of_arg k hz ⟨hk.1.le, hk.2.le⟩)

theorem kmfwMPiece_jump_cast (α τ : ℝ) (j : Fin 5) {z : ℂ} (hz : z ≠ 0)
    (harg : arg z = kmfwExactAngle j.castSucc) :
    kmfwMPiece α τ j.succ z = kmfwMPiece α τ j.castSucc z * kmfwAdjJump (α - 1) j.castSucc := by
  have hπ := Real.pi_pos
  obtain ⟨hjm0, hjm1, hjm2, hjm3, hjm4, -⟩ := kmfw_jump_matrices (α - 1)
  have hlog_neg : arg z < 0 → log (-z) - π * I = log z := log_neg_of_neg
  have hlog_pos : 0 < arg z → log (-z) + π * I = log z := log_neg_of_pos hz
  fin_cases j
  · change kmfwMPiece α τ 1 z = kmfwMPiece α τ 0 z * kmfwAdjJump (α - 1) 0
    have hl : kmfwLog 1 z = kmfwLog 0 z := rfl
    have hi : kmfwExactHpIdx 1 = kmfwExactHpIdx 0 := rfl
    simp only [kmfwMPiece, hl, hi, Matrix.smul_mul, Matrix.mul_assoc, hjm0]
  · change kmfwMPiece α τ 2 z = kmfwMPiece α τ 1 z * kmfwAdjJump (α - 1) 1
    have hlog : kmfwLog 1 z = kmfwLog 2 z := hlog_neg (by rw [harg]; simp [kmfwExactAngle]; linarith)
    have hi1 : kmfwExactHpIdx 1 = 0 := rfl
    have hi2 : kmfwExactHpIdx 2 = 1 := rfl
    simp only [kmfwMPiece, hi1, hi2, hlog, Matrix.smul_mul]
    congr 1
    calc kmfwLeftMat (α - 1) (-τ) z * hpW (α - 1) (-τ) 1 (kmfwLog 2 z) * kmfwT (α - 1) 2
        = kmfwLeftMat (α - 1) (-τ) z * (hpW (α - 1) (-τ) 0 (kmfwLog 2 z) * hpJ3) *
            kmfwT (α - 1) 2 := by rw [hpW_J3]
      _ = kmfwLeftMat (α - 1) (-τ) z * hpW (α - 1) (-τ) 0 (kmfwLog 2 z) *
            (hpJ3 * kmfwT (α - 1) 2) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hjm1]; simp only [Matrix.mul_assoc]
  · change kmfwMPiece α τ 3 z = kmfwMPiece α τ 2 z * kmfwAdjJump (α - 1) 2
    have hl : kmfwLog 3 z = kmfwLog 2 z := rfl
    have hi : kmfwExactHpIdx 3 = kmfwExactHpIdx 2 := rfl
    simp only [kmfwMPiece, hl, hi, Matrix.smul_mul, Matrix.mul_assoc, hjm2]
  · change kmfwMPiece α τ 4 z = kmfwMPiece α τ 3 z * kmfwAdjJump (α - 1) 3
    have hlog : kmfwLog 4 z = kmfwLog 3 z := hlog_pos (by rw [harg]; simp [kmfwExactAngle]; linarith)
    have hi3 : kmfwExactHpIdx 3 = 1 := rfl
    have hi4 : kmfwExactHpIdx 4 = 2 := rfl
    simp only [kmfwMPiece, hi3, hi4, hlog, Matrix.smul_mul]
    congr 1
    calc kmfwLeftMat (α - 1) (-τ) z * hpW (α - 1) (-τ) 2 (kmfwLog 3 z) * kmfwT (α - 1) 4
        = kmfwLeftMat (α - 1) (-τ) z * (hpW (α - 1) (-τ) 1 (kmfwLog 3 z) * hpJ1) *
            kmfwT (α - 1) 4 := by rw [hpW_J1]
      _ = kmfwLeftMat (α - 1) (-τ) z * hpW (α - 1) (-τ) 1 (kmfwLog 3 z) *
            (hpJ1 * kmfwT (α - 1) 4) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hjm3]; simp only [Matrix.mul_assoc]
  · change kmfwMPiece α τ 5 z = kmfwMPiece α τ 4 z * kmfwAdjJump (α - 1) 4
    have hl : kmfwLog 5 z = kmfwLog 4 z := rfl
    have hi : kmfwExactHpIdx 5 = kmfwExactHpIdx 4 := rfl
    simp only [kmfwMPiece, hl, hi, Matrix.smul_mul, Matrix.mul_assoc, hjm4]

theorem kmfwMPiece_jump_last (α τ : ℝ) (z : ℂ) :
    kmfwMPiece α τ 0 z = kmfwMPiece α τ 5 z * kmfwAdjJump (α - 1) 5 := by
  obtain ⟨-, -, -, -, -, hjm5⟩ := kmfw_jump_matrices (α - 1)
  have hlog : kmfwLog 5 z = kmfwLog 0 z + 2 * π * I := by
    change log (-z) + π * I = log (-z) - π * I + 2 * π * I; ring
  have hsc : exp (-(2 * π * I / 3) + (((α : ℂ) - 3) / 3) * kmfwLog 5 z) =
      exp (-(2 * π * I / 3) + (((α : ℂ) - 3) / 3) * kmfwLog 0 z) * hpEta (α - 1) := by
    rw [hlog, hpEta, ← exp_add]; congr 1; push_cast; ring
  have hi0 : kmfwExactHpIdx 0 = 0 := rfl
  have hi5 : kmfwExactHpIdx 5 = 2 := rfl
  simp only [kmfwMPiece, hi0, hi5, hsc, Matrix.smul_mul]
  rw [show (exp (-(2 * π * I / 3) + (((α : ℂ) - 3) / 3) * kmfwLog 0 z) * hpEta (α - 1)) •
        (kmfwLeftMat (α - 1) (-τ) z * hpW (α - 1) (-τ) 2 (kmfwLog 5 z) * kmfwT (α - 1) 5 *
          kmfwAdjJump (α - 1) 5) =
      exp (-(2 * π * I / 3) + (((α : ℂ) - 3) / 3) * kmfwLog 0 z) •
        (kmfwLeftMat (α - 1) (-τ) z * hpW (α - 1) (-τ) 2 (kmfwLog 5 z) *
          (hpEta (α - 1) • (kmfwT (α - 1) 5 * kmfwAdjJump (α - 1) 5))) by
      rw [Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]]
  rw [hjm5, hlog]
  congr 1
  calc kmfwLeftMat (α - 1) (-τ) z * hpW (α - 1) (-τ) 0 (kmfwLog 0 z) * kmfwT (α - 1) 0
      = kmfwLeftMat (α - 1) (-τ) z * (hpW (α - 1) (-τ) 2 (kmfwLog 0 z + 2 * π * I) *
          hpJ2 (α - 1)) * kmfwT (α - 1) 0 := by rw [hpW_J2]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem inv_transpose_mul_kmfwAdjJump {A : Matrix (Fin 3) (Fin 3) ℂ} (α : ℝ) (k : Fin 6) :
    (A * kmfwAdjJump (α - 1) k)⁻¹ᵀ = A⁻¹ᵀ * kmfwDirectJump α k := by
  have hJinv : (kmfwAdjJump (α - 1) k)⁻¹ᵀ = kmfwDirectJump α k := by
    rw [kmfwDirectJump_eq_kmfwJumpOutward,
      Matrix.inv_eq_right_inv (kmfwAdjJump_inv_transpose (α - 1) k), Matrix.transpose_transpose]
  rw [Matrix.mul_inv_rev, Matrix.transpose_mul, hJinv]

/-- **All six exact outward jump conditions of Model RHP 8.1** on `0, ±π/4, ±3π/4, π`,
for all real `α, τ`. -/
theorem kmfwPhi_hasJump (α τ : ℝ) : (kmfwDirectJumpData α).HasJump (kmfwPhi α τ) := by
  refine (kmfwPhi_isSectorial α τ).hasJump kmfwExactAngle_isSectorAngles (fun _ ↦ rfl)
    (fun k z hz hk ↦ (differentiableAt_kmfwPhiPiece α τ k hz
      (differentiableAt_kmfwLog_of_arg k hz ⟨(kmfwExactAngle_isSectorAngles.sectorLo_lt k).le.trans hk.ge,
        hk.le⟩)).continuousAt)
    (fun j z hz hj ↦ (differentiableAt_kmfwPhiPiece α τ j.succ hz
      (differentiableAt_kmfwLog_of_arg j.succ hz ⟨hj.ge,
        hj.le.trans (kmfwExactAngle_isSectorAngles.strictMono j.castSucc_lt_succ).le⟩)).continuousAt)
    (fun z hz h ↦ (differentiableAt_kmfwPhiPiece α τ 0 hz
      (differentiableAt_meijerLog_zero (by linarith [Real.pi_pos]))).continuousAt)
    (fun j z hz hj ↦ ?_) (fun z _ _ ↦ ?_)
  · change (kmfwMPiece α τ j.succ z)⁻¹ᵀ = (kmfwMPiece α τ j.castSucc z)⁻¹ᵀ * kmfwDirectJump α j.castSucc
    rw [kmfwMPiece_jump_cast α τ j hz hj, inv_transpose_mul_kmfwAdjJump]
  · change (kmfwMPiece α τ 0 z)⁻¹ᵀ = (kmfwMPiece α τ 5 z)⁻¹ᵀ * kmfwDirectJump α 5
    rw [kmfwMPiece_jump_last α τ z, inv_transpose_mul_kmfwAdjJump]

/-! ### First-order matrix ODE `(8.3.3)` -/

/-- The coefficient matrix of the first-order ODE `ζ Φ' = A(ζ) Φ` (`(8.3.3)`). -/
def kmfwODE (α τ : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, ζ, 0; 0, 0, ζ; 1, (τ : ℂ), -(α : ℂ)]

theorem kmfwODE_adj_identity (α τ : ℝ) (ζ : ℂ) :
    ((((α : ℂ) - 3) / 3) • kmfwLeftMat (α - 1) (-τ) ζ +
      ζ • !![0, 0, 1; 0, -1, 0; 1, 0, 0] +
      kmfwLeftMat (α - 1) (-τ) ζ * hpCompanion (α - 1) (-τ) ζ) =
    -(kmfwODE α τ ζ)ᵀ * kmfwLeftMat (α - 1) (-τ) ζ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kmfwLeftMat, hpCompanion, kmfwODE, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

theorem hasDerivAt_kmfwLog {k : Fin 6} {ζ : ℂ} (hζ : ζ ≠ 0)
    (hk : arg ζ ∈ Ioo (sectorLo kmfwExactAngle k) (kmfwExactAngle k)) :
    HasDerivAt (kmfwLog k) ζ⁻¹ ζ := by
  have hπ := Real.pi_pos
  have e2 : arg ζ ≠ 0 → HasDerivAt (fun z ↦ log (-z)) ζ⁻¹ ζ := fun h ↦ by
    refine ((hasDerivAt_log (neg_mem_slitPlane h)).comp ζ (hasDerivAt_neg ζ)).congr_deriv ?_
    rw [inv_neg]; ring
  obtain ⟨h1, h2⟩ := hk
  fin_cases k
  · change arg ζ < -(3 * π / 4) at h2
    exact (e2 (by linarith)).sub_const _
  · change arg ζ < -(π / 4) at h2
    exact (e2 (by linarith)).sub_const _
  · change arg ζ < 0 at h2
    exact hasDerivAt_log (mem_slitPlane_of_arg hζ (by linarith))
  · change arg ζ < π / 4 at h2
    exact hasDerivAt_log (mem_slitPlane_of_arg hζ (by linarith))
  · change π / 4 < arg ζ at h1
    exact (e2 (by linarith)).add_const _
  · change 3 * π / 4 < arg ζ at h1
    exact (e2 (by linarith)).add_const _

theorem hasDerivAt_inv_of_mul {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {B : Matrix (Fin 3) (Fin 3) ℂ}
    {ζ : ℂ} (hM : HasDerivAt M (B * M ζ) ζ) (hdet : (M ζ).det ≠ 0) :
    HasDerivAt (fun w ↦ (M w)⁻¹) (-(M ζ)⁻¹ * B) ζ := by
  have hinv_diff : DifferentiableAt ℂ (fun w ↦ (M w)⁻¹) ζ := by
    have h1 : DifferentiableAt ℂ (fun w ↦ ((M w).det)⁻¹ • (M w).adjugate) ζ :=
      ((ModelRHP.differentiable_det.differentiableAt.comp ζ hM.differentiableAt).inv hdet).smul
        (ModelRHP.differentiable_adjugate.differentiableAt.comp ζ hM.differentiableAt)
    exact h1.congr_of_eventuallyEq (.of_forall fun w ↦ by simp [Matrix.inv_def])
  have hprod : HasDerivAt (fun w ↦ (M w)⁻¹ * M w)
      (deriv (fun w ↦ (M w)⁻¹) ζ * M ζ + (M ζ)⁻¹ * (B * M ζ)) ζ :=
    hinv_diff.hasDerivAt.mul hM
  have hev : (fun w ↦ (M w)⁻¹ * M w) =ᶠ[𝓝 ζ] fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hopen : ∀ᶠ w in 𝓝 ζ, (M w).det ≠ 0 :=
      (ModelRHP.differentiable_det.differentiableAt.comp ζ hM.differentiableAt).continuousAt.eventually_ne hdet
    filter_upwards [hopen] with w hw
    exact Matrix.nonsing_inv_mul _ hw.isUnit
  have h0 : deriv (fun w ↦ (M w)⁻¹) ζ * M ζ + (M ζ)⁻¹ * (B * M ζ) = 0 := by
    have hconst : HasDerivAt (fun w ↦ (M w)⁻¹ * M w) 0 ζ :=
      (hasDerivAt_const ζ (1 : Matrix (Fin 3) (Fin 3) ℂ)).congr_of_eventuallyEq hev
    exact hprod.unique hconst
  have hD : deriv (fun w ↦ (M w)⁻¹) ζ = -(M ζ)⁻¹ * B := by
    have h1 : deriv (fun w ↦ (M w)⁻¹) ζ * M ζ = (-(M ζ)⁻¹ * B) * M ζ := by
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]; exact eq_neg_of_add_eq_zero_left h0
    have h2 := congrArg (· * (M ζ)⁻¹) h1
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.mul_one] at h2
    exact h2
  rw [← hD]
  exact hinv_diff.hasDerivAt

theorem hasDerivAt_inv_transpose_of_mul {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    {B : Matrix (Fin 3) (Fin 3) ℂ} {ζ : ℂ} (hM : HasDerivAt M (B * M ζ) ζ) (hdet : (M ζ).det ≠ 0) :
    HasDerivAt (fun w ↦ (M w)⁻¹ᵀ) (-(Bᵀ) * (M ζ)⁻¹ᵀ) ζ := by
  have h1 := hasDerivAt_inv_of_mul hM hdet
  have htr : HasDerivAt (fun w ↦ (M w)⁻¹ᵀ) ((-(M ζ)⁻¹ * B)ᵀ) ζ := by
    refine hasDerivAt_matrix fun i j ↦ ?_
    exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ j i)).hasFDerivAt.comp_hasDerivAt ζ h1
  refine htr.congr_deriv ?_
  rw [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg]

/-- **First-order matrix ODE `(8.3.3)`:** `ζ Φ_α'(ζ; τ) = A(ζ) Φ_α(ζ; τ)` on `ℂ \ Σ`,
for all real `α, τ`. -/
theorem kmfwPhi_hasDerivAt (α τ : ℝ) {ζ : ℂ} (hζ : ζ ∈ (kmfwDirectJumpData α).contourᶜ) :
    HasDerivAt (kmfwPhi α τ) (ζ⁻¹ • (kmfwODE α τ ζ * kmfwPhi α τ ζ)) ζ := by
  obtain ⟨hζ0, k, hk⟩ := kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hζ
  have hlog := hasDerivAt_kmfwLog hζ0 hk
  have hexp : exp (kmfwLog k ζ) = ζ := exp_kmfwLog_eq hζ0
  set sc : ℂ → ℂ := fun w ↦ exp (-(2 * π * I / 3) + (((α : ℂ) - 3) / 3) * kmfwLog k w)
  have hsc : HasDerivAt sc ((((α : ℂ) - 3) / 3 * ζ⁻¹) * sc ζ) ζ := by
    have h1 := ((hlog.const_mul (((α : ℂ) - 3) / 3)).const_add (-(2 * π * I / 3))).cexp
    refine h1.congr_deriv ?_; ring
  have hW : HasDerivAt (fun w ↦ hpW (α - 1) (-τ) (kmfwExactHpIdx k) (kmfwLog k w))
      (ζ⁻¹ • (hpCompanion (α - 1) (-τ) ζ * hpW (α - 1) (-τ) (kmfwExactHpIdx k) (kmfwLog k ζ))) ζ := by
    have h1 := (hasDerivAt_hpW (α - 1) (-τ) (kmfwExactHpIdx k) (kmfwLog k ζ)).scomp ζ hlog
    rwa [hexp] at h1
  have hL : HasDerivAt (kmfwLeftMat (α - 1) (-τ)) !![0, 0, 1; 0, -1, 0; 1, 0, 0] ζ :=
    hasDerivAt_kmfwLeftMat (α - 1) (-τ) ζ
  have hM : HasDerivAt (kmfwMPiece α τ k)
      ((ζ⁻¹ • -(kmfwODE α τ ζ)ᵀ) * kmfwMPiece α τ k ζ) ζ := by
    have h1 := hsc.smul ((hL.mul hW).mul (hasDerivAt_const ζ (kmfwT (α - 1) k)))
    refine h1.congr_deriv ?_
    set W0 := hpW (α - 1) (-τ) (kmfwExactHpIdx k) (kmfwLog k ζ)
    set L0 := kmfwLeftMat (α - 1) (-τ) ζ
    set T0 := kmfwT (α - 1) k
    have hid := kmfwODE_adj_identity α τ ζ
    have h1eq : (kmfwLeftMat (α - 1) (-τ) * fun w ↦ hpW (α - 1) (-τ) (kmfwExactHpIdx k)
        (kmfwLog k w)) ζ = L0 * W0 := rfl
    rw [h1eq]
    calc sc ζ • ((!![0, 0, 1; 0, -1, 0; 1, 0, 0] * W0 +
              L0 * (ζ⁻¹ • (hpCompanion (α - 1) (-τ) ζ * W0))) * T0 +
              L0 * W0 * 0) +
            ((((α : ℂ) - 3) / 3 * ζ⁻¹) * sc ζ) • (L0 * W0 * T0)
        = (ζ⁻¹ * sc ζ) • ((((((α : ℂ) - 3) / 3) • L0 +
            ζ • !![0, 0, 1; 0, -1, 0; 1, 0, 0] +
            L0 * hpCompanion (α - 1) (-τ) ζ) * W0) * T0) := by
          simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_add, smul_smul, Matrix.mul_assoc]
          have hc1 : ((α : ℂ) - 3) / 3 * ζ⁻¹ * sc ζ = ζ⁻¹ * sc ζ * (((α : ℂ) - 3) / 3) := by ring
          have hc2 : sc ζ = ζ⁻¹ * sc ζ * ζ := by field_simp [hζ0]
          have hc3 : sc ζ * ζ⁻¹ = ζ⁻¹ * sc ζ := by ring
          rw [hc1, hc3]
          conv_lhs => lhs; lhs; rw [hc2]
          abel
      _ = (ζ⁻¹ * sc ζ) • ((-(kmfwODE α τ ζ)ᵀ * L0 * W0) * T0) := by rw [hid]
      _ = (ζ⁻¹ • -(kmfwODE α τ ζ)ᵀ) * kmfwMPiece α τ k ζ := by
          simp only [kmfwMPiece, W0, L0, T0, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_assoc]
          rw [mul_comm (sc ζ)]
  have hPhiP := hasDerivAt_inv_transpose_of_mul hM
    (by rw [det_kmfwMPiece α τ k hζ0]; exact exp_ne_zero _)
  rw [kmfwPhi_isSectorial α τ k ζ hζ0 hk]
  refine (hPhiP.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Matrix.transpose_smul, Matrix.transpose_neg, Matrix.transpose_transpose, smul_neg, neg_neg,
      Matrix.smul_mul]; rfl
  · filter_upwards [eventually_arg_mem (kmfwExactAngle_isSectorAngles.mem k).2 hζ0 hk] with w hw
    exact kmfwPhi_isSectorial α τ k w hw.1 hw.2

/-! ### Asymptotics at infinity on the exact `±π/4` contour -/

/-- Monomial leading matrix `P_+` (`Im ζ > 0`) for `T_k⁻¹ᵀ`. -/
noncomputable def kmfwPPlus (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 1; -exp (I * π * α), 0, 0; 0, -exp (-(I * π * α)), 0]

/-- Monomial leading matrix `P_-` (`Im ζ < 0`) for `T_k⁻¹ᵀ`. -/
noncomputable def kmfwPMinus (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 1; 0, exp (I * π * α), 0; -exp (-(I * π * α)), 0, 0]

theorem kmfwT_inv_transpose (α : ℝ) (k : Fin 6) :
    (kmfwT α k)⁻¹ᵀ =
    let e := exp (I * π * α)
    let eb := exp (-(I * π * α))
    match k with
    | 0 => !![0, 0, 1; -e, e, 0; -eb, 0, 0]
    | 1 => !![0, 0, 1; -e, e, 1; -eb, 0, 0]
    | 2 => !![0, 0, 1; 0, e, 1; -eb, 0, 1]
    | 3 => !![0, 0, 1; -e, 0, 1; 0, -eb, 1]
    | 4 => !![0, 0, 1; -e, 0, 0; -eb, -eb, 1]
    | 5 => !![0, 0, 1; -e, 0, 0; -eb, -eb, 0] := by
  have he : exp (I * π * α) * exp (-(I * π * α)) = 1 := by rw [← exp_add]; simp
  have he' : exp (-(I * π * α)) * exp (I * π * α) = 1 := by rw [← exp_add]; simp
  suffices h : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ), kmfwT α k * Mᵀ = 1 → (kmfwT α k)⁻¹ᵀ = M by
    fin_cases k <;> refine h _ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [kmfwT, Matrix.mul_apply, Fin.sum_univ_three, he, he']
  intro M hM
  rw [Matrix.inv_eq_right_inv hM, Matrix.transpose_transpose]

theorem hpL_eq_explicit (β : ℝ) :
    hpL β = hpKappa •
      !![1, exp (I * (2 * π / 3) * (β - 1)), exp (-(I * (2 * π / 3) * (β - 1)));
        -1, -(exp (I * (2 * π / 3) * (β - 1)) * hepOmega ^ 2),
          -(exp (-(I * (2 * π / 3) * (β - 1))) * hepOmega);
        1, exp (I * (2 * π / 3) * (β - 1)) * hepOmega,
          exp (-(I * (2 * π / 3) * (β - 1))) * hepOmega ^ 2] := by
  set A := exp (I * (2 * π / 3) * (β - 1))
  set A' := exp (-(I * (2 * π / 3) * (β - 1)))
  have w1 : hepOmega ^ 2 = exp (-(I * (2 * π / 3))) := by
    rw [hepOmega, ← exp_natCast_mul, ← mul_one (exp (-_)), ← exp_two_pi_mul_I, ← exp_add]
    congr 1; push_cast; ring
  have w2 : hepOmega = exp (-(2 * (I * (2 * π / 3)))) := by
    rw [hepOmega, ← mul_one (exp (-_)), ← exp_two_pi_mul_I, ← exp_add]
    congr 1; ring
  have w3 : hepOmega = exp (I * (2 * π / 3)) := by rw [hepOmega]; congr 1; ring
  have c1 : A * hepOmega ^ 2 = exp (I * (2 * π / 3) * (β - 1 - 1)) := by
    rw [w1, ← exp_add]; congr 1; ring
  have c2 : A * hepOmega = exp (I * (2 * π / 3) * (β - 1 - 2)) := by
    rw [w2, ← exp_add]; congr 1; ring
  have c3 : A' * hepOmega = exp (I * -(2 * π / 3) * (β - 1 - 1)) := by
    rw [w3, ← exp_add]; congr 1; ring
  have c4 : A' * hepOmega ^ 2 = exp (I * -(2 * π / 3) * (β - 1 - 2)) := by
    rw [w3, ← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
  have c5 : A' = exp (I * -(2 * π / 3) * (β - 1)) := by
    change exp _ = exp _; congr 1; ring
  rw [c1, c2, c3, c4, c5]
  ext m k
  fin_cases m <;> fin_cases k <;> simp [hpL, hpKappa, hpAngle, A]

theorem kmfwL_const_identity_pos (α : ℝ) :
    (hpL (α - 1))ᵀ * kmfwJAnti * ((I / √3) • kmfwLConstPos α) =
      exp (2 * π * I / 3) • kmfwPPlus (α - 1) := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hω := hepOmega_pow_three
  have hωs := hepOmega_sum
  have hI : hpKappa * (I / √3) * 3 = exp (2 * π * I / 3) := by
    rw [hpKappa]
    have h1 : exp (I * π / 6) * I = exp (2 * π * I / 3) := by
      calc exp (I * π / 6) * I = exp (I * π / 6) * exp (π / 2 * I) := by rw [exp_pi_div_two_mul_I]
        _ = exp (2 * π * I / 3) := by rw [← exp_add]; congr 1; ring
    calc exp (I * π / 6) / √3 * (I / √3) * 3 = exp (I * π / 6) * I * (3 / ((√3 : ℂ) ^ 2)) := by ring
      _ = exp (2 * π * I / 3) := by rw [h1, h3, div_self (by norm_num), mul_one]
  set A := exp (I * (2 * π / 3) * (((α - 1 : ℝ) : ℂ) - 1))
  set A' := exp (-(I * (2 * π / 3) * (((α - 1 : ℝ) : ℂ) - 1)))
  have hA1 : A * exp (α * π * I / 3) * hepOmega ^ 2 = -exp (I * π * ((α - 1 : ℝ) : ℂ)) := by
    calc A * exp (α * π * I / 3) * hepOmega ^ 2
        = exp (I * (2 * π / 3) * (((α - 1 : ℝ) : ℂ) - 1) + α * π * I / 3 +
            2 * (2 * π * I / 3)) := by
            rw [hepOmega, ← exp_natCast_mul, ← exp_add, ← exp_add]; push_cast; rfl
      _ = exp (I * π * ((α - 1 : ℝ) : ℂ) + π * I) := by congr 1; push_cast; ring
      _ = -exp (I * π * ((α - 1 : ℝ) : ℂ)) := by rw [exp_add, exp_pi_mul_I]; ring
  have hA2 : A' * exp (-(α * π * I / 3)) * hepOmega = -exp (-(I * π * ((α - 1 : ℝ) : ℂ))) := by
    calc A' * exp (-(α * π * I / 3)) * hepOmega
        = exp (-(I * (2 * π / 3) * (((α - 1 : ℝ) : ℂ) - 1)) + -(α * π * I / 3) +
            2 * π * I / 3) := by rw [hepOmega, ← exp_add, ← exp_add]
      _ = exp (-(I * π * ((α - 1 : ℝ) : ℂ)) + π * I) := by congr 1; push_cast; ring
      _ = -exp (-(I * π * ((α - 1 : ℝ) : ℂ))) := by rw [exp_add, exp_pi_mul_I]; ring
  rw [hpL_eq_explicit (α - 1), kmfwLConstPos, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [kmfwJAnti, kmfwPPlus, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, neg_mul, mul_neg, neg_neg]
  · linear_combination (hpKappa * (I / √3) * exp (α * π * I / 3)) * hωs
  · linear_combination (hpKappa * (I / √3) * exp (-(α * π * I / 3))) * hωs
  · linear_combination hI
  · linear_combination (A * exp (α * π * I / 3) * hepOmega ^ 2) * hI + exp (2 * π * I / 3) * hA1
  · linear_combination (hpKappa * (I / √3) * A * exp (-(α * π * I / 3))) * (hepOmega * hωs)
  · linear_combination (hpKappa * (I / √3) * A) * hωs
  · linear_combination (hpKappa * (I / √3) * A' * exp (α * π * I / 3)) * (hepOmega * hωs)
  · linear_combination (hpKappa * (I / √3) * A' * exp (-(α * π * I / 3)) * hepOmega) * hω +
      (A' * exp (-(α * π * I / 3)) * hepOmega) * hI + exp (2 * π * I / 3) * hA2
  · linear_combination (hpKappa * (I / √3) * A') * hωs

theorem kmfwL_const_identity_neg (α : ℝ) :
    (hpL (α - 1))ᵀ * kmfwJAnti * ((I / √3) • kmfwLConstNeg α) =
      exp (2 * π * I / 3) • kmfwPMinus (α - 1) := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hω := hepOmega_pow_three
  have hωs := hepOmega_sum
  have hI : hpKappa * (I / √3) * 3 = exp (2 * π * I / 3) := by
    rw [hpKappa]
    have h1 : exp (I * π / 6) * I = exp (2 * π * I / 3) := by
      calc exp (I * π / 6) * I = exp (I * π / 6) * exp (π / 2 * I) := by rw [exp_pi_div_two_mul_I]
        _ = exp (2 * π * I / 3) := by rw [← exp_add]; congr 1; ring
    calc exp (I * π / 6) / √3 * (I / √3) * 3 = exp (I * π / 6) * I * (3 / ((√3 : ℂ) ^ 2)) := by ring
      _ = exp (2 * π * I / 3) := by rw [h1, h3, div_self (by norm_num), mul_one]
  set A := exp (I * (2 * π / 3) * (((α - 1 : ℝ) : ℂ) - 1))
  set A' := exp (-(I * (2 * π / 3) * (((α - 1 : ℝ) : ℂ) - 1)))
  have hA1 : A * exp (α * π * I / 3) * hepOmega ^ 2 = -exp (I * π * ((α - 1 : ℝ) : ℂ)) := by
    calc A * exp (α * π * I / 3) * hepOmega ^ 2
        = exp (I * (2 * π / 3) * (((α - 1 : ℝ) : ℂ) - 1) + α * π * I / 3 +
            2 * (2 * π * I / 3)) := by
            rw [hepOmega, ← exp_natCast_mul, ← exp_add, ← exp_add]; push_cast; rfl
      _ = exp (I * π * ((α - 1 : ℝ) : ℂ) + π * I) := by congr 1; push_cast; ring
      _ = -exp (I * π * ((α - 1 : ℝ) : ℂ)) := by rw [exp_add, exp_pi_mul_I]; ring
  have hA2 : A' * exp (-(α * π * I / 3)) * hepOmega = -exp (-(I * π * ((α - 1 : ℝ) : ℂ))) := by
    calc A' * exp (-(α * π * I / 3)) * hepOmega
        = exp (-(I * (2 * π / 3) * (((α - 1 : ℝ) : ℂ) - 1)) + -(α * π * I / 3) +
            2 * π * I / 3) := by rw [hepOmega, ← exp_add, ← exp_add]
      _ = exp (-(I * π * ((α - 1 : ℝ) : ℂ)) + π * I) := by congr 1; push_cast; ring
      _ = -exp (-(I * π * ((α - 1 : ℝ) : ℂ))) := by rw [exp_add, exp_pi_mul_I]; ring
  rw [hpL_eq_explicit (α - 1), kmfwLConstNeg, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [kmfwJAnti, kmfwPMinus, Matrix.diagonal_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, neg_mul, mul_neg, neg_neg]
  · linear_combination (hpKappa * (I / √3) * exp (-(α * π * I / 3))) * hωs
  · linear_combination -(hpKappa * (I / √3) * exp (α * π * I / 3)) * hωs
  · linear_combination hI
  · linear_combination (hpKappa * (I / √3) * A * exp (-(α * π * I / 3))) * (hepOmega * hωs)
  · linear_combination -(A * exp (α * π * I / 3) * hepOmega ^ 2) * hI - exp (2 * π * I / 3) * hA1
  · linear_combination (hpKappa * (I / √3) * A) * hωs
  · linear_combination (hpKappa * (I / √3) * A' * exp (-(α * π * I / 3)) * hepOmega) * hω +
      (A' * exp (-(α * π * I / 3)) * hepOmega) * hI + exp (2 * π * I / 3) * hA2
  · linear_combination -(hpKappa * (I / √3) * A' * exp (α * π * I / 3)) * (hepOmega * hωs)
  · linear_combination (hpKappa * (I / √3) * A') * hωs

theorem kmfwL_factor_eq_pos (α : ℝ) :
    exp (2 * π * I / 3) • (kmfwJAnti * (hpL (α - 1))⁻¹ᵀ * kmfwPPlus (α - 1)) =
      (I / √3) • kmfwLConstPos α := by
  have hu : IsUnit (hpL (α - 1))ᵀ.det := by rw [Matrix.det_transpose, det_hpL]; exact isUnit_one
  have h1 := congrArg (fun X ↦ kmfwJAnti * ((hpL (α - 1))ᵀ)⁻¹ * X) (kmfwL_const_identity_pos α)
  simp only [Matrix.mul_smul, Matrix.mul_assoc] at h1
  rw [← Matrix.mul_assoc ((hpL (α - 1))ᵀ)⁻¹, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
    ← Matrix.mul_assoc kmfwJAnti, kmfwJAnti_sq, Matrix.one_mul,
    ← Matrix.transpose_nonsing_inv, ← Matrix.mul_assoc kmfwJAnti] at h1
  exact h1.symm

theorem kmfwL_factor_eq_neg (α : ℝ) :
    exp (2 * π * I / 3) • (kmfwJAnti * (hpL (α - 1))⁻¹ᵀ * kmfwPMinus (α - 1)) =
      (I / √3) • kmfwLConstNeg α := by
  have hu : IsUnit (hpL (α - 1))ᵀ.det := by rw [Matrix.det_transpose, det_hpL]; exact isUnit_one
  have h1 := congrArg (fun X ↦ kmfwJAnti * ((hpL (α - 1))ᵀ)⁻¹ * X) (kmfwL_const_identity_neg α)
  simp only [Matrix.mul_smul, Matrix.mul_assoc] at h1
  rw [← Matrix.mul_assoc ((hpL (α - 1))ᵀ)⁻¹, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
    ← Matrix.mul_assoc kmfwJAnti, kmfwJAnti_sq, Matrix.one_mul,
    ← Matrix.transpose_nonsing_inv, ← Matrix.mul_assoc kmfwJAnti] at h1
  exact h1.symm

/-- `hpW` asymptotics on the exact `±π/4` sectors (using the same special-function estimates
from `HardEdgePearceyAsymptotics.lean`, which already hold on `(-π, π/3)` and `(-π/3, π)`). -/
theorem exists_hpW_isBigO_pi_div_four (α σ : ℝ) (s : Fin 3) :
    (fun ζ ↦ hpW α σ s (log ζ) * (hpD ζ * hpL α * hpE σ ζ)⁻¹ - hpC0 α σ)
      =O[cobounded ℂ ⊓ 𝓟 (sector (sectorLo (meijerAngle (π / 4)) s) (meijerAngle (π / 4) s))]
        fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
  obtain ⟨S, hS⟩ := exists_isHepSeries (σ : ℂ) α 8
  obtain ⟨C₁, T₁, hC₁, hT₁, h₁⟩ := exists_hepP_sub_le hS
  obtain ⟨C₂, T₂, hC₂, hT₂, h₂⟩ := exists_hepN_sub_le hS
  obtain ⟨C₃, T₃, hC₃, hT₃, h₃⟩ := exists_hepV_sub_le hS
  obtain ⟨C', hC', h'⟩ := exists_hepS_remainder α σ S
  have hπ := Real.pi_pos
  set Ccol := C₁ + C₂ + C₃
  set T := T₁ + T₂ + T₃
  have hcol : ∀ k : Fin 3, ∀ ζ ∈ sector (sectorLo (meijerAngle (π / 4)) s) (meijerAngle (π / 4) s),
      T ≤ (log ζ).re → ∀ j : Fin 3,
      ‖hpCol σ s k (α - (j : ℕ)) (log ζ) - hepConst σ * hepMode α σ S j (log ζ + hpShift k)‖ ≤
        Ccol * hepSize α σ j (log ζ + hpShift k) (log ζ).re := by
    intro k ζ hζ hT j
    have hsz : ∀ x : ℂ, 0 ≤ hepSize α σ j x (log ζ).re := fun x ↦ by unfold hepSize; positivity
    have p0 : |(log ζ).im| ≤ 3 * π / 2 → ‖hepP (α - (j : ℕ)) σ (log ζ) -
        hepConst σ * hepMode α σ S j (log ζ + 0)‖ ≤
          Ccol * hepSize α σ j (log ζ + 0) (log ζ).re := fun h ↦ by
      rw [add_zero]
      exact (h₁ _ h (by linarith) j).trans (mul_le_mul_of_nonneg_right (by linarith) (hsz _))
    have pu : -π ≤ (log ζ).im → (log ζ).im ≤ π / 3 → ‖hepV (α - (j : ℕ)) σ (π * I) (exp (log ζ)) -
        hepConst σ * hepMode α σ S j (log ζ + 2 * π * I)‖ ≤
          Ccol * hepSize α σ j (log ζ + 2 * π * I) (log ζ).re := fun h h' ↦ by
      have := h₃ 1 (Or.inl rfl) (log ζ) (by linarith) (by linarith) (by linarith) j
      rw [ofReal_one, one_mul, ← mul_assoc] at this
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (hsz _))
    have pl : -(π / 3) ≤ (log ζ).im → (log ζ).im ≤ π →
        ‖hepV (α - (j : ℕ)) σ (-(π * I)) (exp (log ζ)) -
        hepConst σ * hepMode α σ S j (log ζ + -(2 * π * I))‖ ≤
          Ccol * hepSize α σ j (log ζ + -(2 * π * I)) (log ζ).re := fun h h' ↦ by
      have := h₃ (-1) (Or.inr rfl) (log ζ) (by linarith) (by linarith) (by linarith) j
      rw [show ((-1 : ℝ) : ℂ) * π * I = -(π * I) by push_cast; ring,
        show 2 * -(π * I) = -(2 * π * I) by ring] at this
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (hsz _))
    have im1 : (log ζ - π * I).im = (log ζ).im - π := by simp
    have im2 : (log ζ - -(π * I)).im = (log ζ).im + π := by simp
    obtain ⟨⟨r1, -⟩, r2, -⟩ := hp_shift_facts
    have n1 : 0 ≤ (log ζ).im → (log ζ).im ≤ π → ‖hepN (α - (j : ℕ)) σ (π * I) (log ζ) -
        hepConst σ * hepMode α σ S j (log ζ + 2 * π * I)‖ ≤
          Ccol * hepSize α σ j (log ζ + 2 * π * I) (log ζ).re := fun h h' ↦ by
      have := h₂ (π * I) r1 exp_pi_mul_I (log ζ)
        (by rw [im1, abs_le]; constructor <;> linarith) (by linarith) j
      rw [← mul_assoc] at this
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (hsz _))
    have n2 : (log ζ).im ≤ 0 → -π ≤ (log ζ).im → ‖hepN (α - (j : ℕ)) σ (-(π * I)) (log ζ) -
        hepConst σ * hepMode α σ S j (log ζ + -(2 * π * I))‖ ≤
          Ccol * hepSize α σ j (log ζ + -(2 * π * I)) (log ζ).re := fun h h' ↦ by
      have := h₂ (-(π * I)) r2 exp_neg_pi_mul_I (log ζ)
        (by rw [im2, abs_le]; constructor <;> linarith) (by linarith) j
      rw [show 2 * -(π * I) = -(2 * π * I) by ring] at this
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (hsz _))
    have b1 := neg_pi_lt_arg ζ
    have b2 := arg_le_pi ζ
    rw [← log_im] at b1 b2
    have b3 : |(log ζ).im| ≤ 3 * π / 2 := by rw [abs_le]; constructor <;> linarith
    obtain ⟨-, lo, hi⟩ := hζ
    rw [← log_im] at lo hi
    fin_cases s
    · change (log ζ).im < -(π / 4) at hi
      fin_cases k
      · exact p0 b3
      · exact pu b1.le (by linarith)
      · exact n2 (by linarith) b1.le
    · change -(π / 4) < (log ζ).im at lo
      change (log ζ).im < π / 4 at hi
      fin_cases k
      · exact p0 b3
      · exact pu b1.le (by linarith)
      · exact pl (by linarith) b2
    · change π / 4 < (log ζ).im at lo
      fin_cases k
      · exact p0 b3
      · exact n1 (by linarith) b2
      · exact pl (by linarith) b2
  set c : ℂ := exp (-(I * π / 6)) * √(2 * π) * Real.exp (σ ^ 2 / 6)
  set Cerr := ‖c⁻¹‖ * Ccol + ‖hpKappa‖ * C'
  set A := hpA (hpCoeff α σ S)
  set B := hpB (hpCoeff α σ S)
  have herr : ∀ ζ ∈ sector (sectorLo (meijerAngle (π / 4)) s) (meijerAngle (π / 4) s),
      T ≤ (log ζ).re → ∀ j k : Fin 3,
      ‖hpW α σ s (log ζ) j k - ((hpC0 α σ + ζ⁻¹ • A + ζ⁻¹ ^ 2 • B) *
        (hpD ζ * hpL α * hpE σ ζ)) j k‖ ≤
      Cerr * Real.exp (hepTheta σ (log ζ + hpShift k)).re * Real.exp (-(5 * (log ζ).re / 3)) := by
    intro ζ hζ hre j k
    have h0 : 0 ≤ (log ζ).re := by linarith
    have hF : ‖hpFactor α σ (log ζ)‖ = ‖c⁻¹‖ * Real.exp ((2 - α) / 3 * (log ζ).re) := by
      change ‖_ / c‖ = _
      rw [div_eq_inv_mul, norm_mul, norm_exp, show (2 - (α : ℂ)) / 3 = (((2 - α) / 3 : ℝ) : ℂ) by
        push_cast; ring, re_ofReal_mul]
    have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have hs : ∀ n : ℕ, ‖((-1 : ℂ)) ^ n‖ = 1 := fun n ↦ by rw [norm_pow, norm_neg, norm_one, one_pow]
    have e : hpW α σ s (log ζ) j k -
          ((hpC0 α σ + ζ⁻¹ • A + ζ⁻¹ ^ 2 • B) * (hpD ζ * hpL α * hpE σ ζ)) j k =
        hpFactor α σ (log ζ) * ((-1) ^ (j : ℕ) * (hpCol σ s k (α - (j : ℕ)) (log ζ) -
          hepConst σ * hepMode α σ S j (log ζ + hpShift k))) +
        hpKappa * (-1) ^ (j : ℕ) * (hpLead α k (log ζ) * hpRoot k (log ζ) ^ (j : ℕ)) *
        exp (hepTheta σ (log ζ + hpShift k)) *
          ((hepS σ α S j).eval (hpRoot k (log ζ)) -
            ∑ l ∈ Finset.range 6, hpCoeff α σ S j l * hpRoot k (log ζ) ^ l) := by
      have := hp_mode_eq hS hζ.1 j k
      rw [hpW, Matrix.of_apply]
      linear_combination this
    have hu : ‖hpRoot k (log ζ)‖ ≤ 1 := by rw [norm_hpRoot, Real.exp_le_one_iff]; linarith
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, add_mul]
    refine add_le_add ?_ ?_
    · rw [norm_mul, norm_mul, hs, one_mul, hF]
      calc _ ≤ ‖c⁻¹‖ * Real.exp ((2 - α) / 3 * (log ζ).re) *
            (Ccol * hepSize α σ j (log ζ + hpShift k) (log ζ).re) := by gcongr; exact hcol k ζ hζ hre j
        _ = ‖c⁻¹‖ * Ccol * Real.exp (hepTheta σ (log ζ + hpShift k)).re *
            (Real.exp ((2 - α) / 3 * (log ζ).re) *
              Real.exp ((α - 7 - (j : ℕ)) * (log ζ).re / 3)) := by rw [hepSize]; ring
        _ ≤ _ := by rw [← Real.exp_add]; gcongr; nlinarith
    · rw [norm_mul, norm_mul, norm_mul, norm_mul, hs, mul_one, norm_mul, norm_hpLead, norm_pow,
        norm_exp]
      calc _ ≤ ‖hpKappa‖ * (Real.exp ((log ζ).re / 3) * 1) *
            Real.exp (hepTheta σ (log ζ + hpShift k)).re * (C' * ‖hpRoot k (log ζ)‖ ^ 6) := by
            gcongr
            · exact pow_le_one₀ (norm_nonneg _) hu
            · exact h' j _ hu
        _ = ‖hpKappa‖ * C' * Real.exp (hepTheta σ (log ζ + hpShift k)).re *
            (Real.exp ((log ζ).re / 3) * Real.exp (-((log ζ).re / 3)) ^ 6) := by
            rw [norm_hpRoot]; ring
        _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 2; push_cast; ring
  set l := cobounded ℂ ⊓ 𝓟 (sector (sectorLo (meijerAngle (π / 4)) s) (meijerAngle (π / 4) s))
  have hev : ∀ᶠ ζ in l, ζ ∈ sector (sectorLo (meijerAngle (π / 4)) s) (meijerAngle (π / 4) s) ∧
      T ≤ (log ζ).re := by
    refine (eventually_inf_principal.2 (.of_forall fun _ h ↦ h)).and ?_
    refine Eventually.filter_mono inf_le_left ?_
    simp only [log_re]
    exact (Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop).eventually_ge_atTop T
  have hpow : ∀ z : ℂ, z ≠ 0 → ‖z‖ ^ (-1 : ℝ) = Real.exp (-(log z).re) := fun z hz ↦ by
    rw [Real.rpow_neg_one, Real.exp_neg, log_re, Real.exp_log (norm_pos_iff.2 hz)]
  have hinv : ∀ z : ℂ, z ≠ 0 → ‖z⁻¹‖ = Real.exp (-(log z).re) := fun z hz ↦ by
    rw [← hpow z hz, norm_inv, Real.rpow_neg_one]
  have hid : ∀ ζ : ℂ, ζ ≠ 0 → hpW α σ s (log ζ) * (hpD ζ * hpL α * hpE σ ζ)⁻¹ - hpC0 α σ =
      ζ⁻¹ • A + ζ⁻¹ ^ 2 • B + (hpW α σ s (log ζ) -
        (hpC0 α σ + ζ⁻¹ • A + ζ⁻¹ ^ 2 • B) * (hpD ζ * hpL α * hpE σ ζ)) *
        (hpD ζ * hpL α * hpE σ ζ)⁻¹ := fun ζ hζ ↦ by
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_det_hpRight α σ hζ)]
    abel
  refine (isBigO_matrix fun j k ↦ ?_).congr' (hev.mono fun ζ hζ ↦ (hid ζ hζ.1.1).symm) .rfl
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine IsBigO.add (IsBigO.add ?_ ?_) ?_
  · refine .of_bound ‖A j k‖ ?_
    filter_upwards [hev] with z hz
    rw [hpow z hz.1.1, norm_mul, hinv z hz.1.1, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  · refine .of_bound ‖B j k‖ ?_
    filter_upwards [hev] with z hz
    have h3 : Real.exp (-(log z).re) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith [hz.2]
    rw [hpow z hz.1.1, norm_mul, norm_pow, hinv z hz.1.1, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm]
    gcongr
    exact pow_le_of_le_one (Real.exp_pos _).le h3 two_ne_zero
  · simp only [Matrix.mul_apply (N := (_ * _)⁻¹)]
    refine .fun_sum fun m _ ↦ .of_bound (Cerr * ‖(hpL α)⁻¹ m k‖) ?_
    filter_upwards [hev] with z ⟨hz, hzR⟩
    have h0 : 0 ≤ (log z).re := by linarith
    have h3 := herr z hz hzR j m
    have h4 := norm_hpRight_inv_le α σ hz.1 h0 m k
    rw [norm_mul, hpow z hz.1, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul h3 h4 (norm_nonneg _) (by positivity)).trans ?_
    calc _ = Cerr * ‖(hpL α)⁻¹ m k‖ * (Real.exp (hepTheta σ (log z + hpShift m)).re *
          Real.exp (-(hepTheta σ (log z + hpShift m)).re) *
          (Real.exp (-(5 * (log z).re / 3)) * Real.exp ((log z).re / 3))) := by ring
      _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        gcongr
        linarith

/-- Exponential decay `exp(a * ‖ζ‖^(2/3) + b * ‖ζ‖^(1/3)) = O(‖ζ‖^(-2))` when `a ≤ -c < 0`. -/
theorem exp_rpow_two_thirds_isBigO {c B : ℝ} (hc : 0 < c) {f : ℂ → ℂ} {S : Set ℂ}
    (hf : ∀ᶠ ζ in cobounded ℂ ⊓ 𝓟 S,
      ‖f ζ‖ ≤ Real.exp (-c * ‖ζ‖ ^ (2 / 3 : ℝ) + B * ‖ζ‖ ^ (1 / 3 : ℝ))) :
    f =O[cobounded ℂ ⊓ 𝓟 S] fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
  have hge : ∀ᶠ ζ : ℂ in cobounded ℂ ⊓ 𝓟 S,
      max 1 ((2 * |B| / c + 1) ^ 3) ≤ ‖ζ‖ :=
    (tendsto_norm_cobounded_atTop.eventually_ge_atTop _).filter_mono inf_le_left
  refine .of_bound ((6 / (c / 2)) ^ 3) ?_
  filter_upwards [hf, hge] with ζ hζ hR
  have h1 : 1 ≤ ‖ζ‖ := (le_max_left _ _).trans hR
  have hpos : 0 < ‖ζ‖ := lt_of_lt_of_le zero_lt_one h1
  set u := ‖ζ‖ ^ (1 / 3 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hpos _
  have hu_sq : u ^ 2 = ‖ζ‖ ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  have hu_cube : u ^ 3 = ‖ζ‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  have hu_ge : 2 * |B| / c ≤ u := by
    have h2 : (2 * |B| / c + 1) ^ 3 ≤ u ^ 3 := by
      rw [hu_cube]; exact (le_max_right _ _).trans hR
    have hnonneg : 0 ≤ 2 * |B| / c + 1 := by positivity
    have hle : 2 * |B| / c + 1 ≤ u := le_of_pow_le_pow_left₀ (by norm_num) hu_pos.le h2
    linarith
  have hexp_le : -c * u ^ 2 + B * u ≤ -(c / 2) * u ^ 2 := by
    have hB : B * u ≤ |B| * u := mul_le_mul_of_nonneg_right (le_abs_self B) hu_pos.le
    have hcu : |B| ≤ (c / 2) * u := by
      have := mul_le_mul_of_nonneg_left hu_ge hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at this
      linarith
    nlinarith
  rw [← hu_sq] at hζ
  have hmain : Real.exp (-(c / 2) * u ^ 2) ≤ (6 / (c / 2)) ^ 3 * ‖ζ‖ ^ (-2 : ℝ) := by
    have hx_pos : 0 < (c / 2) * u ^ 2 := by positivity
    have hpow3 : ((c / 2) * u ^ 2) ^ 3 / 6 ≤ Real.exp ((c / 2) * u ^ 2) := by
      have := Real.pow_div_factorial_le_exp ((c / 2) * u ^ 2) hx_pos.le 3
      simpa [Nat.factorial] using this
    have hinv : Real.exp (-(c / 2) * u ^ 2) = (Real.exp ((c / 2) * u ^ 2))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    rw [hinv, show ‖ζ‖ ^ (-2 : ℝ) = (u ^ 6)⁻¹ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
        ← hu_cube, ← pow_mul]]
    have hpos_lhs : 0 < ((c / 2) * u ^ 2) ^ 3 / 6 := by positivity
    have hle1 : (Real.exp ((c / 2) * u ^ 2))⁻¹ ≤ (((c / 2) * u ^ 2) ^ 3 / 6)⁻¹ :=
      inv_anti₀ hpos_lhs hpow3
    calc (Real.exp ((c / 2) * u ^ 2))⁻¹
        ≤ (((c / 2) * u ^ 2) ^ 3 / 6)⁻¹ := hle1
      _ = 6 / (c / 2) ^ 3 * (u ^ 6)⁻¹ := by field_simp [hc.ne', hu_pos.ne']
      _ ≤ (6 / (c / 2)) ^ 3 * (u ^ 6)⁻¹ := by
          have h6 : (6 : ℝ) / (c / 2) ^ 3 ≤ (6 / (c / 2)) ^ 3 := by
            rw [show (6 / (c / 2)) ^ 3 = 6 ^ 3 / (c / 2) ^ 3 by ring]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_right h6 (by positivity)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact hζ.trans ((Real.exp_le_exp.2 hexp_le).trans hmain)

theorem re_kmfwTheta_sub_le_of_cos {τ : ℝ} {φ0 : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hcos : Real.cos (φ0 + 2 * arg z / 3) ≤ -(1 / 2))
    (hdiff : (3 / 2 : ℂ) * (hepOmega ^ 2 - hepOmega) =
      ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * (-(π / 2))) ∨
      (3 / 2 : ℂ) * (hepOmega - hepOmega ^ 2) =
      ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * (π / 2)) ∨
      (3 / 2 : ℂ) * (hepOmega ^ 2 - 1) =
      ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * (-(5 * π / 6))) ∨
      (3 / 2 : ℂ) * (hepOmega - 1) =
      ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * (5 * π / 6)))
    {a b : Fin 3}
    (heq : (3 / 2 : ℂ) * (hepOmega ^ (2 * ((a : ℕ) + 1)) - hepOmega ^ (2 * ((b : ℕ) + 1))) =
      ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * φ0)) :
    (kmfwTheta τ a z - kmfwTheta τ b z).re ≤
      -(3 * √3 / 4) * ‖z‖ ^ (2 / 3 : ℝ) + (2 * |τ|) * ‖z‖ ^ (1 / 3 : ℝ) := by
  have h1 : kmfwTheta τ a z - kmfwTheta τ b z =
      ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * φ0) * z ^ (2 / 3 : ℂ) +
      (hepOmega ^ ((a : ℕ) + 1) - hepOmega ^ ((b : ℕ) + 1)) * τ * z ^ (1 / 3 : ℂ) := by
    rw [← heq, kmfwTheta, kmfwTheta]; ring
  rw [h1, add_re]
  have hz23 : z ^ (2 / 3 : ℂ) = ((‖z‖ ^ (2 / 3 : ℝ) : ℝ) : ℂ) * exp (I * (2 * arg z / 3)) := by
    rw [cpow_def_of_ne_zero hz,
      show log z = ((Real.log ‖z‖ : ℝ) : ℂ) + arg z * I by
        apply Complex.ext <;> simp [log_re, log_im],
      add_mul, exp_add, Real.rpow_def_of_pos (norm_pos_iff.2 hz), ofReal_exp]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have hre1 : (((3 * √3 / 2 : ℝ) : ℂ) * exp (I * φ0) * z ^ (2 / 3 : ℂ)).re ≤
      -(3 * √3 / 4) * ‖z‖ ^ (2 / 3 : ℝ) := by
    rw [hz23, show ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * φ0) *
        (((‖z‖ ^ (2 / 3 : ℝ) : ℝ) : ℂ) * exp (I * (2 * arg z / 3))) =
        (((3 * √3 / 2 * ‖z‖ ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
          exp ((((φ0 + 2 * arg z / 3 : ℝ) : ℂ)) * I)) by
        have hmul : exp (I * φ0) * exp (I * (2 * arg z / 3)) =
            exp ((((φ0 + 2 * arg z / 3 : ℝ) : ℂ)) * I) := by
          rw [← exp_add]; congr 1; push_cast; ring
        calc ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * φ0) *
              (((‖z‖ ^ (2 / 3 : ℝ) : ℝ) : ℂ) * exp (I * (2 * arg z / 3)))
            = (((3 * √3 / 2 * ‖z‖ ^ (2 / 3 : ℝ) : ℝ) : ℂ)) *
                (exp (I * φ0) * exp (I * (2 * arg z / 3))) := by push_cast; ring
          _ = _ := by rw [hmul],
      re_ofReal_mul, exp_ofReal_mul_I_re]
    have hnn : 0 ≤ 3 * √3 / 2 * ‖z‖ ^ (2 / 3 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcos hnn]
  have hre2 : ((hepOmega ^ ((a : ℕ) + 1) - hepOmega ^ ((b : ℕ) + 1)) * τ * z ^ (1 / 3 : ℂ)).re ≤
      2 * |τ| * ‖z‖ ^ (1 / 3 : ℝ) := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
      show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
    have hωn : ‖hepOmega‖ = 1 := by
      rw [hepOmega, norm_exp]; simp [show (2 * π * I / 3 : ℂ).re = 0 by simp]
    have hsub : ‖hepOmega ^ ((a : ℕ) + 1) - hepOmega ^ ((b : ℕ) + 1)‖ ≤ 2 := by
      calc _ ≤ ‖hepOmega ^ ((a : ℕ) + 1)‖ + ‖hepOmega ^ ((b : ℕ) + 1)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_pow, hωn, one_pow, one_pow]; norm_num
    gcongr
  linarith

theorem hepOmega_diff_angles :
    (3 / 2 : ℂ) * (hepOmega ^ 2 - hepOmega) = ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * (-(π / 2))) ∧
    (3 / 2 : ℂ) * (hepOmega - hepOmega ^ 2) = ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * (π / 2)) ∧
    (3 / 2 : ℂ) * (hepOmega ^ 2 - 1) = ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * (-(5 * π / 6))) ∧
    (3 / 2 : ℂ) * (hepOmega - 1) = ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * (5 * π / 6)) := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4 : hepOmega - hepOmega ^ 2 = √3 * I := by
    rw [hepOmega_eq]; push_cast
    linear_combination (-1 / 4 * (√3 : ℂ) ^ 2) * I_sq + 1 / 4 * h3
  have h1 : hepOmega - 1 = -3 / 2 + √3 / 2 * I := by rw [hepOmega_eq]; push_cast; ring
  have h2 : hepOmega ^ 2 - 1 = -3 / 2 - √3 / 2 * I := by
    linear_combination -h4 + h1
  have e1 : exp (I * (-(π / 2))) = -I := by
    rw [show I * (-(π / 2)) = -(π / 2 * I) by ring, exp_neg, exp_pi_div_two_mul_I, inv_I]
  have e2 : exp (I * (π / 2)) = I := by
    rw [mul_comm, exp_pi_div_two_mul_I]
  have e3 : exp (I * (5 * π / 6)) = -(√3 / 2) + (1 / 2) * I := by
    rw [show I * (5 * π / 6) = ((5 * π / 6 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin,
      show (5 * π / 6 : ℝ) = π - π / 6 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  have e4 : exp (I * (-(5 * π / 6))) = -(√3 / 2) - (1 / 2) * I := by
    rw [show I * (-(5 * π / 6)) = -((5 * π / 6 : ℝ) : ℂ) * I by push_cast; ring, neg_mul,
      exp_neg, show ((5 * π / 6 : ℝ) : ℂ) * I = I * (5 * π / 6) by push_cast; ring, e3]
    have hnorm : (-(√3 / 2 : ℂ) + 1 / 2 * I) * (-(√3 / 2) - 1 / 2 * I) = 1 := by
      linear_combination (1 / 4 : ℂ) * h3 - (1 / 4 : ℂ) * I_sq
    exact inv_eq_of_mul_eq_one_right hnorm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; push_cast; linear_combination -(3 / 2 : ℂ) * h4
  · rw [e2, h4]; push_cast; ring
  · rw [e4, h2]; push_cast; linear_combination (3 / 4 : ℂ) * h3
  · rw [e3, h1]; push_cast; linear_combination (3 / 4 : ℂ) * h3

theorem cos_le_neg_half_of_mem_Icc {x : ℝ} (h1 : 2 * π / 3 ≤ x) (h2 : x ≤ 4 * π / 3) :
    Real.cos x ≤ -(1 / 2) := by
  have hπ := Real.pi_pos
  rcases le_total x π with hx | hx
  · have h3 : Real.cos x ≤ Real.cos (2 * π / 3) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hx⟩ h1
    rwa [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at h3
  · have h3 : Real.cos (2 * π - x) ≤ Real.cos (2 * π / 3) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [Real.cos_two_pi_sub, show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three] at h3
    exact h3

theorem cos_le_neg_half_of_neg_Icc {x : ℝ} (h1 : -(4 * π / 3) ≤ x) (h2 : x ≤ -(2 * π / 3)) :
    Real.cos x ≤ -(1 / 2) := by
  rw [← Real.cos_neg]
  exact cos_le_neg_half_of_mem_Icc (by linarith) (by linarith)

/-- Exponential conjugation decay: on each exact `±π/4` sector `k`,
`(hpE (-τ) ζ)⁻¹ * (kmfwT (α - 1) k)⁻¹ᵀ * (kmfwE τ ζ)⁻¹ = P_± + O(‖ζ‖^(-2))`. -/
theorem kmfwExpConj_isBigO (α τ : ℝ) (k : Fin 6) :
    (fun ζ ↦ (hpE (-τ) ζ)⁻¹ * (kmfwT (α - 1) k)⁻¹ᵀ * (kmfwE τ ζ)⁻¹ -
      (if (k : ℕ) < 3 then kmfwPMinus (α - 1) else kmfwPPlus (α - 1)))
      =O[cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))]
        fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
  have hπ := Real.pi_pos
  have hc : (0 : ℝ) < 3 * √3 / 4 := by positivity
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hepOmega_diff_angles
  have hω := hepOmega_pow_three
  have hω6 : hepOmega ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 + 3 by norm_num, pow_add, hω, one_mul]
  have hphase : ∀ (c : ℂ) (a b : Fin 3) (φ0 : ℝ),
      (3 / 2 : ℂ) * (hepOmega ^ (2 * ((a : ℕ) + 1)) - hepOmega ^ (2 * ((b : ℕ) + 1))) =
        ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * φ0) →
      (∀ z ∈ sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k),
        Real.cos (φ0 + 2 * arg z / 3) ≤ -(1 / 2)) →
      (fun ζ ↦ c * exp (kmfwTheta τ a ζ - kmfwTheta τ b ζ))
        =O[cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))]
          fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
    intro c a b φ0 heq hcos
    refine IsBigO.const_mul_left (exp_rpow_two_thirds_isBigO (c := 3 * √3 / 4) (B := 2 * |τ|) hc ?_) c
    rw [eventually_inf_principal]
    filter_upwards with ζ hζ
    rw [norm_exp]
    exact Real.exp_le_exp.2 (re_kmfwTheta_sub_le_of_cos hζ.1 (hcos ζ hζ) (Or.inl hd1) heq)
  have heq01 : (3 / 2 : ℂ) * (hepOmega ^ (2 * (((0 : Fin 3) : ℕ) + 1)) - hepOmega ^ (2 * (((1 : Fin 3) : ℕ) + 1))) =
      ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * ((-(π / 2) : ℝ) : ℂ)) := by
    rw [show ((-(π / 2) : ℝ) : ℂ) = -(π / 2) by push_cast; rfl, ← hd1]
    simp only [Fin.val_zero, Fin.val_one]; congr 1; linear_combination -hepOmega * hω
  have heq10 : (3 / 2 : ℂ) * (hepOmega ^ (2 * (((1 : Fin 3) : ℕ) + 1)) - hepOmega ^ (2 * (((0 : Fin 3) : ℕ) + 1))) =
      ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * ((π / 2 : ℝ) : ℂ)) := by
    rw [show ((π / 2 : ℝ) : ℂ) = π / 2 by push_cast; rfl, ← hd2]
    simp only [Fin.val_zero, Fin.val_one]; congr 1; linear_combination hepOmega * hω
  have heq02 : (3 / 2 : ℂ) * (hepOmega ^ (2 * (((0 : Fin 3) : ℕ) + 1)) - hepOmega ^ (2 * (((2 : Fin 3) : ℕ) + 1))) =
      ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * ((-(5 * π / 6) : ℝ) : ℂ)) := by
    rw [show ((-(5 * π / 6) : ℝ) : ℂ) = -(5 * π / 6) by push_cast; rfl, ← hd3]
    simp only [Fin.val_zero, Fin.val_two]; congr 1; rw [show 2 * (2 + 1) = 6 by norm_num, hω6]
  have heq12 : (3 / 2 : ℂ) * (hepOmega ^ (2 * (((1 : Fin 3) : ℕ) + 1)) - hepOmega ^ (2 * (((2 : Fin 3) : ℕ) + 1))) =
      ((3 * √3 / 2 : ℝ) : ℂ) * exp (I * ((5 * π / 6 : ℝ) : ℂ)) := by
    rw [show ((5 * π / 6 : ℝ) : ℂ) = 5 * π / 6 by push_cast; rfl, ← hd4]
    simp only [Fin.val_one, Fin.val_two]; congr 1; rw [show 2 * (2 + 1) = 6 by norm_num, hω6]
    linear_combination hepOmega * hω
  have him_neg : ∀ {z : ℂ}, z ≠ 0 → -π < arg z → arg z < 0 → ¬ 0 < z.im := fun {z} hz h1 h2 hp ↦ by
    have hsin : Real.sin (arg z) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := -arg z) (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
    have hdiv : z.im / ‖z‖ < 0 := by rwa [← Complex.sin_arg]
    have := div_pos hp (norm_pos_iff.2 hz); linarith
  have him_pos : ∀ {z : ℂ}, z ≠ 0 → 0 < arg z → arg z < π → 0 < z.im := fun {z} hz h1 h2 ↦ by
    have hsin : 0 < Real.sin (arg z) := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [Complex.sin_arg] at hsin
    have := mul_pos hsin (norm_pos_iff.2 hz)
    rwa [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)] at this
  have hzero : (fun _ : ℂ ↦ (0 : ℂ))
      =O[cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))]
        fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := isBigO_zero _ _
  refine isBigO_matrix fun i j ↦ ?_
  have hEeq : ∀ ζ ∈ sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k),
      ((hpE (-τ) ζ)⁻¹ * (kmfwT (α - 1) k)⁻¹ᵀ * (kmfwE τ ζ)⁻¹ -
        (if (k : ℕ) < 3 then kmfwPMinus (α - 1) else kmfwPPlus (α - 1))) i j =
      if (k : ℕ) < 3 then
        exp (![kmfwTheta τ 2 ζ, kmfwTheta τ 0 ζ, kmfwTheta τ 1 ζ] i) *
          (kmfwT (α - 1) k)⁻¹ᵀ i j *
          exp (-![kmfwTheta τ 1 ζ, kmfwTheta τ 0 ζ, kmfwTheta τ 2 ζ] j) - kmfwPMinus (α - 1) i j
      else
        exp (![kmfwTheta τ 2 ζ, kmfwTheta τ 0 ζ, kmfwTheta τ 1 ζ] i) *
          (kmfwT (α - 1) k)⁻¹ᵀ i j *
          exp (-![kmfwTheta τ 0 ζ, kmfwTheta τ 1 ζ, kmfwTheta τ 2 ζ] j) - kmfwPPlus (α - 1) i j := by
    intro ζ hζ
    obtain ⟨h0, h1⟩ := hζ.2
    obtain ⟨ht0, ht1, ht2⟩ := kmfwTheta_eq_neg_hpTheta τ ζ
    have hhpE : (hpE (-τ) ζ)⁻¹ =
        Matrix.diagonal ![exp (kmfwTheta τ 2 ζ), exp (kmfwTheta τ 0 ζ), exp (kmfwTheta τ 1 ζ)] := by
      rw [hpE_inv]; congr 1; funext m
      fin_cases m <;> simp [ht0, ht1, ht2]
    rw [Matrix.sub_apply, hhpE, kmfwE_inv]
    fin_cases k
    · have hn : ¬ 0 < ζ.im := him_neg hζ.1 (neg_pi_lt_arg ζ) (by change arg ζ < -(3 * π / 4) at h1; linarith)
      simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, hn, ite_false, Matrix.diagonal_mul,
        Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> rfl
    · have hn : ¬ 0 < ζ.im := him_neg hζ.1 (neg_pi_lt_arg ζ) (by change arg ζ < -(π / 4) at h1; linarith)
      simp only [Fin.val_one, Nat.one_lt_succ_succ, ite_true, hn, ite_false, Matrix.diagonal_mul,
        Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> rfl
    · have hn : ¬ 0 < ζ.im := him_neg hζ.1 (neg_pi_lt_arg ζ) (by change arg ζ < 0 at h1; linarith)
      simp only [Fin.val_two, Nat.lt_succ_self, ite_true, hn, ite_false, Matrix.diagonal_mul,
        Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> rfl
    · have hp : 0 < ζ.im := him_pos hζ.1 (by change 0 < arg ζ at h0; exact h0)
        (by change arg ζ < π / 4 at h1; linarith)
      simp only [Fin.val_mk, show ¬ (3 : ℕ) < 3 by omega, ite_false, hp, ite_true,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> rfl
    · have hp : 0 < ζ.im := him_pos hζ.1 (by change π / 4 < arg ζ at h0; linarith)
        (by change arg ζ < 3 * π / 4 at h1; linarith)
      simp only [Fin.val_mk, show ¬ (4 : ℕ) < 3 by omega, ite_false, hp, ite_true,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> rfl
    · have hp : 0 < ζ.im := him_pos hζ.1 (by change 3 * π / 4 < arg ζ at h0; linarith)
        (by change arg ζ < π at h1; exact h1)
      simp only [Fin.val_mk, show ¬ (5 : ℕ) < 3 by omega, ite_false, hp, ite_true,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> rfl
  have hcongr : ∀ g : ℂ → ℂ,
      (∀ ζ ∈ sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k),
        ((hpE (-τ) ζ)⁻¹ * (kmfwT (α - 1) k)⁻¹ᵀ * (kmfwE τ ζ)⁻¹ -
          (if (k : ℕ) < 3 then kmfwPMinus (α - 1) else kmfwPPlus (α - 1))) i j = g ζ) →
      g =O[cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))]
        (fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ)) →
      (fun ζ ↦ ((hpE (-τ) ζ)⁻¹ * (kmfwT (α - 1) k)⁻¹ᵀ * (kmfwE τ ζ)⁻¹ -
        (if (k : ℕ) < 3 then kmfwPMinus (α - 1) else kmfwPPlus (α - 1))) i j)
        =O[cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))]
          fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := fun g hfg hg ↦
    hg.congr' (eventually_inf_principal.2 (.of_forall fun ζ hζ ↦ (hfg ζ hζ).symm)) .rfl
  have hexp_cancel_one : ∀ x : ℂ, exp x * exp (-x) - 1 = 0 := fun x ↦ by
    rw [← exp_add, add_neg_cancel, exp_zero, sub_self]
  have hexp_cancel : ∀ (x c : ℂ), exp x * c * exp (-x) - c = 0 := fun x c ↦ by
    calc exp x * c * exp (-x) - c = c * (exp x * exp (-x)) - c := by ring
      _ = 0 := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one, sub_self]
  have hexp_cancel_neg : ∀ (x c : ℂ), -(exp x * c * exp (-x)) + c = 0 := fun x c ↦ by
    linear_combination -hexp_cancel x c
  have hexp_sub_one : ∀ (x y : ℂ), exp x * exp (-y) = exp (x - y) := fun x y ↦ by
    rw [sub_eq_add_neg, exp_add]
  have hexp_sub : ∀ (x y c : ℂ), exp x * c * exp (-y) = c * exp (x - y) := fun x y c ↦ by
    rw [sub_eq_add_neg, exp_add]; ring
  have hexp_sub_neg : ∀ (x y c : ℂ), -(exp x * c * exp (-y)) = -(c * exp (x - y)) := fun x y c ↦ by
    rw [hexp_sub]
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals
    first
    | (refine hcongr (fun _ ↦ 0) (fun ζ hζ ↦ ?_) hzero
       rw [hEeq ζ hζ, kmfwT_inv_transpose]
       simp [kmfwPMinus, kmfwPPlus, hexp_cancel_one, hexp_cancel, hexp_cancel_neg]
       done)
    | (refine hcongr (fun ζ ↦ -(exp (I * π * ((α - 1 : ℝ) : ℂ)) * exp (kmfwTheta τ 0 ζ - kmfwTheta τ 1 ζ)))
        (fun ζ hζ ↦ ?_) ((hphase _ 0 1 (-(π / 2)) heq01 fun z hz ↦ ?_).neg_left)
       · rw [hEeq ζ hζ, kmfwT_inv_transpose]; simp [kmfwPMinus, hexp_sub_neg]; done
       · obtain ⟨h1, h2⟩ := hz.2
         exact cos_le_neg_half_of_neg_Icc
           (by first | (change -π < arg z at h1; linarith) | (change -(3 * π / 4) < arg z at h1; linarith))
           (by first | (change arg z < -(3 * π / 4) at h2; linarith) | (change arg z < -(π / 4) at h2; linarith)))
    | (refine hcongr (fun ζ ↦ (1 : ℂ) * exp (kmfwTheta τ 0 ζ - kmfwTheta τ 2 ζ))
        (fun ζ hζ ↦ ?_) (hphase _ 0 2 (-(5 * π / 6)) heq02 fun z hz ↦ ?_)
       · rw [hEeq ζ hζ, kmfwT_inv_transpose]; simp [kmfwPMinus, kmfwPPlus, hexp_sub_one]; done
       · obtain ⟨h1, h2⟩ := hz.2
         exact cos_le_neg_half_of_neg_Icc
           (by first | (change -(3 * π / 4) < arg z at h1; linarith) | (change -(π / 4) < arg z at h1; linarith) | (change 0 < arg z at h1; linarith))
           (by first | (change arg z < -(π / 4) at h2; linarith) | (change arg z < 0 at h2; linarith) | (change arg z < π / 4 at h2; linarith)))
    | (refine hcongr (fun ζ ↦ (1 : ℂ) * exp (kmfwTheta τ 1 ζ - kmfwTheta τ 2 ζ))
        (fun ζ hζ ↦ ?_) (hphase _ 1 2 (5 * π / 6) heq12 fun z hz ↦ ?_)
       · rw [hEeq ζ hζ, kmfwT_inv_transpose]; simp [kmfwPMinus, kmfwPPlus, hexp_sub_one]; done
       · obtain ⟨h1, h2⟩ := hz.2
         exact cos_le_neg_half_of_mem_Icc
           (by first | (change -(π / 4) < arg z at h1; linarith) | (change 0 < arg z at h1; linarith) | (change π / 4 < arg z at h1; linarith))
           (by first | (change arg z < 0 at h2; linarith) | (change arg z < π / 4 at h2; linarith) | (change arg z < 3 * π / 4 at h2; linarith)))
    | (refine hcongr (fun ζ ↦ -(exp (-(I * π * ((α - 1 : ℝ) : ℂ))) * exp (kmfwTheta τ 1 ζ - kmfwTheta τ 0 ζ)))
        (fun ζ hζ ↦ ?_) ((hphase _ 1 0 (π / 2) heq10 fun z hz ↦ ?_).neg_left)
       · rw [hEeq ζ hζ, kmfwT_inv_transpose]; simp [kmfwPPlus, hexp_sub_neg]; done
       · obtain ⟨h1, h2⟩ := hz.2
         exact cos_le_neg_half_of_mem_Icc
           (by first | (change π / 4 < arg z at h1; linarith) | (change 3 * π / 4 < arg z at h1; linarith))
           (by first | (change arg z < 3 * π / 4 at h2; linarith) | (change arg z < π at h2; linarith)))

/-- Helper: inverting a matrix-valued function `C + O(‖ζ‖^(-1))` with `det C ≠ 0` gives
`C⁻¹ + O(‖ζ‖^(-1))`. -/
theorem isBigO_inv_of_sub {l : Filter ℂ} {F : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    {C : Matrix (Fin 3) (Fin 3) ℂ} (hC : C.det ≠ 0)
    (hF : (fun z ↦ F z - C) =O[l] fun z ↦ ‖z‖ ^ (-1 : ℝ))
    (hl : l ≤ cobounded ℂ) :
    (fun z ↦ (F z)⁻¹ - C⁻¹) =O[l] fun z ↦ ‖z‖ ^ (-1 : ℝ) := by
  have ht0 : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (-1 : ℝ)) l (𝓝 0) :=
    ((tendsto_rpow_neg_atTop one_pos).comp tendsto_norm_cobounded_atTop).mono_left hl
  have hFlim : Tendsto F l (𝓝 C) := by
    have h1 := (hF.trans_tendsto ht0).add_const C
    rw [zero_add] at h1
    exact h1.congr fun z ↦ sub_add_cancel _ _
  have hinv_cont : ContinuousAt (fun X : Matrix (Fin 3) (Fin 3) ℂ ↦ X⁻¹) C := by
    have h1 : ContinuousAt (fun X : Matrix (Fin 3) (Fin 3) ℂ ↦ (X.det)⁻¹ • X.adjugate) C :=
      ((ModelRHP.differentiable_det.continuous.continuousAt).inv₀ hC).smul
        (ModelRHP.differentiable_adjugate.continuous.continuousAt)
    exact h1.congr (.of_forall fun X ↦ by simp [Matrix.inv_def])
  have hFinv_bd : (fun z ↦ (F z)⁻¹) =O[l] fun _ ↦ (1 : ℝ) :=
    (hinv_cont.tendsto.comp hFlim).isBigO_one ℝ
  have hdet_ne : ∀ᶠ z in l, (F z).det ≠ 0 :=
    (ModelRHP.differentiable_det.continuous.continuousAt.tendsto.comp hFlim).eventually_ne hC
  have hsub : ∀ᶠ z in l, (F z)⁻¹ - C⁻¹ = -((F z)⁻¹ * (F z - C) * C⁻¹) := by
    filter_upwards [hdet_ne] with z hz
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hz.isUnit, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hC.isUnit, Matrix.mul_one, neg_sub]
  have h1 : (fun z ↦ -((F z)⁻¹ * (F z - C) * C⁻¹)) =O[l] fun z ↦ ‖z‖ ^ (-1 : ℝ) := by
    have h2 := ((hFinv_bd.mul hF).mul (isBigO_const_const C⁻¹ one_ne_zero l)).neg_left
    simpa [one_mul, mul_one] using h2
  exact h1.congr' (hsub.mono fun _ h ↦ h.symm) .rfl

theorem kmfwLeftMat_eq (α τ : ℝ) (ζ : ℂ) :
    kmfwLeftMat (α - 1) (-τ) ζ = ζ • kmfwJAnti + !![(-τ : ℂ), 2 - (α : ℂ), 0; (α : ℂ) - 1, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kmfwLeftMat, kmfwJAnti] <;> ring

theorem kmfwJAnti_mul_hpD (ζ : ℂ) (hζ : ζ ≠ 0) :
    (kmfwJAnti * hpD ζ)⁻¹ᵀ = hpD ζ * kmfwJAnti := by
  have h1 : (kmfwJAnti * hpD ζ) * (hpD ζ * kmfwJAnti)ᵀ = 1 := by
    have hconj : kmfwJAnti * hpD ζ * kmfwJAnti =
        Matrix.diagonal ![ζ ^ (-1 / 3 : ℂ), 1, ζ ^ (1 / 3 : ℂ)] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [hpD, Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> simp [kmfwJAnti]
    have hpos : ζ ^ (-1 / 3 : ℂ) * ζ ^ (1 / 3 : ℂ) = 1 := by
      rw [cpow_def_of_ne_zero hζ, cpow_def_of_ne_zero hζ, ← exp_add]
      convert exp_zero using 2; ring
    have hpos' : ζ ^ (1 / 3 : ℂ) * ζ ^ (-1 / 3 : ℂ) = 1 := by rw [mul_comm]; exact hpos
    rw [Matrix.transpose_mul, kmfwJAnti_transpose, hpD, Matrix.diagonal_transpose, ← hpD,
      ← Matrix.mul_assoc, hconj, hpD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext m
    fin_cases m
    · simpa [one_div] using hpos
    · simp
    · simpa [one_div] using hpos'
  rw [Matrix.inv_eq_right_inv h1, Matrix.transpose_transpose]

theorem matrix_inv_smul_of_isUnit {c : ℂ} {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hc : c ≠ 0) (hX : IsUnit X.det) : (c • X)⁻¹ = c⁻¹ • X⁻¹ :=
  Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hX])

theorem kmfwPhi_factor_sector (α τ : ℝ) (k : Fin 6) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hk : arg ζ ∈ Ioo (sectorLo kmfwExactAngle k) (kmfwExactAngle k)) :
    let W := hpW (α - 1) (-τ) (kmfwExactHpIdx k) (log ζ) * (hpD ζ * hpL (α - 1) * hpE (-τ) ζ)⁻¹
    let A := (kmfwJAnti + ζ⁻¹ • !![(-τ : ℂ), 2 - (α : ℂ), 0; (α : ℂ) - 1, 0, 0; 0, 0, 0]) *
      W * kmfwJAnti
    let P := if (k : ℕ) < 3 then kmfwPMinus (α - 1) else kmfwPPlus (α - 1)
    let C := if (k : ℕ) < 3 then kmfwLConstNeg α else kmfwLConstPos α
    let Q := (hpE (-τ) ζ)⁻¹ * (kmfwT (α - 1) k)⁻¹ᵀ * (kmfwE τ ζ)⁻¹
    kmfwPhi α τ ζ * (kmfwE τ ζ)⁻¹ =
      A⁻¹ᵀ * (ζ ^ (-(α : ℂ) / 3) • (hpD ζ * ((I / √3) • C))) * (P⁻¹ * Q) := by
  intro W A P C Q
  have hL : kmfwLeftMat (α - 1) (-τ) ζ =
      ζ • (kmfwJAnti + ζ⁻¹ • !![(-τ : ℂ), 2 - (α : ℂ), 0; (α : ℂ) - 1, 0, 0; 0, 0, 0]) := by
    rw [kmfwLeftMat_eq, smul_add, smul_smul, mul_inv_cancel₀ hζ, one_smul]
  have hW : hpW (α - 1) (-τ) (kmfwExactHpIdx k) (log ζ) =
      W * (hpD ζ * hpL (α - 1) * hpE (-τ) ζ) := by
    simp only [W]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_hpRight (α - 1) (-τ) hζ),
      Matrix.mul_one]
  have hM : kmfwM α τ ζ =
      A * ((exp (-(2 * π * I / 3)) * ζ ^ (((α : ℂ) - 3) / 3) * ζ) •
        (kmfwJAnti * hpD ζ * hpL (α - 1) * hpE (-τ) ζ * kmfwT (α - 1) k)) := by
    rw [kmfwM, kmfwExactSector_eq k hk, hL, hW]
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kmfwJAnti kmfwJAnti, kmfwJAnti_sq, Matrix.one_mul]
  have hsc_inv : (exp (-(2 * π * I / 3)) * ζ ^ (((α : ℂ) - 3) / 3) * ζ)⁻¹ =
      exp (2 * π * I / 3) * ζ ^ (-(α : ℂ) / 3) := by
    rw [cpow_def_of_ne_zero hζ, cpow_def_of_ne_zero hζ,
      show exp (-(2 * π * I / 3)) * exp (log ζ * (((α : ℂ) - 3) / 3)) * ζ =
        exp (-(2 * π * I / 3) + log ζ * (((α : ℂ) - 3) / 3) + log ζ) by
        rw [exp_add, exp_add, exp_log hζ],
      ← exp_neg, ← exp_add]
    congr 1; ring
  have hdetP : IsUnit P.det := by
    have he : exp (I * π * ((α : ℂ) - 1)) * exp (-(I * π * ((α : ℂ) - 1))) = 1 := by
      rw [← exp_add]; simp
    have hPdet : P.det = 1 := by
      simp only [P]
      split_ifs <;> (simp [kmfwPMinus, kmfwPPlus, Matrix.det_fin_three]; exact he)
    rw [hPdet]; exact isUnit_one
  have hPhi : kmfwPhi α τ ζ =
      A⁻¹ᵀ * ((exp (2 * π * I / 3) * ζ ^ (-(α : ℂ) / 3)) •
        (hpD ζ * kmfwJAnti * (hpL (α - 1))⁻¹ᵀ * (hpE (-τ) ζ)⁻¹ * (kmfwT (α - 1) k)⁻¹ᵀ)) := by
    rw [kmfwPhi, hM, Matrix.mul_inv_rev, Matrix.transpose_mul]
    congr 1
    have hsc_ne : exp (-(2 * π * I / 3)) * ζ ^ (((α : ℂ) - 3) / 3) * ζ ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (exp_ne_zero _) ?_) hζ
      rw [cpow_def_of_ne_zero hζ]; exact exp_ne_zero _
    have hXdet : IsUnit (kmfwJAnti * hpD ζ * hpL (α - 1) * hpE (-τ) ζ * kmfwT (α - 1) k).det := by
      simp only [Matrix.det_mul, det_kmfwJAnti, det_hpD hζ, det_hpL, det_hpE, det_kmfwT, mul_one]
      exact isUnit_one
    have hinv_sc : ((exp (-(2 * π * I / 3)) * ζ ^ (((α : ℂ) - 3) / 3) * ζ) •
        (kmfwJAnti * hpD ζ * hpL (α - 1) * hpE (-τ) ζ * kmfwT (α - 1) k))⁻¹ᵀ =
        (exp (2 * π * I / 3) * ζ ^ (-(α : ℂ) / 3)) •
          ((kmfwJAnti * hpD ζ)⁻¹ᵀ * (hpL (α - 1))⁻¹ᵀ * ((hpE (-τ) ζ)⁻¹)ᵀ * (kmfwT (α - 1) k)⁻¹ᵀ) := by
      rw [matrix_inv_smul_of_isUnit hsc_ne hXdet, hsc_inv, Matrix.transpose_smul]
      simp only [Matrix.mul_inv_rev, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hinv_sc, kmfwJAnti_mul_hpD ζ hζ, hpE_inv, Matrix.diagonal_transpose, ← hpE_inv]
  rw [hPhi]
  have hPC : exp (2 * π * I / 3) • (kmfwJAnti * (hpL (α - 1))⁻¹ᵀ * P) = (I / √3) • C := by
    simp only [P, C]
    split_ifs
    · exact kmfwL_factor_eq_neg α
    · exact kmfwL_factor_eq_pos α
  calc A⁻¹ᵀ * ((exp (2 * π * I / 3) * ζ ^ (-(α : ℂ) / 3)) •
          (hpD ζ * kmfwJAnti * (hpL (α - 1))⁻¹ᵀ * (hpE (-τ) ζ)⁻¹ * (kmfwT (α - 1) k)⁻¹ᵀ)) *
          (kmfwE τ ζ)⁻¹
      = A⁻¹ᵀ * (ζ ^ (-(α : ℂ) / 3) •
          (hpD ζ * (exp (2 * π * I / 3) • (kmfwJAnti * (hpL (α - 1))⁻¹ᵀ * P)))) * (P⁻¹ * Q) := by
          simp only [Q, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hdetP, Matrix.one_mul,
            mul_comm (exp (2 * π * I / 3))]
    _ = A⁻¹ᵀ * (ζ ^ (-(α : ℂ) / 3) • (hpD ζ * ((I / √3) • C))) * (P⁻¹ * Q) := by
          rw [hPC]

theorem kmfwL_eq_sector (α : ℝ) (k : Fin 6) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hk : arg ζ ∈ Ioo (sectorLo kmfwExactAngle k) (kmfwExactAngle k)) :
    (I / √3) • kmfwL α ζ =
      ζ ^ (-(α : ℂ) / 3) • (hpD ζ * ((I / √3) •
        if (k : ℕ) < 3 then kmfwLConstNeg α else kmfwLConstPos α)) := by
  have hπ := Real.pi_pos
  obtain ⟨ha, hb⟩ := hk
  have him_neg : -π < arg ζ → arg ζ < 0 → ¬ 0 < ζ.im := fun h1 h2 hp ↦ by
    have hsin : Real.sin (arg ζ) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := -arg ζ) (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
    have hdiv : ζ.im / ‖ζ‖ < 0 := by rwa [← Complex.sin_arg]
    have := div_pos hp (norm_pos_iff.2 hζ); linarith
  have him_pos : 0 < arg ζ → arg ζ < π → 0 < ζ.im := fun h1 h2 ↦ by
    have hsin : 0 < Real.sin (arg ζ) := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [Complex.sin_arg] at hsin
    have := mul_pos hsin (norm_pos_iff.2 hζ)
    rwa [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hζ)] at this
  have him : 0 < ζ.im ↔ ¬ (k : ℕ) < 3 := by
    fin_cases k
    · change arg ζ < -(3 * π / 4) at hb
      simp [him_neg (neg_pi_lt_arg ζ) (by linarith)]
    · change arg ζ < -(π / 4) at hb
      simp [him_neg (neg_pi_lt_arg ζ) (by linarith)]
    · change arg ζ < 0 at hb
      simp [him_neg (neg_pi_lt_arg ζ) hb]
    · change 0 < arg ζ at ha; change arg ζ < π / 4 at hb
      simp [him_pos ha (by linarith)]
    · change π / 4 < arg ζ at ha; change arg ζ < 3 * π / 4 at hb
      simp [him_pos (by linarith) (by linarith)]
    · change 3 * π / 4 < arg ζ at ha; change arg ζ < π at hb
      simp [him_pos (by linarith) hb]
  have hcm : (if 0 < ζ.im then kmfwLConstPos α else kmfwLConstNeg α) =
      (if (k : ℕ) < 3 then kmfwLConstNeg α else kmfwLConstPos α) := by
    by_cases h : 0 < ζ.im
    · simp [h, him.1 h]
    · simp [h, not_not.1 (mt him.2 h)]
  rw [kmfwL, hcm, Matrix.mul_smul, smul_smul, smul_smul, mul_comm]

theorem hpD_isBigO {l : Filter ℂ} (hl : l ≤ cobounded ℂ) :
    (hpD =O[l] fun ζ ↦ ‖ζ‖ ^ (1 / 3 : ℝ)) ∧
    ((fun ζ ↦ (hpD ζ)⁻¹) =O[l] fun ζ ↦ ‖ζ‖ ^ (1 / 3 : ℝ)) := by
  have hge : ∀ᶠ ζ : ℂ in l, 1 ≤ ‖ζ‖ :=
    (tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono hl
  have hpos : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → 0 < ‖ζ‖ := fun _ h ↦ lt_of_lt_of_le zero_lt_one h
  have h13 : (fun ζ : ℂ ↦ ζ ^ (1 / 3 : ℂ)) =O[l] fun ζ ↦ ‖ζ‖ ^ (1 / 3 : ℝ) := by
    refine .of_bound 1 ?_
    filter_upwards [hge] with ζ hζ
    rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hζ) _)]
  have hm13 : (fun ζ : ℂ ↦ ζ ^ (-1 / 3 : ℂ)) =O[l] fun ζ ↦ ‖ζ‖ ^ (1 / 3 : ℝ) := by
    refine .of_bound 1 ?_
    filter_upwards [hge] with ζ hζ
    rw [show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hζ) _)]
    exact Real.rpow_le_rpow_of_exponent_le hζ (by norm_num)
  have hone : (fun _ : ℂ ↦ (1 : ℂ)) =O[l] fun ζ ↦ ‖ζ‖ ^ (1 / 3 : ℝ) := by
    refine .of_bound 1 ?_
    filter_upwards [hge] with ζ hζ
    rw [norm_one, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hζ) _)]
    exact Real.one_le_rpow hζ (by norm_num)
  refine ⟨isBigO_matrix fun i j ↦ ?_, isBigO_matrix fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [hpD, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    · exact h13
    · exact isBigO_zero _ _
    · exact isBigO_zero _ _
    · exact isBigO_zero _ _
    · exact hone
    · exact isBigO_zero _ _
    · exact isBigO_zero _ _
    · exact isBigO_zero _ _
    · exact hm13
  · have hinv : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ →
        (hpD ζ)⁻¹ = Matrix.diagonal ![ζ ^ (-1 / 3 : ℂ), 1, ζ ^ (1 / 3 : ℂ)] := fun ζ hζ ↦ by
      have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (hpos ζ hζ)
      rw [hpD_mul_inv hζ0]; congr 1; funext m
      fin_cases m
      · change exp _ = ζ ^ (-1 / 3 : ℂ)
        rw [cpow_def_of_ne_zero hζ0]; congr 1; push_cast; ring
      · simp
      · change exp _ = ζ ^ (1 / 3 : ℂ)
        rw [cpow_def_of_ne_zero hζ0]; congr 1; push_cast; ring
    have heq : (fun ζ ↦ (hpD ζ)⁻¹ i j) =ᶠ[l]
        fun ζ ↦ (Matrix.diagonal ![ζ ^ (-1 / 3 : ℂ), 1, ζ ^ (1 / 3 : ℂ)]) i j :=
      hge.mono fun ζ hζ ↦ by dsimp only; rw [hinv ζ hζ]
    refine IsBigO.congr' ?_ heq.symm .rfl
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    · exact hm13
    · exact isBigO_zero _ _
    · exact isBigO_zero _ _
    · exact isBigO_zero _ _
    · exact hone
    · exact isBigO_zero _ _
    · exact isBigO_zero _ _
    · exact isBigO_zero _ _
    · exact h13

/-- Unit upper-triangular left gauge matrix `G(a, b, c) = !![1, a, b; 0, 1, c; 0, 0, 1]`. -/
def kmfwUpperGauge (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, a, b; 0, 1, c; 0, 0, 1]

theorem det_kmfwUpperGauge (a b c : ℂ) : (kmfwUpperGauge a b c).det = 1 := by
  simp [kmfwUpperGauge, Matrix.det_fin_three]

theorem hpD_inv_mul_upperGauge_mul_hpD (a b c : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (hpD ζ)⁻¹ * kmfwUpperGauge a b c * hpD ζ - 1 =
      !![0, a * ζ ^ (-1 / 3 : ℂ), b * ζ ^ (-2 / 3 : ℂ);
         0, 0, c * ζ ^ (-1 / 3 : ℂ);
         0, 0, 0] := by
  have h1 : ζ ^ (-1 / 3 : ℂ) * ζ ^ (1 / 3 : ℂ) = 1 := by
    rw [cpow_def_of_ne_zero hζ, cpow_def_of_ne_zero hζ, ← exp_add]
    convert exp_zero using 2; ring
  have h2 : ζ ^ (-1 / 3 : ℂ) * ζ ^ (-1 / 3 : ℂ) = ζ ^ (-2 / 3 : ℂ) := by
    rw [cpow_def_of_ne_zero hζ, cpow_def_of_ne_zero hζ, ← exp_add]
    congr 1; ring
  have hinv : (hpD ζ)⁻¹ = Matrix.diagonal ![ζ ^ (-1 / 3 : ℂ), 1, ζ ^ (1 / 3 : ℂ)] := by
    rw [hpD_mul_inv hζ]; congr 1; funext m
    fin_cases m
    · change exp _ = ζ ^ (-1 / 3 : ℂ)
      rw [cpow_def_of_ne_zero hζ]; congr 1; push_cast; ring
    · simp
    · change exp _ = ζ ^ (1 / 3 : ℂ)
      rw [cpow_def_of_ne_zero hζ]; congr 1; push_cast; ring
  ext i j
  rw [hinv, hpD, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [kmfwUpperGauge, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, mul_zero, zero_mul, mul_one, one_mul, sub_zero, sub_self, h1, h2]
  · ring
  · rw [mul_comm (ζ ^ (-1 / 3 : ℂ)) b, mul_assoc, h2]
  · rw [mul_comm (ζ ^ (1 / 3 : ℂ)), h1, sub_self]

theorem hpD_conj_upperGauge_isBigO (a b c : ℂ) {l : Filter ℂ} (hl : l ≤ cobounded ℂ) :
    (fun ζ ↦ (hpD ζ)⁻¹ * kmfwUpperGauge a b c * hpD ζ - 1) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := by
  have hge : ∀ᶠ ζ : ℂ in l, 1 ≤ ‖ζ‖ :=
    (tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono hl
  refine (isBigO_matrix fun i j ↦ ?_).congr'
    (hge.mono fun ζ hζ ↦ (hpD_inv_mul_upperGauge_mul_hpD a b c (norm_pos_iff.1 (by linarith))).symm) .rfl
  have h13 : (fun ζ : ℂ ↦ ζ ^ (-1 / 3 : ℂ)) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := by
    refine .of_bound 1 ?_
    filter_upwards [hge] with ζ hζ
    rw [show (-1 / 3 : ℂ) = ((-(1 / 3 : ℝ) : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hζ) _)]
  have h23 : (fun ζ : ℂ ↦ ζ ^ (-2 / 3 : ℂ)) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := by
    refine .of_bound 1 ?_
    filter_upwards [hge] with ζ hζ
    rw [show (-2 / 3 : ℂ) = ((-(2 / 3 : ℝ) : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hζ) _)]
    exact Real.rpow_le_rpow_of_exponent_le hζ (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · exact isBigO_zero _ _
  · exact h13.const_mul_left a
  · exact h23.const_mul_left b
  · exact isBigO_zero _ _
  · exact isBigO_zero _ _
  · exact h13.const_mul_left c
  · exact isBigO_zero _ _
  · exact isBigO_zero _ _
  · exact isBigO_zero _ _

/-- **Strong left-normalized asymptotics at infinity:**
`Φ_α(ζ; τ) * ((i/√3) L_α(ζ) E_±(ζ; τ))⁻¹ = C_KMFW(α, τ) + O(‖ζ‖^(-1))` uniformly in all 6
exact sectors, for all real `α, τ`. -/
theorem kmfwPhi_isBigO_left (α τ : ℝ) :
    (fun ζ ↦ kmfwPhi α τ ζ * ((I / √3) • kmfwL α ζ * kmfwE τ ζ)⁻¹ - kmfwC0 α τ)
      =O[(kmfwStrongRHP α τ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
  suffices h : ∀ k : Fin 6,
      (fun ζ ↦ kmfwPhi α τ ζ * ((I / √3) • kmfwL α ζ * kmfwE τ ζ)⁻¹ - kmfwC0 α τ)
        =O[cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))]
          fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) by
    choose c hc using fun k ↦ (h k).bound
    refine .of_bound (∑ k, |c k|) ?_
    have h2 := eventually_all.2 fun k ↦ eventually_inf_principal.1 (hc k)
    refine eventually_inf_principal.2 ?_
    filter_upwards [h2] with z hz hzc
    obtain ⟨h3, k, h4⟩ := kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hzc
    refine (hz k ⟨h3, h4⟩).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |c k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
  intro k
  set l := cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))
  set s := kmfwExactHpIdx k
  set P := if (k : ℕ) < 3 then kmfwPMinus (α - 1) else kmfwPPlus (α - 1)
  set C := (I / √3) • if (k : ℕ) < 3 then kmfwLConstNeg α else kmfwLConstPos α
  have hsub_sec : sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k) ⊆
      sector (sectorLo (meijerAngle (π / 4)) (kmfwExactHpIdx k))
        (meijerAngle (π / 4) (kmfwExactHpIdx k)) := by
    intro ζ hζ
    refine ⟨hζ.1, ?_⟩
    obtain ⟨h1, h2⟩ := hζ.2
    have hπ := Real.pi_pos
    fin_cases k
    · change -π < arg ζ at h1; change arg ζ < -(3 * π / 4) at h2
      change -π < arg ζ ∧ arg ζ < -(π / 4); constructor <;> linarith
    · change -(3 * π / 4) < arg ζ at h1; change arg ζ < -(π / 4) at h2
      change -π < arg ζ ∧ arg ζ < -(π / 4); constructor <;> linarith
    · change -(π / 4) < arg ζ at h1; change arg ζ < 0 at h2
      change -(π / 4) < arg ζ ∧ arg ζ < π / 4; constructor <;> linarith
    · change 0 < arg ζ at h1; change arg ζ < π / 4 at h2
      change -(π / 4) < arg ζ ∧ arg ζ < π / 4; constructor <;> linarith
    · change π / 4 < arg ζ at h1; change arg ζ < 3 * π / 4 at h2
      change π / 4 < arg ζ ∧ arg ζ < π; constructor <;> linarith
    · change 3 * π / 4 < arg ζ at h1; change arg ζ < π at h2
      change π / 4 < arg ζ ∧ arg ζ < π; constructor <;> linarith
  have hl_le : l ≤ cobounded ℂ ⊓ 𝓟 (sector (sectorLo (meijerAngle (π / 4)) s)
      (meijerAngle (π / 4) s)) := inf_le_inf_left _ (principal_mono.2 hsub_sec)
  set W : ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
    fun ζ ↦ hpW (α - 1) (-τ) s (log ζ) * (hpD ζ * hpL (α - 1) * hpE (-τ) ζ)⁻¹
  have hW_O : (fun ζ ↦ W ζ - hpC0 (α - 1) (-τ)) =O[l] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) :=
    (exists_hpW_isBigO_pi_div_four (α - 1) (-τ) s).mono hl_le
  set L0 : Matrix (Fin 3) (Fin 3) ℂ := !![(-τ : ℂ), 2 - (α : ℂ), 0; (α : ℂ) - 1, 0, 0; 0, 0, 0]
  set A : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun ζ ↦ (kmfwJAnti + ζ⁻¹ • L0) * W ζ * kmfwJAnti
  set A0 : Matrix (Fin 3) (Fin 3) ℂ := kmfwJAnti * hpC0 (α - 1) (-τ) * kmfwJAnti
  have hA_O : (fun ζ ↦ A ζ - A0) =O[l] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
    have hinv_O : (fun ζ : ℂ ↦ ζ⁻¹ • L0) =O[l] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
      refine .of_bound ‖L0‖ ?_
      filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono inf_le_left]
        with ζ hζ
      rw [norm_smul, norm_inv, Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.2 hζ.le), mul_comm]
    have hW_bd : W =O[l] fun _ ↦ (1 : ℝ) := by
      have ht0 : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (-1 : ℝ)) l (𝓝 0) :=
        ((tendsto_rpow_neg_atTop one_pos).comp tendsto_norm_cobounded_atTop).mono_left inf_le_left
      have h1 := (hW_O.trans_tendsto ht0).add_const (hpC0 (α - 1) (-τ))
      simpa using h1.isBigO_one ℝ
    have hdecomp : ∀ ζ, A ζ - A0 =
        kmfwJAnti * (W ζ - hpC0 (α - 1) (-τ)) * kmfwJAnti + (ζ⁻¹ • L0) * W ζ * kmfwJAnti := fun ζ ↦ by
      simp only [A, A0, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hterm1 : (fun ζ ↦ kmfwJAnti * (W ζ - hpC0 (α - 1) (-τ)) * kmfwJAnti) =O[l]
        fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) :=
      ((((isBigO_const_const kmfwJAnti one_ne_zero l).mul hW_O).mul
        (isBigO_const_const kmfwJAnti one_ne_zero l)).congr_right fun _ ↦ by ring)
    have hterm2 : (fun ζ ↦ (ζ⁻¹ • L0) * W ζ * kmfwJAnti) =O[l] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) :=
      (((hinv_O.mul hW_bd).mul
        (isBigO_const_const kmfwJAnti one_ne_zero l)).congr_right fun _ ↦ by ring)
    exact (hterm1.add hterm2).congr' (.of_forall fun ζ ↦ (hdecomp ζ).symm) .rfl
  have hA0_det : A0.det ≠ 0 := by
    simp only [A0, Matrix.det_mul, det_kmfwJAnti, det_hpC0, mul_one]
    exact one_ne_zero
  have hAinv_O : (fun ζ ↦ (A ζ)⁻¹ᵀ - kmfwC0 α τ) =O[l] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
    rw [← kmfwC0_eq_inv_transpose α τ]
    have h1 := isBigO_inv_of_sub hA0_det hA_O inf_le_left
    exact isBigO_matrix fun i j ↦ by
      simpa only [Matrix.sub_apply, Matrix.transpose_apply] using isBigO_entry h1 j i
  have hAinv_bd : (fun ζ ↦ (A ζ)⁻¹ᵀ) =O[l] fun _ ↦ (1 : ℝ) := by
    have ht0 : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (-1 : ℝ)) l (𝓝 0) :=
      ((tendsto_rpow_neg_atTop one_pos).comp tendsto_norm_cobounded_atTop).mono_left inf_le_left
    have h1 := (hAinv_O.trans_tendsto ht0).add_const (kmfwC0 α τ)
    simpa using h1.isBigO_one ℝ
  set Q : ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
    fun ζ ↦ (hpE (-τ) ζ)⁻¹ * (kmfwT (α - 1) k)⁻¹ᵀ * (kmfwE τ ζ)⁻¹
  have hQ_O : (fun ζ ↦ P⁻¹ * Q ζ - 1) =O[l] fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
    have hPdet : IsUnit P.det := by
      have he : exp (I * π * ((α : ℂ) - 1)) * exp (-(I * π * ((α : ℂ) - 1))) = 1 := by
        rw [← exp_add]; simp
      have : P.det = 1 := by
        simp only [P]; split_ifs <;> (simp [kmfwPMinus, kmfwPPlus, Matrix.det_fin_three]; exact he)
      rw [this]; exact isUnit_one
    have h1 := (isBigO_const_const P⁻¹ one_ne_zero l).mul (kmfwExpConj_isBigO α τ k)
    refine h1.congr' (.of_forall fun ζ ↦ ?_) (by simp)
    dsimp only
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hPdet]
  have hCdet : IsUnit C.det := by
    simp only [C]
    split_ifs
    · rw [det_kmfwLConstNeg]; exact isUnit_one
    · rw [det_kmfwLConstPos]; exact isUnit_one
  obtain ⟨hD_O, hDinv_O⟩ := hpD_isBigO (l := l) inf_le_left
  have hconj_O : (fun ζ ↦ hpD ζ * C * (P⁻¹ * Q ζ - 1) * C⁻¹ * (hpD ζ)⁻¹) =O[l]
      fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
    have h1 := (((hD_O.mul (isBigO_const_const C one_ne_zero l)).mul hQ_O).mul
      (isBigO_const_const C⁻¹ one_ne_zero l)).mul hDinv_O
    refine h1.trans (.of_bound 1 ?_)
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono inf_le_left]
      with ζ hζ
    have hpos : 0 < ‖ζ‖ := lt_of_lt_of_le zero_lt_one hζ
    have hpow : ‖ζ‖ ^ (1 / 3 : ℝ) * 1 * ‖ζ‖ ^ (-2 : ℝ) * 1 * ‖ζ‖ ^ (1 / 3 : ℝ) =
        ‖ζ‖ ^ (-4 / 3 : ℝ) := by
      rw [mul_one, mul_one, mul_comm (‖ζ‖ ^ (1 / 3 : ℝ)), mul_assoc,
        ← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 1; norm_num
    rw [hpow, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact Real.rpow_le_rpow_of_exponent_le hζ (by norm_num)
  have heq : ∀ᶠ ζ in l,
      kmfwPhi α τ ζ * ((I / √3) • kmfwL α ζ * kmfwE τ ζ)⁻¹ - kmfwC0 α τ =
      ((A ζ)⁻¹ᵀ - kmfwC0 α τ) + (A ζ)⁻¹ᵀ * (hpD ζ * C * (P⁻¹ * Q ζ - 1) * C⁻¹ * (hpD ζ)⁻¹) := by
    filter_upwards [eventually_inf_principal.2 (.of_forall fun _ h ↦ h)] with ζ hζ
    have hζ0 : ζ ≠ 0 := hζ.1
    have hsc0 : ζ ^ (-(α : ℂ) / 3) ≠ 0 := by rw [cpow_def_of_ne_zero hζ0]; exact exp_ne_zero _
    have hL_eq : (I / √3) • kmfwL α ζ = ζ ^ (-(α : ℂ) / 3) • (hpD ζ * C) :=
      kmfwL_eq_sector α k hζ0 hζ.2
    have hDdet : IsUnit (hpD ζ).det := by rw [det_hpD hζ0]; exact isUnit_one
    have hDCdet : IsUnit (hpD ζ * C).det := by rw [Matrix.det_mul]; exact hDdet.mul hCdet
    have hLinv : ((I / √3) • kmfwL α ζ)⁻¹ = (ζ ^ (-(α : ℂ) / 3))⁻¹ • (C⁻¹ * (hpD ζ)⁻¹) := by
      rw [hL_eq, matrix_inv_smul_of_isUnit hsc0 hDCdet, Matrix.mul_inv_rev]
    have hfac := kmfwPhi_factor_sector α τ k hζ0 hζ.2
    rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, hfac]
    change (A ζ)⁻¹ᵀ * (ζ ^ (-(α : ℂ) / 3) • (hpD ζ * C)) * (P⁻¹ * Q ζ) *
        ((I / √3) • kmfwL α ζ)⁻¹ - kmfwC0 α τ = _
    rw [hLinv]
    have hprod : (ζ ^ (-(α : ℂ) / 3) • (hpD ζ * C)) * (P⁻¹ * Q ζ) *
        ((ζ ^ (-(α : ℂ) / 3))⁻¹ • (C⁻¹ * (hpD ζ)⁻¹)) =
        1 + hpD ζ * C * (P⁻¹ * Q ζ - 1) * C⁻¹ * (hpD ζ)⁻¹ := by
      have hsc1 : (ζ ^ (-(α : ℂ) / 3))⁻¹ * ζ ^ (-(α : ℂ) / 3) = 1 := inv_mul_cancel₀ hsc0
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc1, one_smul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      have hcancel : hpD ζ * (C * (C⁻¹ * (hpD ζ)⁻¹)) = 1 := by
        rw [← Matrix.mul_assoc C C⁻¹, Matrix.mul_nonsing_inv _ hCdet, Matrix.one_mul,
          Matrix.mul_nonsing_inv _ hDdet]
      rw [hcancel, add_sub_cancel]
    rw [Matrix.mul_assoc (A ζ)⁻¹ᵀ, Matrix.mul_assoc (A ζ)⁻¹ᵀ, hprod, Matrix.mul_add,
      Matrix.mul_one]
    abel
  have hsum := hAinv_O.add ((hAinv_bd.mul hconj_O).congr_right fun _ ↦ one_mul _)
  exact hsum.congr' (heq.mono fun _ h ↦ h.symm) .rfl

/-- **Exact Model RHP 8.1 asymptotics at infinity (`(8.2.5)`–`(8.2.6)`):**
`((i/√3) L_α(ζ))⁻¹ * Φ_α(ζ; τ) * E_±(ζ; τ)⁻¹ = I + O(‖ζ‖^(-1/3))` uniformly in all 6 exact
sectors, for all real `α, τ`. -/
theorem kmfwPhi_isBigO (α τ : ℝ) :
    (fun ζ ↦ ((I / √3) • kmfwL α ζ)⁻¹ * kmfwPhi α τ ζ * (kmfwE τ ζ)⁻¹ - 1)
      =O[(kmfwRHP α τ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := by
  have hleft := kmfwPhi_isBigO_left α τ
  suffices h : ∀ k : Fin 6,
      (fun ζ ↦ ((I / √3) • kmfwL α ζ)⁻¹ * kmfwPhi α τ ζ * (kmfwE τ ζ)⁻¹ - 1)
        =O[cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))]
          fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) by
    choose c hc using fun k ↦ (h k).bound
    refine .of_bound (∑ k, |c k|) ?_
    have h2 := eventually_all.2 fun k ↦ eventually_inf_principal.1 (hc k)
    refine eventually_inf_principal.2 ?_
    filter_upwards [h2] with z hz hzc
    obtain ⟨h3, k, h4⟩ := kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hzc
    refine (hz k ⟨h3, h4⟩).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |c k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
  intro k
  set l := cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))
  set C := (I / √3) • if (k : ℕ) < 3 then kmfwLConstNeg α else kmfwLConstPos α
  have hCdet : IsUnit C.det := by
    simp only [C]
    split_ifs
    · rw [det_kmfwLConstNeg]; exact isUnit_one
    · rw [det_kmfwLConstPos]; exact isUnit_one
  have hl_le : l ≤ (kmfwStrongRHP α τ).atInfinity := by
    refine inf_le_inf_left _ (principal_mono.2 fun ζ hζ ↦ ?_)
    refine (kmfwExactAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).2 ⟨hζ.1, fun m ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hζ.2
    rcases lt_or_ge m k with hmk | hkm
    · have hle : kmfwExactAngle m ≤ sectorLo kmfwExactAngle k := by
        cases k using Fin.cases with
        | zero => exact absurd hmk (Fin.not_lt_zero _)
        | succ k' =>
          rw [sectorLo_succ]
          exact kmfwExactAngle_isSectorAngles.strictMono.monotone
            (show m ≤ k'.castSucc from Nat.le_of_lt_succ hmk)
      linarith
    · have hle : kmfwExactAngle k ≤ kmfwExactAngle m :=
        kmfwExactAngle_isSectorAngles.strictMono.monotone hkm
      linarith
  have hleft_k : (fun ζ ↦ kmfwPhi α τ ζ * ((I / √3) • kmfwL α ζ * kmfwE τ ζ)⁻¹ - kmfwC0 α τ)
      =O[l] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := hleft.mono hl_le
  obtain ⟨hD_O, hDinv_O⟩ := hpD_isBigO (l := l) inf_le_left
  have hC0_eq : kmfwC0 α τ = kmfwUpperGauge ((-τ : ℂ) / 3 - hepD1 (-τ) (α - 1))
      ((-hepD1 (-τ) (α - 1)) * ((-τ : ℂ) / 3 - hepD1 (-τ) (α - 1)) - hepD2 (-τ) (α - 1))
      (-hepD1 (-τ) (α - 1)) := rfl
  have hC0_conj : (fun ζ ↦ C⁻¹ * ((hpD ζ)⁻¹ * kmfwC0 α τ * hpD ζ - 1) * C)
      =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := by
    rw [hC0_eq]
    refine (((isBigO_const_const C⁻¹ one_ne_zero l).mul
      (hpD_conj_upperGauge_isBigO _ _ _ inf_le_left)).mul
      (isBigO_const_const C one_ne_zero l)).congr_right fun _ ↦ by ring
  have hrem_conj : (fun ζ ↦ C⁻¹ * (hpD ζ)⁻¹ *
      (kmfwPhi α τ ζ * ((I / √3) • kmfwL α ζ * kmfwE τ ζ)⁻¹ - kmfwC0 α τ) * hpD ζ * C)
      =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := by
    have h1 := ((((isBigO_const_const C⁻¹ one_ne_zero l).mul hDinv_O).mul hleft_k).mul hD_O).mul
      (isBigO_const_const C one_ne_zero l)
    refine h1.trans (.of_bound 1 ?_)
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono inf_le_left]
      with ζ hζ
    have hpos : 0 < ‖ζ‖ := lt_of_lt_of_le zero_lt_one hζ
    have hpow : 1 * ‖ζ‖ ^ (1 / 3 : ℝ) * ‖ζ‖ ^ (-1 : ℝ) * ‖ζ‖ ^ (1 / 3 : ℝ) * 1 =
        ‖ζ‖ ^ (-(1 / 3 : ℝ)) := by
      rw [one_mul, mul_one, mul_comm (‖ζ‖ ^ (1 / 3 : ℝ)), mul_assoc,
        ← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 1; norm_num
    rw [hpow, one_mul]
  have heq : ∀ᶠ ζ in l,
      ((I / √3) • kmfwL α ζ)⁻¹ * kmfwPhi α τ ζ * (kmfwE τ ζ)⁻¹ - 1 =
      C⁻¹ * ((hpD ζ)⁻¹ * kmfwC0 α τ * hpD ζ - 1) * C +
      C⁻¹ * (hpD ζ)⁻¹ * (kmfwPhi α τ ζ * ((I / √3) • kmfwL α ζ * kmfwE τ ζ)⁻¹ - kmfwC0 α τ) *
        hpD ζ * C := by
    filter_upwards [eventually_inf_principal.2 (.of_forall fun _ h ↦ h)] with ζ hζ
    have hζ0 : ζ ≠ 0 := hζ.1
    have hsc0 : ζ ^ (-(α : ℂ) / 3) ≠ 0 := by rw [cpow_def_of_ne_zero hζ0]; exact exp_ne_zero _
    have hL_eq : (I / √3) • kmfwL α ζ = ζ ^ (-(α : ℂ) / 3) • (hpD ζ * C) :=
      kmfwL_eq_sector α k hζ0 hζ.2
    have hDdet : IsUnit (hpD ζ).det := by rw [det_hpD hζ0]; exact isUnit_one
    have hDCdet : IsUnit (hpD ζ * C).det := by rw [Matrix.det_mul]; exact hDdet.mul hCdet
    have hLinv : ((I / √3) • kmfwL α ζ)⁻¹ = (ζ ^ (-(α : ℂ) / 3))⁻¹ • (C⁻¹ * (hpD ζ)⁻¹) := by
      rw [hL_eq, matrix_inv_smul_of_isUnit hsc0 hDCdet, Matrix.mul_inv_rev]
    have hEdet : IsUnit (kmfwE τ ζ).det := by rw [det_kmfwE]; exact isUnit_one
    have hLdet : IsUnit ((I / √3) • kmfwL α ζ).det := by
      rw [det_kmfwL α hζ0, cpow_def_of_ne_zero hζ0]; exact (exp_ne_zero _).isUnit
    have h1 : kmfwPhi α τ ζ * ((I / √3) • kmfwL α ζ * kmfwE τ ζ)⁻¹ =
        kmfwPhi α τ ζ * (kmfwE τ ζ)⁻¹ * ((I / √3) • kmfwL α ζ)⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_assoc]
    have h2 : ((I / √3) • kmfwL α ζ)⁻¹ * kmfwPhi α τ ζ * (kmfwE τ ζ)⁻¹ =
        C⁻¹ * (hpD ζ)⁻¹ * (kmfwPhi α τ ζ * ((I / √3) • kmfwL α ζ * kmfwE τ ζ)⁻¹) * hpD ζ * C := by
      have hcancel : ((I / √3) • kmfwL α ζ)⁻¹ * (hpD ζ * C) = (ζ ^ (-(α : ℂ) / 3))⁻¹ • 1 := by
        rw [hLinv, Matrix.smul_mul]
        congr 1
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (hpD ζ)⁻¹, Matrix.nonsing_inv_mul _ hDdet,
          Matrix.one_mul, Matrix.nonsing_inv_mul _ hCdet]
      calc ((I / √3) • kmfwL α ζ)⁻¹ * kmfwPhi α τ ζ * (kmfwE τ ζ)⁻¹
          = ((ζ ^ (-(α : ℂ) / 3))⁻¹ • (C⁻¹ * (hpD ζ)⁻¹)) * kmfwPhi α τ ζ * (kmfwE τ ζ)⁻¹ := by
              rw [hLinv]
        _ = C⁻¹ * (hpD ζ)⁻¹ * (kmfwPhi α τ ζ * (kmfwE τ ζ)⁻¹ * ((ζ ^ (-(α : ℂ) / 3))⁻¹ • 1)) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
        _ = C⁻¹ * (hpD ζ)⁻¹ * (kmfwPhi α τ ζ * (kmfwE τ ζ)⁻¹ * (((I / √3) • kmfwL α ζ)⁻¹ *
              (hpD ζ * C))) := by rw [hcancel]
        _ = C⁻¹ * (hpD ζ)⁻¹ * (kmfwPhi α τ ζ * ((I / √3) • kmfwL α ζ * kmfwE τ ζ)⁻¹) *
              hpD ζ * C := by rw [h1]; simp only [Matrix.mul_assoc]
    rw [h2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hCdet]
    abel
  exact (hC0_conj.add hrem_conj).congr' (heq.mono fun _ h ↦ h.symm) .rfl

end RiemannHilbert
