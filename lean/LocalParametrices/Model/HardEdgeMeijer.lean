module

public import LocalParametrices.Model.GeneralMeijerEntrywise
public import LocalParametrices.Model.GeneralMeijerLax
public import LocalParametrices.Model.GeneralMeijerMuttalibBorodin
public import LocalParametrices.Model.GeneralMeijerSchwarz

/-!
# Chapter 8: the Meijer-G hard-edge problem for `θ = 1/2`

The `3 × 3` model problem of the Muttalib-Borodin ensemble with `θ = 1/2` and `α > -1`. All
matrices are written out. The proofs use that this is the case `r = 2` of chapter 16, up to the
sign matrix `diag (1, -1, -1)`.

* `mgRHP`: the model problem. The condition at the origin is an entrywise bound for `α < 1/2`, and
  a condition on the columns of `Ψ R_k` for `α ≥ 1/2`.
* `mgPsi`: the explicit solution in terms of `G^{3,0}_{0,3}` and `G^{1,0}_{0,3}`.
* `mgPsi_isSolution`, `mg_unique`, `mg_det_eq_one`: existence, uniqueness, determinant.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The data -/

/-- The cube root of unity `ω = exp (2 π i / 3)`. -/
noncomputable def mgOmega : ℂ := exp (2 * π * I / 3)

/-- The jump on the ray of angle `2 π / 3`. -/
noncomputable def mgJ1 (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, -exp (-(4 * π * I * α / 3)); 0, 1, 0; 0, 0, 1]

/-- The jump on the negative axis. -/
noncomputable def mgJ2 : Matrix (Fin 3) (Fin 3) ℂ := mgOmega • !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- The jump on the ray of angle `-2 π / 3`. -/
noncomputable def mgJ3 (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 1, 0; exp (4 * π * I * α / 3), 0, 1]

/-- Rays and jumps, in the order of the angles `-2 π / 3`, `2 π / 3`, `π`. -/
noncomputable def mgJumpData (α : ℝ) : JumpData (Fin 3) (Fin 3) where
  ray k := Ray.ofAngle (meijerAngle (2 * π / 3) k)
  jump k _ := (![mgJ3 α, mgJ1 α, mgJ2] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) k

/-- The matrix which mixes the columns. -/
noncomputable def mgR2 (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, -exp (-(2 * π * I * α / 3)), 0; 0, 1, 0; 0, 0, 1]

/-- The mixing matrices in the sectors `Ω₃`, `Ω₁`, `Ω₂`, listed by increasing angle. -/
noncomputable def mgR (α : ℝ) : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![mgJ2⁻¹ * mgR2 α, mgJ1 α * mgR2 α, mgR2 α]

/-- The matrix `P₀ = diag (ζ ^ (-1/3), 1, ζ ^ (1/3))`. -/
noncomputable def mgP0 (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![ζ ^ (-1 / 3 : ℂ), 1, ζ ^ (1 / 3 : ℂ)]

/-- The constant matrix `L₀`. -/
noncomputable def mgL0 : Matrix (Fin 3) (Fin 3) ℂ :=
  (√3 : ℂ)⁻¹ • !![1, 1, 1; I * mgOmega ^ 2, I, I * mgOmega; mgOmega, 1, mgOmega ^ 2]

/-- The exponential factor `D`. -/
noncomputable def mgD (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![exp (-3 * mgOmega ^ 2 * ζ ^ (1 / 3 : ℂ)), exp (-3 * ζ ^ (1 / 3 : ℂ)),
    exp (-3 * mgOmega * ζ ^ (1 / 3 : ℂ))]

/-- The sign matrix `diag (1, -1, -1)`, which relates this problem to chapter 16. -/
def mgSign : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, -1, -1]

/-- The coefficient of `1 / ζ`. See `mgM1_row_zero` for its first row. -/
noncomputable def mgM1 (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  mgSign * meijerM1 (muttalibBorodin 2 α) * mgSign

/-- **The Meijer-G hard-edge model Riemann-Hilbert problem**, for `θ = 1/2`. -/
noncomputable def mgRHP (α : ℝ) : ModelRHP (Fin 3) (Fin 3) where
  toJumpData := mgJumpData α
  localBehavior Ψ :=
    if α < 1 / 2 then ∀ i m, (fun ζ ↦ Ψ ζ i m) =O[𝓝[(mgJumpData α).contourᶜ] 0] fun ζ ↦
      if α < -1 / 2 then ‖ζ‖ ^ (1 / 6 + 2 * α / 3)
      else if α = -1 / 2 then ‖ζ‖ ^ (-1 / 6 : ℝ) * (1 + |Real.log ‖ζ‖|)
      else ‖ζ‖ ^ (-1 / 3 - α / 3)
    else ∀ (k : Fin 3) (i m : Fin 3), (fun ζ ↦ (Ψ ζ * mgR α k) i m)
      =O[𝓝[sector (sectorLo (meijerAngle (2 * π / 3)) k) (meijerAngle (2 * π / 3) k)] 0]
        fun ζ ↦ ‖ζ‖ ^ (![-1 / 3 - α / 3, 1 / 6 - α / 3, 1 / 6 + 2 * α / 3] m)
  leftFactor _ := 1
  rightFactor ζ := mgP0 ζ * mgL0 * mgD ζ
  expansion ζ := 1 + ζ⁻¹ • mgM1 α
  decay := 2

/-! ### Comparison with chapter 16 -/

theorem mgOmega_pow_three : mgOmega ^ 3 = 1 := by
  rw [mgOmega, ← exp_natCast_mul]
  convert exp_two_pi_mul_I using 2
  push_cast; ring

theorem mgSign_mul_self : mgSign * mgSign = 1 := by
  rw [mgSign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; fin_cases i <;> simp

theorem muttalibBorodin_two (α : ℝ) : muttalibBorodin 2 α = ![α, 0, -1 / 2] := by
  funext i
  fin_cases i
  · rfl
  · change -(((0 : ℕ) : ℝ) / (2 : ℕ)) = 0; norm_num
  · change -(((1 : ℕ) : ℝ) / (2 : ℕ)) = -1 / 2; norm_num

theorem meijerJump_two (α : ℝ) : meijerJump (muttalibBorodin 2 α) =
    ![mgJ3 α, mgJ1 α, mgJ2] := by
  have h1 : exp (I * π * (3 - 2 * (2 : ℕ) * α) / ((2 : ℕ) + 1)) =
      -exp (-(4 * π * I * α / 3)) := by
    rw [← exp_add_pi_mul_I]; congr 1; push_cast; ring
  have h2 : exp (-(I * π * (3 - 2 * (2 : ℕ) * α) / ((2 : ℕ) + 1))) =
      -exp (4 * π * I * α / 3) := by
    rw [← exp_sub_pi_mul_I]; congr 1; push_cast; ring
  have h3 : exp (I * π * (2 : ℕ) / ((2 : ℕ) + 1)) = mgOmega := by
    rw [mgOmega]; congr 1; push_cast; ring
  rw [meijerJump, meijerJ1_muttalibBorodin two_pos, meijerJ3_muttalibBorodin two_pos, meijerJ2,
    h1, h2, h3]
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mgJ3, Fin.ext_iff]
  · congr 1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [mgJ1, Fin.ext_iff]
    · congr 1
      rw [mgJ2]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp

theorem mgJumpData_eq (α : ℝ) :
    mgJumpData α = meijerJumpData (2 * π / 3) (muttalibBorodin 2 α) := by
  rw [mgJumpData, meijerJumpData, meijerJump_two]

theorem meijerShift_two (α : ℝ) : meijerShift (muttalibBorodin 2 α) = α / 3 - 1 / 2 := by
  rw [meijerShift_muttalibBorodin two_pos]; push_cast; ring

theorem meijerSigma_two (α : ℝ) : meijerSigma (muttalibBorodin 2 α) = 1 / 6 - α / 3 := by
  rw [meijerSigma, muttalibBorodin_two, Fin.sum_univ_three]
  change -(α + 0 + -1 / 2) / (((2 : ℕ) : ℝ) + 1) = _
  push_cast; ring

theorem tailSet_two_one : tailSet 2 1 = {2} := by decide

theorem tailSet_two_two : tailSet 2 2 = {1, 2} := by decide

theorem meijerR2_two (α : ℝ) : meijerR2 (muttalibBorodin 2 α) = mgR2 α := by
  have h1 : meijerRho (muttalibBorodin 2 α) 0 1 =
      -exp (-(2 * π * I * α / 3)) * meijerRho (muttalibBorodin 2 α) 1 1 := by
    rw [meijerRho_zero, meijerRho_self _ (by norm_num), meijerShift_two, tailSet_two_one,
      Finset.sum_singleton, muttalibBorodin_two]
    change exp (I * π * ((-1 / 2 : ℝ) : ℂ)) * _ =
      _ * ((-1) ^ 1 * exp (-(I * π * ((-1 / 2 : ℝ) : ℂ))) * _)
    rw [pow_one, neg_one_mul, neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← exp_add, ← exp_add,
      ← exp_add]
    congr 1; push_cast; ring
  have h2 := meijerRho_self_ne_zero (muttalibBorodin 2 α) (m := 0) (by norm_num)
  have h3 := meijerRho_self_ne_zero (muttalibBorodin 2 α) (m := 1) (by norm_num)
  have h4 : ∀ {l m : ℕ}, m ≤ 2 → m < l → meijerRho (muttalibBorodin 2 α) l m = 0 :=
    fun h h' ↦ meijerRho_of_lt _ h h'
  have h5 : meijerRho (muttalibBorodin 2 α) 0 1 / meijerRho (muttalibBorodin 2 α) 1 1 =
      -exp (-(2 * π * I * α / 3)) := by rw [h1, mul_div_assoc, div_self h3, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [meijerR2, mgR2, Fin.ext_iff, h5, h2, h3, h4]

theorem meijerR_two (α : ℝ) : meijerR (muttalibBorodin 2 α) = mgR α := by
  have h := meijerJump_two α
  have h1 : meijerJ1 (muttalibBorodin 2 α) = mgJ1 α := congrFun h 1
  have h2 : meijerJ2 2 = mgJ2 := congrFun h 2
  rw [meijerR, mgR, meijerR2_two, h1, h2]

theorem meijerXi_two : meijerXi 2 0 = mgOmega ^ 2 ∧ meijerXi 2 1 = 1 ∧ meijerXi 2 2 = mgOmega := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : meijerXi 2 0 * mgOmega = 1 := by
      rw [meijerXi, mgOmega, ← exp_add]; convert exp_zero using 2; push_cast; ring
    linear_combination mgOmega ^ 2 * h1 - meijerXi 2 0 * mgOmega_pow_three
  · rw [meijerXi]; convert exp_zero using 2; push_cast; ring
  · rw [meijerXi, mgOmega]; congr 1; push_cast; ring

theorem mgRight_eq (ζ : ℂ) : mgP0 ζ * mgL0 * mgD ζ = mgSign * meijerRight 2 ζ := by
  obtain ⟨h0, h1, h2⟩ := meijerXi_two
  have hP : meijerP0 2 ζ = mgP0 ζ := by
    rw [meijerP0, mgP0]
    congr 1
    funext j
    fin_cases j
    · change ζ ^ ((2 * ((0 : ℕ) : ℂ) - (2 : ℕ)) / (2 * ((2 : ℕ) + 1)) : ℂ) = ζ ^ (-1 / 3 : ℂ)
      congr 1; norm_num
    · change ζ ^ ((2 * ((1 : ℕ) : ℂ) - (2 : ℕ)) / (2 * ((2 : ℕ) + 1)) : ℂ) = 1
      rw [← cpow_zero ζ]; congr 1; norm_num
    · change ζ ^ ((2 * ((2 : ℕ) : ℂ) - (2 : ℕ)) / (2 * ((2 : ℕ) + 1)) : ℂ) = ζ ^ (1 / 3 : ℂ)
      congr 1; norm_num
  have hD : (Matrix.diagonal fun k : Fin 3 ↦ exp (meijerPhase 2 k ζ)) = mgD ζ := by
    have h3 : (1 / ((2 : ℕ) + 1) : ℂ) = 1 / 3 := by norm_num
    rw [mgD]
    congr 1
    funext j
    fin_cases j
    · change exp (-((((2 : ℕ) : ℂ) + 1) * meijerXi 2 0 * ζ ^ (1 / ((2 : ℕ) + 1) : ℂ))) = _
      rw [h0, h3]
      change _ = exp (-3 * mgOmega ^ 2 * ζ ^ (1 / 3 : ℂ))
      congr 1; push_cast; ring
    · change exp (-((((2 : ℕ) : ℂ) + 1) * meijerXi 2 1 * ζ ^ (1 / ((2 : ℕ) + 1) : ℂ))) = _
      rw [h1, h3]
      change _ = exp (-3 * ζ ^ (1 / 3 : ℂ))
      congr 1; push_cast; ring
    · change exp (-((((2 : ℕ) : ℂ) + 1) * meijerXi 2 2 * ζ ^ (1 / ((2 : ℕ) + 1) : ℂ))) = _
      rw [h2, h3]
      change _ = exp (-3 * mgOmega * ζ ^ (1 / 3 : ℂ))
      congr 1; push_cast; ring
  have hL : mgL0 = mgSign * meijerL0 2 := by
    have h3 : (√(((2 : ℕ) : ℝ) + 1) : ℂ) = (√3 : ℂ) := by norm_num
    have h4 := mgOmega_pow_three
    have h5 : ∀ j k : Fin 3, (mgSign * meijerL0 2) j k = (![1, -1, -1] : Fin 3 → ℂ) j *
        ((√3 : ℂ)⁻¹ * (-I * meijerXi 2 k) ^ (j : ℕ)) := fun j k ↦ by
      rw [mgSign, Matrix.diagonal_mul, ← h3]; rfl
    ext j k
    rw [h5, mgL0, Matrix.smul_apply, smul_eq_mul]
    fin_cases k <;> fin_cases j <;> simp [h0, h1, h2, mul_pow]
    ring_nf
    · rw [show mgOmega ^ 4 = mgOmega ^ 3 * mgOmega by ring, h4, one_mul]
  have hc : mgSign * mgP0 ζ = mgP0 ζ * mgSign := by
    rw [mgSign, mgP0, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  rw [meijerRight, hP, hD, hL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc]

/-- Left multiplication by a constant matrix `S` with `S * S = 1`. -/
theorem ModelRHP.IsSolution.const_mul {n ι : Type*} [Fintype n] [DecidableEq n]
    {R R' : ModelRHP n ι} {S : Matrix n n ℂ} (hS : S * S = 1)
    (hD : R'.toJumpData = R.toJumpData) (hl : ∀ z, R.leftFactor z = 1)
    (hl' : ∀ z, R'.leftFactor z = 1) (hr : ∀ z, R'.rightFactor z = S * R.rightFactor z)
    (he : ∀ z, R'.expansion z = S * R.expansion z * S) (hd : R'.decay = R.decay)
    {Ψ : ℂ → Matrix n n ℂ} (h : R.IsSolution Ψ) (hloc : R'.localBehavior fun z ↦ S * Ψ z) :
    R'.IsSolution fun z ↦ S * Ψ z := by
  have hS' : S⁻¹ = S := Matrix.inv_eq_left_inv hS
  have hinf : R'.atInfinity = R.atInfinity := by
    rw [ModelRHP.atInfinity, ModelRHP.atInfinity, hD]
  refine ⟨?_, ?_, hloc, ?_⟩
  · rw [hD]; exact (differentiableOn_const S).mul h.differentiableOn
  · rw [hD]
    intro k z hz hz'
    obtain ⟨A, h1, h2⟩ := h.hasJump k z hz hz'
    refine ⟨S * A, h1.const_mul S, ?_⟩
    rw [Matrix.mul_assoc]; exact h2.const_mul S
  · rw [hinf, hd]
    have h1 : (fun z ↦ (R'.leftFactor z)⁻¹ * (S * Ψ z) * (R'.rightFactor z)⁻¹ - R'.expansion z) =
        fun z ↦ S * ((R.leftFactor z)⁻¹ * Ψ z * (R.rightFactor z)⁻¹ - R.expansion z) * S := by
      funext z
      rw [hl, hl', hr, he, Matrix.mul_inv_rev, hS', inv_one, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [h1]
    refine (IsBigO.of_bound (‖S‖ * ‖S‖) (.of_forall fun z ↦ ?_)).trans h.isBigO
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ ‖S‖ * ‖_‖ * ‖S‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = _ := by ring

/-! ### The explicit solution -/

/-- The function `g₀ = G^{1,0}_{0,3} (α; -1/2, 0)`, as a function of `ℓ = log z`. -/
noncomputable def mgG0 (α : ℝ) (ℓ : ℂ) : ℂ := meijerG ![α, 0, -1 / 2] {0} ℓ

/-- The function `g₃ = G^{3,0}_{0,3} (α, -1/2, 0)`, as a function of `ℓ = log z`. -/
noncomputable def mgG3 (α : ℝ) (ℓ : ℂ) : ℂ := meijerG ![α, 0, -1 / 2] Finset.univ ℓ

/-- The functions `u₋`, `u₀`, `u₊`. -/
noncomputable def mgU (α : ℝ) : Fin 3 → ℂ → ℂ :=
  ![fun ℓ ↦ -exp (2 * π * I * α / 3) * mgG3 α (ℓ - 2 * π * I), mgG3 α,
    fun ℓ ↦ -exp (-(2 * π * I * α / 3)) * mgG3 α (ℓ + 2 * π * I)]

/-- The rows of functions in the sectors `Ω₃`, `Ω₁`, `Ω₂`. -/
noncomputable def mgCol (α : ℝ) : Fin 3 → Fin 3 → ℂ → ℂ :=
  ![![fun ℓ ↦ 4 * π ^ 2 * I * exp (2 * π * I * α / 3) * mgG0 α ℓ, mgU α 1, mgU α 2],
    mgU α,
    ![mgU α 0, mgU α 1, fun ℓ ↦ -(4 * π ^ 2 * I * exp (-(2 * π * I * α / 3))) * mgG0 α ℓ]]

/-- The normalized Wronskian matrix. As `ℓ = log ζ`, the derivative in `ℓ` is `ζ d/dζ`. -/
noncomputable def mgWronskian (α : ℝ) (f : Fin 3 → ℂ → ℂ) (ℓ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  .of fun j k ↦ (2 * π : ℂ)⁻¹ * exp ((1 / 6 - α / 3) * ℓ) * (![1, -I, 1] : Fin 3 → ℂ) j *
    iteratedDeriv j (f k) ℓ

/-- The number `M₁(α)`. -/
noncomputable def mgCoeff1 (α : ℂ) : ℂ := (12 * α ^ 2 + 6 * α - 1) / 36

/-- The number `M₂(α)`. -/
noncomputable def mgCoeff2 (α : ℂ) : ℂ :=
  (144 * α ^ 4 + 48 * α ^ 3 - 204 * α ^ 2 - 48 * α + 25) / 2592

/-- The number `b(α)`. -/
noncomputable def mgB (α : ℂ) : ℂ := (12 * α ^ 2 - 6 * α + 17) / 36

/-- The number `c(α)`. -/
noncomputable def mgC (α : ℂ) : ℂ := (12 * α ^ 2 - 18 * α + 23) / 36

/-- The number `z₀(α)`. -/
noncomputable def mgZ (α : ℂ) : ℂ := mgCoeff2 α + (1 / 3 - 2 * (α / 3 - 1 / 2)) * mgCoeff1 α +
  (α / 3 - 1 / 2) ^ 2

/-- The normalization matrix `C₀`. -/
noncomputable def mgC0 (α : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; I * mgB α, 1, 0; mgZ α, -I * mgC α, 1]

/-- **The explicit solution** `Ψ = C₀⁻¹ Ψ₀`. -/
noncomputable def mgPsi (α : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (mgC0 α)⁻¹ * if arg ζ < -(2 * π / 3) then mgWronskian α (mgCol α 0) (log ζ)
    else if arg ζ < 2 * π / 3 then mgWronskian α (mgCol α 1) (log ζ)
    else mgWronskian α (mgCol α 2) (log ζ)

theorem mgCoeffs (α : ℝ) : meijerCoeff (muttalibBorodin 2 α) 0 = 0 ∧
    meijerCoeff (muttalibBorodin 2 α) 1 = -α / 2 ∧
    meijerCoeff (muttalibBorodin 2 α) 2 = 1 / 2 - α := by
  have h1 : (∏ j, (Polynomial.X - Polynomial.C (muttalibBorodin 2 α j : ℂ)) : Polynomial ℂ) =
      Polynomial.X ^ 3 + Polynomial.C (1 / 2 - α : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C (-α / 2 : ℂ) * Polynomial.X := by
    rw [muttalibBorodin_two, Fin.prod_univ_three]
    change (Polynomial.X - Polynomial.C (α : ℂ)) * (Polynomial.X - Polynomial.C ((0 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C ((-1 / 2 : ℝ) : ℂ)) = _
    have e1 : ((-1 / 2 : ℝ) : ℂ) = -(1 / 2) := by push_cast; ring
    have e2 : (-α / 2 : ℂ) = -(α * (1 / 2)) := by ring
    rw [e1, e2, ofReal_zero, map_zero, map_neg, map_neg, map_mul, map_sub]
    ring
  simp only [meijerCoeff, h1]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X]
  norm_num

theorem meijerGamma_two (α : ℝ) : (meijerGamma (muttalibBorodin 2 α) : ℂ) = α - 3 / 2 := by
  have h1 := meijerShift_two α
  rw [meijerShift, div_eq_iff (by positivity)] at h1
  rw [h1]; push_cast; ring

/-- The first coefficients of the expansion. -/
theorem meijerQ_two_one (α : ℝ) (j : ℕ) : meijerQ (muttalibBorodin 2 α) j 1 =
    mgCoeff1 α - (j * (α - 3 / 2) + j * (j - 1) / 2) / 3 := by
  obtain ⟨h0, h1, h2⟩ := mgCoeffs α
  rw [meijerQ, cyclicQ_eq_sub_sum]
  have h3 : ∑ i ∈ Finset.range j, ((meijerGamma (muttalibBorodin 2 α) : ℂ) + i - (0 : ℕ)) /
      ((2 : ℕ) + 1) * cyclicQ 2 (meijerGamma (muttalibBorodin 2 α))
        (meijerCoeff (muttalibBorodin 2 α)) 0 i =
      (j * (α - 3 / 2) + j * (j - 1) / 2) / 3 := by
    rw [← sum_linear, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cyclicQ_zero, meijerGamma_two]; push_cast; ring
  rw [h3]
  congr 1
  rw [cyclicQ]
  simp [Finset.sum_range_succ, cyclicQ_zero, meijerGamma_two, h1, h2, mgCoeff1]
  ring

theorem meijerQ_two_two (α : ℝ) : meijerQ (muttalibBorodin 2 α) 0 2 = mgCoeff2 α := by
  obtain ⟨h0, h1, h2⟩ := mgCoeffs α
  have h3 := meijerQ_two_one α
  simp only [meijerQ, meijerGamma_two] at h3
  rw [meijerQ, cyclicQ]
  simp [Finset.sum_range_succ, cyclicQ_zero, meijerGamma_two, h0, h1, h2, h3, mgCoeff1, mgCoeff2]
  ring

theorem meijerQ_two_two_two (α : ℝ) : meijerQ (muttalibBorodin 2 α) 2 2 = mgZ α := by
  have h1 := meijerQ_succ_succ (muttalibBorodin 2 α) 0 1
  have h2 := meijerQ_succ_succ (muttalibBorodin 2 α) 1 1
  rw [h2, h1, meijerQ_two_two, meijerQ_two_one, meijerQ_two_one, meijerShift_two, mgZ]
  push_cast
  ring

theorem mgC0_eq (α : ℝ) : mgC0 α = mgSign * meijerC (muttalibBorodin 2 α) 0 * mgSign := by
  have h1 := meijerQ_two_one α 1
  have h2 := meijerQ_two_one α 2
  have h3 := meijerQ_two_two_two α
  have h0 : ∀ j, meijerQ (muttalibBorodin 2 α) j 0 = 1 := fun j ↦ cyclicQ_zero j
  ext i j
  rw [mgSign, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [mgC0, meijerC, h0, h1, h2, h3, mgB, mgC, mgCoeff1]
  all_goals ring

theorem inv_mgC0_eq (α : ℝ) :
    (mgC0 α)⁻¹ = mgSign * (meijerC (muttalibBorodin 2 α) 0)⁻¹ * mgSign := by
  have h1 : mgSign⁻¹ = mgSign := Matrix.inv_eq_left_inv mgSign_mul_self
  rw [mgC0_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, h1, Matrix.mul_assoc]

theorem meijerSheet_two (α : ℝ) : meijerSheet (muttalibBorodin 2 α) 0 = mgU α 0 ∧
    meijerSheet (muttalibBorodin 2 α) 1 = mgU α 1 ∧
    meijerSheet (muttalibBorodin 2 α) 2 = mgU α 2 := by
  refine ⟨funext fun ℓ ↦ ?_, funext fun ℓ ↦ ?_, funext fun ℓ ↦ ?_⟩ <;>
    rw [meijerSheet, meijerShift_two, muttalibBorodin_two]
  · change _ = -exp (2 * π * I * α / 3) * mgG3 α (ℓ - 2 * π * I)
    rw [← exp_sub_pi_mul_I, mgG3]
    congr 2 <;> push_cast <;> ring
  · change _ = mgG3 α ℓ
    rw [mgG3]
    have e1 : -(I * π * (2 * (1 : ℕ) - (2 : ℕ)) * ((α / 3 - 1 / 2 : ℝ) : ℂ)) = 0 := by
      push_cast; ring
    have e2 : ℓ + I * π * (2 * (1 : ℕ) - (2 : ℕ)) = ℓ := by push_cast; ring
    rw [e1, e2, exp_zero, one_mul]
  · change _ = -exp (-(2 * π * I * α / 3)) * mgG3 α (ℓ + 2 * π * I)
    rw [← exp_add_pi_mul_I, mgG3]
    congr 2 <;> push_cast <;> ring

theorem meijerCol_two (α : ℝ) (s k : Fin 3) :
    meijerCol (muttalibBorodin 2 α) s k = mgCol α s k := by
  obtain ⟨h0, h1, h2⟩ := meijerSheet_two α
  have hG : ∀ ℓ, meijerG0 (muttalibBorodin 2 α) ℓ = -(4 * π ^ 2) * mgG0 α ℓ := by
    intro ℓ
    rw [meijerG0, muttalibBorodin_two, mgG0]
    congr 1
    linear_combination 4 * (π : ℂ) ^ 2 * I_sq
  have hp : exp (I * π * (1 / 2)) = I := by 
    rw [show I * π * (1 / 2) = π / 2 * I by ring, exp_pi_div_two_mul_I]
  have hr0 : (meijerRho (muttalibBorodin 2 α) 0 2)⁻¹ = -I * exp (2 * π * I * α / 3) := by
    rw [meijerRho_zero, meijerShift_two, tailSet_two_two, Finset.sum_pair (by decide),
      muttalibBorodin_two, ← exp_add, ← exp_neg]
    change exp (-(I * π * (((0 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ)) + _)) = _
    have e : -(I * π * (((0 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ)) +
        -(I * π * (2 : ℕ) * ((α / 3 - 1 / 2 : ℝ) : ℂ))) =
        I * π * (1 / 2) + 2 * π * I * α / 3 - π * I := by push_cast; ring
    rw [e, exp_sub_pi_mul_I, exp_add, hp]; ring
  have hr2 : (meijerRho (muttalibBorodin 2 α) 2 2)⁻¹ = I * exp (-(2 * π * I * α / 3)) := by
    rw [meijerRho_self _ le_rfl, meijerShift_two, tailSet_two_two, Finset.sum_pair (by decide),
      muttalibBorodin_two, neg_one_sq, one_mul, ← exp_add, ← exp_neg]
    change exp (-(-(I * π * (((0 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ))) + _)) = _
    have e : -(-(I * π * (((0 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ))) +
        (I * π * (2 * (2 : ℕ) - (2 : ℕ)) * ((α / 3 - 1 / 2 : ℝ) : ℂ))) =
        I * π * (1 / 2) + -(2 * π * I * α / 3) := by push_cast; ring
    rw [e, exp_add, hp]
  fin_cases s <;> fin_cases k
  · change (fun ℓ ↦ meijerG0 (muttalibBorodin 2 α) ℓ * (meijerRho (muttalibBorodin 2 α) 0 2)⁻¹) =
      fun ℓ ↦ 4 * π ^ 2 * I * exp (2 * π * I * α / 3) * mgG0 α ℓ
    funext ℓ; rw [hG, hr0]; ring
  · exact h1
  · exact h2
  · exact h0
  · exact h1
  · exact h2
  · exact h0
  · exact h1
  · change (fun ℓ ↦ meijerG0 (muttalibBorodin 2 α) ℓ * (meijerRho (muttalibBorodin 2 α) 2 2)⁻¹) =
      fun ℓ ↦ -(4 * π ^ 2 * I * exp (-(2 * π * I * α / 3))) * mgG0 α ℓ
    funext ℓ; rw [hG, hr2]; ring

theorem mgWronskian_eq (α : ℝ) (s : Fin 3) (ℓ : ℂ) :
    mgWronskian α (mgCol α s) ℓ = mgSign * meijerW (muttalibBorodin 2 α) s ℓ := by
  ext j k
  rw [mgSign, Matrix.diagonal_mul, meijerW, meijerFrame, mgWronskian, Matrix.of_apply,
    Matrix.of_apply, meijerCol_two, meijerSigma_two]
  have h1 : (√(2 * π) : ℂ) ^ 2 = 2 * π := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have h2 : ((1 / 6 - α / 3 : ℝ) : ℂ) = 1 / 6 - α / 3 := by push_cast; ring
  have h3 : (![1, -I, 1] : Fin 3 → ℂ) j = (![1, -1, -1] : Fin 3 → ℂ) j * I ^ (j : ℕ) := by
    fin_cases j <;> simp
  rw [h1, h2, h3]; ring

/-- The solution of this chapter is the one of chapter 16, up to signs. -/
theorem mgPsi_eq (α : ℝ) (ζ : ℂ) :
    mgPsi α ζ = mgSign * meijerPsi (2 * π / 3) (muttalibBorodin 2 α) ζ := by
  have h1 : ∀ s, (mgC0 α)⁻¹ * mgWronskian α (mgCol α s) (log ζ) =
      mgSign * ((meijerC (muttalibBorodin 2 α) 0)⁻¹ *
        meijerW (muttalibBorodin 2 α) s (log ζ)) := by
    intro s
    rw [mgWronskian_eq, inv_mgC0_eq]
    calc _ = mgSign * (meijerC (muttalibBorodin 2 α) 0)⁻¹ * (mgSign * mgSign) *
          meijerW (muttalibBorodin 2 α) s (log ζ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mgSign_mul_self, Matrix.mul_one, Matrix.mul_assoc]
  rw [mgPsi, meijerPsi]
  split_ifs
  · exact h1 0
  · exact h1 1
  · exact h1 2

end RiemannHilbert
