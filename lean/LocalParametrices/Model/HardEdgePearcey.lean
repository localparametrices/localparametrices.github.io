module

public import LocalParametrices.Model.GeneralMeijerOrigin
public import LocalParametrices.SpecialFunctions.HardEdgePearceyAsymptotics

/-!
# Chapter 22: the hard-edge Pearcey problem

* `hpRHP`: the `3 × 3` model problem. The condition at the origin bounds the columns of `Ψ K`, where
  the constant matrix `K` continues `Ψ` from the sector to `Ω₁`. The bounds make the solution unique
  for every `α`.
* `hpPsi`: the explicit solution in terms of the integrals `p₀`, `p_u`, `p_l`, `p₋`.
* `hpPsi_hasJump`: the jump conditions.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The data -/

/-- The number `η = exp (-(2 π i / 3) (2 - α))`. -/
noncomputable def hpEta (α : ℝ) : ℂ := exp (-(2 * π * I / 3 * (2 - α)))

/-- The jump on the ray of angle `π / 3`. -/
def hpJ1 : Matrix (Fin 3) (Fin 3) ℂ := !![1, -1, 0; 0, 1, 0; 0, 0, 1]

/-- The jump on the negative axis. -/
noncomputable def hpJ2 (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  hpEta α • !![0, 1, 0; -exp (-(2 * π * I * α)), 1, exp (-(2 * π * I * α)); 1, 0, 0]

/-- The jump on the ray of angle `-π / 3`. -/
def hpJ3 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 1; 0, 1, 0; 0, 0, 1]

/-- Rays and jumps, in the order of the angles `-π / 3`, `π / 3`, `π`. -/
noncomputable def hpJumpData (α : ℝ) : JumpData (Fin 3) (Fin 3) where
  ray k := Ray.ofAngle (meijerAngle (π / 3) k)
  jump k _ := (![hpJ3, hpJ1, hpJ2 α] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) k

/-- The matrices `J₃`, `1`, `J₁⁻¹` for the sectors `Ω₃`, `Ω₁`, `Ω₂`, listed by increasing angle. -/
def hpK : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := ![hpJ3, 1, !![1, 1, 0; 0, 1, 0; 0, 0, 1]]

/-- The phases `θ_k = -3/2 ω^(2k) ζ^(2/3) + σ ω^k ζ^(1/3)`. -/
noncomputable def hpTheta (σ : ℝ) (k : Fin 3) (ζ : ℂ) : ℂ :=
  -(3 / 2) * hepOmega ^ (2 * (k : ℕ)) * ζ ^ (2 / 3 : ℂ) + σ * hepOmega ^ (k : ℕ) * ζ ^ (1 / 3 : ℂ)

/-- The angles `φ = (0, 2 π / 3, -2 π / 3)`. -/
noncomputable def hpAngle : Fin 3 → ℝ := ![0, 2 * π / 3, -(2 * π / 3)]

/-- The matrix `D = diag (ζ^(1/3), 1, ζ^(-1/3))`. -/
noncomputable def hpD (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![ζ ^ (1 / 3 : ℂ), 1, ζ ^ (-1 / 3 : ℂ)]

/-- The constant matrix `L`. -/
noncomputable def hpL (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  .of fun m k ↦ exp (I * π / 6) / √3 * (-1) ^ (m : ℕ) * exp (I * hpAngle k * (α - 1 - (m : ℕ)))

/-- The exponential factor. -/
noncomputable def hpE (σ : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun k ↦ exp (hpTheta σ k ζ)

/-- **The hard-edge Pearcey model Riemann-Hilbert problem.** At the origin, the columns of `Ψ K`
satisfy the bounds of the solutions `p₀`, `p_u`, `p_l`. The combination of the columns in the last
condition belongs to the solution of exponent `α`. It is only needed for `2 < α`. -/
noncomputable def hpRHP (α σ : ℝ) : ModelRHP (Fin 3) (Fin 3) where
  toJumpData := hpJumpData α
  localBehavior Ψ := ∀ k i : Fin 3,
    let l := 𝓝[sector (sectorLo (meijerAngle (π / 3)) k) (meijerAngle (π / 3) k)] (0 : ℂ)
    ((fun ζ ↦ (Ψ ζ * hpK k) i 0) =O[l]
      fun ζ ↦ ‖ζ‖ ^ ((2 - α) / 3 + min 0 (α - 2)) * (1 + |Real.log ‖ζ‖|)) ∧
    ((fun ζ ↦ (Ψ ζ * hpK k) i 1) =O[l] fun ζ ↦ ‖ζ‖ ^ ((2 - α) / 3)) ∧
    ((fun ζ ↦ (Ψ ζ * hpK k) i 2) =O[l] fun ζ ↦ ‖ζ‖ ^ ((2 - α) / 3)) ∧
    (2 < α → (fun ζ ↦ (1 - exp (2 * π * I * α)) * (Ψ ζ * hpK k) i 0 - (Ψ ζ * hpK k) i 1 +
      exp (2 * π * I * α) * (Ψ ζ * hpK k) i 2) =O[l] fun ζ ↦ ‖ζ‖ ^ (2 * (α - 2) / 3))
  leftFactor _ := 1
  rightFactor ζ := hpD ζ * hpL α * hpE σ ζ
  expansion _ := 1
  decay := 1

theorem hp_angle_pos : 0 < π / 3 := by have := Real.pi_pos; linarith

theorem hp_angle_lt : π / 3 < π := by have := Real.pi_pos; linarith

theorem hp_isSectorAngles : IsSectorAngles (meijerAngle (π / 3)) :=
  meijerAngle_isSectorAngles hp_angle_pos hp_angle_lt

theorem hp_basePoints (α σ : ℝ) : (hpRHP α σ).basePoints = {0} := by
  ext s
  constructor
  · rintro ⟨k, rfl⟩; rfl
  · rintro rfl; exact ⟨0, rfl⟩

theorem hpEta_pow_three (α : ℝ) : hpEta α ^ 3 = exp (2 * π * I * α) := by
  rw [hpEta, ← exp_natCast_mul, show ((3 : ℕ) : ℂ) * -(2 * π * I / 3 * (2 - α)) =
    2 * π * I * α - 2 * π * I - 2 * π * I by push_cast; ring, exp_sub, exp_sub, exp_two_pi_mul_I,
    div_one, div_one]

theorem det_hpJump (α : ℝ) (k : Fin 3) :
    ((![hpJ3, hpJ1, hpJ2 α] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) k).det = 1 := by
  fin_cases k
  · change hpJ3.det = 1
    simp [hpJ3, Matrix.det_fin_three]
  · change hpJ1.det = 1
    simp [hpJ1, Matrix.det_fin_three]
  · change (hpJ2 α).det = 1
    have h1 : exp (2 * π * I * α) * exp (-(2 * π * I * α)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    rw [hpJ2, Matrix.det_smul, Fintype.card_fin, hpEta_pow_three, Matrix.det_fin_three]
    simp [h1]

theorem det_hpK (k : Fin 3) : (hpK k).det = 1 := by
  fin_cases k
  · exact det_hpJump 0 0
  · exact Matrix.det_one
  · change Matrix.det !![1, 1, 0; 0, 1, 0; 0, 0, 1] = (1 : ℂ)
    simp [Matrix.det_fin_three]

/-! ### The explicit solution -/

/-- The columns of the Wronskian matrix in the sectors `Ω₃`, `Ω₁`, `Ω₂`. For `β = α` these are the
functions `p₀, p_u, -exp (-2 π i α) p₋`, then `p₀, p_u, p_l` and `p₀, -p₋, p_l`, as functions of
`ℓ = log ζ`. The derivative of order `j` belongs to `β = α - j`, up to the sign. -/
noncomputable def hpCol (σ : ℝ) : Fin 3 → Fin 3 → ℝ → ℂ → ℂ :=
  let p₀ := fun β ℓ ↦ hepP β σ ℓ
  let pᵤ := fun β ℓ ↦ hepV β σ (π * I) (exp ℓ)
  let pₗ := fun β ℓ ↦ hepV β σ (-(π * I)) (exp ℓ)
  let n₁ := fun β ℓ ↦ hepN β σ (π * I) ℓ
  let n₂ := fun β ℓ ↦ hepN β σ (-(π * I)) ℓ
  ![![p₀, pᵤ, n₂], ![p₀, pᵤ, pₗ], ![p₀, n₁, pₗ]]

/-- The scalar factor of the solution. -/
noncomputable def hpFactor (α σ : ℝ) (ℓ : ℂ) : ℂ :=
  exp ((2 - α) / 3 * ℓ) / (exp (-(I * π / 6)) * √(2 * π) * Real.exp (σ ^ 2 / 6))

/-- The Wronskian matrix `Φ` with the scalar factor, in the three sectors, as a function of
`ℓ = log ζ`. -/
noncomputable def hpW (α σ : ℝ) (s : Fin 3) (ℓ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  .of fun j k ↦ hpFactor α σ ℓ * ((-1) ^ (j : ℕ) * hpCol σ s k (α - (j : ℕ)) ℓ)

/-- The normalization matrix `C₀`. -/
noncomputable def hpC0 (α σ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, -hepD1 σ α, hepD2 σ α; 0, 1, σ / 3 - hepD1 σ α; 0, 0, 1]

/-- **The explicit solution.** -/
noncomputable def hpPsi (α σ : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (hpC0 α σ)⁻¹ * if arg ζ < -(π / 3) then hpW α σ 0 (log ζ)
    else if arg ζ < π / 3 then hpW α σ 1 (log ζ) else hpW α σ 2 (log ζ)

theorem exp_neg_pi_mul_I : exp (-(π * I)) = -1 := by rw [exp_neg, exp_pi_mul_I]; norm_num

theorem hp_shift_facts : ((π * I : ℂ).re = 0 ∧ exp (2 * (π * I : ℂ)) = 1) ∧
    (-(π * I) : ℂ).re = 0 ∧ exp (2 * (-(π * I) : ℂ)) = 1 := by
  refine ⟨⟨by simp, ?_⟩, by simp, ?_⟩
  · rw [two_mul, exp_add, exp_pi_mul_I]; norm_num
  · rw [two_mul, exp_add, exp_neg_pi_mul_I]; norm_num

theorem hasDerivAt_hepN (β σ : ℝ) {a : ℂ} (ha : exp a = -1) (ℓ : ℂ) :
    HasDerivAt (hepN β σ a) (-exp ℓ * hepN (β - 1) σ a ℓ) ℓ := by
  have h1 := (((hasDerivAt_hepP β (-σ) (ℓ - a)).comp ℓ ((hasDerivAt_id ℓ).sub_const a)).const_mul
    (exp (a * β))).neg
  refine h1.congr_deriv ?_
  have h2 : exp (a * ((β - 1 : ℝ) : ℂ)) = -exp (a * β) := by
    rw [show a * ((β - 1 : ℝ) : ℂ) = a * β - a by push_cast; ring, exp_sub, ha, div_neg, div_one]
  have h3 : exp (ℓ - a) = -exp ℓ := by rw [exp_sub, ha, div_neg, div_one]
  rw [hepN, h2, h3]; ring

/-- The rows of the Wronskian matrix are derivatives: `d/dζ f_β = -f_{β - 1}`. -/
theorem hasDerivAt_hpCol (σ : ℝ) (s k : Fin 3) (β : ℝ) (ℓ : ℂ) :
    HasDerivAt (hpCol σ s k β) (-exp ℓ * hpCol σ s k (β - 1) ℓ) ℓ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp_shift_facts
  have p0 := hasDerivAt_hepP β σ ℓ
  have pu := (hasDerivAt_hepV β σ h1 h2 (exp ℓ)).comp ℓ (hasDerivAt_exp ℓ)
  have pl := (hasDerivAt_hepV β σ h3 h4 (exp ℓ)).comp ℓ (hasDerivAt_exp ℓ)
  have n1 := hasDerivAt_hepN β σ exp_pi_mul_I ℓ
  have n2 := hasDerivAt_hepN β σ exp_neg_pi_mul_I ℓ
  have e : ∀ x : ℂ, -x * exp ℓ = -exp ℓ * x := fun x ↦ by ring
  rw [e] at pu pl
  fin_cases s <;> fin_cases k
  · exact p0
  · exact pu
  · exact n2
  · exact p0
  · exact pu
  · exact pl
  · exact p0
  · exact n1
  · exact pl

theorem hepN_recurrence (β σ : ℝ) {a : ℂ} (ha : exp a = -1) (ℓ : ℂ) :
    β * hepN β σ a ℓ - hepN (β + 2) σ a ℓ + σ * hepN (β + 1) σ a ℓ +
      exp ℓ * hepN (β - 1) σ a ℓ = 0 := by
  have h1 := hepP_recurrence β (-σ) (ℓ - a)
  have h2 : exp (a * ((β - 1 : ℝ) : ℂ)) = -exp (a * β) := by
    rw [show a * ((β - 1 : ℝ) : ℂ) = a * β - a by push_cast; ring, exp_sub, ha, div_neg, div_one]
  have h3 : exp (a * ((β + 1 : ℝ) : ℂ)) = -exp (a * β) := by
    rw [show a * ((β + 1 : ℝ) : ℂ) = a * β + a by push_cast; ring, exp_add, ha]; ring
  have h4 : exp (a * ((β + 2 : ℝ) : ℂ)) = exp (a * β) := by
    rw [show a * ((β + 2 : ℝ) : ℂ) = a * β + a + a by push_cast; ring, exp_add, exp_add, ha]; ring
  have h5 : exp (ℓ - a) = -exp ℓ := by rw [exp_sub, ha, div_neg, div_one]
  rw [h5] at h1
  push_cast at h1
  simp only [hepN, h2, h3, h4]
  linear_combination -exp (a * β) * h1

/-- Every column solves the hard-edge Pearcey equation. -/
theorem hpCol_recurrence (σ : ℝ) (s k : Fin 3) (β : ℝ) (ℓ : ℂ) :
    β * hpCol σ s k β ℓ - hpCol σ s k (β + 2) ℓ + σ * hpCol σ s k (β + 1) ℓ +
      exp ℓ * hpCol σ s k (β - 1) ℓ = 0 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp_shift_facts
  have p0 := hepP_recurrence β σ ℓ
  have pu := hepV_recurrence β σ h1 h2 (exp ℓ)
  have pl := hepV_recurrence β σ h3 h4 (exp ℓ)
  have n1 := hepN_recurrence β σ exp_pi_mul_I ℓ
  have n2 := hepN_recurrence β σ exp_neg_pi_mul_I ℓ
  fin_cases s <;> fin_cases k
  · exact p0
  · exact pu
  · exact n2
  · exact p0
  · exact pu
  · exact pl
  · exact p0
  · exact n1
  · exact pl

/-! ### The jumps -/

/-- `-p₋ = p_u - p₀`. -/
theorem hepN_pi (β σ ℓ) : hepN β σ (π * I) ℓ = hepV β σ (π * I) (exp ℓ) - hepP β σ ℓ := by
  rw [← hepP_sub_shift β σ exp_pi_mul_I, hepN]; ring

/-- `-exp (-2 π i α) p₋ = p_l - p₀` in the lower half plane. -/
theorem hepN_neg_pi (β σ ℓ) :
    hepN β σ (-(π * I)) ℓ = hepV β σ (-(π * I)) (exp ℓ) - hepP β σ ℓ := by
  rw [← hepP_sub_shift β σ exp_neg_pi_mul_I, hepN]; ring

theorem hepN_add_two_pi (β σ : ℝ) (ℓ : ℂ) : hepN β σ (-(π * I)) ℓ =
    exp (-(2 * π * I * β)) * hepN β σ (π * I) (ℓ + 2 * π * I) := by
  have h1 : exp (-(2 * π * I * β)) * exp (π * I * β) = exp (-(π * I) * β) := by
    rw [← exp_add]; congr 1; ring
  rw [hepN, hepN, show ℓ + 2 * π * I - π * I = ℓ - -(π * I) by ring, ← h1]; ring

theorem hpW_J1 (α σ : ℝ) (ℓ : ℂ) : hpW α σ 2 ℓ = hpW α σ 1 ℓ * hpJ1 := by
  ext j k
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [hpW, Matrix.of_apply]
  fin_cases k
  · change _ * (_ * hepP _ σ ℓ) = _ * (_ * hepP _ σ ℓ) * 1 + _ * 0 + _ * 0
    ring
  · change _ * (_ * hepN _ σ (π * I) ℓ) = _ * (_ * hepP _ σ ℓ) * -1 +
      _ * (_ * hepV _ σ (π * I) (exp ℓ)) * 1 + _ * 0
    rw [hepN_pi]; ring
  · change _ * (_ * hepV _ σ (-(π * I)) (exp ℓ)) = _ * 0 + _ * 0 +
      _ * (_ * hepV _ σ (-(π * I)) (exp ℓ)) * 1
    ring

theorem hpW_J3 (α σ : ℝ) (ℓ : ℂ) : hpW α σ 1 ℓ = hpW α σ 0 ℓ * hpJ3 := by
  ext j k
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [hpW, Matrix.of_apply]
  fin_cases k
  · change _ * (_ * hepP _ σ ℓ) = _ * (_ * hepP _ σ ℓ) * 1 + _ * 0 + _ * 0
    ring
  · change _ * (_ * hepV _ σ (π * I) (exp ℓ)) = _ * 0 + _ * (_ * hepV _ σ (π * I) (exp ℓ)) * 1 +
      _ * 0
    ring
  · change _ * (_ * hepV _ σ (-(π * I)) (exp ℓ)) = _ * (_ * hepP _ σ ℓ) * 1 + _ * 0 +
      _ * (_ * hepN _ σ (-(π * I)) ℓ) * 1
    rw [hepN_neg_pi]; ring

theorem hpFactor_add_two_pi (α σ : ℝ) (ℓ : ℂ) :
    hpFactor α σ (ℓ + 2 * π * I) * hpEta α = hpFactor α σ ℓ := by
  have h1 : exp ((2 - α) / 3 * (ℓ + 2 * π * I)) * hpEta α = exp ((2 - α) / 3 * ℓ) := by
    rw [hpEta, ← exp_add]; congr 1; ring
  rw [hpFactor, hpFactor, ← h1]; ring

theorem exp_two_pi_sub_nat (α : ℝ) (j : ℕ) :
    exp (-(2 * π * I * ((α - j : ℝ) : ℂ))) = exp (-(2 * π * I * α)) := by
  rw [show -(2 * π * I * ((α - j : ℝ) : ℂ)) = -(2 * π * I * α) + j * (2 * π * I) by push_cast; ring,
    exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

theorem hpW_J2 (α σ : ℝ) (ℓ : ℂ) : hpW α σ 0 ℓ = hpW α σ 2 (ℓ + 2 * π * I) * hpJ2 α := by
  have h0 : exp (ℓ + 2 * π * I) = exp ℓ := by rw [exp_add, exp_two_pi_mul_I, mul_one]
  ext j k
  rw [hpJ2, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul]
  simp only [hpW, Matrix.of_apply, ← hpFactor_add_two_pi α σ ℓ]
  have h1 := hepN_add_two_pi (α - (j : ℕ)) σ ℓ
  rw [exp_two_pi_sub_nat] at h1
  have h2 := hepN_neg_pi (α - (j : ℕ)) σ ℓ
  have h3 := hepN_pi (α - (j : ℕ)) σ (ℓ + 2 * π * I)
  rw [h0] at h3
  fin_cases k
  · change _ * _ * (_ * hepP _ σ ℓ) = _ * (_ * 0 + _ * (_ * hepN _ σ (π * I) (ℓ + 2 * π * I)) *
      -exp (-(2 * π * I * α)) + _ * (_ * hepV _ σ (-(π * I)) (exp (ℓ + 2 * π * I))) * 1)
    rw [h0]
    linear_combination hpFactor α σ (ℓ + 2 * π * I) * hpEta α * (-1) ^ (j : ℕ) * (h2 - h1)
  · change _ * _ * (_ * hepV _ σ (π * I) (exp ℓ)) = _ * (_ * (_ * hepP _ σ (ℓ + 2 * π * I)) * 1 +
      _ * (_ * hepN _ σ (π * I) (ℓ + 2 * π * I)) * 1 + _ * 0)
    linear_combination -hpFactor α σ (ℓ + 2 * π * I) * hpEta α * (-1) ^ (j : ℕ) * h3
  · change _ * _ * (_ * hepN _ σ (-(π * I)) ℓ) = _ * (_ * 0 +
      _ * (_ * hepN _ σ (π * I) (ℓ + 2 * π * I)) * exp (-(2 * π * I * α)) + _ * 0)
    linear_combination hpFactor α σ (ℓ + 2 * π * I) * hpEta α * (-1) ^ (j : ℕ) * h1

/-! ### Analyticity and jump condition -/

theorem differentiable_hpW (α σ : ℝ) (s : Fin 3) : Differentiable ℂ (hpW α σ s) := fun z ↦
  (ModelRHP.differentiableWithinAt_matrix (s := univ) fun j k ↦ by
    have h1 : Differentiable ℂ (hpFactor α σ) := by unfold hpFactor; fun_prop
    exact ((h1 z).mul ((hasDerivAt_hpCol σ s k (α - (j : ℕ)) z).differentiableAt.const_mul
      _)).differentiableWithinAt).differentiableAt univ_mem

theorem hpPsi_eq {α σ : ℝ} {s : Fin 3} {z : ℂ}
    (h : z ∈ sector (sectorLo (meijerAngle (π / 3)) s) (meijerAngle (π / 3) s)) :
    hpPsi α σ z = (hpC0 α σ)⁻¹ * hpW α σ s (log z) := by
  have h0 := hp_angle_pos
  obtain ⟨-, h7, h8⟩ := h
  fin_cases s
  · change arg z < -(π / 3) at h8
    rw [hpPsi, ite_eq_left h8]; rfl
  · change -(π / 3) < arg z at h7
    change arg z < π / 3 at h8
    rw [hpPsi, ite_eq_right (by linarith), ite_eq_left h8]; rfl
  · change π / 3 < arg z at h7
    rw [hpPsi, ite_eq_right (by linarith), ite_eq_right (by linarith)]; rfl

/-- The solution in each sector, continued across its boundary. -/
noncomputable def hpPiece (α σ : ℝ) (s : Fin 3) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (hpC0 α σ)⁻¹ * hpW α σ s (meijerLog s ζ)

theorem hpPsi_isSectorial (α σ : ℝ) :
    IsSectorial (meijerAngle (π / 3)) (hpPsi α σ) (hpPiece α σ) := by
  have h0 := hp_angle_pos
  intro k z hz hk
  obtain ⟨h1, h2⟩ := hk
  fin_cases k
  · change arg z < -(π / 3) at h2
    rw [hpPsi, ite_eq_left h2]
    change _ = _ * hpW α σ 0 (log (-z) - π * I)
    rw [log_neg_of_neg (by linarith)]
  · change -(π / 3) < arg z at h1
    change arg z < π / 3 at h2
    rw [hpPsi, ite_eq_right (by linarith), ite_eq_left h2]
    rfl
  · change π / 3 < arg z at h1
    rw [hpPsi, ite_eq_right (by linarith), ite_eq_right (by linarith)]
    change _ = _ * hpW α σ 2 (log (-z) + π * I)
    rw [log_neg_of_pos hz (by linarith)]

theorem differentiableAt_hpPiece (α σ : ℝ) (s : Fin 3) {ζ : ℂ}
    (h : DifferentiableAt ℂ (meijerLog s) ζ) : DifferentiableAt ℂ (hpPiece α σ s) ζ :=
  (((differentiable_hpW α σ s) _).comp ζ h).const_mul _

theorem hpPsi_differentiableOn (α σ : ℝ) :
    DifferentiableOn ℂ (hpPsi α σ) (hpRHP α σ).contourᶜ := by
  have h0 := hp_angle_pos
  have h1 := hp_angle_lt
  refine (hpPsi_isSectorial α σ).differentiableOn hp_isSectorAngles (fun _ ↦ rfl) fun k z hz hk ↦
    differentiableAt_hpPiece α σ k ?_
  obtain ⟨h2, h3⟩ := hk
  fin_cases k
  · change arg z < -(π / 3) at h3
    exact differentiableAt_meijerLog_zero (by linarith)
  · change arg z < π / 3 at h3
    exact differentiableAt_meijerLog_one hz (by linarith)
  · change π / 3 < arg z at h2
    exact differentiableAt_meijerLog_two (by linarith)

/-- **The jump conditions.** -/
theorem hpPsi_hasJump (α σ : ℝ) : (hpRHP α σ).HasJump (hpPsi α σ) := by
  have h0 := hp_angle_pos
  have h1 := hp_angle_lt
  refine (hpPsi_isSectorial α σ).hasJump hp_isSectorAngles (fun _ ↦ rfl)
    (fun k z hz hk ↦ (differentiableAt_hpPiece α σ k ?_).continuousAt)
    (fun j z hz hj ↦ (differentiableAt_hpPiece α σ _ ?_).continuousAt)
    (fun z hz h ↦ (differentiableAt_hpPiece α σ _ ?_).continuousAt) (fun j z hz hj ↦ ?_)
    fun z hz h ↦ ?_
  · fin_cases k
    · change arg z = -(π / 3) at hk
      exact differentiableAt_meijerLog_zero (by linarith)
    · change arg z = π / 3 at hk
      exact differentiableAt_meijerLog_one hz (by linarith)
    · change arg z = π at hk
      exact differentiableAt_meijerLog_two (by linarith)
  · fin_cases j
    · change arg z = -(π / 3) at hj
      exact differentiableAt_meijerLog_one hz (by linarith)
    · change arg z = π / 3 at hj
      exact differentiableAt_meijerLog_two (by linarith)
  · exact differentiableAt_meijerLog_zero (by linarith)
  · fin_cases j
    · change arg z = -(π / 3) at hj
      change _ * hpW α σ 1 (log z) = _ * hpW α σ 0 (log (-z) - π * I) * hpJ3
      rw [log_neg_of_neg (by linarith), hpW_J3, Matrix.mul_assoc]
    · change arg z = π / 3 at hj
      change _ * hpW α σ 2 (log (-z) + π * I) = _ * hpW α σ 1 (log z) * hpJ1
      rw [log_neg_of_pos hz (by linarith), hpW_J1, Matrix.mul_assoc]
  · change _ * hpW α σ 0 (log (-z) - π * I) = _ * hpW α σ 2 (log (-z) + π * I) * hpJ2 α
    have h2 : log (-z) - π * I + 2 * π * I = log (-z) + π * I := by ring
    rw [hpW_J2, h2, Matrix.mul_assoc]

end RiemannHilbert
