module

public import LocalParametrices.RiemannHilbert.Sectors
public import LocalParametrices.SpecialFunctions.TricomiGeneral

/-!
# The endpoint confluent hypergeometric parametrix: data, solution and jumps

This is Chapter 9 of the library, with general complex parameters `κ`, `ν`, `s₊`, `s₋` in the
non-resonant case `2ν ∉ ℤ`, `s₊ s₋ ≠ 0`. The three rays are `arg ξ = -π/2, π/2, π`, all oriented
away from the origin; in the numbering of the chapter they are `Σ₃, Σ₁, Σ₂`.

* `EndpointCoeff`: the hypotheses on the parameters.
* `endpointRHP`: the model problem, with the Frobenius condition of the chapter at the origin.
* `endpointP`: the explicit solution, in terms of Tricomi's function.
* `endpointP_hasJump`: the jump relations.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The problem -/

/-- The angles of the three rays, in increasing order. -/
noncomputable def endpointAngle : Fin 3 → ℝ := ![-(π / 2), π / 2, π]

/-- Rays and jumps, for `Σ₃, Σ₁, Σ₂` in this order. -/
noncomputable def endpointJumpData (κ sp sm : ℂ) : JumpData (Fin 2) (Fin 3) where
  ray k := Ray.ofAngle (endpointAngle k)
  jump := ![fun ξ ↦ !![1, sm * exp (-(I * ξ)); 0, 1], fun ξ ↦ !![1, 0; sp * exp (I * ξ), 1],
    fun _ ↦ !![exp (2 * π * I * κ), 0; 0, exp (-(2 * π * I * κ))]]

/-- `exp (i ξ σ₃ / 2)`. -/
noncomputable def endpointExp (ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (I * ξ / 2), 0; 0, exp (-(I * ξ / 2))]

/-- `exp (-ν L σ₃)`; for `L = log ξ` this is `ξ ^ (-ν σ₃)`. -/
noncomputable def endpointPow (ν L : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-(ν * L)), 0; 0, exp (ν * L)]

/-- The eigenvectors `V` of the monodromy matrix. -/
noncomputable def endpointV (κ ν sp : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-(2 * π * I * (κ + ν))) - 1, exp (-(2 * π * I * (κ - ν))) - 1; -sp, -sp]

/-- The constant matrices `C₋₁`, `C₀ = 1`, `C₁` in the three sectors. -/
noncomputable def endpointC (sp sm ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if arg ξ < -(π / 2) then !![1, -sm; 0, 1] else if arg ξ < π / 2 then 1 else !![1, 0; sp, 1]

/-- `ξ ^ (-κ σ₃)`. -/
noncomputable def endpointRight (κ ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ξ ^ (-κ), 0; 0, ξ ^ κ]

/-- The condition at the origin: `P = H₀ V ξ^(-ν σ₃) V⁻¹ C_j exp (i ξ σ₃ / 2)` with `H₀` holomorphic
near `0`. The chapter also asks that `H₀` is invertible; this follows from the other conditions, see
`endpoint_frobenius_det`. -/
def EndpointFrobenius (κ ν sp sm : ℂ) (P : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ H₀ : ℂ → Matrix (Fin 2) (Fin 2) ℂ, ∃ r > 0, DifferentiableOn ℂ H₀ (Metric.ball 0 r) ∧
    ∀ ξ ∈ Metric.ball 0 r ∩ (endpointJumpData κ sp sm).contourᶜ, P ξ = H₀ ξ *
      (endpointV κ ν sp * endpointPow ν (log ξ) * (endpointV κ ν sp)⁻¹) * endpointC sp sm ξ *
        endpointExp ξ

/-- **The model problem.** -/
noncomputable def endpointRHP (κ ν sp sm : ℂ) : ModelRHP (Fin 2) (Fin 3) where
  toJumpData := endpointJumpData κ sp sm
  localBehavior := EndpointFrobenius κ ν sp sm
  leftFactor _ := 1
  rightFactor := endpointRight κ
  expansion _ := 1
  decay := 1

/-- The hypotheses on the parameters. They imply `κ ± ν ∉ ℤ`. -/
structure EndpointCoeff (κ ν sp sm : ℂ) : Prop where
  sp_ne : sp ≠ 0
  sm_ne : sm ≠ 0
  two_nu : ∀ n : ℤ, 2 * ν ≠ n
  compat : sp * sm = exp (-(2 * π * I * κ)) * (2 * cos (2 * π * ν) - 2 * cos (2 * π * κ))

variable {κ ν sp sm α β ξ L : ℂ}

theorem endpointAngle_isSectorAngles : IsSectorAngles endpointAngle where
  strictMono := by
    have := Real.pi_pos
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> simp [endpointAngle] <;> linarith
  neg_pi_lt := by simp [endpointAngle]; linarith [Real.pi_pos]
  last := rfl

/-! ### The coefficients `α` and `β` -/

/-- The coefficient `α`. -/
noncomputable def endpointAlpha (κ ν sp : ℂ) : ℂ :=
  2 * π * I * exp (-(π * I * κ)) / sp * ((Gamma (κ + ν))⁻¹ * (Gamma (κ - ν))⁻¹)

/-- The coefficient `β`. -/
noncomputable def endpointBeta (κ ν sm : ℂ) : ℂ :=
  2 * π * I * exp (-(π * I * κ)) / sm * ((Gamma (ν - κ))⁻¹ * (Gamma (-ν - κ))⁻¹)

theorem inv_Gamma_mul_inv_Gamma_neg (s : ℂ) :
    (Gamma s)⁻¹ * (Gamma (-s))⁻¹ = -(s * sin (π * s) / π) := by
  have h := inv_Gamma_mul_inv_Gamma_one_sub s
  rw [inv_Gamma_eq (-s), show -s + 1 = 1 - s by ring]
  linear_combination -s * h

theorem EndpointCoeff.sin_ne (h : EndpointCoeff κ ν sp sm) : sin (π * (1 + 2 * ν)) ≠ 0 := by
  rw [sin_pi_ne_zero_iff]
  rintro ⟨n, hn⟩
  exact h.two_nu (n - 1) (by push_cast; linear_combination -hn)

/-- The product formula `α β = ν² - κ²`. -/
theorem EndpointCoeff.alpha_mul_beta (h : EndpointCoeff κ ν sp sm) :
    endpointAlpha κ ν sp * endpointBeta κ ν sm = ν ^ 2 - κ ^ 2 := by
  have h1 := inv_Gamma_mul_inv_Gamma_neg (κ + ν)
  have h2 := inv_Gamma_mul_inv_Gamma_neg (κ - ν)
  rw [show -(κ + ν) = -ν - κ by ring] at h1
  rw [show -(κ - ν) = ν - κ by ring] at h2
  have h3 : 4 * (sin (π * (κ + ν)) * sin (π * (κ - ν))) =
      2 * cos (2 * π * ν) - 2 * cos (2 * π * κ) := by
    have e1 : 2 * π * ν = π * (κ + ν) - π * (κ - ν) := by ring
    have e2 : 2 * π * κ = π * (κ + ν) + π * (κ - ν) := by ring
    rw [e1, e2, cos_sub, cos_add]; ring
  have h4 : exp (-(π * I * κ)) ^ 2 = exp (-(2 * π * I * κ)) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have h5 := h.compat
  have hp := h.sp_ne
  have hm := h.sm_ne
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [← h3, ← h4] at h5
  have e : endpointAlpha κ ν sp * endpointBeta κ ν sm =
      -4 * π ^ 2 * exp (-(π * I * κ)) ^ 2 / (sp * sm) *
        (((Gamma (κ + ν))⁻¹ * (Gamma (-ν - κ))⁻¹) * ((Gamma (κ - ν))⁻¹ * (Gamma (ν - κ))⁻¹)) := by
    simp only [endpointAlpha, endpointBeta]
    generalize (Gamma (κ + ν))⁻¹ = g₁
    generalize (Gamma (κ - ν))⁻¹ = g₂
    generalize (Gamma (-ν - κ))⁻¹ = g₃
    generalize (Gamma (ν - κ))⁻¹ = g₄
    field_simp
    linear_combination 4 * (g₁ * g₂ * g₃ * g₄) * I_sq
  rw [e, h1, h2]
  generalize sin (π * (κ + ν)) = S₁ at h5 ⊢
  generalize sin (π * (κ - ν)) = S₂ at h5 ⊢
  generalize exp (-(π * I * κ)) = E at h5 ⊢
  field_simp
  linear_combination -(ν ^ 2 - κ ^ 2) * h5

theorem EndpointCoeff.sq_sub_ne (h : EndpointCoeff κ ν sp sm) : ν ^ 2 - κ ^ 2 ≠ 0 := by
  intro h0
  have h1 : (ν - κ) * (ν + κ) = 0 := by linear_combination h0
  have h2 := h.compat
  have h3 : cos (2 * π * ν) = cos (2 * π * κ) := by
    rcases mul_eq_zero.1 h1 with h1 | h1
    · rw [show ν = κ by linear_combination h1]
    · rw [show ν = -κ by linear_combination h1, mul_neg, cos_neg]
  rw [h3, sub_self, mul_zero] at h2
  exact mul_ne_zero h.sp_ne h.sm_ne h2

/-! ### The building blocks -/

/-- `z^ν U(ν + κ, 1 + 2ν, z)` as a function of `Λ = log z`. -/
noncomputable def endpointF (κ ν Λ : ℂ) : ℂ := exp (ν * Λ) * tricomi (ν + κ) (1 + 2 * ν) Λ

/-- `z^ν U(ν + κ + 1, 1 + 2ν, z)` as a function of `Λ = log z`. -/
noncomputable def endpointG (κ ν Λ : ℂ) : ℂ := exp (ν * Λ) * tricomi (ν + κ + 1) (1 + 2 * ν) Λ

private theorem hasDerivAt_exp_mul (c L : ℂ) :
    HasDerivAt (fun L ↦ exp (c * L)) (c * exp (c * L)) L := by
  have h : HasDerivAt (fun L : ℂ ↦ c * L) c L := by simpa using (hasDerivAt_id L).const_mul c
  exact h.cexp.congr_deriv (mul_comm _ _)

theorem hasDerivAt_endpointF (κ ν Λ : ℂ) : HasDerivAt (endpointF κ ν)
    (-κ * endpointF κ ν Λ + (κ ^ 2 - ν ^ 2) * endpointG κ ν Λ) Λ :=
  ((hasDerivAt_exp_mul ν Λ).mul (hasDerivAt_tricomi (ν + κ) (1 + 2 * ν) Λ)).congr_deriv
    (by simp only [endpointF, endpointG]; ring)

theorem hasDerivAt_endpointG (κ ν Λ : ℂ) : HasDerivAt (endpointG κ ν)
    ((κ + exp Λ) * endpointG κ ν Λ - endpointF κ ν Λ) Λ :=
  ((hasDerivAt_exp_mul ν Λ).mul
    (hasDerivAt_tricomi_add_one (ν + κ) (1 + 2 * ν) Λ)).congr_deriv
      (by simp only [endpointF, endpointG]; ring)

/-- The connection formula for `endpointF`. -/
theorem endpointF_connection (κ ν X : ℂ) :
    exp (-(2 * π * I * κ)) * endpointF κ ν (X - π * I) = endpointF κ ν (X + π * I) -
      2 * π * I * exp (-(π * I * κ)) * ((Gamma (κ + ν))⁻¹ * (Gamma (κ - ν))⁻¹) *
        (exp (-exp X) * endpointG (-κ) ν X) := by
  have h := tricomi_connection (ν + κ) (1 + 2 * ν) X
  rw [show ν + κ - (1 + 2 * ν) + 1 = κ - ν by ring, show 1 + 2 * ν - (ν + κ) = ν + -κ + 1 by ring,
    show ν + κ = κ + ν by ring] at h
  simp only [endpointF, endpointG]
  rw [show ν + κ = κ + ν by ring]
  have e1 : exp (ν * (X - π * I)) = exp (ν * X) * exp (-(π * I * ν)) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (ν * (X + π * I)) = exp (ν * X) * exp (π * I * ν) := by
    rw [← exp_add]; congr 1; ring
  have e3 : exp (π * (κ + ν) * I) = exp (π * I * κ) * exp (π * I * ν) := by
    rw [← exp_add]; congr 1; ring
  have e4 : exp (-(π * (κ + ν) * I)) = exp (-(π * I * κ)) * exp (-(π * I * ν)) := by
    rw [← exp_add]; congr 1; ring
  have e5 : exp (-(2 * π * I * κ)) = exp (-(π * I * κ)) * exp (-(π * I * κ)) := by
    rw [← exp_add]; congr 1; ring
  have e6 : exp (π * I * κ) * exp (-(π * I * κ)) = 1 := by rw [← exp_add]; simp
  rw [e3, e4] at h
  rw [e1, e2, e5]
  linear_combination -(exp (-(π * I * κ)) * exp (ν * X)) * h + exp (ν * X) * exp (π * I * ν) *
    tricomi (κ + ν) (1 + 2 * ν) (X + π * I) * e6

/-- The connection formula for `endpointG`. -/
theorem endpointG_connection (κ ν X : ℂ) :
    exp (-(2 * π * I * κ)) * endpointG κ ν (X - π * I) = endpointG κ ν (X + π * I) +
      2 * π * I * exp (-(π * I * κ)) * ((Gamma (κ + ν + 1))⁻¹ * (Gamma (κ - ν + 1))⁻¹) *
        (exp (-exp X) * endpointF (-κ) ν X) := by
  have h := tricomi_connection (ν + κ + 1) (1 + 2 * ν) X
  rw [show ν + κ + 1 - (1 + 2 * ν) + 1 = κ - ν + 1 by ring,
    show 1 + 2 * ν - (ν + κ + 1) = ν + -κ by ring, show ν + κ = κ + ν by ring] at h
  simp only [endpointF, endpointG]
  rw [show ν + κ = κ + ν by ring]
  have e1 : exp (ν * (X - π * I)) = exp (ν * X) * exp (-(π * I * ν)) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (ν * (X + π * I)) = exp (ν * X) * exp (π * I * ν) := by
    rw [← exp_add]; congr 1; ring
  have e3 : exp (π * (κ + ν + 1) * I) = -(exp (π * I * κ) * exp (π * I * ν)) := by
    rw [show π * (κ + ν + 1) * I = π * I * κ + π * I * ν + π * I by ring, exp_add, exp_add,
      exp_pi_mul_I]; ring
  have e4 : exp (-(π * (κ + ν + 1) * I)) = -(exp (-(π * I * κ)) * exp (-(π * I * ν))) := by
    rw [show -(π * (κ + ν + 1) * I) = -(π * I * κ) + -(π * I * ν) - π * I by ring, exp_sub, exp_add,
      exp_pi_mul_I]; ring
  have e5 : exp (-(2 * π * I * κ)) = exp (-(π * I * κ)) * exp (-(π * I * κ)) := by
    rw [← exp_add]; congr 1; ring
  have e6 : exp (π * I * κ) * exp (-(π * I * κ)) = 1 := by rw [← exp_add]; simp
  rw [e3, e4] at h
  rw [e1, e2, e5]
  linear_combination (exp (-(π * I * κ)) * exp (ν * X)) * h +
    exp (ν * X) * exp (π * I * ν) * tricomi (κ + ν + 1) (1 + 2 * ν) (X + π * I) * e6

/-- The first column, as a function of `Λ = log (iξ)`. -/
noncomputable def endpointColA (κ ν β Λ : ℂ) : Fin 2 → ℂ :=
  ![exp (π * I * κ / 2) * endpointF κ ν Λ, -β * (exp (π * I * κ / 2) * endpointG κ ν Λ)]

/-- The second column, as a function of `Λ = log (-iξ)`. -/
noncomputable def endpointColB (κ ν α Λ : ℂ) : Fin 2 → ℂ :=
  ![-α * (exp (π * I * κ / 2) * endpointG (-κ) ν Λ), exp (π * I * κ / 2) * endpointF (-κ) ν Λ]

/-- The solution in the right half-plane, as a function of `L = log ξ`. -/
noncomputable def endpointMid (κ ν α β L : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  .of fun i ↦ ![endpointColA κ ν β (L + π * I / 2) i, endpointColB κ ν α (L - π * I / 2) i]

/-- The solution in the second quadrant, as a function of `L = log ξ`. -/
noncomputable def endpointUp (κ ν α β L : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  .of fun i ↦ ![exp (-(2 * π * I * κ)) * endpointColA κ ν β (L - 3 * π * I / 2) i,
    endpointColB κ ν α (L - π * I / 2) i]

/-- The solution in the third quadrant, as a function of `L = log ξ`. -/
noncomputable def endpointLow (κ ν α β L : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  .of fun i ↦ ![endpointColA κ ν β (L + π * I / 2) i,
    exp (-(2 * π * I * κ)) * endpointColB κ ν α (L + 3 * π * I / 2) i]

theorem exp_add_pi_div_two (L : ℂ) : exp (L + π * I / 2) = I * exp L := by
  rw [exp_add, show π * I / 2 = π / 2 * I by ring, exp_pi_div_two_mul_I, mul_comm]

theorem exp_sub_pi_div_two (L : ℂ) : exp (L - π * I / 2) = -(I * exp L) := by
  rw [exp_sub, show π * I / 2 = π / 2 * I by ring, exp_pi_div_two_mul_I, div_I]; ring

/-- The relations between the coefficients behind the jumps on `Σ₁` and `Σ₃`. They make sense for
every `κ`, `ν`; chapter 4 uses them too. -/
structure EndpointConn (κ ν α β sp sm : ℂ) : Prop where
  alpha_mul_beta : α * β = ν ^ 2 - κ ^ 2
  sp_mul : sp * α =
    2 * π * I * exp (-(π * I * κ)) * ((Gamma (κ + ν))⁻¹ * (Gamma (κ - ν))⁻¹)
  sp_eq : sp = -β *
    (2 * π * I * exp (-(π * I * κ)) * ((Gamma (κ + ν + 1))⁻¹ * (Gamma (κ - ν + 1))⁻¹))
  sm_mul : sm * β =
    2 * π * I * exp (-(π * I * κ)) * ((Gamma (ν - κ))⁻¹ * (Gamma (-ν - κ))⁻¹)
  sm_eq : sm = -α *
    (2 * π * I * exp (-(π * I * κ)) * ((Gamma (ν - κ + 1))⁻¹ * (Gamma (-ν - κ + 1))⁻¹))

theorem EndpointCoeff.conn (h : EndpointCoeff κ ν sp sm) :
    EndpointConn κ ν (endpointAlpha κ ν sp) (endpointBeta κ ν sm) sp sm := by
  have hab := h.alpha_mul_beta
  have h0 := h.sq_sub_ne
  have hsp := h.sp_ne
  have hsm := h.sm_ne
  have hα : sp * endpointAlpha κ ν sp =
      2 * π * I * exp (-(π * I * κ)) * ((Gamma (κ + ν))⁻¹ * (Gamma (κ - ν))⁻¹) := by
    rw [endpointAlpha]; field_simp
  have hβ : sm * endpointBeta κ ν sm =
      2 * π * I * exp (-(π * I * κ)) * ((Gamma (ν - κ))⁻¹ * (Gamma (-ν - κ))⁻¹) := by
    rw [endpointBeta]; field_simp
  refine ⟨hab, hα, mul_left_cancel₀ h0 ?_, hβ, mul_left_cancel₀ h0 ?_⟩
  · rw [inv_Gamma_eq (κ + ν), inv_Gamma_eq (κ - ν)] at hα
    linear_combination -sp * hab + endpointBeta κ ν sm * hα
  · rw [inv_Gamma_eq (ν - κ), inv_Gamma_eq (-ν - κ)] at hβ
    linear_combination -sm * hab + endpointAlpha κ ν sp * hβ

/-- The first column on the ray `Σ₁`. -/
theorem endpointColA_jump (h : EndpointConn κ ν α β sp sm) (L : ℂ) (i : Fin 2) :
    exp (-(2 * π * I * κ)) * endpointColA κ ν β (L - 3 * π * I / 2) i =
      endpointColA κ ν β (L + π * I / 2) i +
        sp * exp (I * exp L) * endpointColB κ ν α (L - π * I / 2) i := by
  have h1 := endpointF_connection κ ν (L - π * I / 2)
  have h2 := endpointG_connection κ ν (L - π * I / 2)
  rw [exp_sub_pi_div_two, neg_neg, show L - π * I / 2 - π * I = L - 3 * π * I / 2 by ring,
    show L - π * I / 2 + π * I = L + π * I / 2 by ring] at h1 h2
  match i with
  | 0 =>
    simp only [endpointColA, endpointColB, Matrix.cons_val_zero]
    linear_combination exp (π * I * κ / 2) * h1 + exp (I * exp L) * exp (π * I * κ / 2) *
      endpointG (-κ) ν (L - π * I / 2) * h.sp_mul
  | 1 =>
    simp only [endpointColA, endpointColB, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -β * exp (π * I * κ / 2) * h2 - exp (I * exp L) *
      exp (π * I * κ / 2) * endpointF (-κ) ν (L - π * I / 2) * h.sp_eq

/-- The second column on the ray `Σ₃`. -/
theorem endpointColB_jump (h : EndpointConn κ ν α β sp sm) (L : ℂ) (i : Fin 2) :
    endpointColB κ ν α (L - π * I / 2) i =
      exp (-(2 * π * I * κ)) * endpointColB κ ν α (L + 3 * π * I / 2) i +
        sm * exp (-(I * exp L)) * endpointColA κ ν β (L + π * I / 2) i := by
  have h1 := endpointF_connection (-κ) ν (L + π * I / 2)
  have h2 := endpointG_connection (-κ) ν (L + π * I / 2)
  have hβ := h.sm_mul
  have hα := h.sm_eq
  have e1 : exp (-(2 * π * I * -κ)) * exp (-(2 * π * I * κ)) = 1 := by rw [← exp_add]; simp
  have e2 : exp (-(π * I * -κ)) * exp (-(2 * π * I * κ)) = exp (-(π * I * κ)) := by
    rw [← exp_add]; congr 1; ring
  rw [exp_add_pi_div_two, show L + π * I / 2 - π * I = L - π * I / 2 by ring, neg_neg,
    show L + π * I / 2 + π * I = L + 3 * π * I / 2 by ring, show -κ + ν = ν - κ by ring,
    show -κ - ν = -ν - κ by ring] at h1 h2
  generalize (Gamma (ν - κ))⁻¹ * (Gamma (-ν - κ))⁻¹ = g at h1 hβ
  generalize (Gamma (ν - κ + 1))⁻¹ * (Gamma (-ν - κ + 1))⁻¹ = g' at h2 hα
  match i with
  | 0 =>
    simp only [endpointColA, endpointColB, Matrix.cons_val_zero]
    linear_combination -α * exp (π * I * κ / 2) * exp (-(2 * π * I * κ)) * h2 +
      α * exp (π * I * κ / 2) * endpointG (-κ) ν (L - π * I / 2) * e1 -
      exp (-(I * exp L)) * exp (π * I * κ / 2) * endpointF κ ν (L + π * I / 2) *
        (hα + α * (2 * π * I * g') * e2)
  | 1 =>
    simp only [endpointColA, endpointColB, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination exp (-(2 * π * I * κ)) * exp (π * I * κ / 2) * h1 -
      exp (π * I * κ / 2) * endpointF (-κ) ν (L - π * I / 2) * e1 -
      exp (π * I * κ / 2) * exp (-(I * exp L)) * endpointG κ ν (L + π * I / 2) *
        (2 * π * I * g * e2 - hβ)

/-! ### Jumps, as identities between functions of `L = log ξ` -/

theorem endpointUp_eq (h : EndpointConn κ ν α β sp sm) (L : ℂ) :
    endpointUp κ ν α β L = endpointMid κ ν α β L *
      !![1, 0; sp * exp (I * exp L), 1] := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  match j with
  | 0 =>
    simp only [endpointUp, endpointMid, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination endpointColA_jump h L i
  | 1 => simp [endpointUp, endpointMid]

theorem endpointMid_eq (h : EndpointConn κ ν α β sp sm) (L : ℂ) :
    endpointMid κ ν α β L = endpointLow κ ν α β L *
      !![1, sm * exp (-(I * exp L)); 0, 1] := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  match j with
  | 0 => simp [endpointLow, endpointMid]
  | 1 =>
    simp only [endpointLow, endpointMid, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination endpointColB_jump h L i

theorem endpointLow_eq (κ ν α β L : ℂ) : endpointLow κ ν α β (L - 2 * π * I) =
    endpointUp κ ν α β L * !![exp (2 * π * I * κ), 0; 0, exp (-(2 * π * I * κ))] := by
  have e : exp (-(2 * π * I * κ)) * exp (2 * π * I * κ) = 1 := by rw [← exp_add]; simp
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  match j with
  | 0 =>
    simp only [endpointLow, endpointUp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero]
    rw [show L - 2 * π * I + π * I / 2 = L - 3 * π * I / 2 by ring]
    linear_combination -endpointColA κ ν β (L - 3 * π * I / 2) i * e
  | 1 =>
    simp only [endpointLow, endpointUp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_add]
    rw [show L - 2 * π * I + 3 * π * I / 2 = L - π * I / 2 by ring]
    ring

/-! ### The solution -/

/-- **The explicit solution** with given coefficients `α`, `β`. -/
noncomputable def endpointSol (κ ν α β ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if arg ξ < -(π / 2) then endpointLow κ ν α β (log ξ)
  else if arg ξ < π / 2 then endpointMid κ ν α β (log ξ) else endpointUp κ ν α β (log ξ)

/-- **The explicit solution of the model problem.** -/
noncomputable def endpointP (κ ν sp sm : ℂ) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  endpointSol κ ν (endpointAlpha κ ν sp) (endpointBeta κ ν sm)

/-- The branches of the logarithm used in the three sectors. Each is holomorphic near the closed
sector, without the origin. -/
noncomputable def endpointLog : Fin 3 → ℂ → ℂ :=
  ![fun z ↦ log (I * z) - π * I / 2, log, fun z ↦ log (-I * z) + π * I / 2]

/-- The three formulas for the solution. -/
noncomputable def endpointSheet (κ ν α β : ℂ) : Fin 3 → ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  ![endpointLow κ ν α β, endpointMid κ ν α β, endpointUp κ ν α β]

theorem log_I_mul (h0 : ξ ≠ 0) (h : arg ξ ≤ π / 2) : log (I * ξ) = log ξ + π * I / 2 := by
  have h1 := log_exp_mul h0 (γ := π / 2) ⟨by linarith [neg_pi_lt_arg ξ, Real.pi_pos], by linarith⟩
  have h2 : exp ((π / 2 : ℝ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  rw [h2] at h1; rw [h1]; push_cast; ring

theorem log_I_mul' (h0 : ξ ≠ 0) (h : π / 2 < arg ξ) : log (I * ξ) = log ξ - 3 * π * I / 2 := by
  have h1 := log_exp_mul h0 (γ := -(3 * π / 2))
    ⟨by linarith, by linarith [arg_le_pi ξ, Real.pi_pos]⟩
  have h2 : exp ((-(3 * π / 2) : ℝ) * I) = I := by
    rw [show ((-(3 * π / 2) : ℝ) : ℂ) * I = π / 2 * I - 2 * π * I by push_cast; ring,
      exp_sub, exp_two_pi_mul_I, exp_pi_div_two_mul_I, div_one]
  rw [h2] at h1; rw [h1]; push_cast; ring

theorem log_neg_I_mul (h0 : ξ ≠ 0) (h : -(π / 2) < arg ξ) :
    log (-I * ξ) = log ξ - π * I / 2 := by
  have h1 := log_exp_mul h0 (γ := -(π / 2)) ⟨by linarith, by linarith [arg_le_pi ξ, Real.pi_pos]⟩
  have h2 : exp ((-(π / 2) : ℝ) * I) = -I := by
    push_cast; rw [show -(π / 2 : ℂ) * I = -π / 2 * I by ring, exp_neg_pi_div_two_mul_I]
  rw [h2] at h1; rw [h1]; push_cast; ring

theorem I_mul_mem_slitPlane (h0 : ξ ≠ 0) (h : arg ξ ≠ π / 2) : I * ξ ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! hc
  simp only [I_mul_re, I_mul_im] at hc
  refine h (arg_eq_pi_div_two_iff.2 ⟨hc.2, lt_of_le_of_ne (by linarith) fun h1 ↦ h0 ?_⟩)
  exact Complex.ext hc.2 h1.symm

theorem neg_I_mul_mem_slitPlane (h0 : ξ ≠ 0) (h : arg ξ ≠ -(π / 2)) : -I * ξ ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! hc
  simp only [neg_mul, neg_re, neg_im, I_mul_re, I_mul_im, neg_neg] at hc
  have h2 : ξ.re = 0 := by linarith [hc.2]
  refine h (arg_eq_neg_pi_div_two_iff.2 ⟨h2, lt_of_le_of_ne hc.1 fun h1 ↦ h0 ?_⟩)
  exact Complex.ext h2 h1

theorem endpointLog_eq (k : Fin 3) (h0 : ξ ≠ 0)
    (h : arg ξ ∈ Icc (sectorLo endpointAngle k) (endpointAngle k)) :
    endpointLog k ξ = log ξ := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := h
  match k with
  | 0 =>
    change arg ξ ≤ -(π / 2) at h2
    change log (I * ξ) - π * I / 2 = _
    rw [log_I_mul h0 (by linarith)]; ring
  | 1 => rfl
  | 2 =>
    change π / 2 ≤ arg ξ at h1
    change log (-I * ξ) + π * I / 2 = _
    rw [log_neg_I_mul h0 (by linarith)]; ring

theorem differentiableAt_endpointLog (k : Fin 3) (h0 : ξ ≠ 0)
    (h : arg ξ ∈ Icc (sectorLo endpointAngle k) (endpointAngle k) ∨ k = 0 ∧ arg ξ = π) :
    DifferentiableAt ℂ (endpointLog k) ξ := by
  have hπ := Real.pi_pos
  match k with
  | 0 =>
    have h1 : arg ξ ≠ π / 2 := by
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · change arg ξ ≤ -(π / 2) at h; linarith
      · linarith
    exact ((differentiableAt_id.const_mul I).clog (I_mul_mem_slitPlane h0 h1)).sub_const _
  | 1 =>
    obtain ⟨-, h⟩ := h.resolve_right (by simp)
    change arg ξ ≤ π / 2 at h
    exact differentiableAt_id.clog (mem_slitPlane_iff_arg.2 ⟨by simp only [id]; linarith, h0⟩)
  | 2 =>
    obtain ⟨h, -⟩ := h.resolve_right (by simp)
    change π / 2 ≤ arg ξ at h
    exact ((differentiableAt_id.const_mul (-I)).clog
      (neg_I_mul_mem_slitPlane h0 (by linarith))).add_const _

theorem differentiable_endpointColA (κ ν β : ℂ) (i : Fin 2) :
    Differentiable ℂ fun Λ ↦ endpointColA κ ν β Λ i := by
  have h1 : Differentiable ℂ (endpointF κ ν) := fun Λ ↦
    (hasDerivAt_endpointF κ ν Λ).differentiableAt
  have h2 : Differentiable ℂ (endpointG κ ν) := fun Λ ↦
    (hasDerivAt_endpointG κ ν Λ).differentiableAt
  match i with
  | 0 => exact h1.const_mul _
  | 1 => exact (h2.const_mul _).const_mul _

theorem differentiable_endpointColB (κ ν α : ℂ) (i : Fin 2) :
    Differentiable ℂ fun Λ ↦ endpointColB κ ν α Λ i := by
  have h1 : Differentiable ℂ (endpointF (-κ) ν) := fun Λ ↦
    (hasDerivAt_endpointF (-κ) ν Λ).differentiableAt
  have h2 : Differentiable ℂ (endpointG (-κ) ν) := fun Λ ↦
    (hasDerivAt_endpointG (-κ) ν Λ).differentiableAt
  match i with
  | 0 => exact (h2.const_mul _).const_mul _
  | 1 => exact h1.const_mul _

theorem differentiable_endpointSheet (κ ν α β : ℂ) (k : Fin 3) :
    Differentiable ℂ (endpointSheet κ ν α β k) := by
  intro L
  rw [← differentiableWithinAt_univ]
  refine ModelRHP.differentiableWithinAt_matrix fun i j ↦ DifferentiableAt.differentiableWithinAt ?_
  have hA : ∀ c, DifferentiableAt ℂ (fun L ↦ endpointColA κ ν β (L + c) i) L := fun c ↦
    ((differentiable_endpointColA κ ν β i).comp (differentiable_id.add_const c)) L
  have hB : ∀ c, DifferentiableAt ℂ (fun L ↦ endpointColB κ ν α (L + c) i) L := fun c ↦
    ((differentiable_endpointColB κ ν α i).comp (differentiable_id.add_const c)) L
  have hA' : ∀ c, DifferentiableAt ℂ (fun L ↦ endpointColA κ ν β (L - c) i) L := fun c ↦
    ((differentiable_endpointColA κ ν β i).comp (differentiable_id.sub_const c)) L
  have hB' : ∀ c, DifferentiableAt ℂ (fun L ↦ endpointColB κ ν α (L - c) i) L := fun c ↦
    ((differentiable_endpointColB κ ν α i).comp (differentiable_id.sub_const c)) L
  match k, j with
  | 0, 0 => exact hA _
  | 0, 1 => exact (hB _).const_mul _
  | 1, 0 => exact hA _
  | 1, 1 => exact hB' _
  | 2, 0 => exact (hA' _).const_mul _
  | 2, 1 => exact hB' _

theorem endpointSol_isSectorial (κ ν α β : ℂ) : IsSectorial endpointAngle (endpointSol κ ν α β)
    fun k z ↦ endpointSheet κ ν α β k (endpointLog k z) := by
  have hπ := Real.pi_pos
  intro k z h0 hz
  dsimp only
  rw [endpointLog_eq k h0 (Ioo_subset_Icc_self hz)]
  obtain ⟨h1, h2⟩ := hz
  match k with
  | 0 =>
    change arg z < -(π / 2) at h2
    rw [endpointSol, ite_eq_left h2]; rfl
  | 1 =>
    change -(π / 2) < arg z at h1
    change arg z < π / 2 at h2
    rw [endpointSol, ite_eq_right (by linarith), ite_eq_left h2]; rfl
  | 2 =>
    change π / 2 < arg z at h1
    rw [endpointSol, ite_eq_right (by linarith), ite_eq_right (by linarith)]; rfl

theorem differentiableAt_endpointSheet (κ ν α β : ℂ) (k : Fin 3) (h0 : ξ ≠ 0)
    (h : arg ξ ∈ Icc (sectorLo endpointAngle k) (endpointAngle k) ∨ k = 0 ∧ arg ξ = π) :
    DifferentiableAt ℂ (fun z ↦ endpointSheet κ ν α β k (endpointLog k z)) ξ :=
  (differentiable_endpointSheet κ ν α β k _).comp ξ (differentiableAt_endpointLog k h0 h)

/-- The jump relations for general coefficients. -/
theorem endpointSol_hasJump (h : EndpointConn κ ν α β sp sm) :
    (endpointJumpData κ sp sm).HasJump (endpointSol κ ν α β) := by
  have hA := endpointAngle_isSectorAngles
  have hlo : ∀ k, sectorLo endpointAngle k ≤ endpointAngle k := fun k ↦ (hA.sectorLo_lt k).le
  have hmem : ∀ (j : Fin 2) (z : ℂ), arg z = endpointAngle j.castSucc →
      arg z ∈ Icc (sectorLo endpointAngle j.succ) (endpointAngle j.succ) := fun j z hz ↦ by
    rw [hz, sectorLo_succ]; exact ⟨le_rfl, (hA.strictMono j.castSucc_lt_succ).le⟩
  refine (endpointSol_isSectorial κ ν _ _).hasJump hA (fun _ ↦ rfl) (fun k z h0 hz ↦ ?_)
    (fun j z h0 hz ↦ ?_) (fun z h0 hz ↦ ?_) (fun j z h0 hz ↦ ?_) fun z h0 hz ↦ ?_
  · exact (differentiableAt_endpointSheet _ _ _ _ k h0
      (Or.inl (by rw [hz]; exact ⟨hlo k, le_rfl⟩))).continuousAt
  · exact (differentiableAt_endpointSheet _ _ _ _ j.succ h0 (Or.inl (hmem j z hz))).continuousAt
  · exact (differentiableAt_endpointSheet _ _ _ _ 0 h0 (Or.inr ⟨rfl, hz⟩)).continuousAt
  · rw [endpointLog_eq j.succ h0 (hmem j z hz),
      endpointLog_eq j.castSucc h0 (by rw [hz]; exact ⟨hlo _, le_rfl⟩)]
    match j with
    | 0 =>
      have := endpointMid_eq h (log z)
      rw [exp_log h0] at this
      exact this
    | 1 =>
      have := endpointUp_eq h (log z)
      rw [exp_log h0] at this
      exact this
  · rw [endpointLog_eq (Fin.last 2) h0 (by rw [hz]; exact ⟨hlo (Fin.last 2), le_rfl⟩)]
    have hπ := Real.pi_pos
    change endpointLow κ ν _ _ (log (I * z) - π * I / 2) = _
    rw [log_I_mul' h0 (by linarith), show log z - 3 * π * I / 2 - π * I / 2 = log z - 2 * π * I by
      ring, endpointLow_eq]
    rfl

/-- **The jump relations.** -/
theorem endpointP_hasJump (h : EndpointCoeff κ ν sp sm) :
    (endpointJumpData κ sp sm).HasJump (endpointP κ ν sp sm) :=
  endpointSol_hasJump h.conn

end RiemannHilbert
