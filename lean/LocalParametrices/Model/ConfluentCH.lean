module

public import LocalParametrices.Model.EndpointCHSolution

/-!
# The confluent hypergeometric parametrix (Fisher-Hartwig singularities)

Chapter 4: eight rays from the origin, parameters `α` (root) and `β` (jump) with `Re α > -1/2` and
`α ± β ∉ {-1, -2, …}`. The solution is built from `U(α ± β, 1 + 2α, ·)`, and `2α` may be an integer.

The functions are those of chapter 9 (`EndpointCH.lean`) with `κ = β`, `ν = α`. The solution `chPsi`
is the chapter 9 solution times `exp (-iζσ₃/2)`, times a constant matrix in each sector.

* `chRHP`: the model problem. `chPsi`: the explicit solution.
* `chPsi_eq_sector_one`: the formula of the chapter in the first sector, with Tricomi's `U`.
* `chPsi_hasJump`: the eight jump relations.
* `ch_cyclic`: the cyclic product of the jump matrices.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The model problem -/

/-- The angles of the eight rays. -/
noncomputable def chAngle : Fin 8 → ℝ :=
  ![-(3 * π / 4), -(π / 2), -(π / 4), 0, π / 4, π / 2, 3 * π / 4, π]

/-- The lower triangular matrix `L(c)`. -/
def chL (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; c, 1]

/-- The rotation `R₀`. -/
def chR : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- The diagonal matrix `exp (iπc σ₃ / 2)`. -/
noncomputable def chE (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (π * I * c / 2), 0; 0, exp (-(π * I * c / 2))]

/-- The jump matrices, in the order of `chAngle`: `J₅, J₆, J₇, J₈, J₁, J₂, J₃, J₄`. -/
noncomputable def chJump (α β : ℂ) : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![chL (-exp (-(π * I * β))), !![exp (-(π * I * α)), 0; 0, exp (π * I * α)],
    chL (exp (π * I * β)), !![0, exp (-(π * I * β)); -exp (π * I * β), 0],
    chL (exp (π * I * β)), !![exp (-(π * I * α)), 0; 0, exp (π * I * α)],
    chL (-exp (-(π * I * β))), !![0, -exp (π * I * β); exp (-(π * I * β)), 0]]

/-- The contour and the jumps. All rays are oriented away from the origin. -/
noncomputable def chJumpData (α β : ℂ) : JumpData (Fin 2) (Fin 8) where
  ray k := Ray.ofAngle (chAngle k)
  jump k _ := chJump α β k

/-- The index of the sector of `ζ`, counted from the negative half-axis: `Ω₅, Ω₆, Ω₇, Ω₈, Ω₁, Ω₂,
Ω₃, Ω₄`. -/
noncomputable def chSector (ζ : ℂ) : Fin 8 :=
  if arg ζ < -(3 * π / 4) then 0 else if arg ζ < -(π / 2) then 1 else if arg ζ < -(π / 4) then 2
  else if arg ζ < 0 then 3 else if arg ζ < π / 4 then 4 else if arg ζ < π / 2 then 5
  else if arg ζ < 3 * π / 4 then 6 else 7

/-- The constant matrices `M_j` in the behaviour at infinity. -/
noncomputable def chM (α β : ℂ) : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![chR * chE (α + β), chR * chE (α + β), chR * chE (β - α), chR * chE (β - α),
    chE (α + β), chE (α + β), chE (β - α), chE (β - α)]

/-- The right factor `ζ^(-βσ₃) exp (-iζσ₃/2) M_j`. -/
noncomputable def chRight (α β ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  endpointRight β ζ * endpointExp (-ζ) * chM α β (chSector ζ)

/-- The bound at the origin: `|ζ| ^ (-|Re α|)`, and `log |ζ|` for `α = 0`. -/
noncomputable def chWeight (α : ℂ) (r : ℝ) : ℝ := if α = 0 then Real.log r else r ^ (-|α.re|)

/-- The sectors `Ω₂, Ω₃, Ω₆, Ω₇`, that is `|Re ζ| < |Im ζ|`. -/
def chOuter : Set ℂ := {ζ | |ζ.re| < |ζ.im|}

/-- The condition at the origin. All entries are `O(|ζ| ^ (-|Re α|))`, or `O(log |ζ|)` for `α = 0`,
and in `Ω₂, Ω₃, Ω₆, Ω₇` the first column is `O(|ζ| ^ Re α)`. This is the list of cases in the
chapter: for `Re α < 0`, and for `Re α = 0`, `α ≠ 0`, the second condition follows from the
first. -/
def CHOrigin (α β : ℂ) (Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (Ψ =O[𝓝[(chJumpData α β).contourᶜ] 0] fun ζ ↦ chWeight α ‖ζ‖) ∧
    ∀ i, (fun ζ ↦ Ψ ζ i 0) =O[𝓝[(chJumpData α β).contourᶜ ∩ chOuter] 0] fun ζ ↦ ‖ζ‖ ^ α.re

/-- **The model problem of chapter 4.** -/
noncomputable def chRHP (α β : ℂ) : ModelRHP (Fin 2) (Fin 8) where
  toJumpData := chJumpData α β
  localBehavior := CHOrigin α β
  leftFactor _ := 1
  rightFactor := chRight α β
  expansion _ := 1
  decay := 1

/-- The hypotheses on the parameters. -/
structure CHParam (α β : ℂ) : Prop where
  re_pos : -(1 / 2) < α.re
  add_ne : ∀ n : ℕ, 1 + α + β ≠ -n
  sub_ne : ∀ n : ℕ, 1 + α - β ≠ -n

/-- The coefficient `c₁₂`. -/
noncomputable def chC₁₂ (α β : ℂ) : ℂ := -(Gamma (1 + α - β) * (Gamma (α + β))⁻¹)

/-- The coefficient `c₂₁`. -/
noncomputable def chC₂₁ (α β : ℂ) : ℂ := -(Gamma (1 + α + β) * (Gamma (α - β))⁻¹)

variable {α β ζ L : ℂ}

theorem chAngle_isSectorAngles : IsSectorAngles chAngle where
  strictMono := by
    have := Real.pi_pos
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> simp [chAngle] <;> linarith
  neg_pi_lt := by simp [chAngle]; linarith [Real.pi_pos]
  last := rfl

/-! ### The coefficients -/

theorem chC_mul (h : CHParam α β) : chC₁₂ α β * chC₂₁ α β = α ^ 2 - β ^ 2 := by
  have h1 := mul_inv_cancel₀ (Gamma_ne_zero h.add_ne)
  have h2 := mul_inv_cancel₀ (Gamma_ne_zero h.sub_ne)
  rw [chC₁₂, chC₂₁, inv_Gamma_eq (α + β), inv_Gamma_eq (α - β),
    show α + β + 1 = 1 + α + β by ring, show α - β + 1 = 1 + α - β by ring]
  linear_combination (α + β) * (α - β) * Gamma (1 + α - β) * (Gamma (1 + α - β))⁻¹ * h1 +
    (α + β) * (α - β) * h2

/-- The constant which plays the role of `s₊` in chapter 9. -/
noncomputable def chSp (α β : ℂ) : ℂ :=
  exp (-(π * I * α)) - exp (π * I * α) * exp (-(2 * π * I * β))

/-- The constant which plays the role of `s₋` in chapter 9. -/
noncomputable def chSm (α β : ℂ) : ℂ :=
  exp (-(π * I * α)) * exp (-(2 * π * I * β)) - exp (π * I * α)

theorem ch_conn (h : CHParam α β) :
    EndpointConn β α (-chC₁₂ α β) (-chC₂₁ α β) (chSp α β) (chSm α β) := by
  have h1 := mul_inv_cancel₀ (Gamma_ne_zero h.add_ne)
  have h2 := mul_inv_cancel₀ (Gamma_ne_zero h.sub_ne)
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have r1 := inv_Gamma_mul_inv_Gamma_one_sub (α - β)
  have r2 := inv_Gamma_mul_inv_Gamma_one_sub (α + β)
  have r3 := inv_Gamma_mul_inv_Gamma_one_sub (β - α)
  have r4 := inv_Gamma_mul_inv_Gamma_one_sub (-α - β)
  rw [show 1 - (β - α) = 1 + α - β by ring] at r3
  rw [show 1 - (-α - β) = 1 + α + β by ring] at r4
  rw [eq_div_iff hpi] at r1 r2 r3 r4
  have e : exp (-(2 * π * I * β)) = exp (-(π * I * β)) * exp (-(π * I * β)) := by
    rw [← exp_add]; congr 1; ring
  have e' : exp (-(π * I * β)) * exp (π * I * β) = 1 := by rw [← exp_add]; simp
  have hs : ∀ s : ℂ, 2 * I * sin (π * s) = exp (π * I * s) - exp (-(π * I * s)) := fun s ↦ by
    rw [sin, show π * s * I = π * I * s by ring, show -(π * s) * I = -(π * I * s) by ring]
    linear_combination (exp (-(π * I * s)) - exp (π * I * s)) * I_sq
  have k1 : chSp α β = 2 * I * exp (-(π * I * β)) * sin (π * (β - α)) := by
    have := hs (β - α)
    rw [show π * I * (β - α) = π * I * β + -(π * I * α) by ring, exp_add, neg_add, neg_neg,
      exp_add] at this
    rw [chSp, e]
    linear_combination -exp (-(π * I * β)) * this - exp (-(π * I * α)) * e'
  have k1' : chSp α β = -(2 * I * exp (-(π * I * β)) * sin (π * (α - β))) := by
    rw [k1, show π * (β - α) = -(π * (α - β)) by ring, sin_neg]; ring
  have k2 : chSm α β = -(2 * I * exp (-(π * I * β)) * sin (π * (α + β))) := by
    have := hs (α + β)
    rw [show π * I * (α + β) = π * I * α + π * I * β by ring, exp_add, neg_add, exp_add] at this
    rw [chSm, e]
    linear_combination exp (-(π * I * β)) * this + exp (π * I * α) * e'
  have k2' : chSm α β = 2 * I * exp (-(π * I * β)) * sin (π * (-α - β)) := by
    rw [k2, show π * (-α - β) = -(π * (α + β)) by ring, sin_neg]; ring
  refine ⟨by linear_combination chC_mul h, ?_, ?_, ?_, ?_⟩
  · rw [k1, chC₁₂, show β + α = α + β by ring]
    linear_combination -(2 * I * exp (-(π * I * β)) * Gamma (1 + α - β) * (Gamma (α + β))⁻¹) * r3 +
      2 * π * I * exp (-(π * I * β)) * (Gamma (α + β))⁻¹ * (Gamma (β - α))⁻¹ * h2
  · rw [k1', chC₂₁, show β + α + 1 = 1 + α + β by ring, show 1 - (α - β) = β - α + 1 by ring] at *
    linear_combination 2 * I * exp (-(π * I * β)) * r1 +
      2 * π * I * exp (-(π * I * β)) * (Gamma (α - β))⁻¹ * (Gamma (β - α + 1))⁻¹ * h1
  · rw [k2', chC₂₁]
    linear_combination -(2 * I * exp (-(π * I * β)) * Gamma (1 + α + β) * (Gamma (α - β))⁻¹) * r4 +
      2 * π * I * exp (-(π * I * β)) * (Gamma (α - β))⁻¹ * (Gamma (-α - β))⁻¹ * h1
  · rw [k2, chC₁₂, show α - β + 1 = 1 + α - β by ring, show 1 - (α + β) = -α - β + 1 by ring] at *
    linear_combination 2 * I * exp (-(π * I * β)) * r2 +
      2 * π * I * exp (-(π * I * β)) * (Gamma (α + β))⁻¹ * (Gamma (-α - β + 1))⁻¹ * h2

/-! ### The solution -/

/-- The constant matrices in the eight sectors. -/
noncomputable def chConst (α β : ℂ) : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![chR * chE (α + β), chR * chE (α + β) * chL (-exp (-(π * I * β))),
    chR * chE (β - α) * chL (-exp (π * I * β)), chR * chE (β - α), chE (α + β),
    chE (α + β) * chL (exp (π * I * β)), chE (β - α) * chL (exp (-(π * I * β))), chE (β - α)]

/-- **The explicit solution.** -/
noncomputable def chPsi (α β ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  endpointSol β α (-chC₁₂ α β) (-chC₂₁ α β) ζ * endpointExp (-ζ) * chConst α β (chSector ζ)

/-- The formula used in each of the eight sectors: one of the three of chapter 9. -/
def chIdx : Fin 8 → Fin 3 := ![0, 0, 1, 1, 1, 1, 2, 2]

theorem chSector_eq (k : Fin 8) (h : arg ζ ∈ Ioo (sectorLo chAngle k) (chAngle k)) :
    chSector ζ = k := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := h
  match k with
  | 0 =>
    change arg ζ < -(3 * π / 4) at h2
    rw [chSector, ite_eq_left h2]
  | 1 =>
    change -(3 * π / 4) < arg ζ at h1; change arg ζ < -(π / 2) at h2
    rw [chSector, ite_eq_right (by linarith), ite_eq_left h2]
  | 2 =>
    change -(π / 2) < arg ζ at h1; change arg ζ < -(π / 4) at h2
    rw [chSector, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]
  | 3 =>
    change -(π / 4) < arg ζ at h1; change arg ζ < 0 at h2
    rw [chSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left h2]
  | 4 =>
    change 0 < arg ζ at h1; change arg ζ < π / 4 at h2
    rw [chSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left h2]
  | 5 =>
    change π / 4 < arg ζ at h1; change arg ζ < π / 2 at h2
    rw [chSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]
  | 6 =>
    change π / 2 < arg ζ at h1; change arg ζ < 3 * π / 4 at h2
    rw [chSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left h2]
  | 7 =>
    change 3 * π / 4 < arg ζ at h1
    rw [chSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith)]

theorem chIdx_lo (k : Fin 8) : sectorLo endpointAngle (chIdx k) ≤ sectorLo chAngle k := by
  have hπ := Real.pi_pos
  match k with
  | 0 => exact le_rfl
  | 1 => change -π ≤ -(3 * π / 4); linarith
  | 2 => exact le_rfl
  | 3 => change -(π / 2) ≤ -(π / 4); linarith
  | 4 => change -(π / 2) ≤ 0; linarith
  | 5 => change -(π / 2) ≤ π / 4; linarith
  | 6 => exact le_rfl
  | 7 => change π / 2 ≤ 3 * π / 4; linarith

theorem chIdx_hi (k : Fin 8) : chAngle k ≤ endpointAngle (chIdx k) := by
  have hπ := Real.pi_pos
  match k with
  | 0 => change -(3 * π / 4) ≤ -(π / 2); linarith
  | 1 => exact le_rfl
  | 2 => change -(π / 4) ≤ π / 2; linarith
  | 3 => change 0 ≤ π / 2; linarith
  | 4 => change π / 4 ≤ π / 2; linarith
  | 5 => exact le_rfl
  | 6 => change 3 * π / 4 ≤ π; linarith
  | 7 => exact le_rfl

/-- The formula in the `k`-th sector, as a function which is holomorphic across its boundary. -/
noncomputable def chSheet (α β : ℂ) (k : Fin 8) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  endpointSheet β α (-chC₁₂ α β) (-chC₂₁ α β) (chIdx k) (endpointLog (chIdx k) z) *
    endpointExp (-z) * chConst α β k

theorem chPsi_isSectorial (α β : ℂ) : IsSectorial chAngle (chPsi α β) (chSheet α β) := by
  intro k z h0 hz
  have h1 := endpointSol_isSectorial β α (-chC₁₂ α β) (-chC₂₁ α β) (chIdx k) z h0
    ⟨(chIdx_lo k).trans_lt hz.1, hz.2.trans_le (chIdx_hi k)⟩
  rw [chPsi, chSector_eq k hz, h1, chSheet]

set_option linter.flexible false in
theorem differentiable_endpointExp : Differentiable ℂ endpointExp := by
  intro z
  rw [← differentiableWithinAt_univ]
  refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
    DifferentiableAt.differentiableWithinAt ?_
  fin_cases i <;> fin_cases j <;> simp [endpointExp] <;> fun_prop

theorem differentiableAt_chSheet (α β : ℂ) (k : Fin 8) {z : ℂ} (h0 : z ≠ 0)
    (h : arg z ∈ Icc (sectorLo chAngle k) (chAngle k) ∨ k = 0 ∧ arg z = π) :
    DifferentiableAt ℂ (chSheet α β k) z := by
  refine DifferentiableAt.mul (DifferentiableAt.mul (differentiableAt_endpointSheet _ _ _ _ _ h0 ?_)
    ((differentiable_endpointExp _).comp z differentiableAt_id.fun_neg)) (differentiableAt_const _)
  rcases h with h | ⟨rfl, h⟩
  · exact Or.inl ⟨(chIdx_lo k).trans h.1, h.2.trans (chIdx_hi k)⟩
  · exact Or.inr ⟨rfl, h⟩

/-! ### The jump relations -/

private theorem exp_facts (α β : ℂ) :
    exp (π * I * (α + β) / 2) = exp (π * I * α / 2) * exp (π * I * β / 2) ∧
    exp (π * I * (β - α) / 2) = (exp (π * I * α / 2))⁻¹ * exp (π * I * β / 2) ∧
    exp (2 * π * I * α) = exp (π * I * α / 2) ^ 4 ∧
    exp (π * I * α) = exp (π * I * α / 2) ^ 2 ∧ exp (π * I * β) = exp (π * I * β / 2) ^ 2 ∧
    exp (2 * π * I * β) = exp (π * I * β / 2) ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← exp_add]; congr 1; ring
  · rw [← exp_neg, ← exp_add]; congr 1; ring
  · rw [← exp_natCast_mul]; congr 1; push_cast; ring
  · rw [← exp_natCast_mul]; congr 1; push_cast; ring
  · rw [← exp_natCast_mul]; congr 1; push_cast; ring
  · rw [← exp_natCast_mul]; congr 1; push_cast; ring

/-- A tactic for identities between the constant matrices. -/
local macro "ch_matrix" α:term:max β:term:max : tactic => `(tactic| (
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := exp_facts $α $β
  have hA : exp (π * I * $α / 2) ≠ 0 := exp_ne_zero _
  have hB : exp (π * I * $β / 2) ≠ 0 := exp_ne_zero _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chJump, chConst, chR, chE, chL, chSp, chSm, Matrix.mul_apply, Fin.sum_univ_two,
      -Matrix.cons_mul, exp_neg, e1, e2, e3, e4, e5, e6] <;>
    field_simp <;> try ring))

/-- Across the rays where the formula of chapter 9 does not change. -/
theorem ch_const_same (α β : ℂ) :
    chConst α β 1 = chConst α β 0 * chJump α β 0 ∧ chConst α β 3 = chConst α β 2 * chJump α β 2 ∧
    chConst α β 4 = chConst α β 3 * chJump α β 3 ∧ chConst α β 5 = chConst α β 4 * chJump α β 4 ∧
    chConst α β 7 = chConst α β 6 * chJump α β 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ch_matrix α β

theorem ch_const_lower (α β : ℂ) :
    !![1, chSm α β; 0, 1] * chConst α β 2 = chConst α β 1 * chJump α β 1 := by
  ch_matrix α β

theorem ch_const_upper (α β : ℂ) :
    !![1, 0; chSp α β, 1] * chConst α β 6 = chConst α β 5 * chJump α β 5 := by
  ch_matrix α β

theorem ch_const_neg (α β : ℂ) :
    !![exp (2 * π * I * β), 0; 0, exp (-(2 * π * I * β))] * chConst α β 0 =
      chConst α β 7 * chJump α β 7 := by
  ch_matrix α β

/-- The cyclic product of the jump matrices, starting in `Ω₂`. -/
theorem ch_cyclic (α β : ℂ) :
    chJump α β 5 * chJump α β 6 * chJump α β 7 * chJump α β 0 * chJump α β 1 * chJump α β 2 *
      chJump α β 3 * chJump α β 4 =
    !![exp (-(2 * π * I * α)), -(2 * I * exp (-(π * I * α)) * sin (π * (α + β)));
      0, exp (2 * π * I * α)] := by
  have h : 2 * I * exp (-(π * I * α)) * sin (π * (α + β)) =
      exp (-(π * I * α)) * (exp (π * I * α) * exp (π * I * β) -
        (exp (π * I * α))⁻¹ * (exp (π * I * β))⁻¹) := by
    rw [← exp_neg, ← exp_neg, ← exp_add, ← exp_add, sin,
      show π * (α + β) * I = π * I * α + π * I * β by ring,
      show -(π * (α + β)) * I = -(π * I * α) + -(π * I * β) by ring]
    linear_combination exp (-(π * I * α)) * (exp (-(π * I * α) + -(π * I * β)) -
      exp (π * I * α + π * I * β)) * I_sq
  rw [h]
  ch_matrix α β

theorem endpointExp_neg_eq (ζ : ℂ) :
    endpointExp (-ζ) = !![exp (-(I * ζ / 2)), 0; 0, exp (I * ζ / 2)] := by
  rw [endpointExp]; congr! 4 <;> ring_nf

theorem ch_conj_upper (s ζ : ℂ) : !![1, 0; s * exp (I * ζ), 1] * endpointExp (-ζ) =
    endpointExp (-ζ) * !![1, 0; s, 1] := by
  have e : exp (I * ζ) * exp (-(I * ζ / 2)) = exp (I * ζ / 2) := by rw [← exp_add]; ring_nf
  rw [endpointExp_neg_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination s * e

theorem ch_conj_lower (s ζ : ℂ) : !![1, s * exp (-(I * ζ)); 0, 1] * endpointExp (-ζ) =
    endpointExp (-ζ) * !![1, s; 0, 1] := by
  have e : exp (-(I * ζ)) * exp (I * ζ / 2) = exp (-(I * ζ / 2)) := by
    rw [← exp_add]; ring_nf
  rw [endpointExp_neg_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination s * e

theorem ch_conj_diag (s t ζ : ℂ) : !![s, 0; 0, t] * endpointExp (-ζ) =
    endpointExp (-ζ) * !![s, 0; 0, t] := by
  rw [endpointExp_neg_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- **The eight jump relations.** -/
theorem chPsi_hasJump (h : CHParam α β) : (chJumpData α β).HasJump (chPsi α β) := by
  have hA := chAngle_isSectorAngles
  have hlo : ∀ k, sectorLo chAngle k ≤ chAngle k := fun k ↦ (hA.sectorLo_lt k).le
  have hmem : ∀ (j : Fin 7) (z : ℂ), arg z = chAngle j.castSucc →
      arg z ∈ Icc (sectorLo chAngle j.succ) (chAngle j.succ) := fun j z hz ↦ by
    rw [hz, sectorLo_succ]; exact ⟨le_rfl, (hA.strictMono j.castSucc_lt_succ).le⟩
  have hlog : ∀ (k : Fin 8) (z : ℂ), z ≠ 0 → arg z ∈ Icc (sectorLo chAngle k) (chAngle k) →
      endpointLog (chIdx k) z = log z := fun k z h0 hz ↦
    endpointLog_eq _ h0 ⟨(chIdx_lo k).trans hz.1, hz.2.trans (chIdx_hi k)⟩
  obtain ⟨s0, s2, s3, s4, s6⟩ := ch_const_same α β
  refine (chPsi_isSectorial α β).hasJump hA (fun _ ↦ rfl) (fun k z h0 hz ↦ ?_)
    (fun j z h0 hz ↦ ?_) (fun z h0 hz ↦ ?_) (fun j z h0 hz ↦ ?_) fun z h0 hz ↦ ?_
  · exact (differentiableAt_chSheet _ _ k h0
      (Or.inl (by rw [hz]; exact ⟨hlo k, le_rfl⟩))).continuousAt
  · exact (differentiableAt_chSheet _ _ j.succ h0 (Or.inl (hmem j z hz))).continuousAt
  · exact (differentiableAt_chSheet _ _ 0 h0 (Or.inr ⟨rfl, hz⟩)).continuousAt
  · have l1 := hlog j.succ z h0 (hmem j z hz)
    have l2 := hlog j.castSucc z h0 (by rw [hz]; exact ⟨hlo _, le_rfl⟩)
    have u1 := endpointMid_eq (ch_conn h) (log z)
    have u2 := endpointUp_eq (ch_conn h) (log z)
    rw [exp_log h0] at u1 u2
    simp only [chSheet, l1, l2]
    match j with
    | 0 =>
      change _ * chConst α β 1 = _ * chConst α β 0 * chJump α β 0
      rw [s0, Matrix.mul_assoc _ (chConst α β 0)]; rfl
    | 1 =>
      change endpointMid _ _ _ _ _ * _ * chConst α β 2 =
        endpointLow _ _ _ _ _ * _ * chConst α β 1 * chJump α β 1
      rw [u1, Matrix.mul_assoc (endpointLow _ _ _ _ _), ch_conj_lower,
        Matrix.mul_assoc _ (chConst _ _ _), ← ch_const_lower]
      simp only [Matrix.mul_assoc]
    | 2 =>
      change _ * chConst α β 3 = _ * chConst α β 2 * chJump α β 2
      rw [s2, Matrix.mul_assoc _ (chConst α β 2)]; rfl
    | 3 =>
      change _ * chConst α β 4 = _ * chConst α β 3 * chJump α β 3
      rw [s3, Matrix.mul_assoc _ (chConst α β 3)]; rfl
    | 4 =>
      change _ * chConst α β 5 = _ * chConst α β 4 * chJump α β 4
      rw [s4, Matrix.mul_assoc _ (chConst α β 4)]; rfl
    | 5 =>
      change endpointUp _ _ _ _ _ * _ * chConst α β 6 =
        endpointMid _ _ _ _ _ * _ * chConst α β 5 * chJump α β 5
      rw [u2, Matrix.mul_assoc (endpointMid _ _ _ _ _), ch_conj_upper,
        Matrix.mul_assoc _ (chConst _ _ _), ← ch_const_upper]
      simp only [Matrix.mul_assoc]
    | 6 =>
      change _ * chConst α β 7 = _ * chConst α β 6 * chJump α β 6
      rw [s6, Matrix.mul_assoc _ (chConst α β 6)]; rfl
  · have hπ := Real.pi_pos
    have l2 := hlog (Fin.last 7) z h0 (by rw [hz]; exact ⟨hlo (Fin.last 7), le_rfl⟩)
    simp only [chSheet, l2]
    change endpointLow _ _ _ _ (log (I * z) - π * I / 2) * _ * chConst α β 0 =
      endpointUp _ _ _ _ (log z) * _ * chConst α β 7 * chJump α β 7
    rw [log_I_mul' h0 (by linarith), show log z - 3 * π * I / 2 - π * I / 2 = log z - 2 * π * I by
      ring, endpointLow_eq, Matrix.mul_assoc (endpointUp _ _ _ _ _), ch_conj_diag,
      Matrix.mul_assoc _ (chConst _ _ _), ← ch_const_neg]
    simp only [Matrix.mul_assoc]

/-- **The formula of the chapter in `Ω₁`**, with Tricomi's function `U`. -/
theorem chPsi_eq_sector_one (α β : ℂ) {ζ : ℂ} (h : arg ζ ∈ Ioo 0 (π / 4)) :
    chPsi α β ζ = (ζ ^ α • !![
        exp (π * I * (α + β) / 2) * tricomiU (α + β) (1 + 2 * α) (I * ζ) * exp (-(I * ζ / 2)),
        chC₁₂ α β * exp (-(π * I * (α - β) / 2)) * tricomiU (1 + α - β) (1 + 2 * α) (-I * ζ) *
          exp (I * ζ / 2);
        chC₂₁ α β * exp (π * I * (α + β) / 2) * tricomiU (1 + α + β) (1 + 2 * α) (I * ζ) *
          exp (-(I * ζ / 2)),
        exp (-(π * I * (α - β) / 2)) * tricomiU (α - β) (1 + 2 * α) (-I * ζ) *
          exp (I * ζ / 2)]) * chE (α + β) := by
  have hπ := Real.pi_pos
  have h0 : ζ ≠ 0 := by rintro rfl; simp at h
  have h1 : chSector ζ = 4 := chSector_eq 4 h
  rw [chPsi, h1]
  change _ * chE (α + β) = _
  congr 1
  rw [endpointSol, ite_eq_right (by linarith [h.1]), ite_eq_left (by linarith [h.2]),
    endpointExp_neg_eq]
  have e1 : exp (π * I * β / 2) * exp (α * (log ζ + π * I / 2)) =
      ζ ^ α * exp (π * I * (α + β) / 2) := by
    rw [cpow_def_of_ne_zero h0, ← exp_add, ← exp_add]; congr 1; ring
  have e2 : exp (π * I * β / 2) * exp (α * (log ζ - π * I / 2)) =
      ζ ^ α * exp (-(π * I * (α - β) / 2)) := by
    rw [cpow_def_of_ne_zero h0, ← exp_add, ← exp_add]; congr 1; ring
  simp only [tricomiU, log_I_mul h0 (by linarith [h.2] : arg ζ ≤ π / 2),
    log_neg_I_mul h0 (by linarith [h.1] : -(π / 2) < arg ζ)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [endpointMid, endpointColA, endpointColB, endpointF, endpointG, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
      zero_add, neg_neg]
  · linear_combination tricomi (α + β) (1 + 2 * α) (log ζ + π * I / 2) * exp (-(I * ζ / 2)) * e1
  · rw [show α + -β + 1 = 1 + α - β by ring]
    linear_combination chC₁₂ α β * tricomi (1 + α - β) (1 + 2 * α) (log ζ - π * I / 2) *
      exp (I * ζ / 2) * e2
  · rw [show α + β + 1 = 1 + α + β by ring]
    linear_combination chC₂₁ α β * tricomi (1 + α + β) (1 + 2 * α) (log ζ + π * I / 2) *
      exp (-(I * ζ / 2)) * e1
  · rw [show α + -β = α - β by ring]
    linear_combination tricomi (α - β) (1 + 2 * α) (log ζ - π * I / 2) * exp (I * ζ / 2) * e2

end RiemannHilbert
