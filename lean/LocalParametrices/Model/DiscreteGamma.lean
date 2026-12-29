module

public import LocalParametrices.RiemannHilbert.Sectors
public import LocalParametrices.RiemannHilbert.RealAxis
public import LocalParametrices.SpecialFunctions.Stirling

/-!
# The Gamma function parametrix for discrete problems

This is Chapter 14 of the library, for `0 < α < 1` and `π/2 < φ < π`. The three rays are
`arg ζ = -φ, φ, π`, all oriented away from the origin; in the numbering of the chapter they are
`Σ₃, Σ₁, Σ₂`.

* `dgRHP`: the model problem.
* `dgPsi`: the explicit solution, in terms of Euler's Gamma function.
* `dg_existsUnique`, `dg_det_eq_one`: existence and uniqueness, `det Ψ = 1`.
* `dgPsi_expansion`: the expansion at infinity to every order, in exponential form.
* `dgD0_shift`, `dgDpm_eq_inv`: the shift and the reflection.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {α φ : ℝ} {ζ : ℂ}

/-! ### The problem -/

/-- The angles of the three rays, in increasing order. -/
noncomputable def dgAngle (φ : ℝ) : Fin 3 → ℝ := ![-φ, φ, π]

/-- The matrix `diag (d, 1/d) = d ^ σ₃`. -/
noncomputable def dgDiag (d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![d, 0; 0, d⁻¹]

/-- Rays and jumps, for `Σ₃, Σ₁, Σ₂` in this order. -/
noncomputable def dgJumpData (α φ : ℝ) : JumpData (Fin 2) (Fin 3) where
  ray k := Ray.ofAngle (dgAngle φ k)
  jump := ![fun ζ ↦ dgDiag (1 - exp (-(2 * π * I * (α + ζ)))),
    fun ζ ↦ dgDiag (1 - exp (2 * π * I * (α + ζ)))⁻¹, fun _ ↦ 1]

/-- **The model problem.** -/
noncomputable def dgRHP (α φ : ℝ) : ModelRHP (Fin 2) (Fin 3) where
  toJumpData := dgJumpData α φ
  localBehavior Ψ := Ψ =O[𝓝[(dgJumpData α φ).contourᶜ] 0] fun ζ ↦ ‖ζ‖ ^ (-|α - 1 / 2|)
  leftFactor _ := 1
  rightFactor _ := 1
  expansion _ := 1
  decay := 1

theorem dgAngle_isSectorAngles (h1 : π / 2 < φ) (h2 : φ < π) : IsSectorAngles (dgAngle φ) where
  strictMono := by
    have := Real.pi_pos
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> simp [dgAngle] <;> linarith
  neg_pi_lt := by simp [dgAngle]; linarith
  last := rfl

/-! ### The solution -/

/-- The function `d₀`, used for `|arg ζ| < φ`. -/
noncomputable def dgD0 (α ζ : ℂ) : ℂ :=
  √(2 * π) / Gamma (α + ζ) * ζ ^ (ζ + α - 1 / 2) * exp (-ζ)

/-- The function `d_±`, used for `φ < |arg ζ|`. -/
noncomputable def dgDpm (α ζ : ℂ) : ℂ :=
  Gamma (1 - α - ζ) / √(2 * π) * (-ζ) ^ (ζ + α - 1 / 2) * exp (-ζ)

/-- **The explicit solution.** -/
noncomputable def dgPsi (α φ : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if |arg ζ| < φ then dgDiag (dgD0 α ζ) else dgDiag (dgDpm α ζ)

private theorem sqrt_ne : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by
  have := Real.pi_pos
  exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'

private theorem sqrt_mul_sqrt : ((√(2 * π) : ℝ) : ℂ) * (√(2 * π) : ℝ) = 2 * π := by
  have := Real.pi_pos
  rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring

/-- The two functions are exchanged by `ζ ↦ -ζ`, `α ↦ 1 - α`, up to inversion. -/
theorem dgDpm_eq_inv (α ζ : ℂ) : dgDpm α ζ = (dgD0 (1 - α) (-ζ))⁻¹ := by
  rw [dgDpm, dgD0, mul_inv, mul_inv, inv_div, ← cpow_neg, ← exp_neg, sub_eq_add_neg (1 - α)]
  congr 3 <;> ring

/-- The shift `α ↦ α + 1`. -/
theorem dgD0_shift (α : ℂ) (h0 : ζ ≠ 0) (h1 : α + ζ ≠ 0) :
    dgD0 (α + 1) ζ = ζ / (ζ + α) * dgD0 α ζ := by
  have h2 : ζ + α ≠ 0 := by rwa [add_comm]
  rw [dgD0, dgD0, show α + 1 + ζ = α + ζ + 1 by ring, Gamma_add_one _ h1,
    show ζ + (α + 1) - 1 / 2 = ζ + α - 1 / 2 + 1 by ring, cpow_add _ _ h0, cpow_one,
    add_comm ζ α, div_mul_eq_div_div_swap]
  field_simp

theorem gamma_arg_ne (h0 : 0 < α) (hζ : ζ ∈ slitPlane) (m : ℕ) : (α : ℂ) + ζ ≠ -m := by
  intro h
  have h1 : ζ = ((-(m : ℝ) - α : ℝ) : ℂ) := by push_cast; linear_combination h
  rw [h1, ofReal_mem_slitPlane] at hζ
  linarith [m.cast_nonneg (α := ℝ)]

theorem dgD0_ne_zero (h0 : 0 < α) (hζ : ζ ∈ slitPlane) : dgD0 α ζ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (div_ne_zero sqrt_ne (Gamma_ne_zero (gamma_arg_ne h0 hζ)))
    (by rw [cpow_def_of_ne_zero (slitPlane_ne_zero hζ)]; exact exp_ne_zero _)) (exp_ne_zero _)

theorem differentiableAt_dgD0 (α : ℂ) (hζ : ζ ∈ slitPlane) : DifferentiableAt ℂ (dgD0 α) ζ := by
  have h1 : DifferentiableAt ℂ (fun ζ ↦ (Gamma (α + ζ))⁻¹) ζ :=
    (differentiable_one_div_Gamma.differentiableAt (x := α + ζ)).comp ζ (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun ζ : ℂ ↦ ζ ^ (ζ + α - 1 / 2)) ζ :=
    differentiableAt_id.cpow (by fun_prop) hζ
  exact ((h1.const_mul _).mul h2).mul (by fun_prop)

theorem dgDpm_ne_zero (h1 : α < 1) (hζ : -ζ ∈ slitPlane) : dgDpm α ζ ≠ 0 := by
  rw [dgDpm_eq_inv]
  have := dgD0_ne_zero (α := 1 - α) (by linarith) hζ
  push_cast at this
  exact inv_ne_zero this

theorem differentiableAt_dgDpm (h1 : α < 1) (hζ : -ζ ∈ slitPlane) :
    DifferentiableAt ℂ (dgDpm α) ζ := by
  have h2 := dgD0_ne_zero (α := 1 - α) (by linarith) hζ
  push_cast at h2
  have h3 := ((differentiableAt_dgD0 (1 - α) hζ).comp ζ (by fun_prop :
    DifferentiableAt ℂ (fun ζ : ℂ ↦ -ζ) ζ)).inv h2
  exact h3.congr_of_eventuallyEq (.of_forall fun z ↦ dgDpm_eq_inv _ z)

theorem differentiableAt_dgDiag {d : ℂ → ℂ} (h : DifferentiableAt ℂ d ζ) (h0 : d ζ ≠ 0) :
    DifferentiableAt ℂ (fun ζ ↦ dgDiag (d ζ)) ζ := by
  rw [← differentiableWithinAt_univ]
  refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
    DifferentiableAt.differentiableWithinAt ?_
  fin_cases i <;> fin_cases j
  · exact h
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact h.inv h0

/-! ### The jump relations -/

private theorem jump_aux {a b s c e u : ℂ} (hab : a * b = π / s) (hs : s ≠ 0)
    (hc : c * u = 2 * s) (h2 : e * e = 2 * π) (he : e ≠ 0) (ha : a ≠ 0) :
    e / a = b / e * c * u := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h3 : a * b * s = π := by rw [hab]; field_simp
  field_simp
  linear_combination h2 - 2 * h3 - a * b * hc

theorem sin_dg_ne_zero (h : ζ.im ≠ 0) (α : ℝ) : sin (π * (α + ζ)) ≠ 0 := by
  rw [Ne, sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h1 : (α : ℂ) + ζ = ((k : ℝ) : ℂ) := by
    rw [mul_comm (k : ℂ)] at hk
    simpa using mul_left_cancel₀ hπ hk
  exact h (by simpa using congrArg im h1)

/-- `d₀ = d_± (1 - exp (2πi(α + ζ)))` in the upper half-plane. -/
theorem dgD0_eq_upper (α : ℝ) (h : 0 < ζ.im) :
    dgD0 α ζ = dgDpm α ζ * (1 - exp (2 * π * I * (α + ζ))) := by
  have h0 : ζ ≠ 0 := by rintro rfl; simp at h
  have hs := sin_dg_ne_zero h.ne' α
  have h1 := Gamma_mul_Gamma_one_sub (α + ζ)
  have hG : Gamma (α + ζ) ≠ 0 := by
    intro h2
    rw [h2, zero_mul] at h1
    exact div_ne_zero (by exact_mod_cast Real.pi_pos.ne') hs h1.symm
  have h2 : log (-ζ) = log ζ - π * I := by
    rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h]; push_cast; ring
  have h3 : (-ζ) ^ (ζ + α - 1 / 2) = ζ ^ (ζ + α - 1 / 2) * (I * exp (-(π * (α + ζ) * I))) := by
    rw [cpow_def_of_ne_zero (neg_ne_zero.2 h0), cpow_def_of_ne_zero h0, h2,
      show I * exp (-(π * (α + ζ) * I)) = exp (π / 2 * I) * exp (-(π * (α + ζ) * I)) by
        rw [exp_pi_div_two_mul_I], ← exp_add, ← exp_add]
    congr 1; ring
  have h4 : I * exp (-(π * (α + ζ) * I)) * (1 - exp (2 * π * I * (α + ζ))) =
      2 * sin (π * (α + ζ)) := by
    have : exp (2 * π * I * (α + ζ)) = exp (π * (α + ζ) * I) * exp (π * (α + ζ) * I) := by
      rw [← exp_add]; ring_nf
    have h5 : exp (-(π * (α + ζ) * I)) * exp (π * (α + ζ) * I) = 1 := by rw [← exp_add]; simp
    rw [this, sin, neg_mul]
    linear_combination -(I * exp (π * (α + ζ) * I)) * h5
  have h5 := jump_aux h1 hs h4 sqrt_mul_sqrt sqrt_ne hG
  rw [dgD0, dgDpm, h3, h5, sub_add_eq_sub_sub]
  ring

/-- `d₀ = d_± (1 - exp (-2πi(α + ζ)))` in the lower half-plane. -/
theorem dgD0_eq_lower (α : ℝ) (h : ζ.im < 0) :
    dgD0 α ζ = dgDpm α ζ * (1 - exp (-(2 * π * I * (α + ζ)))) := by
  have h0 : ζ ≠ 0 := by rintro rfl; simp at h
  have hs := sin_dg_ne_zero h.ne α
  have h1 := Gamma_mul_Gamma_one_sub (α + ζ)
  have hG : Gamma (α + ζ) ≠ 0 := by
    intro h2
    rw [h2, zero_mul] at h1
    exact div_ne_zero (by exact_mod_cast Real.pi_pos.ne') hs h1.symm
  have h2 : log (-ζ) = log ζ + π * I := by
    rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h]; push_cast; ring
  have h3 : (-ζ) ^ (ζ + α - 1 / 2) = ζ ^ (ζ + α - 1 / 2) * (-I * exp (π * (α + ζ) * I)) := by
    rw [cpow_def_of_ne_zero (neg_ne_zero.2 h0), cpow_def_of_ne_zero h0, h2,
      show -I * exp (π * (α + ζ) * I) = exp (-π / 2 * I) * exp (π * (α + ζ) * I) by
        rw [exp_neg_pi_div_two_mul_I], ← exp_add, ← exp_add]
    congr 1; ring
  have h4 : -I * exp (π * (α + ζ) * I) * (1 - exp (-(2 * π * I * (α + ζ)))) =
      2 * sin (π * (α + ζ)) := by
    have : exp (-(2 * π * I * (α + ζ))) = exp (-(π * (α + ζ) * I)) * exp (-(π * (α + ζ) * I)) := by
      rw [← exp_add]; ring_nf
    have h5 : exp (-(π * (α + ζ) * I)) * exp (π * (α + ζ) * I) = 1 := by rw [← exp_add]; simp
    rw [this, sin, neg_mul (π * (α + ζ) : ℂ)]
    linear_combination (I * exp (-(π * (α + ζ) * I))) * h5
  have h5 := jump_aux h1 hs h4 sqrt_mul_sqrt sqrt_ne hG
  rw [dgD0, dgDpm, h3, h5, sub_add_eq_sub_sub]
  ring

theorem one_sub_exp_upper_ne_zero (α : ℝ) (h : 0 < ζ.im) :
    1 - exp (2 * π * I * (α + ζ)) ≠ 0 := by
  intro h1
  have h2 := congrArg norm (sub_eq_zero.1 h1)
  rw [norm_one, norm_exp] at h2
  have h3 : (2 * π * I * (α + ζ)).re = -(2 * π * ζ.im) := by simp
  rw [h3] at h2
  have : Real.exp (-(2 * π * ζ.im)) < 1 := Real.exp_lt_one_iff.2 (by have := Real.pi_pos; nlinarith)
  linarith

theorem one_sub_exp_lower_ne_zero (α : ℝ) (h : ζ.im < 0) :
    1 - exp (-(2 * π * I * (α + ζ))) ≠ 0 := by
  intro h1
  have h2 := congrArg norm (sub_eq_zero.1 h1)
  rw [norm_one, norm_exp] at h2
  have h3 : (-(2 * π * I * (α + ζ))).re = 2 * π * ζ.im := by simp
  rw [h3] at h2
  have : Real.exp (2 * π * ζ.im) < 1 := Real.exp_lt_one_iff.2 (by have := Real.pi_pos; nlinarith)
  linarith

theorem dgDiag_mul (a b : ℂ) : dgDiag (a * b) = dgDiag a * dgDiag b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dgDiag, mul_comm]

theorem det_dgDiag {d : ℂ} (h : d ≠ 0) : (dgDiag d).det = 1 := by
  simp [dgDiag, Matrix.det_fin_two, h]

/-- The formula in each sector. -/
noncomputable def dgSheet (α : ℝ) : Fin 3 → ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  ![fun ζ ↦ dgDiag (dgDpm α ζ), fun ζ ↦ dgDiag (dgD0 α ζ), fun ζ ↦ dgDiag (dgDpm α ζ)]

theorem dgPsi_isSectorial (α φ : ℝ) : IsSectorial (dgAngle φ) (dgPsi α φ) (dgSheet α) := by
  have hπ := Real.pi_pos
  intro k ζ _ hk
  match k with
  | 0 =>
    have h2 : arg ζ < -φ := hk.2
    exact ite_eq_right (by rw [not_lt, le_abs]; right; linarith)
  | 1 =>
    have h2 : -φ < arg ζ := hk.1
    have h3 : arg ζ < φ := hk.2
    exact ite_eq_left (abs_lt.2 ⟨h2, h3⟩)
  | 2 =>
    have h2 : φ < arg ζ := hk.1
    exact ite_eq_right (by rw [not_lt, le_abs]; left; linarith)

theorem mem_slitPlane_of_arg (h0 : ζ ≠ 0) (h : arg ζ ≠ π) : ζ ∈ slitPlane :=
  mem_slitPlane_iff_arg.2 ⟨h, h0⟩

theorem neg_mem_slitPlane_of_arg (h : arg ζ ≠ 0) : -ζ ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! h1
  simp only [neg_re, neg_im, neg_eq_zero] at h1
  exact h (arg_eq_zero_iff.2 ⟨by linarith [h1.1], h1.2⟩)

theorem im_pos_of_arg (h0 : ζ ≠ 0) (h1 : 0 < arg ζ) (h2 : arg ζ < π) : 0 < ζ.im := by
  rw [← norm_mul_sin_arg ζ]
  exact mul_pos (norm_pos_iff.2 h0) (Real.sin_pos_of_pos_of_lt_pi h1 h2)

theorem im_neg_of_arg (h0 : ζ ≠ 0) (h1 : arg ζ < 0) (h2 : -π < arg ζ) : ζ.im < 0 := by
  rw [← norm_mul_sin_arg ζ]
  exact mul_neg_of_pos_of_neg (norm_pos_iff.2 h0) (Real.sin_neg_of_neg_of_neg_pi_lt h1 h2)

private theorem differentiableAt_diag0 (h0 : 0 < α) (hζ : ζ ∈ slitPlane) :
    DifferentiableAt ℂ (fun ζ ↦ dgDiag (dgD0 α ζ)) ζ :=
  differentiableAt_dgDiag (differentiableAt_dgD0 _ hζ) (dgD0_ne_zero h0 hζ)

private theorem differentiableAt_diagPm (h1 : α < 1) (hζ : -ζ ∈ slitPlane) :
    DifferentiableAt ℂ (fun ζ ↦ dgDiag (dgDpm α ζ)) ζ :=
  differentiableAt_dgDiag (differentiableAt_dgDpm h1 hζ) (dgDpm_ne_zero h1 hζ)

/-- **The jump relations.** -/
theorem dgPsi_hasJump (h0 : 0 < α) (h1 : α < 1) (hφ : π / 2 < φ) (hφ' : φ < π) :
    (dgJumpData α φ).HasJump (dgPsi α φ) := by
  have hπ := Real.pi_pos
  refine (dgPsi_isSectorial α φ).hasJump (dgAngle_isSectorAngles hφ hφ') (fun _ ↦ rfl)
    (fun k z hz hk ↦ ?_) (fun j z hz hj ↦ ?_) (fun z hz ha ↦ ?_) (fun j z hz hj ↦ ?_)
    fun z hz ha ↦ ?_
  · match k with
    | 0 =>
      have h2 : arg z = -φ := hk
      exact (differentiableAt_diagPm h1 (neg_mem_slitPlane_of_arg (by linarith))).continuousAt
    | 1 =>
      have h2 : arg z = φ := hk
      exact (differentiableAt_diag0 h0 (mem_slitPlane_of_arg hz (by linarith))).continuousAt
    | 2 =>
      have h2 : arg z = π := hk
      exact (differentiableAt_diagPm h1 (neg_mem_slitPlane_of_arg (by linarith))).continuousAt
  · match j with
    | 0 =>
      have h2 : arg z = -φ := hj
      exact (differentiableAt_diag0 h0 (mem_slitPlane_of_arg hz (by linarith))).continuousAt
    | 1 =>
      have h2 : arg z = φ := hj
      exact (differentiableAt_diagPm h1 (neg_mem_slitPlane_of_arg (by linarith))).continuousAt
  · exact (differentiableAt_diagPm h1 (neg_mem_slitPlane_of_arg (by linarith))).continuousAt
  · match j with
    | 0 =>
      have h2 : arg z = -φ := hj
      have h3 := im_neg_of_arg hz (by linarith) (by linarith)
      change dgDiag (dgD0 α z) = dgDiag (dgDpm α z) * dgDiag _
      rw [← dgDiag_mul, dgD0_eq_lower α h3]
    | 1 =>
      have h2 : arg z = φ := hj
      have h3 := im_pos_of_arg hz (by linarith) (by linarith)
      change dgDiag (dgDpm α z) = dgDiag (dgD0 α z) * dgDiag _
      rw [← dgDiag_mul, dgD0_eq_upper α h3, mul_assoc,
        mul_inv_cancel₀ (one_sub_exp_upper_ne_zero α h3), mul_one]
  · exact (Matrix.mul_one _).symm

/-! ### The behaviour at the origin -/

private theorem norm_cpow_near_zero (a : ℝ) (h0 : ζ ≠ 0) (h1 : ‖ζ‖ ≤ 1) :
    ‖ζ ^ (ζ + a)‖ ≤ Real.exp (1 + π) * ‖ζ‖ ^ a ∧
      ‖ζ ^ (-(ζ + a))‖ ≤ Real.exp (1 + π) * ‖ζ‖ ^ (-a) := by
  have hn := norm_pos_iff.2 h0
  have h2 : |(ζ * log ζ).re| ≤ 1 + π := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have h3 : ‖log ζ‖ ≤ |Real.log ‖ζ‖| + π := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [log_re, log_im]
      gcongr
      exact abs_arg_le_pi ζ
    have h4 := Real.abs_log_mul_self_lt ‖ζ‖ hn h1
    rw [abs_mul, abs_of_pos hn] at h4
    nlinarith [Real.pi_pos]
  have h3 := abs_le.1 h2
  have h4 : ‖ζ‖ ^ a = Real.exp ((a * log ζ).re) := by
    rw [re_ofReal_mul, log_re, Real.rpow_def_of_pos hn, mul_comm]
  have h5 : ‖ζ‖ ^ (-a) = Real.exp (-(a * log ζ).re) := by
    rw [re_ofReal_mul, log_re, Real.rpow_def_of_pos hn]; ring_nf
  constructor
  · rw [cpow_def_of_ne_zero h0, norm_exp, h4, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (log ζ * (ζ + a)).re = (ζ * log ζ).re + (a * log ζ).re := by
      rw [← add_re]; congr 1; ring
    linarith
  · rw [cpow_def_of_ne_zero h0, norm_exp, h5, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (log ζ * -(ζ + a)).re = -(ζ * log ζ).re - (a * log ζ).re := by
      rw [← neg_re, ← sub_re]; congr 1; ring
    linarith

private theorem dgD0_near_zero (h0 : 0 < α) :
    dgD0 α =O[𝓝[≠] 0] (fun ζ ↦ ‖ζ‖ ^ (α - 1 / 2)) ∧
    (fun ζ ↦ (dgD0 α ζ)⁻¹) =O[𝓝[≠] 0] (fun ζ ↦ ‖ζ‖ ^ (-(α - 1 / 2))) := by
  have hle : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hball : ∀ᶠ ζ : ℂ in 𝓝[≠] 0, ζ ≠ 0 ∧ ‖ζ‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, hle (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ζ h1 h2
    exact ⟨h1, (mem_ball_zero_iff.1 h2).le⟩
  have hα : ∀ m : ℕ, (α : ℂ) + 0 ≠ -m := by
    intro m h
    have h1 := congrArg re h
    simp at h1
    linarith [m.cast_nonneg (α := ℝ)]
  have hG : ContinuousAt (fun ζ : ℂ ↦ Gamma (α + ζ)) 0 :=
    ContinuousAt.comp (f := fun ζ : ℂ ↦ (α : ℂ) + ζ) (differentiableAt_Gamma _ hα).continuousAt
      (by fun_prop)
  have hG' : ContinuousAt (fun ζ : ℂ ↦ (Gamma (α + ζ))⁻¹) 0 := hG.inv₀ (Gamma_ne_zero hα)
  have hp : (fun ζ : ℂ ↦ ζ ^ (ζ + α - 1 / 2)) =O[𝓝[≠] 0] fun ζ ↦ ‖ζ‖ ^ (α - 1 / 2) := by
    refine IsBigO.of_bound (Real.exp (1 + π)) ?_
    filter_upwards [hball] with ζ h
    have h1 := (norm_cpow_near_zero (α - 1 / 2) h.1 h.2).1
    rw [Real.norm_of_nonneg (by positivity), add_sub_assoc]
    push_cast at h1
    exact h1
  have hq : (fun ζ : ℂ ↦ (ζ ^ (ζ + α - 1 / 2))⁻¹) =O[𝓝[≠] 0]
      fun ζ ↦ ‖ζ‖ ^ (-(α - 1 / 2)) := by
    refine IsBigO.of_bound (Real.exp (1 + π)) ?_
    filter_upwards [hball] with ζ h
    have h1 := (norm_cpow_near_zero (α - 1 / 2) h.1 h.2).2
    rw [Real.norm_of_nonneg (by positivity), ← cpow_neg, add_sub_assoc]
    push_cast at h1
    exact h1
  constructor
  · have h1 : (fun ζ : ℂ ↦ √(2 * π) / Gamma (α + ζ)) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) :=
      ((hG'.const_mul _).tendsto.mono_left hle).isBigO_one ℝ
    have h2 : (fun ζ : ℂ ↦ exp (-ζ)) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) :=
      (((by fun_prop : Continuous fun ζ : ℂ ↦ exp (-ζ)).tendsto 0).mono_left hle).isBigO_one ℝ
    exact ((h1.mul hp).mul h2).congr_right fun ζ ↦ by ring
  · have h1 : (fun ζ : ℂ ↦ (√(2 * π) / Gamma (α + ζ))⁻¹) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
      simp only [inv_div]
      exact ((hG.div_const _).tendsto.mono_left hle).isBigO_one ℝ
    have h2 : (fun ζ : ℂ ↦ (exp (-ζ))⁻¹) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
      simp only [← exp_neg, neg_neg]
      exact ((continuous_exp.tendsto 0).mono_left hle).isBigO_one ℝ
    refine ((h1.mul hq).mul h2).congr (fun ζ ↦ ?_) fun ζ ↦ by ring
    rw [dgD0, mul_inv, mul_inv]

private theorem rpow_isBigO {a b : ℝ} (h : b ≤ a) :
    (fun ζ : ℂ ↦ ‖ζ‖ ^ a) =O[𝓝[≠] 0] fun ζ ↦ ‖ζ‖ ^ b := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ζ h1 h2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 h1) (mem_ball_zero_iff.1 h2).le h

private theorem dgDiag_isBigO {d : ℂ → ℂ} {l : Filter ℂ} {g : ℂ → ℝ} (h1 : d =O[l] g)
    (h2 : (fun ζ ↦ (d ζ)⁻¹) =O[l] g) : (fun ζ ↦ dgDiag (d ζ)) =O[l] g := by
  refine isBigO_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact h1
  · exact isBigO_zero _ _
  · exact isBigO_zero _ _
  · exact h2

/-- **The behaviour at the origin.** -/
theorem dgPsi_isBigO_zero (h0 : 0 < α) (h1 : α < 1) (φ : ℝ) :
    dgPsi α φ =O[𝓝[≠] 0] fun ζ ↦ ‖ζ‖ ^ (-|α - 1 / 2|) := by
  have hA : (fun ζ ↦ dgDiag (dgD0 α ζ)) =O[𝓝[≠] 0] fun ζ ↦ ‖ζ‖ ^ (-|α - 1 / 2|) :=
    dgDiag_isBigO ((dgD0_near_zero h0).1.trans (rpow_isBigO (neg_abs_le _)))
      ((dgD0_near_zero h0).2.trans (rpow_isBigO (neg_le_neg (le_abs_self _))))
  have hneg : Tendsto (fun ζ : ℂ ↦ -ζ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_neg (G := ℂ)).tendsto 0
      rw [neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ h using neg_ne_zero.2 h
  have hB : (fun ζ ↦ dgDiag (dgDpm α ζ)) =O[𝓝[≠] 0] fun ζ ↦ ‖ζ‖ ^ (-|α - 1 / 2|) := by
    obtain ⟨b1, b2⟩ := dgD0_near_zero (α := 1 - α) (by linarith)
    have c1 := b1.comp_tendsto hneg
    have c2 := b2.comp_tendsto hneg
    simp only [Function.comp_def, norm_neg] at c1 c2
    push_cast at c1 c2
    refine dgDiag_isBigO ((c2.congr_left fun ζ ↦ (dgDpm_eq_inv _ ζ).symm).trans (rpow_isBigO ?_))
      ((c1.congr_left fun ζ ↦ ?_).trans (rpow_isBigO ?_))
    · linarith [neg_abs_le (α - 1 / 2)]
    · rw [dgDpm_eq_inv, inv_inv]
    · linarith [le_abs_self (α - 1 / 2)]
  obtain ⟨a, ha⟩ := hA.bound
  obtain ⟨b, hb⟩ := hB.bound
  refine IsBigO.of_bound (max a b) ?_
  filter_upwards [ha, hb] with ζ h2 h3
  rw [dgPsi]
  split_ifs
  · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-! ### The behaviour at infinity -/

theorem _root_.bernoulliFun_one_sub (k : ℕ) (x : ℝ) :
    bernoulliFun k (1 - x) = (-1) ^ k * bernoulliFun k x := by
  have h := congrArg (fun p ↦ (p.map (algebraMap ℚ ℝ)).eval x)
    (Polynomial.bernoulli_comp_one_sub_X k)
  simpa [bernoulliFun, Polynomial.map_comp] using h

theorem stirlingSum_one_sub (α : ℝ) (K : ℕ) (ζ : ℂ) :
    stirlingSum (1 - α) K (-ζ) = -stirlingSum α K ζ := by
  rw [stirlingSum, stirlingSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  rw [stirlingCoeff, stirlingCoeff, bernoulliFun_one_sub, inv_neg, neg_pow ζ⁻¹]
  push_cast
  rw [pow_add (-1 : ℂ) k 2, pow_succ (-1 : ℂ) k]
  linear_combination -((-1 : ℂ) ^ k * bernoulliFun (k + 2) α / ((k + 2) * (k + 1)) *
    ζ⁻¹ ^ (k + 1)) * h

private theorem dgD0_eq_exp (α : ℝ) {S : ℂ} {K : ℕ} (h0 : ζ ≠ 0)
    (h : Gamma (ζ + α) = (√(2 * π) : ℝ) * exp (stirlingMain α K ζ + S)) :
    dgD0 α ζ = exp (-stirlingSum α K ζ - S) := by
  rw [dgD0, add_comm (α : ℂ), h, cpow_def_of_ne_zero h0, div_mul_eq_div_div, div_self sqrt_ne,
    one_div, ← exp_neg, ← exp_add, ← exp_add, stirlingMain]
  congr 1; ring

/-- In every sector the solution is `exp (-∑ …)` up to an error of any order. -/
private theorem exists_dg_exponent (h0 : 0 < α) (h1 : α < 1) (hφ : π / 2 < φ) (hφ' : φ < π)
    (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → ∃ S : ℂ, ‖S‖ ≤ C / ‖ζ‖ ^ (K + 1) ∧
      dgPsi α φ ζ = dgDiag (exp (-stirlingSum α K ζ + S)) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC, h⟩ := exists_Gamma_stirling K (h := α) ⟨h0.le, h1.le⟩ hφ'
  obtain ⟨C', hC', h'⟩ := exists_Gamma_stirling K (h := 1 - α) ⟨by linarith, by linarith⟩
    (show π - φ < π by linarith)
  refine ⟨max C C', le_max_of_le_left hC, fun ζ hζ ↦ ?_⟩
  have hz : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [dgPsi]
  split_ifs with hk
  · obtain ⟨S, hS, hG⟩ := h ζ hζ hk.le
    refine ⟨-S, ?_, ?_⟩
    · rw [norm_neg]; exact hS.trans (by gcongr; exact le_max_left _ _)
    · rw [dgD0_eq_exp α hz hG, sub_eq_add_neg]
  · have harg : |arg (-ζ)| ≤ π - φ := by
      rw [not_lt, le_abs] at hk
      have h2 := neg_pi_lt_arg ζ
      have h3 := arg_le_pi ζ
      rcases hk with hk | hk
      · rcases h3.lt_or_eq with h3 | h3
        · rw [arg_neg_eq_arg_sub_pi_of_im_pos (im_pos_of_arg hz (by linarith) h3), abs_le]
          constructor <;> linarith
        · have h4 := arg_eq_pi_iff.1 h3
          have h5 : arg (-ζ) = 0 := arg_eq_zero_iff.2 ⟨by simp [h4.1.le], by simp [h4.2]⟩
          rw [h5, abs_zero]; linarith
      · rw [arg_neg_eq_arg_add_pi_of_im_neg (im_neg_of_arg hz (by linarith) h2), abs_le]
        constructor <;> linarith
    obtain ⟨S, hS, hG⟩ := h' (-ζ) (by rwa [norm_neg]) harg
    rw [norm_neg] at hS
    refine ⟨S, hS.trans (by gcongr; exact le_max_right _ _), ?_⟩
    have h2 := dgD0_eq_exp (1 - α) (neg_ne_zero.2 hz) hG
    push_cast at h2
    rw [dgDpm_eq_inv, h2, stirlingSum_one_sub, ← exp_neg]
    congr 2; ring

private theorem inv_pow_isBigO (K : ℕ) : (fun ζ : ℂ ↦ (‖ζ‖ ^ (K + 1))⁻¹) =O[cobounded ℂ]
    fun ζ ↦ ‖ζ‖ ^ (-(K + 1) : ℝ) := by
  refine IsBigO.of_bound 1 (.of_forall fun ζ ↦ ?_)
  rw [one_mul, Real.rpow_neg (norm_nonneg _)]
  exact_mod_cast le_rfl

theorem tendsto_stirlingSum (α : ℝ) (K : ℕ) :
    Tendsto (stirlingSum α K) (cobounded ℂ) (𝓝 0) := by
  have h2 := tendsto_finsetSum (Finset.range K) fun k _ ↦
    ((tendsto_inv₀_cobounded (α := ℂ)).pow (k + 1)).const_mul (stirlingCoeff α k : ℂ)
  have h3 : Tendsto (stirlingSum α K) (cobounded ℂ) _ := h2
  simpa only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    mul_zero, Finset.sum_const_zero] using h3

/-- **The expansion at infinity**, to every order, in exponential form. The error is uniform in all
directions, including the rays. -/
theorem dgPsi_expansion (h0 : 0 < α) (h1 : α < 1) (hφ : π / 2 < φ) (hφ' : φ < π) (K : ℕ) :
    (fun ζ ↦ dgPsi α φ ζ - dgDiag (exp (-stirlingSum α K ζ))) =O[cobounded ℂ]
      fun ζ ↦ ‖ζ‖ ^ (-(K + 1) : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_dg_exponent h0 h1 hφ hφ' K
  have key : ∀ᶠ ζ : ℂ in cobounded ℂ, ∃ S : ℂ, ‖S‖ ≤ C * (‖ζ‖ ^ (K + 1))⁻¹ ∧ ‖S‖ ≤ 1 ∧
      dgPsi α φ ζ = dgDiag (exp (-stirlingSum α K ζ + S)) := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (max 1 C)] with ζ hζ
    have h2 : 1 ≤ ‖ζ‖ := (le_max_left _ _).trans hζ
    obtain ⟨S, hS, hP⟩ := h ζ h2
    refine ⟨S, by rwa [← div_eq_mul_inv], hS.trans ?_, hP⟩
    rw [div_le_one (by positivity)]
    exact ((le_max_right _ _).trans hζ).trans (le_self_pow₀ h2 (by simp))
  have hb : ∀ σ : ℂ, (fun ζ ↦ exp (σ * stirlingSum α K ζ)) =O[cobounded ℂ] fun _ ↦ (1 : ℝ) :=
    fun σ ↦ ((continuous_exp.tendsto _).comp ((tendsto_stirlingSum α K).const_mul σ)).isBigO_one ℝ
  -- both entries
  have hmain : ∀ f : ℂ → ℂ, ∀ σ : ℂ, (∀ᶠ ζ : ℂ in cobounded ℂ, ∃ S : ℂ,
      ‖S‖ ≤ C * (‖ζ‖ ^ (K + 1))⁻¹ ∧ ‖S‖ ≤ 1 ∧ f ζ = exp (σ * stirlingSum α K ζ + S) -
        exp (σ * stirlingSum α K ζ)) → f =O[cobounded ℂ] fun ζ ↦ ‖ζ‖ ^ (-(K + 1) : ℝ) := by
    intro f σ hf
    have h3 : f =O[cobounded ℂ]
        fun ζ ↦ ‖exp (σ * stirlingSum α K ζ)‖ * (‖ζ‖ ^ (K + 1))⁻¹ := by
      refine IsBigO.of_bound (2 * C) ?_
      filter_upwards [hf] with ζ ⟨S, hS, hS1, hfz⟩
      rw [hfz, exp_add, ← mul_sub_one, norm_mul, Real.norm_of_nonneg (by positivity)]
      have h4 := norm_exp_sub_one_le hS1
      calc _ ≤ ‖exp (σ * stirlingSum α K ζ)‖ * (2 * (C * (‖ζ‖ ^ (K + 1))⁻¹)) := by
            gcongr; linarith
        _ = _ := by ring
    have h4 := h3.trans ((hb σ).norm_left.mul (inv_pow_isBigO K))
    simpa using h4
  refine isBigO_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · refine hmain _ (-1) ?_
    filter_upwards [key] with ζ ⟨S, hS, hS1, hP⟩
    exact ⟨S, hS, hS1, by simp [hP, dgDiag]⟩
  · refine (isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [key] with ζ ⟨S, _, _, hP⟩
    simp [hP, dgDiag]
  · refine (isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [key] with ζ ⟨S, _, _, hP⟩
    simp [hP, dgDiag]
  · refine hmain _ 1 ?_
    filter_upwards [key] with ζ ⟨S, hS, hS1, hP⟩
    refine ⟨-S, by rwa [norm_neg], by rwa [norm_neg], ?_⟩
    simp only [hP, dgDiag, ← exp_neg]
    simp
    ring_nf

/-! ### Uniqueness -/

private theorem zero_mem (hφ : π / 2 < φ) (hφ' : φ < π) : (0 : ℂ) ∈ (dgJumpData α φ).contour := by
  by_contra h
  exact ((dgAngle_isSectorAngles hφ hφ').mem_contour_compl (fun _ ↦ rfl)).1 h |>.1 rfl

private theorem weakSingularity (h0 : 0 < α) (h1 : α < 1) (hφ : π / 2 < φ) (hφ' : φ < π)
    {E : Type*} [NormedAddCommGroup E] {F : ℂ → E}
    (hF : F =O[𝓝[(dgJumpData α φ).contourᶜ] 0]
      fun ζ ↦ ‖ζ‖ ^ (-|α - 1 / 2|) * ‖ζ‖ ^ (-|α - 1 / 2|)) :
    HasWeakSingularity F (dgJumpData α φ).contour 0 := by
  have hd := (dgJumpData α φ).isPiecewiseLinear (dgAngle_isSectorAngles hφ hφ').disjoint
  have hb : |α - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hl : 𝓝[(dgJumpData α φ).contourᶜ] (0 : ℂ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun w hw h ↦ hw (h ▸ zero_mem hφ hφ')
  have h2 : (fun ζ : ℂ ↦ ‖ζ‖ ^ (-|α - 1 / 2|) * ‖ζ‖ ^ (-|α - 1 / 2|)) =o[𝓝[≠] 0]
      fun ζ ↦ (ζ - 0)⁻¹ := by
    refine IsLittleO.of_norm_right ((isLittleO_iff_tendsto' ?_).2 ?_)
    · filter_upwards [self_mem_nhdsWithin] with ζ h h'
      exact absurd (by simpa using h') h
    · have hp : 0 < 1 - 2 * |α - 1 / 2| := by linarith
      have h3 : Tendsto (fun ζ : ℂ ↦ ‖ζ‖ ^ (1 - 2 * |α - 1 / 2|)) (𝓝[≠] 0) (𝓝 0) := by
        have h4 := ((continuous_norm (E := ℂ)).rpow_const fun _ ↦ Or.inr hp.le).tendsto 0
        rw [norm_zero, Real.zero_rpow hp.ne'] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ h
      have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h
      rw [sub_zero, norm_inv, div_inv_eq_mul, ← Real.rpow_add hn, ← Real.rpow_add_one hn.ne']
      congr 1; ring
  have h3 := hF.trans_isLittleO (h2.mono hl)
  exact ⟨1, by simpa using h3.isBigO, _,
    mem_closure_iff_nhdsWithin_neBot.1 (hd.dense_compl 0), le_rfl, h3⟩

/-- The problem has at most one solution, and solutions have determinant one. -/
theorem dgRHP_admissible (h0 : 0 < α) (h1 : α < 1) (hφ : π / 2 < φ) (hφ' : φ < π) :
    (dgRHP α φ).Admissible where
  disjoint := (dgAngle_isSectorAngles hφ hφ').disjoint
  det_jump := by
    have hA := dgAngle_isSectorAngles hφ hφ'
    have hπ := Real.pi_pos
    intro j z hz
    have hz' := (Ray.mem_carrier_ofAngle (hA.mem j)).1 hz
    match j with
    | 0 =>
      have h2 : arg z = -φ := hz'.2
      exact det_dgDiag (one_sub_exp_lower_ne_zero α
        (im_neg_of_arg hz'.1 (by linarith) (by linarith)))
    | 1 =>
      have h2 : arg z = φ := hz'.2
      exact det_dgDiag (inv_ne_zero (one_sub_exp_upper_ne_zero α
        (im_pos_of_arg hz'.1 (by linarith) (by linarith))))
    | 2 => exact Matrix.det_one
  det_factor := .of_forall fun z ↦ by simp [dgRHP]
  tendsto_expansion := tendsto_const_nhds
  decay_pos := one_pos
  isLittleO_leftFactor := by
    have h1 := isLittleO_norm_rpow (a := 0) (b := 1) one_pos
      (l := (dgRHP α φ).atInfinity) inf_le_left
    simp only [Real.rpow_zero] at h1
    refine IsBigO.trans_isLittleO (g := fun _ ↦ (1 : ℝ)) ?_ h1
    exact isBigO_const_const (‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹‖) one_ne_zero _
  weak_det := by
    rintro Ψ h _ ⟨k, rfl⟩
    have e := isBigO_entry h
    simp only [Matrix.det_fin_two]
    exact weakSingularity h0 h1 hφ hφ' (((e 0 0).mul (e 1 1)).sub ((e 0 1).mul (e 1 0)))
  weak_mul_adjugate := by
    rintro Ψ Ψ' h h' _ ⟨k, rfl⟩
    have e := isBigO_entry h'
    refine weakSingularity h0 h1 hφ hφ' (h.mul (isBigO_matrix fun i j ↦ ?_))
    simp only [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    exacts [e 1 1, (e 0 1).neg_left, (e 1 0).neg_left, e 0 0]

/-! ### The main theorem -/

theorem dgPsi_isSolution (h0 : 0 < α) (h1 : α < 1) (hφ : π / 2 < φ) (hφ' : φ < π) :
    (dgRHP α φ).IsSolution (dgPsi α φ) where
  differentiableOn := by
    have hπ := Real.pi_pos
    refine (dgPsi_isSectorial α φ).differentiableOn (dgAngle_isSectorAngles hφ hφ')
      (fun _ ↦ rfl) fun k z hz hk ↦ ?_
    match k with
    | 0 =>
      have h2 : arg z < -φ := hk.2
      exact differentiableAt_diagPm h1 (neg_mem_slitPlane_of_arg (by linarith))
    | 1 =>
      have h2 : arg z < φ := hk.2
      exact differentiableAt_diag0 h0 (mem_slitPlane_of_arg hz (by linarith))
    | 2 =>
      have h2 : φ < arg z := hk.1
      exact differentiableAt_diagPm h1 (neg_mem_slitPlane_of_arg (by linarith))
  hasJump := dgPsi_hasJump h0 h1 hφ hφ'
  localBehavior := (dgPsi_isBigO_zero h0 h1 φ).mono
    (nhdsWithin_mono _ fun w hw h ↦ hw (h ▸ zero_mem hφ hφ'))
  isBigO := by
    have h := (dgPsi_expansion h0 h1 hφ hφ' 0).mono
      (inf_le_left : (dgRHP α φ).atInfinity ≤ cobounded ℂ)
    refine (h.congr_left fun z ↦ ?_).congr_right fun z ↦ ?_
    · have : dgDiag (exp (-stirlingSum α 0 z)) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [dgDiag, stirlingSum]
      simp [dgRHP, this]
    · simp [dgRHP]

/-- **Existence and uniqueness**, for `0 < α < 1` and `π/2 < φ < π`. -/
theorem dg_existsUnique (h0 : 0 < α) (h1 : α < 1) (hφ : π / 2 < φ) (hφ' : φ < π) :
    (dgRHP α φ).IsSolution (dgPsi α φ) ∧
      ∀ Ψ, (dgRHP α φ).IsSolution Ψ → ∀ ζ ∈ (dgRHP α φ).contourᶜ, Ψ ζ = dgPsi α φ ζ :=
  ⟨dgPsi_isSolution h0 h1 hφ hφ', fun _ hΨ ↦
    (dgRHP_admissible h0 h1 hφ hφ').unique hΨ (dgPsi_isSolution h0 h1 hφ hφ')⟩

/-- Every solution has determinant one. -/
theorem dg_det_eq_one (h0 : 0 < α) (h1 : α < 1) (hφ : π / 2 < φ) (hφ' : φ < π)
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : (dgRHP α φ).IsSolution Ψ) :
    ∀ ζ ∈ (dgRHP α φ).contourᶜ, (Ψ ζ).det = 1 :=
  (dgRHP_admissible h0 h1 hφ hφ').det_eq_one hΨ

end RiemannHilbert
