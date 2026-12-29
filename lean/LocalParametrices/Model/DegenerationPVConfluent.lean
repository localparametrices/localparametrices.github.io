module

public import LocalParametrices.Model.PainleveVSpecial
public import LocalParametrices.Model.ConfluentCHSolution
public import LocalParametrices.RiemannHilbert.Shift
public import LocalParametrices.RiemannHilbert.BoundedForm

/-!
# Painlevé V with `α₂ = β₂ = 0` is the confluent hypergeometric problem

If `α₂ = β₂ = 0`, the point `1` is not a singularity of the model problem of chapter 6: only the
lenses start there. For `s > 0` the solution is the confluent hypergeometric parametrix of
chapter 4 at `s (ζ + 1)`.

* `pvCHLeft`: the constant left factor `diag (d⁻¹, d) * !![0, 1; -1, 0]`, `d = s ^ β exp (i s / 2)`.
  The rotation is needed because the exponentials of the two chapters have opposite signs.
* `pvCHRight`: the piecewise constant right factor. It removes the lenses of chapter 4 and opens
  those of chapter 6 (`pvCHLens`).
* `pvConfluent_isSolution`: `pvCHLeft * chPsi (s (ζ + 1)) * pvCHRight` solves the problem.
* `pv_eq_chPsi`: every solution is equal to it.

The proof writes the solution as `G (log (ζ + 1))` times constant matrices, where `G` (`pvCHG`) is
entire. Near `-1` the quotient by the local form of chapter 6 has no jumps, and the behaviour of
`chPsi` at the origin shows that its singularity is removable.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

variable {α β ζ : ℂ} {s : ℝ}

/-! ### The data -/

/-- The parameters `α₁ = α`, `α₂ = 0`, `β₁ = β`, `β₂ = 0`. -/
def pvCHParam (α β : ℂ) : PVParam := ⟨α, 0, β, 0⟩

theorem pvCHParam_β : (pvCHParam α β).β = β := add_zero β

/-- The jump matrices for `α₂ = β₂ = 0`. -/
theorem pvCHParam_J (α β : ℂ) : (pvCHParam α β).J =
    ![!![1, -(exp (π * I * α))⁻¹; exp (π * I * α), 0], !![1, -(exp (π * I * α))⁻¹; 0, 1],
      !![1, exp (π * I * α) * (exp (2 * π * I * β))⁻¹; 0, 1],
      !![(exp (2 * π * I * β))⁻¹, 0; 0, exp (2 * π * I * β)],
      !![1, 0; -((exp (π * I * α))⁻¹ * (exp (2 * π * I * β))⁻¹), 1],
      !![1, 0; exp (π * I * α), 1]] := by
  have e1 : exp (π * I * (α - 2 * β)) = exp (π * I * α) * (exp (2 * π * I * β))⁻¹ := by
    rw [← exp_neg, ← exp_add]; congr 1; ring
  have e2 : exp (-(π * I * (α + 2 * β))) = (exp (π * I * α))⁻¹ * (exp (2 * π * I * β))⁻¹ := by
    rw [← exp_neg, ← exp_neg, ← exp_add]; congr 1; ring
  simp only [PVParam.J, pvCHParam, PVParam.α, PVParam.β, add_zero, sub_zero, mul_zero, exp_zero,
    e1, e2, exp_neg]

/-- The matrix on the right in the lenses of chapter 6. It is `1` outside the lenses. -/
noncomputable def pvCHLens (α β ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if |ζ.re| < 1 + |ζ.im| then
    if 0 < ζ.im then
      if arg (ζ + 1) < π / 2 then (pvCHParam α β).J 1 else ((pvCHParam α β).J 2)⁻¹
    else if ζ.im < 0 then
      if arg (ζ + 1) < -(π / 2) then (pvCHParam α β).J 4 else ((pvCHParam α β).J 5)⁻¹
    else 1
  else 1

/-- The piecewise constant right factor. The matrix `chConst α β k` removes the lenses of
chapter 4 from `chPsi`, and `pvCHLens` opens those of chapter 6. -/
noncomputable def pvCHRight (α β : ℂ) (s : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (chConst α β (chSector (s * (ζ + 1))))⁻¹ * chR * pvCHLens α β ζ

/-- The constant left factor `diag (d⁻¹, d) * chR⁻¹`, where `d = s ^ β exp (i s / 2)`. -/
noncomputable def pvCHLeft (β : ℂ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((s : ℂ) ^ β * exp (I * s / 2))⁻¹, 0; 0, (s : ℂ) ^ β * exp (I * s / 2)] * !![0, 1; -1, 0]

/-- **The solution**: the confluent hypergeometric parametrix at `s (ζ + 1)`. -/
noncomputable def pvCH (α β : ℂ) (s : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pvCHLeft β s * chPsi α β (s * (ζ + 1)) * pvCHRight α β s ζ

theorem det_chConst (α β : ℂ) (k : Fin 8) : (chConst α β k).det = 1 := by
  have h1 : chR.det = 1 := by simp [chR]
  have h2 : ∀ c, (chL c).det = 1 := fun c ↦ by simp [chL]
  fin_cases k <;> simp [chConst, Matrix.det_mul, det_chE, h1, h2]

/-- The lenses of chapter 4 disappear. -/
theorem pvCH_eq_sol (α β : ℂ) (s : ℝ) (ζ : ℂ) : pvCH α β s ζ = pvCHLeft β s *
    (endpointSol β α (-chC₁₂ α β) (-chC₂₁ α β) (s * (ζ + 1)) * endpointExp (-(s * (ζ + 1))) *
      chR) * pvCHLens α β ζ := by
  have h : IsUnit (chConst α β (chSector (s * (ζ + 1)))).det := by
    rw [det_chConst]; exact isUnit_one
  rw [pvCH, pvCHRight, chPsi]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (chConst _ _ _), Matrix.mul_nonsing_inv _ h, Matrix.one_mul]

/-! ### One entire function of the logarithm -/

/-- The solution near the positive axis, without its lenses, as a function of `ℓ = log (ζ + 1)`. -/
noncomputable def pvCHG (α β : ℂ) (s : ℝ) (ℓ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  endpointMid β α (-chC₁₂ α β) (-chC₂₁ α β) (ℓ + Real.log s) * endpointExp (-(s * exp ℓ)) * chR

theorem differentiable_pvCHG (α β : ℂ) (s : ℝ) : Differentiable ℂ (pvCHG α β s) := by
  have hF : ∀ κ ν, Differentiable ℂ (endpointF κ ν) := fun κ ν Λ ↦
    (hasDerivAt_endpointF κ ν Λ).differentiableAt
  have hG : ∀ κ ν, Differentiable ℂ (endpointG κ ν) := fun κ ν Λ ↦
    (hasDerivAt_endpointG κ ν Λ).differentiableAt
  have h1 : Differentiable ℂ (endpointMid β α (-chC₁₂ α β) (-chC₂₁ α β)) := by
    intro ℓ
    rw [← differentiableWithinAt_univ]
    refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
      DifferentiableAt.differentiableWithinAt ?_
    have a1 := (hF β α).comp (differentiable_id.add_const (π * I / 2))
    have a2 := (hG β α).comp (differentiable_id.add_const (π * I / 2))
    have a3 := (hF (-β) α).comp (differentiable_id.sub_const (π * I / 2))
    have a4 := (hG (-β) α).comp (differentiable_id.sub_const (π * I / 2))
    match i, j with
    | 0, 0 => exact (a1.const_mul _) ℓ
    | 1, 0 => exact ((a2.const_mul _).const_mul _) ℓ
    | 0, 1 => exact ((a4.const_mul _).const_mul _) ℓ
    | 1, 1 => exact (a3.const_mul _) ℓ
  have h2 : Differentiable ℂ fun ℓ ↦ endpointExp (-(s * exp ℓ)) :=
    differentiable_endpointExp.comp (by fun_prop)
  exact ((h1.comp (differentiable_id.add_const _)).mul h2).mul_const _

/-- The matrices of the four sectors at `-1`: `(J₄ J₅)⁻¹, J₅⁻¹, J₁, J₁ J₂`. -/
noncomputable def pvCHConn (α β : ℂ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; chSm α β, 1], !![1, 0; -exp (π * I * α), 1], !![1, -(exp (π * I * α))⁻¹; 0, 1],
    !![1, -chSp α β; 0, 1]]

theorem chSp_eq (α β : ℂ) : chSp α β =
    (exp (π * I * α))⁻¹ - exp (π * I * α) * (exp (2 * π * I * β))⁻¹ := by
  rw [chSp, exp_neg, exp_neg]

theorem chSm_eq (α β : ℂ) : chSm α β =
    (exp (π * I * α))⁻¹ * (exp (2 * π * I * β))⁻¹ - exp (π * I * α) := by
  rw [chSm, exp_neg, exp_neg]

theorem pvCHConn_succ (α β : ℂ) (j : Fin 3) : pvCHConn α β j.succ =
    pvCHConn α β j.castSucc * (pvCHParam α β).jumpLeft j.castSucc := by
  have h0 : exp (π * I * α) ≠ 0 := exp_ne_zero _
  match j with
  | 0 =>
    change !![1, 0; -exp (π * I * α), 1] = !![1, 0; chSm α β, 1] * (pvCHParam α β).J 4
    rw [pvCHParam_J, chSm_eq]
    simp only [Matrix.cons_val, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  | 1 =>
    change !![1, -(exp (π * I * α))⁻¹; 0, 1] = !![1, 0; -exp (π * I * α), 1] * (pvCHParam α β).J 0
    rw [pvCHParam_J]
    simp only [Matrix.cons_val, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h0]
  | 2 =>
    change !![1, -chSp α β; 0, 1] = !![1, -(exp (π * I * α))⁻¹; 0, 1] * (pvCHParam α β).J 2
    rw [pvCHParam_J, chSp_eq]
    simp only [Matrix.cons_val, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring

theorem chR_mul_lower (c : ℂ) : chR * !![1, 0; c, 1] = !![1, -c; 0, 1] * chR := by
  rw [chR, Matrix.mul_fin_two, Matrix.mul_fin_two]; simp

theorem chR_mul_upper (c : ℂ) : chR * !![1, c; 0, 1] = !![1, 0; -c, 1] * chR := by
  rw [chR, Matrix.mul_fin_two, Matrix.mul_fin_two]; simp

private theorem exp_shift_log (hs : 0 < s) (ℓ : ℂ) :
    exp (ℓ + Real.log s) = s * exp ℓ := by
  rw [exp_add, ← ofReal_exp, Real.exp_log hs, mul_comm]

/-- The formula in the third quadrant. -/
theorem pvCHG_low (h : CHParam α β) (hs : 0 < s) (ℓ : ℂ) :
    endpointLow β α (-chC₁₂ α β) (-chC₂₁ α β) (ℓ + Real.log s) * endpointExp (-(s * exp ℓ)) *
      chR = pvCHG α β s ℓ * pvCHConn α β 0 := by
  have h1 := endpointMid_eq (ch_conn h) (ℓ + Real.log s)
  rw [exp_shift_log hs] at h1
  change _ = _ * !![1, 0; chSm α β, 1]
  rw [pvCHG, h1, Matrix.mul_assoc _ chR, chR_mul_lower, Matrix.mul_assoc _ _ (endpointExp _),
    ch_conj_lower]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc !![1, chSm α β; 0, 1], Matrix.mul_fin_two]
  congr 2
  rw [show !![1 * 1 + chSm α β * 0, 1 * -chSm α β + chSm α β * 1; 0 * 1 + 1 * 0,
    0 * -chSm α β + 1 * 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ) by
      rw [Matrix.one_fin_two]; simp, Matrix.one_mul]

/-- The formula in the second quadrant. -/
theorem pvCHG_up (h : CHParam α β) (hs : 0 < s) (ℓ : ℂ) :
    endpointUp β α (-chC₁₂ α β) (-chC₂₁ α β) (ℓ + Real.log s) * endpointExp (-(s * exp ℓ)) *
      chR = pvCHG α β s ℓ * pvCHConn α β 3 := by
  have h1 := endpointUp_eq (ch_conn h) (ℓ + Real.log s)
  rw [exp_shift_log hs] at h1
  change _ = _ * !![1, -chSp α β; 0, 1]
  rw [pvCHG, h1, Matrix.mul_assoc _ chR, chR_mul_upper, neg_neg, Matrix.mul_assoc _ _
    (endpointExp _), ch_conj_upper]
  simp only [Matrix.mul_assoc]

/-- Going around `-1`. -/
theorem pvCHG_cut (h : CHParam α β) (hs : 0 < s) (ℓ : ℂ) :
    pvCHG α β s (ℓ - 2 * π * I) * pvCHConn α β 0 =
      pvCHG α β s ℓ * pvCHConn α β 3 * (pvCHParam α β).jumpLeft 3 := by
  have e : exp (ℓ - 2 * π * I) = exp ℓ := by rw [exp_sub, exp_two_pi_mul_I, div_one]
  rw [← pvCHG_low h hs, ← pvCHG_up h hs, e,
    show ℓ - 2 * π * I + Real.log s = ℓ + Real.log s - 2 * π * I by ring, endpointLow_eq,
    Matrix.mul_assoc (endpointUp _ _ _ _ _), ch_conj_diag]
  simp only [Matrix.mul_assoc]
  congr 2
  change _ = chR * (pvCHParam α β).J 3
  rw [pvCHParam_J, chR]
  simp only [Matrix.cons_val, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [exp_neg]

/-- The solution near `-1`, in the variable `ξ = ζ + 1`, without the left factor. -/
noncomputable def pvCHNear (α β : ℂ) (s : ℝ) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  sectorForm pvAngleLeft (pvCHG α β s) (pvCHConn α β)

theorem pvCHNear_hasJump (h : CHParam α β) (hs : 0 < s) :
    (rayJumpData pvAngleLeft (pvCHParam α β).jumpLeft).HasJump (pvCHNear α β s) :=
  sectorForm_hasJump pvAngleLeft_sector (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (differentiable_pvCHG α β s).continuous (pvCHConn_succ α β) (pvCHG_cut h hs)

theorem pvCHNear_differentiableOn (α β : ℂ) (s : ℝ) : DifferentiableOn ℂ (pvCHNear α β s)
    (rayJumpData pvAngleLeft (pvCHParam α β).jumpLeft).contourᶜ := by
  refine (sectorForm_isSectorial pvAngleLeft_sector _ _).differentiableOn pvAngleLeft_sector
    (fun _ ↦ rfl) fun k z h0 hk ↦ ?_
  have hz : z ∈ slitPlane :=
    mem_slitPlane_iff_arg.2 ⟨(hk.2.trans_le (pvAngleLeft_sector.mem k).2).ne, h0⟩
  exact ((differentiable_pvCHG α β s _).comp z (differentiableAt_log hz)).mul_const _

/-- The factor on the right of `pvCHG`. -/
noncomputable def pvCHFactor (α β ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if arg (ζ + 1) < -(π / 2) then pvCHConn α β 0
    else if arg (ζ + 1) < π / 2 then 1 else pvCHConn α β 3) * pvCHLens α β ζ

/-- The solution in terms of one entire function of `log (ζ + 1)`. -/
theorem pvCH_eq (h : CHParam α β) (hs : 0 < s) (h0 : ζ + 1 ≠ 0) :
    pvCH α β s ζ = pvCHLeft β s * (pvCHG α β s (log (ζ + 1)) * pvCHFactor α β ζ) := by
  have hl : log (s * (ζ + 1)) = log (ζ + 1) + Real.log s := by
    rw [log_ofReal_mul hs h0, add_comm]
  have e : (s : ℂ) * (ζ + 1) = s * exp (log (ζ + 1)) := by rw [exp_log h0]
  rw [pvCH_eq_sol, Matrix.mul_assoc]
  congr 1
  rw [pvCHFactor, ← Matrix.mul_assoc]
  congr 1
  rw [endpointSol, arg_ofReal_mul hs, hl]
  split_ifs
  · rw [e, pvCHG_low h hs]
  · rw [e, Matrix.mul_one, pvCHG]
  · rw [e, pvCHG_up h hs]

/-! ### The regions -/

private theorem im_sub_re' {ξ : ℂ} : ξ.im - ξ.re = √2 * ‖ξ‖ * Real.sin (arg ξ - π / 4) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination (-(1 / 2) * (‖ξ‖ * Real.sin (arg ξ) - ‖ξ‖ * Real.cos (arg ξ))) * h2 -
    norm_mul_sin_arg ξ + norm_mul_cos_arg ξ

private theorem im_add_re' {ξ : ℂ} : ξ.im + ξ.re = √2 * ‖ξ‖ * Real.sin (arg ξ + π / 4) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination (-(1 / 2) * (‖ξ‖ * Real.sin (arg ξ) + ‖ξ‖ * Real.cos (arg ξ))) * h2 -
    norm_mul_sin_arg ξ - norm_mul_cos_arg ξ

private theorem sin_neg_of {x : ℝ} (h : π < x) (h' : x < 2 * π) : Real.sin x < 0 := by
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

private theorem sin_pos_of {x : ℝ} (h : -(2 * π) < x) (h' : x < -π) : 0 < Real.sin x := by
  rw [← Real.sin_add_two_pi]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

theorem pvCHLens_outer (h : 1 + |ζ.im| ≤ |ζ.re|) : pvCHLens α β ζ = 1 := by
  rw [pvCHLens, ite_eq_right h.not_gt]

theorem pvCHLens_upper (h : 0 < ζ.im) (h1 : |ζ.re| < 1 + ζ.im) : pvCHLens α β ζ =
    if arg (ζ + 1) < π / 2 then (pvCHParam α β).J 1 else ((pvCHParam α β).J 2)⁻¹ := by
  rw [pvCHLens, ite_eq_left (by rwa [abs_of_pos h]), ite_eq_left h]

theorem pvCHLens_lower (h : ζ.im < 0) (h1 : |ζ.re| < 1 - ζ.im) : pvCHLens α β ζ =
    if arg (ζ + 1) < -(π / 2) then (pvCHParam α β).J 4 else ((pvCHParam α β).J 5)⁻¹ := by
  rw [pvCHLens, ite_eq_left (by rwa [abs_of_neg h, ← sub_eq_add_neg]), ite_eq_right h.not_gt,
    ite_eq_left h]

theorem pvCH_J_one (α β : ℂ) : (pvCHParam α β).J 1 = pvCHConn α β 2 := by
  rw [pvCHParam_J]; rfl

theorem pvCH_J_five (α β : ℂ) : ((pvCHParam α β).J 5)⁻¹ = pvCHConn α β 1 := by
  rw [inv_eq_of_det_one (det_pvJ 5), pvCHParam_J]
  simp [pvCHConn]

/-- For `Re ζ < 1` the factor is constant in the four sectors at `-1`. -/
theorem pvCHFactor_left {k : Fin 4} (hre : ζ.re < 1) (h1 : ζ + 1 ≠ 0)
    (hk : arg (ζ + 1) ∈ Ioo (sectorLo pvAngleLeft k) (pvAngleLeft k)) :
    pvCHFactor α β ζ = pvCHConn α β k := by
  have hπ := Real.pi_pos
  have e1 := im_sub_re' (ξ := ζ + 1)
  have e2 := im_add_re' (ξ := ζ + 1)
  have e3 := norm_mul_sin_arg (ζ + 1)
  have hn : 0 < ‖ζ + 1‖ := norm_pos_iff.2 h1
  have hn2 : 0 < √2 * ‖ζ + 1‖ := by positivity
  simp only [add_re, add_im, one_re, one_im, add_zero] at e1 e2 e3
  match k with
  | 0 =>
    obtain ⟨h3, h4⟩ : -π < arg (ζ + 1) ∧ arg (ζ + 1) < -(3 * π / 4) := hk
    have h5 := mul_neg_of_pos_of_neg hn (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h3)
    have h6 := mul_pos hn2 (sin_pos_of (x := arg (ζ + 1) - π / 4) (by linarith) (by linarith))
    rw [pvCHFactor, ite_eq_left (by linarith), pvCHLens_outer, Matrix.mul_one]
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  | 1 =>
    obtain ⟨h3, h4⟩ : -(3 * π / 4) < arg (ζ + 1) ∧ arg (ζ + 1) < 0 := hk
    have h5 := mul_neg_of_pos_of_neg hn (Real.sin_neg_of_neg_of_neg_pi_lt h4 (by linarith))
    have h6 := mul_neg_of_pos_of_neg hn2 (Real.sin_neg_of_neg_of_neg_pi_lt
      (x := arg (ζ + 1) - π / 4) (by linarith) (by linarith))
    rw [pvCHFactor, pvCHLens_lower (by linarith) (by rw [abs_lt]; constructor <;> linarith)]
    by_cases h7 : arg (ζ + 1) < -(π / 2)
    · rw [ite_eq_left h7, ite_eq_left h7]
      exact (pvCHConn_succ α β 0).symm
    · rw [ite_eq_right h7, ite_eq_right h7, ite_eq_left (by linarith), Matrix.one_mul, pvCH_J_five]
  | 2 =>
    obtain ⟨h3, h4⟩ : 0 < arg (ζ + 1) ∧ arg (ζ + 1) < 3 * π / 4 := hk
    have h5 := mul_pos hn (Real.sin_pos_of_pos_of_lt_pi h3 (by linarith))
    have h6 := mul_pos hn2 (Real.sin_pos_of_pos_of_lt_pi (x := arg (ζ + 1) + π / 4)
      (by linarith) (by linarith))
    rw [pvCHFactor, pvCHLens_upper (by linarith) (by rw [abs_lt]; constructor <;> linarith),
      ite_eq_right (by linarith)]
    by_cases h7 : arg (ζ + 1) < π / 2
    · rw [ite_eq_left h7, ite_eq_left h7, Matrix.one_mul, pvCH_J_one]
    · rw [ite_eq_right h7, ite_eq_right h7, show pvCHConn α β 3 = pvCHConn α β 2 *
        (pvCHParam α β).J 2 from pvCHConn_succ α β 2, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_det_pvJ 2), Matrix.mul_one]
  | 3 =>
    obtain ⟨h3, h4⟩ : 3 * π / 4 < arg (ζ + 1) ∧ arg (ζ + 1) < π := hk
    have h5 := mul_pos hn (Real.sin_pos_of_pos_of_lt_pi (by linarith) h4)
    have h6 := mul_neg_of_pos_of_neg hn2 (sin_neg_of (x := arg (ζ + 1) + π / 4)
      (by linarith) (by linarith))
    rw [pvCHFactor, ite_eq_right (by linarith), ite_eq_right (by linarith), pvCHLens_outer,
      Matrix.mul_one]
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith

/-- The matrices of the three sectors at `1`: `J₅⁻¹, 1, J₁`. -/
noncomputable def pvCHConnR (α β : ℂ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![((pvCHParam α β).J 5)⁻¹, 1, (pvCHParam α β).J 1]

theorem pvCHFactor_eq_lens (hre : -1 < ζ.re) : pvCHFactor α β ζ = pvCHLens α β ζ := by
  have h : 0 < (ζ + 1).re := by simp; linarith
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h))
  rw [pvCHFactor, ite_eq_right (by linarith), ite_eq_left h2, Matrix.one_mul]

/-- For `Re ζ > -1` the factor is constant in the three sectors at `1`. -/
theorem pvCHFactor_right {k : Fin 3} (hre : -1 < ζ.re) (h1 : ζ - 1 ≠ 0)
    (hk : arg (ζ - 1) ∈ Ioo (sectorLo pvAngleRight k) (pvAngleRight k)) :
    pvCHFactor α β ζ = pvCHConnR α β k := by
  have hπ := Real.pi_pos
  rw [pvCHFactor_eq_lens hre]
  have h : 0 < (ζ + 1).re := by simp; linarith
  obtain ⟨h8, h9⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h))
  have e1 := im_sub_re' (ξ := ζ - 1)
  have e2 := im_add_re' (ξ := ζ - 1)
  have e3 := norm_mul_sin_arg (ζ - 1)
  have hn : 0 < ‖ζ - 1‖ := norm_pos_iff.2 h1
  have hn2 : 0 < √2 * ‖ζ - 1‖ := by positivity
  simp only [sub_re, sub_im, one_re, one_im, sub_zero] at e1 e2 e3
  generalize arg (ζ - 1) = x at e1 e2 e3 hk
  match k with
  | 0 =>
    obtain ⟨h3, h4⟩ : -π < x ∧ x < -(π / 4) := hk
    have h5 := mul_neg_of_pos_of_neg hn (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h3)
    have h6 := mul_neg_of_pos_of_neg hn2 (Real.sin_neg_of_neg_of_neg_pi_lt (x := x + π / 4)
      (by linarith) (by linarith))
    rw [pvCHLens_lower (by linarith) (by rw [abs_lt]; constructor <;> linarith),
      ite_eq_right (by linarith)]
    rfl
  | 1 =>
    obtain ⟨h3, h4⟩ : -(π / 4) < x ∧ x < π / 4 := hk
    have h5 := mul_pos hn2 (Real.sin_pos_of_pos_of_lt_pi (x := x + π / 4)
      (by linarith) (by linarith))
    have h6 := mul_neg_of_pos_of_neg hn2 (Real.sin_neg_of_neg_of_neg_pi_lt (x := x - π / 4)
      (by linarith) (by linarith))
    rw [pvCHLens_outer]
    · rfl
    · rw [abs_of_pos (by linarith : 0 < ζ.re), ← le_sub_iff_add_le', abs_le]
      constructor <;> linarith
  | 2 =>
    obtain ⟨h3, h4⟩ : π / 4 < x ∧ x < π := hk
    have h5 := mul_pos hn (Real.sin_pos_of_pos_of_lt_pi (by linarith) h4)
    have h6 := mul_pos hn2 (Real.sin_pos_of_pos_of_lt_pi (x := x - π / 4)
      (by linarith) (by linarith))
    rw [pvCHLens_upper (by linarith) (by rw [abs_lt]; constructor <;> linarith), ite_eq_left h9]
    rfl

/-- The solution for `Re ζ < 1`. -/
theorem pvCH_eq_near (h : CHParam α β) (hs : 0 < s)
    (hζ : ζ ∈ (pvJumpData (pvCHParam α β)).contourᶜ) (hre : ζ.re < 1) :
    pvCH α β s ζ = pvCHLeft β s * pvCHNear α β s (ζ - (-1)) := by
  obtain ⟨h1, k, hk⟩ := pvAngleLeft_sector.exists_sector (fun _ ↦ rfl) (pv_mem_left hζ)
  rw [pvCHNear, sectorForm_isSectorial pvAngleLeft_sector _ _ k _ h1 hk]
  rw [sub_neg_eq_add] at h1 hk ⊢
  rw [pvCH_eq h hs h1, pvCHFactor_left hre h1 hk]

/-- The right factor for `Re ζ > -1`, in the variable `ζ - 1`. -/
noncomputable def pvCHFar (α β : ℂ) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  sectorForm pvAngleRight (fun _ ↦ 1) (pvCHConnR α β)

/-- The solution for `Re ζ > -1`. -/
theorem pvCH_eq_far (h : CHParam α β) (hs : 0 < s)
    (hζ : ζ ∈ (pvJumpData (pvCHParam α β)).contourᶜ) (hre : -1 < ζ.re) : pvCH α β s ζ =
      pvCHLeft β s * pvCHG α β s (log (ζ + 1)) * pvCHFar α β (ζ - 1) := by
  obtain ⟨h1, k, hk⟩ := pvAngleRight_sector.exists_sector (fun _ ↦ rfl) (pv_mem_right hζ)
  rw [pvCHFar, sectorForm_isSectorial pvAngleRight_sector _ _ k _ h1 hk]
  have h0 := (pv_notMem (k := 0) hζ).1
  rw [show pvBase 0 = -1 from rfl, sub_neg_eq_add] at h0
  rw [pvCH_eq h hs h0, pvCHFactor_right hre h1 hk]
  beta_reduce
  rw [Matrix.one_mul, Matrix.mul_assoc]

theorem pvCHFar_hasJump (α β : ℂ) :
    (rayJumpData pvAngleRight (pvCHParam α β).jumpRight).HasJump (pvCHFar α β) := by
  have h5 := isUnit_det_pvJ (q := pvCHParam α β) 5
  refine sectorForm_hasJump pvAngleRight_sector (fun _ ↦ rfl) (fun _ _ ↦ rfl) continuous_const
    (fun j ↦ ?_) fun ℓ ↦ ?_
  · match j with
    | 0 => exact (Matrix.nonsing_inv_mul _ h5).symm
    | 1 => exact (Matrix.one_mul _).symm
  · rw [Matrix.one_mul, Matrix.one_mul]
    change ((pvCHParam α β).J 5)⁻¹ = (pvCHParam α β).J 1 * ((pvCHParam α β).J 0)⁻¹
    have e : (pvCHParam α β).J 0 = (pvCHParam α β).J 5 * (pvCHParam α β).J 1 := by
      rw [pvCHParam_J]
      simp only [Matrix.cons_val, Matrix.mul_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [e, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_pvJ 1), Matrix.one_mul]

/-! ### Analyticity and jumps -/

private theorem continuousAt_pvCHG_log (α β : ℂ) (s : ℝ) (h : ζ + 1 ∈ slitPlane) :
    DifferentiableAt ℂ (fun w ↦ pvCHG α β s (log (w + 1))) ζ :=
  (differentiable_pvCHG α β s _).comp ζ
    ((differentiableAt_log h).comp ζ (differentiableAt_id.add_const 1))

private theorem mem_slit_of_re (h : -1 < ζ.re) : ζ + 1 ∈ slitPlane :=
  Or.inl (by simp; linarith)

theorem pvCH_differentiableOn (h : CHParam α β) (hs : 0 < s) :
    DifferentiableOn ℂ (pvCH α β s) (pvJumpData (pvCHParam α β)).contourᶜ := by
  intro ζ hζ
  have ho : IsOpen (pvJumpData (pvCHParam α β)).contourᶜ :=
    pv_isPiecewiseLinear.isClosed.isOpen_compl
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_or_ge ζ.re 1 with h1 | h1
  · have h2 : DifferentiableAt ℂ (pvCHNear α β s) (ζ - (-1)) :=
      (pvCHNear_differentiableOn α β s).differentiableAt
        ((JumpData.isPiecewiseLinear _ pvAngleLeft_sector.disjoint).isClosed.isOpen_compl.mem_nhds
          (pv_mem_left hζ))
    refine (((h2.comp ζ (differentiableAt_id.sub_const (-1)))).const_mul
      (pvCHLeft β s)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hζ, continuous_re.continuousAt.eventually_lt_const h1] with w hw hw1
    exact pvCH_eq_near h hs hw hw1
  · have h1 : -1 < ζ.re := by linarith
    obtain ⟨h0, k, hk⟩ := pvAngleRight_sector.exists_sector (fun _ ↦ rfl) (pv_mem_right hζ)
    refine (((continuousAt_pvCHG_log α β s (mem_slit_of_re h1)).const_mul (pvCHLeft β s)).mul_const
      (pvCHConnR α β k)).congr_of_eventuallyEq ?_
    have h3 : Tendsto (fun w : ℂ ↦ w - 1) (𝓝 ζ) (𝓝 (ζ - 1)) :=
      (continuous_id.sub continuous_const).tendsto ζ
    filter_upwards [ho.mem_nhds hζ, continuous_re.continuousAt.eventually_const_lt h1,
      h3.eventually (eventually_arg_mem (pvAngleRight_sector.mem k).2 h0 hk)] with w hw hw1 hw2
    rw [pvCH_eq_far h hs hw hw1, pvCHFar,
      sectorForm_isSectorial pvAngleRight_sector _ _ k _ hw2.1 hw2.2]
    beta_reduce
    rw [Matrix.one_mul]

/-- Near an inner point of a ray, both sides are off the contour. -/
private theorem side_notMem {q : PVParam} {k : Fin 6} {z : ℂ} (hz : z ∈ (pvRay k).carrier)
    (hzb : z ∉ (pvJumpData q).basePoints) : ∀ᶠ w in 𝓝 z,
      (w ∈ (pvRay k).right ∨ w ∈ (pvRay k).left) → w ∈ (pvJumpData q).contourᶜ := by
  filter_upwards [(pvJumpData q).eventually_mem_carrier pv_disjoint hz hzb] with w hw hw1 hw2
  have h3 := ((pvRay k).mem_carrier_iff.1 (hw hw2)).2
  rcases hw1 with h4 | h4
  · have h4 : ((w - _) * conj _).im < 0 := h4
    rw [h3] at h4; exact lt_irrefl _ h4
  · have h4 : 0 < ((w - _) * conj _).im := h4
    rw [h3] at h4; exact lt_irrefl _ h4

/-- Translation of the boundary values. -/
private theorem boundary_shift {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {b z : ℂ} {θ : ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℂ} :
    (HasBoundaryValue f (Ray.ofAngle θ).right (z - b) A →
      HasBoundaryValue (fun w ↦ f (w - b)) (Ray.ofAngleAt b θ).right z A) ∧
    (HasBoundaryValue f (Ray.ofAngle θ).left (z - b) A →
      HasBoundaryValue (fun w ↦ f (w - b)) (Ray.ofAngleAt b θ).left z A) := by
  have h1 : Tendsto (fun w : ℂ ↦ w - b) (𝓝 z) (𝓝 (z - b)) :=
    (continuous_id.sub continuous_const).tendsto z
  constructor <;> intro h <;> refine Tendsto.comp h (tendsto_nhdsWithin_iff.2
    ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩) <;> filter_upwards [self_mem_nhdsWithin] with w hw
  · change ((w - b - 0) * conj _).im < 0
    rw [sub_zero]; exact hw
  · change 0 < ((w - b - 0) * conj _).im
    rw [sub_zero]; exact hw

/-- The jumps on the rays from `-1`. -/
private theorem jump_near (h : CHParam α β) (hs : 0 < s) {k : Fin 6} (j : Fin 4) {z : ℂ}
    (hb : pvRay k = Ray.ofAngleAt (-1) (pvAngleLeft j)) (hre : z.re < 1)
    (hz : z ∈ (pvRay k).carrier) (hzb : z ∉ (pvJumpData (pvCHParam α β)).basePoints) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, HasBoundaryValue (pvCH α β s) (pvRay k).right z A ∧
      HasBoundaryValue (pvCH α β s) (pvRay k).left z (A * (pvCHParam α β).jumpLeft j) := by
  have hz' : z - (-1) ∈ (Ray.ofAngle (pvAngleLeft j)).carrier := by
    rw [hb] at hz; exact Ray.mem_ofAngleAt.1 hz
  obtain ⟨A, h1, h2⟩ := pvCHNear_hasJump h hs j _ hz'
    (JumpData.notMem_basePoints _ (fun _ ↦ rfl) hz')
  have h3 := side_notMem hz hzb
  have h4 : ∀ᶠ w : ℂ in 𝓝 z, w.re < 1 := continuous_re.continuousAt.eventually_lt_const hre
  refine ⟨pvCHLeft β s * A, ?_, ?_⟩
  · have h5 := (boundary_shift.1 h1).const_mul (pvCHLeft β s)
    rw [← hb] at h5
    refine h5.congr' ?_
    filter_upwards [nhdsWithin_le_nhds h3, nhdsWithin_le_nhds h4, self_mem_nhdsWithin]
      with w h6 h7 h8 using (pvCH_eq_near h hs (h6 (Or.inl h8)) h7).symm
  · have h5 := (boundary_shift.2 h2).const_mul (pvCHLeft β s)
    rw [← hb] at h5
    rw [Matrix.mul_assoc]
    refine h5.congr' ?_
    filter_upwards [nhdsWithin_le_nhds h3, nhdsWithin_le_nhds h4, self_mem_nhdsWithin]
      with w h6 h7 h8 using (pvCH_eq_near h hs (h6 (Or.inr h8)) h7).symm

/-- The jumps on the rays from `1`. -/
private theorem jump_far (h : CHParam α β) (hs : 0 < s) {k : Fin 6} (j : Fin 3) {z : ℂ}
    (hb : pvRay k = Ray.ofAngleAt 1 (pvAngleRight j)) (hre : -1 < z.re)
    (hz : z ∈ (pvRay k).carrier) (hzb : z ∉ (pvJumpData (pvCHParam α β)).basePoints) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, HasBoundaryValue (pvCH α β s) (pvRay k).right z A ∧
      HasBoundaryValue (pvCH α β s) (pvRay k).left z (A * (pvCHParam α β).jumpRight j) := by
  have hz' : z - 1 ∈ (Ray.ofAngle (pvAngleRight j)).carrier := by
    rw [hb] at hz; exact Ray.mem_ofAngleAt.1 hz
  obtain ⟨A, h1, h2⟩ := pvCHFar_hasJump α β j _ hz'
    (JumpData.notMem_basePoints _ (fun _ ↦ rfl) hz')
  have h3 := side_notMem hz hzb
  have h4 : ∀ᶠ w : ℂ in 𝓝 z, -1 < w.re := continuous_re.continuousAt.eventually_const_lt hre
  have hG : ∀ S, Tendsto (fun w ↦ pvCHLeft β s * pvCHG α β s (log (w + 1))) (𝓝[S] z)
      (𝓝 (pvCHLeft β s * pvCHG α β s (log (z + 1)))) := fun S ↦
    ((continuousAt_pvCHG_log α β s (mem_slit_of_re hre)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).const_mul _
  refine ⟨pvCHLeft β s * pvCHG α β s (log (z + 1)) * A, ?_, ?_⟩
  · have h5 := boundary_shift.1 h1
    rw [← hb] at h5
    refine ((hG _).mul h5).congr' ?_
    filter_upwards [nhdsWithin_le_nhds h3, nhdsWithin_le_nhds h4, self_mem_nhdsWithin]
      with w h6 h7 h8 using (pvCH_eq_far h hs (h6 (Or.inl h8)) h7).symm
  · have h5 := boundary_shift.2 h2
    rw [← hb] at h5
    rw [Matrix.mul_assoc]
    refine ((hG _).mul h5).congr' ?_
    filter_upwards [nhdsWithin_le_nhds h3, nhdsWithin_le_nhds h4, self_mem_nhdsWithin]
      with w h6 h7 h8 using (pvCH_eq_far h hs (h6 (Or.inr h8)) h7).symm

theorem pvCH_hasJump (h : CHParam α β) (hs : 0 < s) :
    (pvJumpData (pvCHParam α β)).HasJump (pvCH α β s) := by
  have hπ := Real.pi_pos
  intro k z hz hzb
  have hpos := pvRay_position hz
  have hz1 : z ≠ 1 := fun e ↦ hzb (by rw [pv_basePoints, e]; simp)
  match k with
  | 0 =>
    obtain ⟨h3, h4⟩ : z.im = 0 ∧ -1 < z.re := hpos
    change ∃ A : Matrix (Fin 2) (Fin 2) ℂ, HasBoundaryValue _ (pvRay 0).right z A ∧
      HasBoundaryValue _ (pvRay 0).left z
        (A * if (0 : Fin 6) = 0 ∧ 1 ≤ z.re then 1 else (pvCHParam α β).J 0)
    rcases lt_or_ge z.re 1 with h5 | h5
    · rw [ite_eq_right (by simp [h5])]
      exact jump_near h hs 1 rfl h5 hz hzb
    · rw [ite_eq_left ⟨rfl, h5⟩]
      simp only [Matrix.mul_one]
      have h6 : 1 < z.re := lt_of_le_of_ne h5 fun e ↦ hz1 (Complex.ext e.symm h3)
      have h7 : z - 1 ≠ 0 := sub_ne_zero.2 hz1
      have h8 : arg (z - 1) = 0 := arg_eq_zero_iff.2 ⟨by simp; linarith, by simp [h3]⟩
      have h9 : arg (z - 1) ∈ Ioo (sectorLo pvAngleRight 1) (pvAngleRight 1) := by
        rw [h8]; change -(π / 4) < 0 ∧ 0 < π / 4; constructor <;> linarith
      have h10 : Tendsto (fun w : ℂ ↦ w - 1) (𝓝 z) (𝓝 (z - 1)) :=
        (continuous_id.sub continuous_const).tendsto z
      have key : ∀ᶠ w in 𝓝 z, (w ∈ (pvRay 0).right ∨ w ∈ (pvRay 0).left) →
          pvCHLeft β s * pvCHG α β s (log (w + 1)) = pvCH α β s w := by
        filter_upwards [side_notMem hz hzb, continuous_re.continuousAt.eventually_const_lt h4,
          h10.eventually (eventually_arg_mem (pvAngleRight_sector.mem 1).2 h7 h9)]
          with w hw hw1 hw2 hw3
        rw [pvCH_eq_far h hs (hw hw3) hw1, pvCHFar,
          sectorForm_isSectorial pvAngleRight_sector _ _ 1 _ hw2.1 hw2.2]
        change _ = _ * (1 * (1 : Matrix (Fin 2) (Fin 2) ℂ))
        rw [Matrix.mul_one, Matrix.mul_one]
      have hG : ∀ S, Tendsto (fun w ↦ pvCHLeft β s * pvCHG α β s (log (w + 1))) (𝓝[S] z)
          (𝓝 (pvCHLeft β s * pvCHG α β s (log (z + 1)))) := fun S ↦
        ((continuousAt_pvCHG_log α β s (mem_slit_of_re h4)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).const_mul _
      refine ⟨_, (hG _).congr' ?_, (hG _).congr' ?_⟩ <;>
        filter_upwards [nhdsWithin_le_nhds key, self_mem_nhdsWithin] with w h1 h2
      exacts [h1 (Or.inl h2), h1 (Or.inr h2)]
  | 1 =>
    obtain ⟨h3, h4⟩ : 0 < z.im ∧ 1 < z.re := hpos
    exact jump_far h hs 1 rfl (by linarith) hz hzb
  | 2 =>
    obtain ⟨h3, h4⟩ : 0 < z.im ∧ z.re < -1 := hpos
    exact jump_near h hs 2 rfl (by linarith) hz hzb
  | 3 =>
    obtain ⟨h3, h4⟩ : z.im = 0 ∧ z.re < -1 := hpos
    exact jump_near h hs 3 rfl (by linarith) hz hzb
  | 4 =>
    obtain ⟨h3, h4⟩ : z.im < 0 ∧ z.re < -1 := hpos
    exact jump_near h hs 0 rfl (by linarith) hz hzb
  | 5 =>
    obtain ⟨h3, h4⟩ : z.im < 0 ∧ 1 < z.re := hpos
    exact jump_far h hs 0 rfl (by linarith) hz hzb

/-! ### The local form at `1` -/

theorem pvCH_localRight (h : CHParam α β) (hs : 0 < s) :
    HasLocalForm (fun ζ ↦ pvLocalRight (pvCHParam α β) (ζ - 1)) (pvCH α β s)
      (pvJumpData (pvCHParam α β)).contour 1 := by
  set q := pvCHParam α β with hq
  have hc : q.c₂ = 0 := by simp [PVParam.c₂, hq, pvCHParam]
  have hP : ∀ ℓ, logPow q.α₂ (-pvMu q.α₂ q.c₂) ℓ = 1 := fun ℓ ↦ by
    rw [hc, show q.α₂ = 0 from rfl, show pvMu 0 0 = 0 by simp [pvMu], logPow, Matrix.one_fin_two]
    simp
  set C := pvConn q.α₂ q.c₂ with hC
  have hCu : IsUnit C.det := by rw [hC, det_pvConn]; exact isUnit_one
  have hK : ∀ k, pvCHConnR α β k = q.J 1 * C⁻¹ * q.connRight k := by
    have e : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, q.J 1 * C⁻¹ * (C * M) = q.J 1 * M := fun M ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C⁻¹, Matrix.nonsing_inv_mul _ hCu, Matrix.one_mul]
    intro k
    match k with
    | 0 =>
      change (q.J 5)⁻¹ = q.J 1 * C⁻¹ * (C * (q.J 1)⁻¹ * (q.J 5)⁻¹)
      rw [Matrix.mul_assoc C, e, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_pvJ 1),
        Matrix.one_mul]
    | 1 =>
      change 1 = q.J 1 * C⁻¹ * (C * (q.J 1)⁻¹)
      rw [e, Matrix.mul_nonsing_inv _ (isUnit_det_pvJ 1)]
    | 2 =>
      change q.J 1 = q.J 1 * C⁻¹ * C
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hCu, Matrix.mul_one]
  have h0 : ∀ᶠ ζ : ℂ in 𝓝 1, -1 < ζ.re :=
    continuous_re.continuousAt.eventually_const_lt (by simp)
  refine ⟨fun ζ ↦ pvCHLeft β s * pvCHG α β s (log (ζ + 1)) * (q.J 1 * C⁻¹), ?_, ?_⟩
  · filter_upwards [h0] with ζ hζ
    exact ((continuousAt_pvCHG_log α β s (mem_slit_of_re hζ)).const_mul _).mul_const _
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h0] with ζ hζ hre
    obtain ⟨h1, k, hk⟩ := pvAngleRight_sector.exists_sector (fun _ ↦ rfl) (pv_mem_right hζ)
    rw [pvCH_eq_far h hs hζ hre, pvCHFar, pvLocalRight,
      sectorForm_isSectorial pvAngleRight_sector _ _ k _ h1 hk,
      sectorForm_isSectorial pvAngleRight_sector _ _ k _ h1 hk]
    beta_reduce
    rw [hP, Matrix.one_mul, Matrix.one_mul, hK, ← Matrix.mul_assoc]

/-! ### The local form at `-1` -/

private theorem exp_log_isBigO (ν : ℂ) :
    (fun ξ ↦ exp (ν * log ξ)) =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ ν.re := by
  refine IsBigO.of_bound (Real.exp (π * |ν.im|)) ?_
  filter_upwards [self_mem_nhdsWithin] with ξ h0
  have h0 : ξ ≠ 0 := h0
  rw [mul_comm ν, ← cpow_def_of_ne_zero h0, Real.norm_of_nonneg (by positivity), mul_comm]
  exact norm_cpow_le_of_ne_zero h0 ν

private theorem norm_tendsto : Tendsto (fun ξ : ℂ ↦ ‖ξ‖) (𝓝[≠] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun ζ : ℂ ↦ ‖ζ‖) (𝓝 0) (𝓝 0) := by simpa using continuous_norm.tendsto (0 : ℂ)
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ζ h0 using norm_pos_iff.2 h0

private theorem rpow_mono {a b : ℝ} (h : b ≤ a) :
    (fun ξ : ℂ ↦ ‖ξ‖ ^ a) =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ b := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)]
    with ξ h0 h1
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  have h1 : ‖ξ‖ < 1 := mem_ball_zero_iff.1 h1
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_ge hn h1.le h

private theorem log_norm_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun ξ : ℂ ↦ Real.log ‖ξ‖) =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ (-ε) :=
  ((isLittleO_log_rpow_nhdsGT_zero (neg_lt_zero.2 hε)).comp_tendsto norm_tendsto).isBigO

private theorem const_isBigO {E : Type*} [NormedAddCommGroup E] (c : E) {a : ℝ} (ha : a ≤ 0) :
    (fun _ : ℂ ↦ c) =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ a := by
  have h := rpow_mono ha
  simp only [Real.rpow_zero] at h
  exact (isBigO_const_const c (one_ne_zero (α := ℝ)) _).trans h

private theorem log_isBigO {ε : ℝ} (hε : 0 < ε) :
    log =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ (-ε) := by
  have h1 := (log_norm_isBigO hε).norm_left.add (const_isBigO π (a := -ε) (by linarith))
  refine IsBigO.trans (IsBigO.of_bound 1 (.of_forall fun ξ ↦ ?_)) h1
  rw [one_mul]
  refine (norm_le_abs_re_add_abs_im _).trans (le_trans ?_ (le_abs_self _))
  rw [log_re, log_im, Real.norm_eq_abs]
  linarith [abs_arg_le_pi ξ]

private theorem rpow_mul_isBigO {F G : ℂ → ℂ} {a b c : ℝ} {l : Filter ℂ} (hl : l ≤ 𝓝[≠] 0)
    (hF : F =O[l] fun ξ ↦ ‖ξ‖ ^ a) (hG : G =O[l] fun ξ ↦ ‖ξ‖ ^ b) (h : c ≤ a + b) :
    (fun ξ ↦ F ξ * G ξ) =O[l] fun ξ ↦ ‖ξ‖ ^ c := by
  refine ((hF.mul hG).congr' .rfl ?_).trans ((rpow_mono h).mono hl)
  filter_upwards [hl self_mem_nhdsWithin] with ξ h0
  exact (Real.rpow_add (norm_pos_iff.2 h0) _ _).symm

private theorem scale_tendsto (hs : 0 < s) :
    Tendsto (fun ξ : ℂ ↦ (s : ℂ) * ξ) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun ξ : ℂ ↦ (s : ℂ) * ξ) (𝓝 0) (𝓝 (s * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ξ h0 using mul_ne_zero hs' h0

private theorem norm_scale (hs : 0 < s) (ξ : ℂ) : ‖(s : ℂ) * ξ‖ = s * ‖ξ‖ := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le]

private theorem scale_rpow (hs : 0 < s) (a : ℝ) :
    (fun ξ : ℂ ↦ ‖(s : ℂ) * ξ‖ ^ a) =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ a := by
  refine IsBigO.of_bound (s ^ a) (.of_forall fun ξ ↦ ?_)
  rw [norm_scale hs, Real.mul_rpow hs.le (norm_nonneg _), norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ s ^ a)]

private theorem weight_isBigO (α : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (fun ξ : ℂ ↦ chWeight α ‖ξ‖) =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ (-|α.re| - ε) := by
  by_cases h0 : α = 0
  · simp only [chWeight, h0, ite_true, zero_re, abs_zero, neg_zero, zero_sub]
    exact log_norm_isBigO hε
  · simp only [chWeight, h0, ite_false]
    exact rpow_mono (by linarith)

/-- The solution before the constant matrices. -/
private noncomputable def solS (α β : ℂ) (s : ℝ) (ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  endpointSol β α (-chC₁₂ α β) (-chC₂₁ α β) (s * ξ) * endpointExp (-(s * ξ)) * chR

private theorem solS_isBigO (hα : -(1 / 2) < α.re) (β : ℂ) (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    solS α β s =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ (-|α.re| - ε) := by
  have h1 := (endpointSol_isBigO_chWeight hα β (-chC₁₂ α β) (-chC₂₁ α β) {0} rfl).trans
    (weight_isBigO α hε)
  have h2 := (h1.comp_tendsto (scale_tendsto hs)).trans (scale_rpow hs _)
  have h3 : (fun ξ : ℂ ↦ endpointExp (-(s * ξ)) * chR) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
    have : Continuous fun ξ : ℂ ↦ endpointExp (-(s * ξ)) * chR :=
      (differentiable_endpointExp.continuous.comp (by fun_prop)).mul continuous_const
    exact ((this.tendsto 0).isBigO_one ℝ).mono nhdsWithin_le_nhds
  refine (h2.mul h3).congr (fun ξ ↦ ?_) fun ξ ↦ mul_one _
  rw [solS, Matrix.mul_assoc]; rfl

private theorem pvCHG_eq_solS (h : CHParam α β) (hs : 0 < s) {ξ : ℂ} (h0 : ξ ≠ 0) :
    ∃ i : Fin 3, pvCHG α β s (log ξ) = solS α β s ξ *
      (![(pvCHConn α β 0)⁻¹, 1, (pvCHConn α β 3)⁻¹] : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) i := by
  have hl : log (s * ξ) = log ξ + Real.log s := by rw [log_ofReal_mul hs h0, add_comm]
  have e : (s : ℂ) * ξ = s * exp (log ξ) := by rw [exp_log h0]
  have hu : ∀ k, (k = 0 ∨ k = 3) → IsUnit (pvCHConn α β k).det := by
    rintro k (rfl | rfl) <;> simp [pvCHConn]
  rw [solS, endpointSol, arg_ofReal_mul hs, hl]
  split_ifs
  · refine ⟨0, ?_⟩
    rw [e, pvCHG_low h hs, Matrix.mul_assoc]
    change _ = _ * (_ * (pvCHConn α β 0)⁻¹)
    rw [Matrix.mul_nonsing_inv _ (hu 0 (Or.inl rfl)), Matrix.mul_one]
  · refine ⟨1, ?_⟩
    change _ = _ * 1
    rw [e, Matrix.mul_one, pvCHG]
  · refine ⟨2, ?_⟩
    rw [e, pvCHG_up h hs, Matrix.mul_assoc]
    change _ = _ * (_ * (pvCHConn α β 3)⁻¹)
    rw [Matrix.mul_nonsing_inv _ (hu 3 (Or.inr rfl)), Matrix.mul_one]

private theorem adj_logPow (ν c ℓ : ℂ) : (logPow ν c ℓ).adjugate =
    !![exp (-ν * ℓ), -(exp (ν * ℓ) * (c * ℓ)); 0, exp (ν * ℓ)] := by
  rw [logPow, Matrix.adjugate_fin_two_of]; simp

private theorem adj_logPow_isBigO (ν c : ℂ) :
    (fun ξ ↦ (logPow ν c (log ξ)).adjugate) =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ (-|ν.re| - 1) := by
  have h1 := exp_log_isBigO ν
  have h2 := exp_log_isBigO (-ν)
  have h3 := (log_isBigO one_pos).const_mul_left c
  have a1 := neg_abs_le ν.re
  have a2 := le_abs_self ν.re
  simp only [adj_logPow]
  refine isBigO_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 => exact h2.trans (rpow_mono (by rw [neg_re]; linarith))
  | 0, 1 => exact (rpow_mul_isBigO le_rfl h1 h3 (by linarith)).neg_left
  | 1, 0 => exact isBigO_zero _ _
  | 1, 1 => exact h1.trans (rpow_mono (by linarith))

/-- The direction along which the second column of the solution is small. -/
private noncomputable def goodDir : ℂ := exp ((3 * π / 8 : ℝ) * I)

private theorem arg_goodDir {t : ℝ} (ht : 0 < t) : arg (t * goodDir) = 3 * π / 8 := by
  have hπ := Real.pi_pos
  rw [arg_ofReal_mul ht, goodDir, arg_exp_mul_I, (toIocMod_eq_self _).2]
  constructor <;> linarith

private theorem goodDir_ne : goodDir ≠ 0 := exp_ne_zero _

private theorem goodDir_tendsto : Tendsto (fun t : ℝ ↦ (t : ℂ) * goodDir) (𝓝[>] 0) (𝓝 0) := by
  have : Tendsto (fun t : ℝ ↦ (t : ℂ) * goodDir) (𝓝 0) (𝓝 ((0 : ℝ) * goodDir)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * goodDir).tendsto 0
  rw [ofReal_zero, zero_mul] at this
  exact this.mono_left nhdsWithin_le_nhds

private theorem goodDir_ch (α β : ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * goodDir ∈ (chJumpData α β).contourᶜ ∩ chOuter := by
  have hπ := Real.pi_pos
  have h0 : (t : ℂ) * goodDir ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 ht.ne') goodDir_ne
  constructor
  · refine (chAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).2 ⟨h0, fun k ↦ ?_⟩
    rw [arg_goodDir ht]
    match k with
    | 0 => change _ ≠ -(3 * π / 4); intro h; linarith
    | 1 => change _ ≠ -(π / 2); intro h; linarith
    | 2 => change _ ≠ -(π / 4); intro h; linarith
    | 3 => change _ ≠ (0 : ℝ); intro h; linarith
    | 4 => change _ ≠ π / 4; intro h; linarith
    | 5 => change _ ≠ π / 2; intro h; linarith
    | 6 => change _ ≠ 3 * π / 4; intro h; linarith
    | 7 => change _ ≠ π; intro h; linarith
  · change |((t : ℂ) * goodDir).re| < |((t : ℂ) * goodDir).im|
    have h1 := im_sub_re' (ξ := (t : ℂ) * goodDir)
    have hn : 0 < √2 * ‖(t : ℂ) * goodDir‖ := by have := norm_pos_iff.2 h0; positivity
    have h2 := norm_mul_cos_arg ((t : ℂ) * goodDir)
    rw [arg_goodDir ht] at h1 h2
    have h3 := mul_pos hn (Real.sin_pos_of_pos_of_lt_pi (x := 3 * π / 8 - π / 4)
      (by linarith) (by linarith))
    have h4 := mul_pos (norm_pos_iff.2 h0) (Real.cos_pos_of_mem_Ioo (x := 3 * π / 8)
      ⟨by linarith, by linarith⟩)
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith

/-- The second column in the upper region is a multiple of the first column of `chPsi`. -/
private theorem second_col (hs : 0 < s) {t : ℝ} (ht : 0 < t) (i : Fin 2) :
    (pvCHG α β s (log (t * goodDir)) * pvCHConn α β 2) i 1 =
      -exp (-(π * I * (α + β) / 2)) * chPsi α β (s * (t * goodDir)) i 0 := by
  have hπ := Real.pi_pos
  have h0 : (t : ℂ) * goodDir ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 ht.ne') goodDir_ne
  have hl : log (s * (t * goodDir)) = log (t * goodDir) + Real.log s := by
    rw [log_ofReal_mul hs h0, add_comm]
  have ha : arg (s * (t * goodDir)) = 3 * π / 8 := by rw [arg_ofReal_mul hs, arg_goodDir ht]
  have h5 : chSector (s * (t * goodDir)) = 5 := by
    refine chSector_eq 5 ?_
    rw [ha]
    change π / 4 < 3 * π / 8 ∧ 3 * π / 8 < π / 2
    constructor <;> linarith
  rw [chPsi, h5, endpointSol, ha, ite_eq_right (by linarith), ite_eq_left (by linarith), hl, pvCHG,
    exp_log h0]
  generalize endpointMid _ _ _ _ _ * endpointExp _ = M
  have e1 : exp (-(π * I * (α + β) / 2)) * exp (π * I * (α + β) / 2) = 1 := by
    rw [← exp_add]; simp
  have e2 : exp (-(π * I * (α + β) / 2)) * (exp (-(π * I * (α + β) / 2)) * exp (π * I * β)) =
      (exp (π * I * α))⁻¹ := by
    rw [← exp_neg, ← exp_add, ← exp_add]; congr 1; ring
  change (M * chR * !![1, -(exp (π * I * α))⁻¹; 0, 1]) i 1 =
    _ * (M * (chE (α + β) * chL (exp (π * I * β)))) i 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, chR, chE, chL, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination M i 0 * e1 + M i 1 * e2

private theorem weak_left (h : CHParam α β) (hs : 0 < s) :
    HasWeakSingularity (fun ξ ↦ pvCHNear α β s ξ * (pvLocalLeft (pvCHParam α β) ξ).adjugate)
      (rayJumpData pvAngleLeft (pvCHParam α β).jumpLeft).contour 0 := by
  have hπ := Real.pi_pos
  set q := pvCHParam α β with hq
  set Γ := (rayJumpData pvAngleLeft q.jumpLeft).contour with hΓ
  have hl : 𝓝[Γᶜ] (0 : ℂ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun w hw hw0 ↦
    ((pvAngleLeft_sector.mem_contour_compl (fun _ ↦ rfl)).1 hw).1 hw0
  set c := -pvMu q.α₁ q.c₁ with hc
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * |α.re| + 2)
  refine ⟨M, ?_, map (fun t : ℝ ↦ (t : ℂ) * goodDir) (𝓝[>] 0), inferInstance, ?_, ?_⟩
  · -- a power bound in all directions
    set C₁ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![(pvCHConn α β 0)⁻¹, 1, (pvCHConn α β 3)⁻¹]
    set K := ∑ i, ∑ k, ‖C₁ i * pvCHConn α β k * (q.connLeft k).adjugate‖ with hK
    have h1 : (fun ξ ↦ pvCHNear α β s ξ * (pvLocalLeft q ξ).adjugate) =O[𝓝[Γᶜ] 0]
        fun ξ ↦ ‖solS α β s ξ‖ * ‖(logPow q.α₁ c (log ξ)).adjugate‖ := by
      refine IsBigO.of_bound K ?_
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      obtain ⟨h0, k, hk⟩ := pvAngleLeft_sector.exists_sector (fun _ ↦ rfl) hξ
      obtain ⟨i, hi⟩ := pvCHG_eq_solS h hs h0
      rw [pvCHNear, pvLocalLeft, sectorForm_isSectorial pvAngleLeft_sector _ _ k _ h0 hk,
        sectorForm_isSectorial pvAngleLeft_sector _ _ k _ h0 hk]
      beta_reduce
      rw [hi, Matrix.adjugate_mul_distrib, ← hc]
      have e : ∀ A B C D E : Matrix (Fin 2) (Fin 2) ℂ, A * B * C * (D * E) = A * (B * C * D) * E :=
        fun A B C D E ↦ by simp only [Matrix.mul_assoc]
      rw [e, Real.norm_of_nonneg (by positivity)]
      have h2 : ‖C₁ i * pvCHConn α β k * (q.connLeft k).adjugate‖ ≤ K :=
        (Finset.single_le_sum (f := fun k ↦ ‖C₁ i * pvCHConn α β k * (q.connLeft k).adjugate‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (f := fun i ↦ ∑ k,
            ‖C₁ i * pvCHConn α β k * (q.connLeft k).adjugate‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
      calc _ ≤ ‖solS α β s ξ‖ * ‖C₁ i * pvCHConn α β k * (q.connLeft k).adjugate‖ *
            ‖(logPow q.α₁ c (log ξ)).adjugate‖ :=
            (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
        _ ≤ ‖solS α β s ξ‖ * K * ‖(logPow q.α₁ c (log ξ)).adjugate‖ := by gcongr
        _ = _ := by ring
    have h2 := ((solS_isBigO h.re_pos β hs one_pos).norm_left.mul
      (adj_logPow_isBigO q.α₁ c).norm_left).mono hl
    refine (h1.trans h2).trans ?_
    refine IsBigO.trans ?_ ((rpow_mono (a := -(2 * |α.re| + 2)) (b := -M) (by linarith)).mono hl
      |>.trans (IsBigO.of_bound 1 ?_))
    · refine EventuallyEq.isBigO ?_
      filter_upwards [hl self_mem_nhdsWithin] with ξ h0
      rw [← Real.rpow_add (norm_pos_iff.2 h0)]
      change _ ^ (-|α.re| - 1 + (-|α.re| - 1)) = _
      congr 1; ring
    · refine .of_forall fun ξ ↦ ?_
      rw [one_mul, sub_zero, norm_inv, norm_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast,
        Real.norm_of_nonneg (by positivity)]
  · -- the direction avoids the contour
    refine tendsto_nhdsWithin_iff.2 ⟨goodDir_tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine (pvAngleLeft_sector.mem_contour_compl (fun _ ↦ rfl)).2
      ⟨mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt ht)) goodDir_ne, fun k ↦ ?_⟩
    rw [arg_goodDir ht]
    match k with
    | 0 => change _ ≠ -(3 * π / 4); intro h; linarith
    | 1 => change _ ≠ (0 : ℝ); intro h; linarith
    | 2 => change _ ≠ 3 * π / 4; intro h; linarith
    | 3 => change _ ≠ π; intro h; linarith
  · -- the bound in this direction
    set l := map (fun t : ℝ ↦ (t : ℂ) * goodDir) (𝓝[>] 0) with hldef
    have hl' : l ≤ 𝓝[≠] 0 := by
      refine tendsto_nhdsWithin_iff.2 ⟨goodDir_tendsto, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt ht)) goodDir_ne
    have hray : ∀ᶠ ξ in l, ∃ t : ℝ, 0 < t ∧ ξ = t * goodDir := by
      rw [hldef, eventually_map]
      filter_upwards [self_mem_nhdsWithin] with t ht using ⟨t, ht, rfl⟩
    have hα := h.re_pos
    set μ := min α.re 0 with hμ
    have hμ1 : -(1 / 2) < μ := lt_min hα (by norm_num)
    have hμ2 : μ ≤ α.re := min_le_left _ _
    have hμ3 : μ ≤ 0 := min_le_right _ _
    have hμ4 : 2 * μ ≤ α.re - |α.re| := by
      rcases le_total α.re 0 with h1 | h1
      · rw [abs_of_nonpos h1]; linarith
      · rw [abs_of_nonneg h1]; linarith
    set ε := (1 + 2 * μ) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    set X := fun ξ ↦ pvCHG α β s (log ξ) * pvCHConn α β 2 with hX
    have hX0 : ∀ i, (fun ξ ↦ X ξ i 0) =O[l] fun ξ ↦ ‖ξ‖ ^ (-|α.re| - ε) := by
      intro i
      have h1 : X =O[l] fun ξ ↦ ‖ξ‖ ^ (-|α.re| - ε) := by
        refine IsBigO.trans ?_ ((solS_isBigO hα β hs hε0).mono hl')
        set C₁ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![(pvCHConn α β 0)⁻¹, 1, (pvCHConn α β 3)⁻¹]
        refine IsBigO.of_bound (∑ i, ‖C₁ i * pvCHConn α β 2‖) ?_
        filter_upwards [hl' self_mem_nhdsWithin] with ξ h0
        obtain ⟨i, hi⟩ := pvCHG_eq_solS h hs h0
        rw [hX]
        beta_reduce
        rw [hi, Matrix.mul_assoc, mul_comm]
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact Finset.single_le_sum (f := fun i ↦ ‖C₁ i * pvCHConn α β 2‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      exact isBigO_entry h1 i 0
    have hX1 : ∀ i, (fun ξ ↦ X ξ i 1) =O[l] fun ξ ↦ ‖ξ‖ ^ α.re := by
      intro i
      have h1 : Tendsto (fun ξ : ℂ ↦ (s : ℂ) * ξ) l
          (𝓝[(chJumpData α β).contourᶜ ∩ chOuter] 0) := by
        refine tendsto_nhdsWithin_iff.2
          ⟨((scale_tendsto hs).mono_left hl').mono_right nhdsWithin_le_nhds, ?_⟩
        filter_upwards [hray] with ξ ⟨t, ht, hξ⟩
        rw [hξ, ← mul_assoc, ← ofReal_mul]
        exact goodDir_ch α β (mul_pos hs ht)
      have h2 := (((chPsi_origin h).2 i).comp_tendsto h1).trans ((scale_rpow hs _).mono hl')
      refine (h2.const_mul_left (-exp (-(π * I * (α + β) / 2)))).congr' ?_ .rfl
      filter_upwards [hray] with ξ ⟨t, ht, hξ⟩
      rw [hξ]
      exact (second_col hs ht i).symm
    have hp := (exp_log_isBigO α).mono hl'
    have hm := (exp_log_isBigO (-α)).mono hl'
    have hL := ((log_isBigO hε0).const_mul_left c).mono hl'
    set κ := pvKappa q.α₁ q.c₁ with hκ
    have hO : (fun ξ ↦ pvCHNear α β s ξ * (pvLocalLeft q ξ).adjugate) =O[l]
        fun ξ ↦ ‖ξ‖ ^ (2 * μ - ε) := by
      have h1 : ∀ᶠ ξ in l, X ξ * (!![0, -1; 1, -κ] * !![exp (-α * log ξ),
          -(exp (α * log ξ) * (c * log ξ)); 0, exp (α * log ξ)]) =
          pvCHNear α β s ξ * (pvLocalLeft q ξ).adjugate := by
        filter_upwards [hray] with ξ ⟨t, ht, hξ⟩
        have h0 : ξ ≠ 0 := hξ ▸ mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt ht)) goodDir_ne
        have hk : arg ξ ∈ Ioo (sectorLo pvAngleLeft 2) (pvAngleLeft 2) := by
          rw [hξ, arg_goodDir ht]
          change 0 < 3 * π / 8 ∧ 3 * π / 8 < 3 * π / 4
          constructor <;> linarith
        rw [pvCHNear, pvLocalLeft, sectorForm_isSectorial pvAngleLeft_sector _ _ 2 _ h0 hk,
          sectorForm_isSectorial pvAngleLeft_sector _ _ 2 _ h0 hk]
        beta_reduce
        rw [Matrix.adjugate_mul_distrib, adj_logPow]
        congr 2
        change _ = (pvConn q.α₁ q.c₁).adjugate
        rw [pvConn, Matrix.adjugate_fin_two_of]; simp [hκ]
      refine IsBigO.congr' (isBigO_matrix fun i j ↦ ?_) h1 .rfl
      match j with
      | 0 =>
        refine (rpow_mul_isBigO hl' (hX1 i) hm (c := 2 * μ - ε)
          (by rw [neg_re]; linarith)).congr_left fun ξ ↦ ?_
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      | 1 =>
        have t1 := rpow_mul_isBigO hl' (hX1 i) (rpow_mul_isBigO hl' hp hL le_rfl)
          (c := 2 * μ - ε) (by linarith)
        have t2 := rpow_mul_isBigO hl' (hX0 i) hp (c := 2 * μ - ε) (by linarith)
        have t3 := (rpow_mul_isBigO hl' (hX1 i) hp (c := 2 * μ - ε)
          (by linarith)).const_mul_left κ
        refine ((t1.add t2).add t3).neg_left.congr_left fun ξ ↦ ?_
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
    refine hO.trans_isLittleO (IsLittleO.of_norm_right ?_)
    have hρ : 0 < 2 * μ - ε + 1 := by rw [hε]; linarith
    have h1 : Tendsto (fun ξ : ℂ ↦ ‖ξ‖ ^ (2 * μ - ε + 1)) l (𝓝 0) := by
      have h2 := ((Real.continuousAt_rpow_const 0 (2 * μ - ε + 1) (Or.inr hρ.le)).tendsto).comp
        ((norm_tendsto.mono_left hl').mono_right nhdsWithin_le_nhds)
      rwa [Real.zero_rpow hρ.ne'] at h2
    refine (isLittleO_iff_tendsto' ?_).2 (h1.congr' ?_)
    · filter_upwards [hl' self_mem_nhdsWithin] with ξ h0 h2
      have h0 : ξ ≠ 0 := h0
      simp [h0] at h2
    · filter_upwards [hl' self_mem_nhdsWithin] with ξ h0
      rw [Real.rpow_add_one (norm_pos_iff.2 h0).ne', sub_zero, norm_inv, div_inv_eq_mul]

theorem pvCH_localLeft (h : CHParam α β) (hs : 0 < s) :
    HasLocalForm (fun ζ ↦ pvLocalLeft (pvCHParam α β) (ζ - (-1))) (pvCH α β s)
      (pvJumpData (pvCHParam α β)).contour (-1) := by
  have hdet : ∀ ξ, (pvLocalLeft (pvCHParam α β) ξ).det = 1 :=
    det_sectorForm det_logPow det_pvConnLeft
  obtain ⟨F, hF, hF'⟩ := exists_entire_mul_inv
    (D := rayJumpData pvAngleLeft (pvCHParam α β).jumpLeft) (Ψ' := pvLocalLeft (pvCHParam α β))
    pvAngleLeft_sector.disjoint
    (fun k z ↦ by
      change ((pvCHParam α β).jumpLeft k).det = 1
      fin_cases k
      exacts [det_pvJ 4, det_pvJ 0, det_pvJ 2, det_pvJ 3])
    (pvCHNear_differentiableOn α β s) (pvCHNear_hasJump h hs)
    (fun z hz ↦ (hasDerivAt_sectorForm pvAngleLeft_sector (fun _ ↦ rfl) hasDerivAt_logPow _
      hz).differentiableAt.differentiableWithinAt)
    (pvLocalLeft_hasJump _) (fun z _ ↦ hdet z) (by
      rintro _ ⟨k, rfl⟩
      exact weak_left h hs)
  refine ⟨fun ζ ↦ pvCHLeft β s * F (ζ - (-1)), .of_forall fun ζ ↦
    ((hF _).comp ζ (differentiableAt_id.sub_const _)).const_mul _, ?_⟩
  have h0 : ∀ᶠ ζ : ℂ in 𝓝 (-1), ζ.re < 1 :=
    continuous_re.continuousAt.eventually_lt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h0] with ζ hζ hre
  rw [pvCH_eq_near h hs hζ hre, hF' _ (pv_mem_left hζ), Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one), Matrix.mul_one]

/-! ### The behaviour at infinity -/

private theorem mul_sub_one_isBigO {l : Filter ℂ} {P Q : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hl : l ≤ cobounded ℂ) (hP : (fun ζ ↦ P ζ - 1) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)))
    (hQ : (fun ζ ↦ Q ζ - 1) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ))) :
    (fun ζ ↦ P ζ * Q ζ - 1) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)) := by
  have h1 : (fun ζ : ℂ ↦ ‖ζ‖ ^ (-(1 : ℝ))) =O[l] fun _ ↦ (1 : ℝ) := by
    simpa using (isLittleO_norm_rpow (a := -1) (b := 0) (by norm_num) hl).isBigO
  have h2 := hP.mul (hQ.trans h1)
  simp only [mul_one] at h2
  refine ((h2.add hP).add hQ).congr_left fun ζ ↦ ?_
  noncomm_ring

/-- The factor `diag ((1 + 1/ζ) ^ β, (1 + 1/ζ) ^ (-β))`. -/
private noncomputable def shiftFactor (β ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + ζ⁻¹) ^ β, 0; 0, (1 + ζ⁻¹) ^ (-β)]

private theorem shiftFactor_isBigO (β : ℂ) :
    (fun ζ ↦ shiftFactor β ζ - 1) =O[cobounded ℂ] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)) := by
  have h : ∀ b : ℂ, (fun ζ : ℂ ↦ (1 + ζ⁻¹) ^ b - 1) =O[cobounded ℂ] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)) := by
    intro b
    refine ((one_add_cpow_isBigO_one b).comp_tendsto tendsto_inv₀_cobounded).trans
      (IsBigO.of_bound 1 (.of_forall fun ζ ↦ ?_))
    rw [Real.rpow_neg_one, norm_inv, norm_norm, one_mul]; simp
  refine isBigO_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 => simpa [shiftFactor] using h β
  | 0, 1 => simpa [shiftFactor] using isBigO_zero _ _
  | 1, 0 => simpa [shiftFactor] using isBigO_zero _ _
  | 1, 1 => simpa [shiftFactor] using h (-β)

private theorem add_one_cpow (h : ζ.im ≠ 0) (b : ℂ) :
    (ζ + 1) ^ b = (1 + ζ⁻¹) ^ b * ζ ^ b := by
  have h0 : ζ ≠ 0 := fun e ↦ h (by rw [e, zero_im])
  have e : ζ + 1 = (1 + ζ⁻¹) * ζ := by field_simp
  have h1 : (1 + ζ⁻¹) ≠ 0 := by
    intro h2; rw [h2, zero_mul] at e
    exact h (by simpa using congrArg im e)
  have hn : 0 < normSq ζ := normSq_pos.2 h0
  have him : (1 + ζ⁻¹).im = -(ζ.im / normSq ζ) := by simp [inv_im]; ring
  have h3 : arg (1 + ζ⁻¹) + arg ζ ∈ Ioc (-π) π := by
    rcases h.lt_or_gt with h4 | h4
    · have h5 : 0 ≤ (1 + ζ⁻¹).im := by
        rw [him]; exact (neg_pos.2 (div_neg_of_neg_of_pos h4 hn)).le
      have a1 := arg_nonneg_iff.2 h5
      have a2 := arg_le_pi (1 + ζ⁻¹)
      have a3 := arg_neg_iff.2 h4
      have a4 := neg_pi_lt_arg ζ
      constructor <;> linarith
    · have h5 : (1 + ζ⁻¹).im < 0 := by
        rw [him]; exact neg_neg_of_pos (div_pos h4 hn)
      have a1 := arg_neg_iff.2 h5
      have a2 := neg_pi_lt_arg (1 + ζ⁻¹)
      have a3 := arg_nonneg_iff.2 h4.le
      have a4 := arg_le_pi ζ
      constructor <;> linarith
  rw [cpow_def_of_ne_zero (by rw [e]; exact mul_ne_zero h1 h0), cpow_def_of_ne_zero h1,
    cpow_def_of_ne_zero h0, ← exp_add, ← add_mul, ← log_mul h1 h0 h3, ← e]

/-- The exponential and power factors of the two problems agree. -/
private theorem factor_eq (β : ℂ) (hs : 0 < s) (h : ζ.im ≠ 0) :
    pvCHLeft β s * (endpointRight β (s * (ζ + 1)) * endpointExp (-(s * (ζ + 1))) * chR) =
      shiftFactor β ζ * pvRight β s ζ := by
  have h0 : ζ ≠ 0 := fun e ↦ h (by rw [e, zero_im])
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hsm : ∀ b : ℂ, ((s : ℂ) * (ζ + 1)) ^ b = (s : ℂ) ^ b * ((1 + ζ⁻¹) ^ b * ζ ^ b) := by
    intro b
    have h1 : ζ + 1 ≠ 0 := fun e ↦ h (by simpa using congrArg im e)
    rw [← add_one_cpow h, cpow_def_of_ne_zero (mul_ne_zero hs' h1), log_ofReal_mul hs h1,
      cpow_def_of_ne_zero hs', cpow_def_of_ne_zero h1, ← exp_add, ofReal_log hs.le]
    congr 1; ring
  have e1 : exp (I * (s * (ζ + 1)) / 2) = exp (I * s / 2) * exp (I * s * ζ / 2) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-(I * (s * (ζ + 1)) / 2)) = (exp (I * s / 2))⁻¹ * exp (-(I * s * ζ / 2)) := by
    rw [← exp_neg, ← exp_add]; congr 1; ring
  have e3 : (s : ℂ) ^ (-β) = ((s : ℂ) ^ β)⁻¹ := cpow_neg _ _
  have h3 : (s : ℂ) ^ β ≠ 0 := by rw [cpow_def_of_ne_zero hs']; exact exp_ne_zero _
  have h4 : exp (I * s / 2) ≠ 0 := exp_ne_zero _
  rw [pvRight_eq h0, endpointExp_neg_eq, endpointRight, hsm, hsm, e1, e2, e3, pvCHLeft, chR,
    shiftFactor]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

private theorem decay_isBigO (hs : 0 < s) (a : ℝ) :
    (fun ζ : ℂ ↦ ‖ζ‖ ^ a * Real.exp (-(s / 2) * ‖ζ‖)) =O[cobounded ℂ]
      fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)) := by
  have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + 1) (s / 2) (by positivity)).comp
    (tendsto_norm_cobounded_atTop (E := ℂ))).isBigO_one ℝ
  have h2 := h1.mul (isBigO_refl (fun ζ : ℂ ↦ ‖ζ‖ ^ (-(1 : ℝ))) (cobounded ℂ))
  refine h2.congr' ?_ (.of_forall fun _ ↦ one_mul _)
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with ζ h0
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  simp only [Function.comp]
  rw [mul_right_comm, ← Real.rpow_add hn]
  congr 2; ring

private theorem exp_small (hs : 0 < s) (h1 : |ζ.re| < 1 + ζ.im) (h : 0 < ζ.im) :
    ‖exp (I * s * ζ)‖ ≤ Real.exp (s / 2) * Real.exp (-(s / 2) * ‖ζ‖) := by
  have h3 := norm_le_abs_re_add_abs_im ζ
  rw [abs_of_pos h] at h3
  rw [norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have h5 : (I * s * ζ).re = -(s * ζ.im) := by simp
  rw [h5]; nlinarith

/-- Conjugation of the lenses by the right factor. -/
private noncomputable def lensFactor (α β : ℂ) (s : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pvRight β s ζ * pvCHLens α β ζ * (pvRight β s ζ)⁻¹

private theorem pvRight_inv (h0 : ζ ≠ 0) (s : ℂ) : (pvRight β s ζ)⁻¹ =
    !![ζ ^ (-β) * exp (-(I * s * ζ / 2)), 0; 0, ζ ^ β * exp (I * s * ζ / 2)] := by
  rw [inv_eq_of_det_one (det_pvRight β s ζ), pvRight_eq h0]; simp

private theorem conj_upper (h0 : ζ ≠ 0) (s c : ℂ) :
    pvRight β s ζ * !![1, c; 0, 1] * (pvRight β s ζ)⁻¹ - 1 =
      (c * (ζ ^ β * ζ ^ β) * exp (I * s * ζ)) • !![0, 1; 0, 0] := by
  have e1 : ζ ^ β * ζ ^ (-β) = 1 := by rw [← cpow_add _ _ h0]; simp
  have e2 : exp (I * s * ζ / 2) * exp (-(I * s * ζ / 2)) = 1 := by rw [← exp_add]; simp
  have e3 : exp (I * s * ζ) = exp (I * s * ζ / 2) * exp (I * s * ζ / 2) := by
    rw [← exp_add]; congr 1; ring
  rw [pvRight_inv h0, pvRight_eq h0, e3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination ζ ^ β * ζ ^ (-β) * e2 + e1
  · ring
  · linear_combination ζ ^ β * ζ ^ (-β) * e2 + e1

private theorem conj_lower (h0 : ζ ≠ 0) (s c : ℂ) :
    pvRight β s ζ * !![1, 0; c, 1] * (pvRight β s ζ)⁻¹ - 1 =
      (c * (ζ ^ (-β) * ζ ^ (-β)) * exp (I * s * -ζ)) • !![0, 0; 1, 0] := by
  have e1 : ζ ^ β * ζ ^ (-β) = 1 := by rw [← cpow_add _ _ h0]; simp
  have e2 : exp (I * s * ζ / 2) * exp (-(I * s * ζ / 2)) = 1 := by rw [← exp_add]; simp
  have e3 : exp (I * s * -ζ) = exp (-(I * s * ζ / 2)) * exp (-(I * s * ζ / 2)) := by
    rw [← exp_add]; congr 1; ring
  rw [pvRight_inv h0, pvRight_eq h0, e3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination ζ ^ β * ζ ^ (-β) * e2 + e1
  · ring
  · linear_combination ζ ^ β * ζ ^ (-β) * e2 + e1

private theorem lens_cases (α β ζ : ℂ) (h : ζ.im ≠ 0) :
    pvCHLens α β ζ = 1 ∨
    (0 < ζ.im ∧ |ζ.re| < 1 + ζ.im ∧ ∃ c, ‖c‖ ≤ ‖(exp (π * I * α))⁻¹‖ +
      ‖exp (π * I * α) * (exp (2 * π * I * β))⁻¹‖ ∧ pvCHLens α β ζ = !![1, c; 0, 1]) ∨
    (ζ.im < 0 ∧ |ζ.re| < 1 - ζ.im ∧ ∃ c, ‖c‖ ≤ ‖exp (π * I * α)‖ +
      ‖(exp (π * I * α))⁻¹ * (exp (2 * π * I * β))⁻¹‖ ∧ pvCHLens α β ζ = !![1, 0; c, 1]) := by
  by_cases h1 : |ζ.re| < 1 + |ζ.im|
  · right
    rcases h.lt_or_gt with h2 | h2
    · right
      rw [abs_of_neg h2, ← sub_eq_add_neg] at h1
      refine ⟨h2, h1, ?_⟩
      rw [pvCHLens_lower h2 h1]
      split_ifs
      · refine ⟨_, ?_, by rw [pvCHParam_J]; rfl⟩
        rw [norm_neg]; exact le_add_of_nonneg_left (norm_nonneg _)
      · refine ⟨_, ?_, pvCH_J_five α β⟩
        rw [norm_neg]; exact le_add_of_nonneg_right (norm_nonneg _)
    · left
      rw [abs_of_pos h2] at h1
      refine ⟨h2, h1, ?_⟩
      rw [pvCHLens_upper h2 h1]
      split_ifs
      · refine ⟨_, ?_, pvCH_J_one α β⟩
        rw [norm_neg]; exact le_add_of_nonneg_right (norm_nonneg _)
      · refine ⟨-(exp (π * I * α) * (exp (2 * π * I * β))⁻¹), ?_, ?_⟩
        · rw [norm_neg]; exact le_add_of_nonneg_left (norm_nonneg _)
        · rw [inv_eq_of_det_one (det_pvJ 2), pvCHParam_J]
          simp
  · exact Or.inl (pvCHLens_outer (not_lt.1 h1))

private theorem lensFactor_isBigO (α β : ℂ) (hs : 0 < s) :
    (fun ζ ↦ lensFactor α β s ζ - 1)
      =O[cobounded ℂ ⊓ 𝓟 (pvJumpData (pvCHParam α β)).contourᶜ] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)) := by
  set K₁ := ‖(exp (π * I * α))⁻¹‖ + ‖exp (π * I * α) * (exp (2 * π * I * β))⁻¹‖
  set K₂ := ‖exp (π * I * α)‖ + ‖(exp (π * I * α))⁻¹ * (exp (2 * π * I * β))⁻¹‖
  set E₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  set E₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  set P := Real.exp (π * |β.im|)
  have h1 : (fun ζ ↦ lensFactor α β s ζ - 1)
      =O[cobounded ℂ ⊓ 𝓟 (pvJumpData (pvCHParam α β)).contourᶜ] fun ζ ↦
        ‖ζ‖ ^ (β.re + β.re) * Real.exp (-(s / 2) * ‖ζ‖) +
          ‖ζ‖ ^ (-β.re + -β.re) * Real.exp (-(s / 2) * ‖ζ‖) := by
    refine IsBigO.of_bound (K₁ * (P * P) * Real.exp (s / 2) * ‖E₁‖ +
      K₂ * (P * P) * Real.exp (s / 2) * ‖E₂‖) ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
    have him := pv_im_ne_zero hζ
    have h0 : ζ ≠ 0 := fun e ↦ him (by rw [e, zero_im])
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h0
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_add hn, Real.rpow_add hn, lensFactor]
    have b1 := norm_cpow_le_of_ne_zero h0 β
    have b2 := norm_cpow_le_of_ne_zero h0 (-β)
    rw [neg_re, neg_im, abs_neg] at b2
    set A := ‖ζ‖ ^ β.re
    set B := ‖ζ‖ ^ (-β.re)
    set X := Real.exp (-(s / 2) * ‖ζ‖)
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    have hK₁ : 0 ≤ K₁ := by positivity
    have hK₂ : 0 ≤ K₂ := by positivity
    rcases lens_cases α β ζ him with h2 | ⟨h2, h3, c, hc, h4⟩ | ⟨h2, h3, c, hc, h4⟩
    · rw [h2, Matrix.mul_one, Matrix.mul_nonsing_inv _ (by rw [det_pvRight]; exact isUnit_one),
        sub_self, norm_zero]
      positivity
    · have h5 := exp_small hs h3 h2
      rw [h4, conj_upper h0, norm_smul, norm_mul, norm_mul, norm_mul]
      calc _ ≤ K₁ * ((A * P) * (A * P)) * (Real.exp (s / 2) * X) * ‖E₁‖ := by gcongr
        _ = K₁ * (P * P) * Real.exp (s / 2) * ‖E₁‖ * (A * A * X) := by ring
        _ ≤ _ := by
          gcongr
          · exact le_add_of_nonneg_right (by positivity)
          · exact le_add_of_nonneg_right (by positivity)
    · have h5 := exp_small (ζ := -ζ) hs (by rwa [neg_re, abs_neg, neg_im, ← sub_eq_add_neg])
        (by simpa using h2)
      rw [norm_neg] at h5
      rw [h4, conj_lower h0, norm_smul, norm_mul, norm_mul, norm_mul]
      calc _ ≤ K₂ * ((B * P) * (B * P)) * (Real.exp (s / 2) * X) * ‖E₂‖ := by gcongr
        _ = K₂ * (P * P) * Real.exp (s / 2) * ‖E₂‖ * (B * B * X) := by ring
        _ ≤ _ := by
          gcongr
          · exact le_add_of_nonneg_left (by positivity)
          · exact le_add_of_nonneg_left (by positivity)
  exact h1.trans (((decay_isBigO hs _).add (decay_isBigO hs _)).mono inf_le_left)

/-- The expansion of chapter 9 in the variable `s (ζ + 1)`. -/
private theorem sol_isBigO (α β : ℂ) (hs : 0 < s) :
    (fun ζ : ℂ ↦ endpointSol β α (-chC₁₂ α β) (-chC₂₁ α β) (s * (ζ + 1)) *
      (endpointRight β (s * (ζ + 1)))⁻¹ - 1)
      =O[cobounded ℂ ⊓ 𝓟 {ζ | ζ.im ≠ 0 ∧ ζ.re ≠ -1}] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)) := by
  have hπ := Real.pi_pos
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  set F := cobounded ℂ ⊓ 𝓟 (endpointJumpData β 0 0).contourᶜ with hF
  have hl : F ≤ cobounded ℂ := inf_le_left
  have h1 : (fun ξ ↦ endpointSol β α (-chC₁₂ α β) (-chC₂₁ α β) ξ * (endpointRight β ξ)⁻¹ - 1)
      =O[F] fun ξ ↦ ‖ξ‖ ^ (-(1 : ℝ)) := by
    have h2 : (fun ξ : ℂ ↦ ξ⁻¹ • endpointP₁ β α (-chC₁₂ α β) (-chC₂₁ α β)) =O[F]
        fun ξ ↦ ‖ξ‖ ^ (-(1 : ℝ)) := by
      refine IsBigO.of_bound ‖endpointP₁ β α (-chC₁₂ α β) (-chC₂₁ α β)‖ (.of_forall fun z ↦ ?_)
      rw [norm_smul, norm_inv, Real.rpow_neg_one, norm_inv, norm_norm, mul_comm]
    refine (((endpointSol_expansion β α 0 0 (-chC₁₂ α β) (-chC₂₁ α β)).trans
      (isLittleO_norm_rpow (by norm_num) hl).isBigO).add h2).congr_left fun ξ ↦ ?_
    abel
  have h3 : Tendsto (fun ζ : ℂ ↦ (s : ℂ) * (ζ + 1))
      (cobounded ℂ ⊓ 𝓟 {ζ | ζ.im ≠ 0 ∧ ζ.re ≠ -1}) F := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · refine Tendsto.mono_left ?_ inf_le_left
      exact (tendsto_mul_left_cobounded hs').comp (tendsto_add_const_cobounded 1)
    · filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ ⟨h4, h5⟩
      have him : (ζ + 1).im ≠ 0 := by simpa using h4
      have hre : (ζ + 1).re ≠ 0 := by
        intro h6; rw [add_re, one_re] at h6; exact h5 (by linarith)
      have h0 : ζ + 1 ≠ 0 := fun e ↦ him (by rw [e, zero_im])
      refine (endpointAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).2
        ⟨mul_ne_zero hs' h0, fun k ↦ ?_⟩
      rw [arg_ofReal_mul hs]
      match k with
      | 0 =>
        change _ ≠ -(π / 2)
        intro h6; exact hre (arg_eq_neg_pi_div_two_iff.1 h6).1
      | 1 =>
        change _ ≠ π / 2
        intro h6; exact hre (arg_eq_pi_div_two_iff.1 h6).1
      | 2 =>
        change _ ≠ π
        intro h6; exact him (arg_eq_pi_iff.1 h6).2
  refine (h1.comp_tendsto h3).trans (IsBigO.of_bound (2 / s) ?_)
  have h4 : ∀ᶠ ζ : ℂ in cobounded ℂ, 2 ≤ ‖ζ‖ :=
    tendsto_norm_cobounded_atTop.eventually_ge_atTop 2
  filter_upwards [h4.filter_mono inf_le_left] with ζ h5
  have h6 : ‖ζ‖ / 2 ≤ ‖ζ + 1‖ := by
    have := norm_sub_le (ζ + 1) 1
    rw [add_sub_cancel_right, norm_one] at this
    linarith
  simp only [Function.comp]
  rw [norm_scale hs, Real.rpow_neg_one, Real.rpow_neg_one, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have h7 : 0 < ‖ζ‖ := by linarith
  calc (s * ‖ζ + 1‖)⁻¹ ≤ (s * (‖ζ‖ / 2))⁻¹ := by gcongr
    _ = _ := by field_simp

private theorem det_pvCHLeft (β : ℂ) (hs : 0 < s) : (pvCHLeft β s).det = 1 := by
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have h3 : (s : ℂ) ^ β ≠ 0 := by rw [cpow_def_of_ne_zero hs']; exact exp_ne_zero _
  have h4 : (s : ℂ) ^ β * exp (I * s / 2) ≠ 0 := mul_ne_zero h3 (exp_ne_zero _)
  rw [pvCHLeft, Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  rw [mul_zero, sub_zero, inv_mul_cancel₀ h4]; simp

theorem pvCH_isBigO (h : CHParam α β) (hs : 0 < s) :
    (fun ζ ↦ pvCH α β s ζ * (pvRight β s ζ)⁻¹ - 1)
      =O[cobounded ℂ ⊓ 𝓟 (pvJumpData (pvCHParam α β)).contourᶜ] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)) := by
  set S := (pvJumpData (pvCHParam α β)).contourᶜ with hS
  set S' := S ∩ {ζ : ℂ | ζ.re ≠ -1} with hS'
  have hdense : S ⊆ closure S' := by
    have h1 : Dense {ζ : ℂ | ζ.re ≠ -1} :=
      (dense_compl_singleton (-1 : ℝ)).preimage isOpenMap_re
    exact h1.open_subset_closure_inter pv_isPiecewiseLinear.isClosed.isOpen_compl
  have hcont : ContinuousOn (fun ζ ↦ pvCH α β s ζ * (pvRight β s ζ)⁻¹ - 1) S := by
    refine ((pvCH_differentiableOn h hs).continuousOn.mul fun ζ hζ ↦ ?_).sub continuousOn_const
    have hsl := pv_mem_slitPlane hζ
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ∀ b c : ℂ, DifferentiableAt ℂ (fun w ↦ w ^ b * exp (c * w)) ζ := fun b c ↦
      (differentiableAt_id.cpow_const hsl).mul (by fun_prop)
    have h2 : DifferentiableAt ℂ (fun w ↦ !![w ^ (-β) * exp (-(I * s / 2) * w), 0; 0,
        w ^ β * exp (I * s / 2 * w)]) ζ := by
      rw [← differentiableWithinAt_univ]
      refine ModelRHP.differentiableWithinAt_matrix fun i j ↦ ?_
      rw [differentiableWithinAt_univ]
      match i, j with
      | 0, 0 => exact h1 _ _
      | 0, 1 => exact differentiableAt_const _
      | 1, 0 => exact differentiableAt_const _
      | 1, 1 => exact h1 _ _
    refine h2.continuousAt.congr ?_
    filter_upwards [isOpen_ne.mem_nhds (slitPlane_ne_zero hsl)] with w hw
    rw [pvRight_inv hw]
    congr! 5 <;> ring_nf
  refine isBigO_of_dense inter_subset_left hdense hcont ?_
  have hl : cobounded ℂ ⊓ 𝓟 S' ≤ cobounded ℂ := inf_le_left
  have hLu : IsUnit (pvCHLeft β s).det := by rw [det_pvCHLeft β hs]; exact isUnit_one
  set A := fun ζ : ℂ ↦ endpointSol β α (-chC₁₂ α β) (-chC₂₁ α β) (s * (ζ + 1)) *
      (endpointRight β (s * (ζ + 1)))⁻¹ with hA
  have h1 : (fun ζ ↦ pvCHLeft β s * A ζ * (pvCHLeft β s)⁻¹ - 1) =O[cobounded ℂ ⊓ 𝓟 S']
      fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)) := by
    have h2 := (sol_isBigO α β hs).mono (inf_le_inf_left (cobounded ℂ)
      (principal_mono.2 (fun ζ hζ ↦ ⟨pv_im_ne_zero hζ.1, hζ.2⟩ :
        S' ⊆ {ζ | ζ.im ≠ 0 ∧ ζ.re ≠ -1})))
    have h3 := ((isBigO_const_const (pvCHLeft β s) (one_ne_zero (α := ℝ)) _).mul h2).mul
      (isBigO_const_const (pvCHLeft β s)⁻¹ (one_ne_zero (α := ℝ)) _)
    refine h3.congr (fun ζ ↦ ?_) fun ζ ↦ by ring
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hLu]
  have h2 := mul_sub_one_isBigO hl (mul_sub_one_isBigO hl h1 ((shiftFactor_isBigO β).mono hl))
    ((lensFactor_isBigO α β hs).mono
      (inf_le_inf_left _ (principal_mono.2 (inter_subset_left : S' ⊆ S))))
  refine h2.congr' ?_ .rfl
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
  have him := pv_im_ne_zero hζ.1
  have h0 : (s : ℂ) * (ζ + 1) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hs.ne') fun e ↦
    him (by simpa using congrArg im e)
  have hR : IsUnit (endpointRight β (s * (ζ + 1))).det := by
    rw [det_endpointRight h0]; exact isUnit_one
  congr 1
  rw [lensFactor, pvCH_eq_sol, hA]
  have e := factor_eq β hs him
  calc _ = pvCHLeft β s * (endpointSol β α (-chC₁₂ α β) (-chC₂₁ α β) (s * (ζ + 1)) *
        (endpointRight β (s * (ζ + 1)))⁻¹) * (pvCHLeft β s)⁻¹ *
        (shiftFactor β ζ * pvRight β s ζ) * (pvCHLens α β ζ * (pvRight β s ζ)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = pvCHLeft β s * (endpointSol β α (-chC₁₂ α β) (-chC₂₁ α β) (s * (ζ + 1)) *
        ((endpointRight β (s * (ζ + 1)))⁻¹ * (((pvCHLeft β s)⁻¹ * pvCHLeft β s) *
        endpointRight β (s * (ζ + 1))))) * endpointExp (-(s * (ζ + 1))) * chR *
        (pvCHLens α β ζ * (pvRight β s ζ)⁻¹) := by
        rw [← e]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Matrix.nonsing_inv_mul _ hLu, Matrix.one_mul, Matrix.nonsing_inv_mul _ hR,
          Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-! ### The main theorems -/

/-- **Painlevé V with `α₂ = β₂ = 0`.** For `s > 0`, the confluent hypergeometric parametrix
`chPsi α β` at `s (ζ + 1)`, with the constant matrix `pvCHLeft β s` on the left and the piecewise
constant matrix `pvCHRight α β s` on the right, solves the model problem of chapter 6 with the
parameters `α₁ = α`, `α₂ = 0`, `β₁ = β`, `β₂ = 0`. The hypotheses on `α`, `β` are those of
chapter 4. -/
theorem pvConfluent_isSolution (h : CHParam α β) (hs : 0 < s) :
    (pvRHP ⟨α, 0, β, 0⟩ s).IsSolution fun ζ ↦
      pvCHLeft β s * chPsi α β (s * (ζ + 1)) * pvCHRight α β s ζ where
  differentiableOn := pvCH_differentiableOn h hs
  hasJump := pvCH_hasJump h hs
  localBehavior := ⟨pvCH_localLeft h hs, pvCH_localRight h hs⟩
  isBigO := by
    have h1 := pvCH_isBigO h hs
    change (fun ζ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pvCH α β s ζ *
      (pvRight (pvCHParam α β).β s ζ)⁻¹ - 1) =O[_] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ))
    simp only [pvCHParam_β, inv_one, Matrix.one_mul]
    exact h1

/-- **Every solution** of the Painlevé V problem with `α₂ = β₂ = 0` and `s > 0` is the confluent
hypergeometric parametrix at `s (ζ + 1)`, up to the explicit constant matrices. -/
theorem pv_eq_chPsi (h : CHParam α β) (hs : 0 < s) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (pvRHP ⟨α, 0, β, 0⟩ s).IsSolution Ψ) :
    ∀ ζ ∈ (pvRHP ⟨α, 0, β, 0⟩ s).contourᶜ,
      Ψ ζ = pvCHLeft β s * chPsi α β (s * (ζ + 1)) * pvCHRight α β s ζ :=
  pv_unique hΨ (pvConfluent_isSolution h hs)

end RiemannHilbert
