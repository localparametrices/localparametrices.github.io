module

public import LocalParametrices.Model.EndpointCH

/-!
# The endpoint confluent hypergeometric parametrix: existence and uniqueness

* `endpointMid_frobenius`, `endpointH₀`: the behaviour at the origin, with an explicit entire `H₀`.
* `endpointP_expansion`: two terms of the expansion at infinity, with the matrix `P^[1]`.
* `endpoint_existsUnique`: existence and uniqueness; `endpoint_det_eq_one`.
* `endpoint_frobenius_det`: the factor `H₀` of a solution has determinant one.
* `hasDerivAt_endpointP`: the differential equation.
* `endpointP_neg`, `endpointP_gauge`: the symmetries `ν ↦ -ν` and `(s₊, s₋) ↦ (c s₊, s₋ / c)`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {κ ν sp sm α β ξ L : ℂ}

/-! ### Uniqueness -/

theorem det_endpointExp (ξ : ℂ) : (endpointExp ξ).det = 1 := by
  rw [endpointExp, Matrix.det_fin_two_of, ← exp_add]; simp

theorem det_endpointPow (ν L : ℂ) : (endpointPow ν L).det = 1 := by
  rw [endpointPow, Matrix.det_fin_two_of, ← exp_add]; simp

theorem det_endpointC (sp sm ξ : ℂ) : (endpointC sp sm ξ).det = 1 := by
  unfold endpointC; split_ifs <;> simp

theorem det_endpointV_ne (h : EndpointCoeff κ ν sp sm) : (endpointV κ ν sp).det ≠ 0 := by
  rw [endpointV, Matrix.det_fin_two_of]
  intro h0
  have h1 : exp (-(2 * π * I * (κ + ν))) = exp (-(2 * π * I * (κ - ν))) := by
    refine mul_left_cancel₀ h.sp_ne ?_
    linear_combination -h0
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
  have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  refine h.two_nu (-n) (mul_left_cancel₀ h2 ?_)
  push_cast
  linear_combination -hn

/-- The factor next to `H₀` in the condition at the origin has determinant one. -/
theorem det_endpoint_factor (h : EndpointCoeff κ ν sp sm) (ξ : ℂ) :
    ((endpointV κ ν sp * endpointPow ν (log ξ) * (endpointV κ ν sp)⁻¹) * endpointC sp sm ξ *
      endpointExp ξ).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_endpointExp,
    det_endpointC, det_endpointPow, mul_one, mul_one, mul_one, ← Matrix.det_mul,
    Matrix.mul_nonsing_inv _ (det_endpointV_ne h).isUnit, Matrix.det_one]

theorem det_endpointRight (h : ξ ≠ 0) : (endpointRight κ ξ).det = 1 := by
  rw [endpointRight, Matrix.det_fin_two_of, ← cpow_add _ _ h]; simp

theorem endpointRight_inv (h : ξ ≠ 0) :
    (endpointRight κ ξ)⁻¹ = !![ξ ^ κ, 0; 0, ξ ^ (-κ)] := by
  rw [inv_eq_of_det_one (det_endpointRight h), endpointRight]; simp

private theorem neBot_origin (κ sp sm : ℂ) :
    IsPiecewiseLinear (endpointJumpData κ sp sm).contour (endpointJumpData κ sp sm).basePoints ∧
    (𝓝[(endpointJumpData κ sp sm).contourᶜ] (0 : ℂ)).NeBot := by
  have hd := (endpointJumpData κ sp sm).isPiecewiseLinear endpointAngle_isSectorAngles.disjoint
  exact ⟨hd, mem_closure_iff_nhdsWithin_neBot.1 (hd.dense_compl 0)⟩

theorem endpointRHP_admissible (h : EndpointCoeff κ ν sp sm) :
    (endpointRHP κ ν sp sm).Admissible where
  disjoint := endpointAngle_isSectorAngles.disjoint
  det_jump := by
    intro j z _
    change ((endpointJumpData κ sp sm).jump j z).det = 1
    fin_cases j <;> simp [endpointJumpData, Matrix.det_fin_two, ← exp_add]
  det_factor := by
    filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).det * (endpointRight κ z).det = 1
    rw [det_endpointRight hz, Matrix.det_one, one_mul]
  tendsto_expansion := tendsto_const_nhds
  decay_pos := one_pos
  isLittleO_leftFactor := by
    have h1 := isLittleO_norm_rpow (a := 0) (b := 1) one_pos
      (l := (endpointRHP κ ν sp sm).atInfinity) inf_le_left
    simp only [Real.rpow_zero] at h1
    refine IsBigO.trans_isLittleO (g := fun _ ↦ (1 : ℝ)) ?_ h1
    exact isBigO_const_const (‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹‖) one_ne_zero _
  weak_det := by
    rintro P ⟨H₀, r, hr, hd, hP⟩ _ ⟨k, rfl⟩
    obtain ⟨hl, hn⟩ := neBot_origin κ sp sm
    change HasWeakSingularity _ (endpointJumpData κ sp sm).contour (0 : ℂ)
    refine HasWeakSingularity.of_isBigO_one (hl.subset ⟨k, rfl⟩) ?_
    have hb := Metric.ball_mem_nhds (0 : ℂ) hr
    have h1 : ContinuousAt (fun z ↦ (H₀ z).det) 0 :=
      ModelRHP.differentiable_det.continuous.continuousAt.comp
        (hd.continuousOn.continuousAt hb)
    refine IsBigO.congr' (f₁ := fun z ↦ (H₀ z).det) ?_ ?_ .rfl
    · exact (h1.tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with z hz hzc
      rw [hP z ⟨hz, hzc⟩, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.det_mul,
        ← Matrix.mul_assoc, det_endpoint_factor h, mul_one]
  weak_mul_adjugate := by
    rintro P P' ⟨H₀, r, hr, hd, hP⟩ ⟨H₀', r', hr', hd', hP'⟩ _ ⟨k, rfl⟩
    obtain ⟨hl, hn⟩ := neBot_origin κ sp sm
    change HasWeakSingularity _ (endpointJumpData κ sp sm).contour (0 : ℂ)
    refine HasWeakSingularity.of_isBigO_one (hl.subset ⟨k, rfl⟩) ?_
    have hb := Metric.ball_mem_nhds (0 : ℂ) hr
    have hb' := Metric.ball_mem_nhds (0 : ℂ) hr'
    have h1 : ContinuousAt (fun z ↦ H₀ z * (H₀' z).adjugate) 0 :=
      (hd.continuousOn.continuousAt hb).mul
        (ModelRHP.differentiable_adjugate.continuous.continuousAt.comp
          (hd'.continuousOn.continuousAt hb'))
    refine IsBigO.congr' (f₁ := fun z ↦ H₀ z * (H₀' z).adjugate) ?_ ?_ .rfl
    · exact (h1.tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds hb, nhdsWithin_le_nhds hb', self_mem_nhdsWithin]
        with z hz hz' hzc
      have h2 := det_endpoint_factor h z
      have e : P z = H₀ z * ((endpointV κ ν sp * endpointPow ν (log z) * (endpointV κ ν sp)⁻¹) *
          endpointC sp sm z * endpointExp z) := by
        rw [hP z ⟨hz, hzc⟩]; simp only [Matrix.mul_assoc]
      have e' : P' z = H₀' z * ((endpointV κ ν sp * endpointPow ν (log z) *
          (endpointV κ ν sp)⁻¹) * endpointC sp sm z * endpointExp z) := by
        rw [hP' z ⟨hz', hzc⟩]; simp only [Matrix.mul_assoc]
      rw [e, e']
      generalize (endpointV κ ν sp * endpointPow ν (log z) * (endpointV κ ν sp)⁻¹) *
        endpointC sp sm z * endpointExp z = N at h2 ⊢
      rw [Matrix.adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc N,
        Matrix.mul_adjugate, h2, one_smul, Matrix.one_mul]

/-! ### The behaviour at the origin -/

/-- The vector in the rank-one matrix `F⁺`, without its factor `exp (-iξ/2)`; the one in `F⁻` is
obtained by `ν ↦ -ν`. Since `Γ(-2ν) Γ(1 + 2ν) = π / sin (π (1 + 2ν))`, this is the vector of the
chapter, written with the regularized function `₁F₁(a; b; z) / Γ(b)`. -/
noncomputable def endpointVec (κ ν β ξ : ℂ) : Fin 2 → ℂ :=
  ![π / sin (π * (1 + 2 * ν)) * exp (π * I * (κ + ν) / 2) *
      ((Gamma (κ - ν))⁻¹ * regularizedHGFun {κ + ν} {1 + 2 * ν} (I * ξ)),
    π / sin (π * (1 + 2 * ν)) * exp (π * I * (κ + ν) / 2) *
      (-β * ((Gamma (κ - ν + 1))⁻¹ * regularizedHGFun {κ + ν + 1} {1 + 2 * ν} (I * ξ)))]

private theorem kummer_congr {a a' b b' : ℂ} (h1 : a = a') (h2 : b = b') (z : ℂ) :
    regularizedHGFun {a} {b} z = regularizedHGFun {a'} {b'} z := by rw [h1, h2]

theorem endpointColA_eq (hb : sin (π * (1 + 2 * ν)) ≠ 0) (κ β L : ℂ) (i : Fin 2) :
    endpointColA κ ν β (L + π * I / 2) i =
    exp (ν * L) * endpointVec κ ν β (exp L) i +
      exp (-(ν * L)) * endpointVec κ (-ν) β (exp L) i := by
  have hs : sin (π * (1 + 2 * -ν)) = -sin (π * (1 + 2 * ν)) := by
    rw [show π * (1 + 2 * -ν) = 2 * π - π * (1 + 2 * ν) by ring, sin_two_pi_sub]
  have e1 : exp (π * I * κ / 2) * exp (ν * (L + π * I / 2)) =
      exp (ν * L) * exp (π * I * (κ + ν) / 2) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have e2 : exp (π * I * κ / 2) * exp (ν * (L + π * I / 2)) *
      exp ((1 - (1 + 2 * ν)) * (L + π * I / 2)) =
      exp (-(ν * L)) * exp (π * I * (κ + -ν) / 2) := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
  match i with
  | 0 =>
    simp only [endpointColA, endpointVec, endpointF, tricomi_eq_tricomiLog hb, tricomiLog,
      Matrix.cons_val_zero]
    rw [exp_add_pi_div_two, hs, show ν + κ - (1 + 2 * ν) + 1 = κ - ν by ring,
      kummer_congr (show κ - ν = κ + -ν by ring) (show 2 - (1 + 2 * ν) = 1 + 2 * -ν by ring),
      show κ - -ν = κ + ν by ring, show ν + κ = κ + ν by ring, div_neg]
    generalize π / sin (π * (1 + 2 * ν)) = S
    linear_combination S * ((Gamma (κ - ν))⁻¹ * regularizedHGFun {κ + ν} {1 + 2 * ν} (I * exp L)) *
      e1 - S * ((Gamma (κ + ν))⁻¹ * regularizedHGFun {κ + -ν} {1 + 2 * -ν} (I * exp L)) * e2
  | 1 =>
    simp only [endpointColA, endpointVec, endpointG, tricomi_eq_tricomiLog hb, tricomiLog,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [exp_add_pi_div_two, hs, show ν + κ + 1 - (1 + 2 * ν) + 1 = κ - ν + 1 by ring,
      kummer_congr (show κ - ν + 1 = κ + -ν + 1 by ring)
        (show 2 - (1 + 2 * ν) = 1 + 2 * -ν by ring),
      show κ - -ν = κ + ν by ring, show ν + κ = κ + ν by ring, div_neg]
    generalize π / sin (π * (1 + 2 * ν)) = S
    linear_combination -β * S * ((Gamma (κ - ν + 1))⁻¹ *
      regularizedHGFun {κ + ν + 1} {1 + 2 * ν} (I * exp L)) * e1 +
        β * S * ((Gamma (κ + ν + 1))⁻¹ *
          regularizedHGFun {κ + -ν + 1} {1 + 2 * -ν} (I * exp L)) * e2

/-- **The holomorphic factor** `H₀ = F⁺ + F⁻` at the origin. It is entire. -/
noncomputable def endpointH₀ (κ ν sp β ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  .of fun i ↦ ![exp (-(I * ξ / 2)) * (endpointVec κ ν β ξ i + endpointVec κ (-ν) β ξ i),
    exp (-(I * ξ / 2)) / sp * (endpointVec κ ν β ξ i * (exp (-(2 * π * I * (κ + ν))) - 1) +
      endpointVec κ (-ν) β ξ i * (exp (-(2 * π * I * (κ - ν))) - 1))]

theorem differentiable_endpointH₀ (κ ν sp β : ℂ) : Differentiable ℂ (endpointH₀ κ ν sp β) := by
  have hk : ∀ a b : ℂ, Differentiable ℂ fun ξ ↦ regularizedHGFun {a} {b} (I * ξ) := fun a b ξ ↦
    (hasDerivAt_kummer a b (I * ξ)).differentiableAt.comp ξ (by fun_prop)
  have hv : ∀ ν i, Differentiable ℂ fun ξ ↦ endpointVec κ ν β ξ i := by
    intro ν i
    match i with
    | 0 => exact ((hk _ _).const_mul _).const_mul _
    | 1 => exact (((hk _ _).const_mul _).const_mul _).const_mul _
  have he : Differentiable ℂ fun ξ : ℂ ↦ exp (-(I * ξ / 2)) := by fun_prop
  intro ξ
  rw [← differentiableWithinAt_univ]
  refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
    DifferentiableAt.differentiableWithinAt ?_
  match j with
  | 0 => exact (he.mul ((hv _ i).add (hv _ i))) ξ
  | 1 => exact ((he.div_const _).mul (((hv _ i).mul_const _).add ((hv _ i).mul_const _))) ξ

/-- The condition at the origin in the right half-plane. -/
theorem endpointMid_frobenius (h : EndpointCoeff κ ν sp sm) (L : ℂ) :
    endpointMid κ ν (endpointAlpha κ ν sp) (endpointBeta κ ν sm) L =
      endpointH₀ κ ν sp (endpointBeta κ ν sm) (exp L) *
        (endpointV κ ν sp * endpointPow ν L * (endpointV κ ν sp)⁻¹) * endpointExp (exp L) := by
  have hV := (det_endpointV_ne h).isUnit
  have hsp := h.sp_ne
  have hB := endpointColA_jump h.conn L
  have hA := endpointColA_eq h.sin_ne κ (endpointBeta κ ν sm) L
  have hA' := endpointColA_eq h.sin_ne κ (endpointBeta κ ν sm) (L - 2 * π * I)
  set α := endpointAlpha κ ν sp
  set β := endpointBeta κ ν sm
  have hexp : exp (L - 2 * π * I) = exp L := by rw [exp_sub, exp_two_pi_mul_I, div_one]
  rw [hexp, show L - 2 * π * I + π * I / 2 = L - 3 * π * I / 2 by ring] at hA'
  set v := endpointVec κ ν β (exp L)
  set v' := endpointVec κ (-ν) β (exp L)
  set E := exp (-(2 * π * I * (κ + ν)))
  set E' := exp (-(2 * π * I * (κ - ν)))
  set W : Matrix (Fin 2) (Fin 2) ℂ := .of fun i ↦
    ![exp (-(I * exp L / 2)) * (exp (ν * L) * v i + exp (-(ν * L)) * v' i),
      exp (-(I * exp L / 2)) / sp * (exp (ν * L) * v i * (E - 1) +
        exp (-(ν * L)) * v' i * (E' - 1))]
  have k1 : exp (-(I * exp L / 2)) * exp (I * exp L / 2) = 1 := by rw [← exp_add]; simp
  have k2 : exp (I * exp L) = exp (I * exp L / 2) * exp (I * exp L / 2) := by
    rw [← exp_add]; congr 1; ring
  have k3 : exp (-(2 * π * I * κ)) * exp (ν * (L - 2 * π * I)) = exp (ν * L) * E := by
    simp only [E]; rw [← exp_add, ← exp_add]; congr 1; ring
  have k4 : exp (-(2 * π * I * κ)) * exp (-(ν * (L - 2 * π * I))) = exp (-(ν * L)) * E' := by
    simp only [E']; rw [← exp_add, ← exp_add]; congr 1; ring
  have c1 : endpointMid κ ν α β L = W * endpointExp (exp L) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    match j with
    | 0 =>
      simp only [endpointMid, W, endpointExp, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
      rw [hA i]
      linear_combination -(exp (ν * L) * v i + exp (-(ν * L)) * v' i) * k1
    | 1 =>
      simp only [endpointMid, W, endpointExp, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add]
      have h1 := hB i
      rw [hA i, hA' i, k2] at h1
      generalize exp (I * exp L / 2) = X at k1 h1 ⊢
      generalize exp (-(I * exp L / 2)) = X' at k1 h1 ⊢
      refine mul_left_cancel₀ hsp ?_
      have h2 : ∀ Q, sp * (X' / sp * Q * X') = X' * Q * X' := fun Q ↦ by field_simp
      rw [h2]
      linear_combination -X' ^ 2 * h1 + X' ^ 2 * v i * k3 + X' ^ 2 * v' i * k4 -
        sp * endpointColB κ ν α (L - π * I / 2) i * (X' * X + 1) * k1
  have c2 : W * endpointV κ ν sp = endpointH₀ κ ν sp β (exp L) * endpointV κ ν sp *
      endpointPow ν L := by
    have eV : endpointV κ ν sp = !![E - 1, E' - 1; -sp, -sp] := rfl
    have eH : endpointH₀ κ ν sp β (exp L) = .of fun i ↦ ![exp (-(I * exp L / 2)) * (v i + v' i),
      exp (-(I * exp L / 2)) / sp * (v i * (E - 1) + v' i * (E' - 1))] := rfl
    rw [eV, eH]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    match j with
    | 0 =>
      simp only [W, endpointPow, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
      field_simp
      ring
    | 1 =>
      simp only [W, endpointPow, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add]
      field_simp
      ring
  have c3 : W = endpointH₀ κ ν sp β (exp L) *
      (endpointV κ ν sp * endpointPow ν L * (endpointV κ ν sp)⁻¹) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c2, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hV, Matrix.mul_one]
  rw [c1, c3]

/-- **The condition at the origin**, valid on the whole plane off the contour. -/
theorem endpointP_frobenius (h : EndpointCoeff κ ν sp sm) (h0 : ξ ≠ 0) :
    endpointP κ ν sp sm ξ = endpointH₀ κ ν sp (endpointBeta κ ν sm) ξ *
      (endpointV κ ν sp * endpointPow ν (log ξ) * (endpointV κ ν sp)⁻¹) * endpointC sp sm ξ *
        endpointExp ξ := by
  have h1 := endpointMid_frobenius h (log ξ)
  have h2 := endpointUp_eq h.conn (log ξ)
  have h3 := endpointMid_eq h.conn (log ξ)
  rw [exp_log h0] at h1 h2 h3
  have k1 : exp (-(I * ξ / 2)) * exp (I * ξ / 2) = 1 := by rw [← exp_add]; simp
  have k2 : exp (I * ξ) = exp (I * ξ / 2) * exp (I * ξ / 2) := by rw [← exp_add]; congr 1; ring
  have k3 : exp (-(I * ξ)) = exp (-(I * ξ / 2)) * exp (-(I * ξ / 2)) := by
    rw [← exp_add]; congr 1; ring
  unfold endpointP endpointSol endpointC
  split_ifs
  · have h4 : endpointLow κ ν (endpointAlpha κ ν sp) (endpointBeta κ ν sm) (log ξ) =
        endpointMid κ ν (endpointAlpha κ ν sp) (endpointBeta κ ν sm) (log ξ) *
          !![1, -(sm * exp (-(I * ξ))); 0, 1] := by
      rw [h3, Matrix.mul_assoc]
      simp [← Matrix.one_fin_two]
    rw [h4, h1, Matrix.mul_assoc, Matrix.mul_assoc _ !![1, -sm; 0, 1]]
    congr 1
    rw [endpointExp, Matrix.mul_fin_two, Matrix.mul_fin_two, k3]
    congr! 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination (sm * exp (-(I * ξ / 2))) * k1
  · rw [h1, Matrix.mul_one]
  · rw [h2, h1, Matrix.mul_assoc, Matrix.mul_assoc _ !![1, 0; sp, 1]]
    congr 1
    rw [endpointExp, Matrix.mul_fin_two, Matrix.mul_fin_two, k2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination (sp * exp (I * ξ / 2)) * k1

/-! ### The behaviour at infinity -/

/-- The matrix `P^[1]`. -/
noncomputable def endpointP₁ (κ ν α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![I * (κ ^ 2 - ν ^ 2), -(I * α); I * β, I * (ν ^ 2 - κ ^ 2)]

/-- The expansion of the two building blocks. -/
theorem exists_endpointFG_bound (κ ν : ℂ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ Λ : ℂ, |Λ.im| ≤ π → 0 ≤ Λ.re →
      ‖exp (κ * Λ) * endpointF κ ν Λ - (1 + (ν ^ 2 - κ ^ 2) * exp (-Λ))‖ ≤ C * ‖exp (-Λ)‖ ^ 2 ∧
      ‖exp (κ * Λ) * endpointG κ ν Λ - exp (-Λ)‖ ≤ C * ‖exp (-Λ)‖ ^ 2 := by
  obtain ⟨C₁, h1, h2⟩ := exists_tricomi_asymptotics (ν + κ) (1 + 2 * ν)
  obtain ⟨C₂, h3, h4⟩ := exists_tricomi_asymptotics (ν + κ + 1) (1 + 2 * ν)
  set D := ‖(ν + κ + 1) * (1 + 2 * ν - (ν + κ + 1) - 1)‖
  refine ⟨C₁ + (D + C₂), by positivity, fun Λ hΛ hΛ0 ↦ ⟨?_, ?_⟩⟩
  · have e : exp (κ * Λ) * endpointF κ ν Λ - (1 + (ν ^ 2 - κ ^ 2) * exp (-Λ)) =
        exp ((ν + κ) * Λ) * tricomi (ν + κ) (1 + 2 * ν) Λ -
          (1 + (ν + κ) * (1 + 2 * ν - (ν + κ) - 1) * exp (-Λ)) := by
      rw [endpointF, ← mul_assoc, ← exp_add, show κ * Λ + ν * Λ = (ν + κ) * Λ by ring]; ring
    rw [e]
    have : 0 ≤ D + C₂ := by positivity
    exact (h2 Λ hΛ hΛ0).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have k := h4 Λ hΛ hΛ0
    have hne : ‖exp (-Λ)‖ ≤ 1 := by
      rw [norm_exp, neg_re]; exact Real.exp_le_one_iff.2 (by linarith)
    have e : exp (κ * Λ) * endpointG κ ν Λ - exp (-Λ) = exp (-Λ) *
        ((exp ((ν + κ + 1) * Λ) * tricomi (ν + κ + 1) (1 + 2 * ν) Λ -
          (1 + (ν + κ + 1) * (1 + 2 * ν - (ν + κ + 1) - 1) * exp (-Λ))) +
            (ν + κ + 1) * (1 + 2 * ν - (ν + κ + 1) - 1) * exp (-Λ)) := by
      have : exp (-Λ) * exp ((ν + κ + 1) * Λ) = exp (κ * Λ) * exp (ν * Λ) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      rw [endpointG]
      linear_combination -tricomi (ν + κ + 1) (1 + 2 * ν) Λ * this
    rw [e, norm_mul]
    set q := ‖exp (-Λ)‖
    have hq : 0 ≤ q := norm_nonneg _
    have h5 := norm_add_le (exp ((ν + κ + 1) * Λ) * tricomi (ν + κ + 1) (1 + 2 * ν) Λ -
          (1 + (ν + κ + 1) * (1 + 2 * ν - (ν + κ + 1) - 1) * exp (-Λ)))
            ((ν + κ + 1) * (1 + 2 * ν - (ν + κ + 1) - 1) * exp (-Λ))
    rw [norm_mul _ (exp (-Λ))] at h5
    have h6 : C₂ * q ^ 2 ≤ C₂ * q := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hq hne) h3
    calc _ ≤ q * (C₂ * q + D * q) := by
          gcongr
          exact h5.trans (add_le_add (k.trans h6) le_rfl)
      _ = (D + C₂) * q ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The first column, normalized. -/
theorem exists_endpointColA_bound (κ ν β : ℂ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ Λ : ℂ, |Λ.im| ≤ π → 0 ≤ Λ.re → ∀ i,
      ‖exp (κ * Λ - π * I * κ / 2) * endpointColA κ ν β Λ i -
        (![1 + (ν ^ 2 - κ ^ 2) * exp (-Λ), -β * exp (-Λ)] : Fin 2 → ℂ) i‖ ≤
          C * ‖exp (-Λ)‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_endpointFG_bound κ ν
  refine ⟨C + ‖β‖ * C, by positivity, fun Λ hΛ hΛ0 i ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h Λ hΛ hΛ0
  have e : exp (κ * Λ - π * I * κ / 2) * exp (π * I * κ / 2) = exp (κ * Λ) := by
    rw [← exp_add]; congr 1; ring
  have hq : 0 ≤ ‖exp (-Λ)‖ ^ 2 := by positivity
  match i with
  | 0 =>
    simp only [endpointColA, Matrix.cons_val_zero]
    rw [← mul_assoc, e]
    refine h1.trans ?_
    gcongr
    have : 0 ≤ ‖β‖ * C := by positivity
    linarith
  | 1 =>
    simp only [endpointColA, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show exp (κ * Λ - π * I * κ / 2) * (-β * (exp (π * I * κ / 2) * endpointG κ ν Λ)) -
      -β * exp (-Λ) = -β * (exp (κ * Λ - π * I * κ / 2) * exp (π * I * κ / 2) *
        endpointG κ ν Λ - exp (-Λ)) by ring, e, norm_mul, norm_neg]
    calc _ ≤ ‖β‖ * (C * ‖exp (-Λ)‖ ^ 2) := by gcongr
      _ = ‖β‖ * C * ‖exp (-Λ)‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

/-- The second column is the first one with `κ` replaced by `-κ`, up to order. -/
theorem endpointColB_eq (κ ν α Λ : ℂ) : endpointColB κ ν α Λ =
    fun i ↦ exp (π * I * κ) * endpointColA (-κ) ν α Λ (1 - i) := by
  have e : exp (π * I * κ) * exp (π * I * -κ / 2) = exp (π * I * κ / 2) := by
    rw [← exp_add]; congr 1; ring
  funext i
  match i with
  | 0 =>
    change -α * (exp (π * I * κ / 2) * endpointG (-κ) ν Λ) =
      exp (π * I * κ) * (-α * (exp (π * I * -κ / 2) * endpointG (-κ) ν Λ))
    linear_combination α * endpointG (-κ) ν Λ * e
  | 1 =>
    change exp (π * I * κ / 2) * endpointF (-κ) ν Λ =
      exp (π * I * κ) * (exp (π * I * -κ / 2) * endpointF (-κ) ν Λ)
    linear_combination -endpointF (-κ) ν Λ * e

theorem exists_endpointColB_bound (κ ν α : ℂ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ Λ : ℂ, |Λ.im| ≤ π → 0 ≤ Λ.re → ∀ i,
      ‖exp (-(κ * Λ) - π * I * κ / 2) * endpointColB κ ν α Λ i -
        (![-α * exp (-Λ), 1 + (ν ^ 2 - κ ^ 2) * exp (-Λ)] : Fin 2 → ℂ) i‖ ≤
          C * ‖exp (-Λ)‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_endpointColA_bound (-κ) ν α
  refine ⟨C, hC, fun Λ hΛ hΛ0 i ↦ ?_⟩
  have e : exp (-(κ * Λ) - π * I * κ / 2) * exp (π * I * κ) =
      exp (-κ * Λ - π * I * -κ / 2) := by rw [← exp_add]; congr 1; ring
  have h1 := h Λ hΛ hΛ0 (1 - i)
  rw [endpointColB_eq, ← mul_assoc, e]
  rw [neg_sq] at h1
  match i with
  | 0 => exact h1
  | 1 => exact h1

private theorem exp_neg_add {d c : ℂ} (h0 : ξ ≠ 0) (hd : exp (-d) = c) :
    exp (-(log ξ + d)) = c * ξ⁻¹ := by
  rw [neg_add, exp_add, exp_neg, exp_log h0, hd, mul_comm]

private theorem exp_shifts : exp (-(π * I / 2)) = -I ∧ exp (-(-(3 * π * I / 2))) = -I ∧
    exp (-(-(π * I / 2))) = I ∧ exp (-(3 * π * I / 2)) = I := by
  have h1 : exp (π * I / 2) = I := by
    rw [show π * I / 2 = π / 2 * I by ring, exp_pi_div_two_mul_I]
  have h2 : exp (3 * π * I / 2) = -I := by
    rw [show 3 * π * I / 2 = π * I + π * I / 2 by ring, exp_add, exp_pi_mul_I, h1]; ring
  refine ⟨by rw [exp_neg, h1, inv_I], by rw [neg_neg, h2], by rw [neg_neg, h1], ?_⟩
  rw [exp_neg, h2, inv_neg, inv_I, neg_neg]

/-- **The expansion at infinity**, with an error `O(ξ⁻²)`. -/
theorem endpointSol_expansion (κ ν sp sm α β : ℂ) :
    (fun ξ ↦ endpointSol κ ν α β ξ * (endpointRight κ ξ)⁻¹ - (1 + ξ⁻¹ • endpointP₁ κ ν α β))
      =O[cobounded ℂ ⊓ 𝓟 (endpointJumpData κ sp sm).contourᶜ] fun ξ ↦ ‖ξ‖ ^ (-2 : ℝ) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC, hA⟩ := exists_endpointColA_bound κ ν β
  obtain ⟨C', hC', hB⟩ := exists_endpointColB_bound κ ν α
  obtain ⟨s1, s2, s3, s4⟩ := exp_shifts
  refine isBigO_matrix fun i j ↦
    endpointAngle_isSectorAngles.isBigO_atInfinity (fun _ ↦ rfl) fun k ↦ ⟨C + C', fun z hz hk ↦ ?_⟩
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hL : 0 ≤ (log z).re := by rw [log_re]; exact Real.log_nonneg hz
  have hp : ‖‖z‖ ^ (-2 : ℝ)‖ = ‖z⁻¹‖ ^ 2 := by
    rw [Real.rpow_neg hpos.le, Real.rpow_ofNat, Real.norm_of_nonneg (by positivity), norm_inv,
      inv_pow]
  have hn : ∀ c : ℂ, ‖c‖ = 1 → ‖c * z⁻¹‖ ^ 2 = ‖‖z‖ ^ (-2 : ℝ)‖ := fun c hc ↦ by
    rw [norm_mul, hc, one_mul, hp]
  have z1 : z ^ κ = exp (κ * log z) := by rw [cpow_def_of_ne_zero h0, mul_comm]
  have z2 : z ^ (-κ) = exp (-(κ * log z)) := by rw [cpow_def_of_ne_zero h0]; congr 1; ring
  -- the bounds, for a general shift of the logarithm
  have bA : ∀ c d : ℂ, exp (-d) = -I → c * exp (κ * log z) = exp (κ * (log z + d) - π * I * κ / 2) →
      d.re = 0 → |arg z + d.im| ≤ π →
      ‖c * endpointColA κ ν β (log z + d) i * z ^ κ -
        (1 + z⁻¹ • endpointP₁ κ ν α β) i 0‖ ≤ (C + C') * ‖‖z‖ ^ (-2 : ℝ)‖ := by
    intro c d hd hc hr hi
    have h1 := hA (log z + d) (by rw [add_im, log_im]; exact hi) (by rw [add_re, hr]; linarith) i
    rw [exp_neg_add h0 hd, hn _ (by simp), ← hc] at h1
    refine (le_of_eq ?_).trans (h1.trans (by gcongr; linarith))
    congr 1
    rw [z1]
    match i with
    | 0 => simp [endpointP₁]; ring
    | 1 => simp [endpointP₁]; ring
  have bB : ∀ c d : ℂ, exp (-d) = I →
      c * exp (-(κ * log z)) = exp (-(κ * (log z + d)) - π * I * κ / 2) →
      d.re = 0 → |arg z + d.im| ≤ π →
      ‖c * endpointColB κ ν α (log z + d) i * z ^ (-κ) -
        (1 + z⁻¹ • endpointP₁ κ ν α β) i 1‖ ≤ (C + C') * ‖‖z‖ ^ (-2 : ℝ)‖ := by
    intro c d hd hc hr hi
    have h1 := hB (log z + d) (by rw [add_im, log_im]; exact hi) (by rw [add_re, hr]; linarith) i
    rw [exp_neg_add h0 hd, hn _ (by simp), ← hc] at h1
    refine (le_of_eq ?_).trans (h1.trans (by gcongr; linarith))
    congr 1
    rw [z2]
    match i with
    | 0 => simp [endpointP₁]; ring
    | 1 => simp [endpointP₁]; ring
  have r1 : (π * I / 2 : ℂ).re = 0 ∧ (π * I / 2 : ℂ).im = π / 2 := by
    rw [show (π * I / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring]; simp
  have r2 : (3 * π * I / 2 : ℂ).re = 0 ∧ (3 * π * I / 2 : ℂ).im = 3 * π / 2 := by
    rw [show (3 * π * I / 2 : ℂ) = ((3 * π / 2 : ℝ) : ℂ) * I by push_cast; ring]; simp
  have r3 : (-(π * I / 2) : ℂ).re = 0 ∧ (-(π * I / 2) : ℂ).im = -(π / 2) := by
    rw [neg_re, neg_im, r1.1, r1.2, neg_zero]; simp
  have r4 : (-(3 * π * I / 2) : ℂ).re = 0 ∧ (-(3 * π * I / 2) : ℂ).im = -(3 * π / 2) := by
    rw [neg_re, neg_im, r2.1, r2.2, neg_zero]; simp
  have hM : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (M * (endpointRight κ z)⁻¹) i 0 = M i 0 * z ^ κ ∧
      (M * (endpointRight κ z)⁻¹) i 1 = M i 1 * z ^ (-κ) := fun M ↦ by
    rw [endpointRight_inv h0]; constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [endpointSol_isSectorial κ ν α β k z h0 hk]
  dsimp only
  rw [endpointLog_eq k h0 (Ioo_subset_Icc_self hk), Matrix.sub_apply]
  have q1 : 1 * exp (κ * log z) = exp (κ * (log z + π * I / 2) - π * I * κ / 2) := by
    rw [one_mul]; congr 1; ring
  have q2 : exp (-(2 * π * I * κ)) * exp (κ * log z) =
      exp (κ * (log z + -(3 * π * I / 2)) - π * I * κ / 2) := by
    rw [← exp_add]; congr 1; ring
  have q3 : 1 * exp (-(κ * log z)) = exp (-(κ * (log z + -(π * I / 2))) - π * I * κ / 2) := by
    rw [one_mul]; congr 1; ring
  have q4 : exp (-(2 * π * I * κ)) * exp (-(κ * log z)) =
      exp (-(κ * (log z + 3 * π * I / 2)) - π * I * κ / 2) := by
    rw [← exp_add]; congr 1; ring
  obtain ⟨a1, a2⟩ := hk
  match k, j with
  | 0, 0 =>
    change -π < _ at a1; change _ < -(π / 2) at a2
    have := bA 1 _ s1 q1 r1.1 (by rw [r1.2, abs_le]; constructor <;> linarith)
    rw [one_mul] at this
    rw [(hM _).1]; exact this
  | 0, 1 =>
    change -π < _ at a1; change _ < -(π / 2) at a2
    have := bB _ _ s4 q4 r2.1 (by rw [r2.2, abs_le]; constructor <;> linarith)
    rw [(hM _).2]; exact this
  | 1, 0 =>
    change -(π / 2) < _ at a1; change _ < π / 2 at a2
    have := bA 1 _ s1 q1 r1.1 (by rw [r1.2, abs_le]; constructor <;> linarith)
    rw [one_mul] at this
    rw [(hM _).1]; exact this
  | 1, 1 =>
    change -(π / 2) < _ at a1; change _ < π / 2 at a2
    have := bB 1 _ s3 q3 r3.1 (by rw [r3.2, abs_le]; constructor <;> linarith)
    rw [one_mul] at this
    rw [(hM _).2]; exact this
  | 2, 0 =>
    change π / 2 < _ at a1; change _ < π at a2
    have := bA _ _ s2 q2 r4.1 (by rw [r4.2, abs_le]; constructor <;> linarith)
    rw [(hM _).1]; exact this
  | 2, 1 =>
    change π / 2 < _ at a1; change _ < π at a2
    have := bB 1 _ s3 q3 r3.1 (by rw [r3.2, abs_le]; constructor <;> linarith)
    rw [one_mul] at this
    rw [(hM _).2]; exact this

/-- **The expansion at infinity** of the solution, with the matrix `P^[1]` of the chapter. -/
theorem endpointP_expansion (κ ν sp sm : ℂ) :
    (fun ξ ↦ endpointP κ ν sp sm ξ * (endpointRight κ ξ)⁻¹ -
      (1 + ξ⁻¹ • endpointP₁ κ ν (endpointAlpha κ ν sp) (endpointBeta κ ν sm)))
      =O[(endpointRHP κ ν sp sm).atInfinity] fun ξ ↦ ‖ξ‖ ^ (-2 : ℝ) :=
  endpointSol_expansion κ ν sp sm _ _

/-! ### Existence and uniqueness -/

theorem endpointP_isSolution (h : EndpointCoeff κ ν sp sm) :
    (endpointRHP κ ν sp sm).IsSolution (endpointP κ ν sp sm) where
  differentiableOn := (endpointSol_isSectorial κ ν _ _).differentiableOn
    endpointAngle_isSectorAngles (fun _ ↦ rfl) fun k _ h0 hz ↦
      differentiableAt_endpointSheet _ _ _ _ k h0 (Or.inl (Ioo_subset_Icc_self hz))
  hasJump := endpointP_hasJump h
  localBehavior := by
    refine ⟨endpointH₀ κ ν sp (endpointBeta κ ν sm), 1, one_pos,
      (differentiable_endpointH₀ _ _ _ _).differentiableOn, fun ξ hξ ↦ ?_⟩
    exact endpointP_frobenius h
      ((endpointAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).1 hξ.2).1
  isBigO := by
    have hl : (endpointRHP κ ν sp sm).atInfinity ≤ cobounded ℂ := inf_le_left
    set A := endpointP₁ κ ν (endpointAlpha κ ν sp) (endpointBeta κ ν sm)
    have hA : (fun z : ℂ ↦ z⁻¹ • A) =O[(endpointRHP κ ν sp sm).atInfinity]
        fun z ↦ ‖z‖ ^ (-1 : ℝ) := by
      refine IsBigO.of_bound ‖A‖ (.of_forall fun z ↦ ?_)
      rw [norm_smul, norm_inv, Real.rpow_neg_one, norm_inv, norm_norm, mul_comm]
    refine (((endpointP_expansion κ ν sp sm).trans
      (isLittleO_norm_rpow (by norm_num) hl).isBigO).add hA).congr_left fun z ↦ ?_
    simp only [endpointRHP, inv_one, Matrix.one_mul]
    abel

/-- **Existence and uniqueness.** -/
theorem endpoint_existsUnique (h : EndpointCoeff κ ν sp sm) :
    (endpointRHP κ ν sp sm).IsSolution (endpointP κ ν sp sm) ∧
      ∀ P, (endpointRHP κ ν sp sm).IsSolution P →
        ∀ ξ ∈ (endpointRHP κ ν sp sm).contourᶜ, P ξ = endpointP κ ν sp sm ξ :=
  ⟨endpointP_isSolution h, fun _ hP ↦
    (endpointRHP_admissible h).unique hP (endpointP_isSolution h)⟩

/-- Every solution has determinant one. -/
theorem endpoint_det_eq_one (h : EndpointCoeff κ ν sp sm) {P : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : (endpointRHP κ ν sp sm).IsSolution P) :
    ∀ ξ ∈ (endpointRHP κ ν sp sm).contourᶜ, (P ξ).det = 1 :=
  (endpointRHP_admissible h).det_eq_one hP

/-- The holomorphic factor of a solution at the origin has determinant one; in particular it is
invertible, as the chapter requires. -/
theorem endpoint_frobenius_det (h : EndpointCoeff κ ν sp sm) {P H₀ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : (endpointRHP κ ν sp sm).IsSolution P) {r : ℝ}
    (hd : DifferentiableOn ℂ H₀ (Metric.ball 0 r))
    (hH : ∀ ξ ∈ Metric.ball 0 r ∩ (endpointJumpData κ sp sm).contourᶜ, P ξ = H₀ ξ *
      (endpointV κ ν sp * endpointPow ν (log ξ) * (endpointV κ ν sp)⁻¹) * endpointC sp sm ξ *
        endpointExp ξ) : ∀ ξ ∈ Metric.ball 0 r, (H₀ ξ).det = 1 := by
  intro ξ hξ
  have hl := (neBot_origin κ sp sm).1
  have hn : (𝓝[(endpointJumpData κ sp sm).contourᶜ] ξ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hl.dense_compl ξ)
  have hb := Metric.isOpen_ball.mem_nhds hξ
  have h1 : Tendsto (fun z ↦ (H₀ z).det) (𝓝[(endpointJumpData κ sp sm).contourᶜ] ξ)
      (𝓝 (H₀ ξ).det) :=
    ((ModelRHP.differentiable_det.continuous.continuousAt.comp
      (hd.continuousOn.continuousAt hb)).tendsto).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with z hz hzc
  have h2 := endpoint_det_eq_one h hP z hzc
  rw [hH z ⟨hz, hzc⟩, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.det_mul, ← Matrix.mul_assoc,
    det_endpoint_factor h, mul_one] at h2
  exact h2.symm

/-- The explicit factor `H₀` has determinant one on the whole plane. -/
theorem det_endpointH₀ (h : EndpointCoeff κ ν sp sm) (ξ : ℂ) :
    (endpointH₀ κ ν sp (endpointBeta κ ν sm) ξ).det = 1 := by
  refine endpoint_frobenius_det h (endpointP_isSolution h) (r := ‖ξ‖ + 1)
    (differentiable_endpointH₀ _ _ _ _).differentiableOn (fun z hz ↦ ?_) ξ (by simp)
  exact endpointP_frobenius h
    ((endpointAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).1 hz.2).1

/-! ### The differential equation -/

/-- The coefficient matrix `-(i/2) σ₃ + A₀ / ξ`. -/
noncomputable def endpointA (κ α β ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(I / 2) - κ / ξ, α / ξ; β / ξ, I / 2 + κ / ξ]

private theorem hasDerivAt_colA (hab : α * β = ν ^ 2 - κ ^ 2) (h0 : ξ ∈ slitPlane) (c : ℂ) {d : ℂ}
    (hd : exp d = I) (i : Fin 2) :
    HasDerivAt (fun ξ ↦ c * endpointColA κ ν β (log ξ + d) i * exp (-(I * ξ / 2)))
      (endpointA κ α β ξ i 0 * (c * endpointColA κ ν β (log ξ + d) 0 * exp (-(I * ξ / 2))) +
        endpointA κ α β ξ i 1 * (c * endpointColA κ ν β (log ξ + d) 1 * exp (-(I * ξ / 2)))) ξ := by
  have hξ := slitPlane_ne_zero h0
  have hl : HasDerivAt (fun ξ ↦ log ξ + d) ξ⁻¹ ξ := (hasDerivAt_log h0).add_const d
  have he : exp (log ξ + d) = I * ξ := by rw [exp_add, exp_log hξ, hd, mul_comm]
  have hF := (hasDerivAt_endpointF κ ν (log ξ + d)).comp ξ hl
  have hG := (hasDerivAt_endpointG κ ν (log ξ + d)).comp ξ hl
  rw [he] at hG
  have hE : HasDerivAt (fun ξ : ℂ ↦ exp (-(I * ξ / 2))) (exp (-(I * ξ / 2)) * -(I / 2)) ξ := by
    have : HasDerivAt (fun ξ : ℂ ↦ -(I * ξ / 2)) (-(I / 2)) ξ := by
      simpa using (((hasDerivAt_id ξ).const_mul I).div_const 2).fun_neg
    exact this.cexp
  match i with
  | 0 =>
    refine (((hF.const_mul (exp (π * I * κ / 2))).const_mul c).mul hE).congr_deriv ?_
    simp only [endpointA, endpointColA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Function.comp]
    field_simp
    linear_combination -2 * c * endpointG κ ν (log ξ + d) * -hab
  | 1 =>
    refine ((((hG.const_mul (exp (π * I * κ / 2))).const_mul (-β)).const_mul c).mul
      hE).congr_deriv ?_
    simp only [endpointA, endpointColA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Function.comp]
    field_simp
    ring

private theorem hasDerivAt_colB (hab : α * β = ν ^ 2 - κ ^ 2) (h0 : ξ ∈ slitPlane) (c : ℂ) {d : ℂ}
    (hd : exp d = -I) (i : Fin 2) :
    HasDerivAt (fun ξ ↦ c * endpointColB κ ν α (log ξ + d) i * exp (I * ξ / 2))
      (endpointA κ α β ξ i 0 * (c * endpointColB κ ν α (log ξ + d) 0 * exp (I * ξ / 2)) +
        endpointA κ α β ξ i 1 * (c * endpointColB κ ν α (log ξ + d) 1 * exp (I * ξ / 2))) ξ := by
  have hξ := slitPlane_ne_zero h0
  have hl : HasDerivAt (fun ξ ↦ log ξ + d) ξ⁻¹ ξ := (hasDerivAt_log h0).add_const d
  have he : exp (log ξ + d) = -I * ξ := by rw [exp_add, exp_log hξ, hd, mul_comm]
  have hF := (hasDerivAt_endpointF (-κ) ν (log ξ + d)).comp ξ hl
  have hG := (hasDerivAt_endpointG (-κ) ν (log ξ + d)).comp ξ hl
  rw [he] at hG
  have hE : HasDerivAt (fun ξ : ℂ ↦ exp (I * ξ / 2)) (exp (I * ξ / 2) * (I / 2)) ξ := by
    have : HasDerivAt (fun ξ : ℂ ↦ I * ξ / 2) (I / 2) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul I).div_const 2
    exact this.cexp
  match i with
  | 0 =>
    refine ((((hG.const_mul (exp (π * I * κ / 2))).const_mul (-α)).const_mul c).mul
      hE).congr_deriv ?_
    simp only [endpointA, endpointColB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Function.comp]
    field_simp
    ring
  | 1 =>
    refine (((hF.const_mul (exp (π * I * κ / 2))).const_mul c).mul hE).congr_deriv ?_
    simp only [endpointA, endpointColB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Function.comp]
    field_simp
    linear_combination -2 * c * endpointG (-κ) ν (log ξ + d) * -hab

/-- The differential equation for general coefficients `α`, `β`. -/
theorem hasDerivAt_endpointSol (hab : α * β = ν ^ 2 - κ ^ 2)
    (hξ : ξ ∈ (endpointJumpData κ sp sm).contourᶜ) :
    HasDerivAt (fun ξ ↦ endpointSol κ ν α β ξ * endpointExp (-ξ))
      (endpointA κ α β ξ *
        (endpointSol κ ν α β ξ * endpointExp (-ξ))) ξ := by
  have hA := endpointAngle_isSectorAngles
  have hS := endpointSol_isSectorial κ ν α β
  obtain ⟨h0, k, hk⟩ := hA.exists_sector (fun _ ↦ rfl) hξ
  have hs : ξ ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨(hk.2.trans_le (hA.mem k).2).ne, h0⟩
  have heq : ∀ z, z ≠ 0 → arg z ∈ Ioo (sectorLo endpointAngle k) (endpointAngle k) →
      endpointSol κ ν α β z = endpointSheet κ ν α β k (log z) := fun z hz0 hz ↦ by
    have := hS k z hz0 hz
    dsimp only at this
    rwa [endpointLog_eq k hz0 (Ioo_subset_Icc_self hz)] at this
  obtain ⟨s1, s2, s3, s4⟩ := exp_shifts
  have t1 : exp (π * I / 2) = I := by simpa using s3
  have t2 : exp (-(3 * π * I / 2)) = I := s4
  have t3 : exp (-(π * I / 2)) = -I := s1
  have t4 : exp (3 * π * I / 2) = -I := by simpa using s2
  have hE : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (i : Fin 2),
      (M * endpointExp (-z)) i 0 = M i 0 * exp (-(I * z / 2)) ∧
      (M * endpointExp (-z)) i 1 = M i 1 * exp (I * z / 2) := fun M z i ↦ by
    constructor <;> simp [endpointExp, Matrix.mul_apply, Fin.sum_univ_two, neg_div]
  rw [heq ξ h0 hk]
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun z ↦ endpointSheet κ ν α β k (log z) * endpointExp (-z)) ?_ ?_
  · refine hasDerivAt_matrix fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    match k, j with
    | 0, 0 =>
      simp only [(hE _ _ _).1]
      have := hasDerivAt_colA hab hs 1 t1 i
      simp only [one_mul] at this
      exact this
    | 0, 1 =>
      simp only [(hE _ _ _).2]
      exact hasDerivAt_colB hab hs _ t4 i
    | 1, 0 =>
      simp only [(hE _ _ _).1]
      have := hasDerivAt_colA hab hs 1 t1 i
      simp only [one_mul] at this
      exact this
    | 1, 1 =>
      simp only [(hE _ _ _).2]
      have := hasDerivAt_colB hab hs 1 t3 i
      simp only [one_mul] at this
      exact this
    | 2, 0 =>
      simp only [(hE _ _ _).1]
      exact hasDerivAt_colA hab hs _ t2 i
    | 2, 1 =>
      simp only [(hE _ _ _).2]
      have := hasDerivAt_colB hab hs 1 t3 i
      simp only [one_mul] at this
      exact this
  · filter_upwards [eventually_arg_mem (hA.mem k).2 h0 hk] with z hz
    rw [heq z hz.1 hz.2]

/-- **The differential equation** `W' = (-(i/2) σ₃ + A₀ / ξ) W` for `W = P exp (-iξ σ₃ / 2)`. -/
theorem hasDerivAt_endpointP (h : EndpointCoeff κ ν sp sm)
    (hξ : ξ ∈ (endpointJumpData κ sp sm).contourᶜ) :
    HasDerivAt (fun ξ ↦ endpointP κ ν sp sm ξ * endpointExp (-ξ))
      (endpointA κ (endpointAlpha κ ν sp) (endpointBeta κ ν sm) ξ *
        (endpointP κ ν sp sm ξ * endpointExp (-ξ))) ξ :=
  hasDerivAt_endpointSol h.alpha_mul_beta hξ

/-! ### Symmetries -/

/-- The solution does not change under `ν ↦ -ν`. -/
theorem endpointP_neg (κ ν sp sm : ℂ) : endpointP κ (-ν) sp sm = endpointP κ ν sp sm := by
  have hF : ∀ κ, endpointF κ (-ν) = endpointF κ ν := fun κ ↦ by
    funext Λ
    rw [endpointF, endpointF, tricomi_symm (ν + κ), ← mul_assoc, ← exp_add]
    congr 2 <;> ring
  have hG : ∀ κ, endpointG κ (-ν) = endpointG κ ν := fun κ ↦ by
    funext Λ
    rw [endpointG, endpointG, tricomi_symm (ν + κ + 1), ← mul_assoc, ← exp_add]
    congr 2 <;> ring
  have h1 : endpointAlpha κ (-ν) sp = endpointAlpha κ ν sp := by
    rw [endpointAlpha, endpointAlpha, show κ + -ν = κ - ν by ring, show κ - -ν = κ + ν by ring,
      mul_comm (Gamma (κ - ν))⁻¹]
  have h2 : endpointBeta κ (-ν) sm = endpointBeta κ ν sm := by
    rw [endpointBeta, endpointBeta, neg_neg, mul_comm (Gamma (-ν - κ))⁻¹]
  have h3 : ∀ β, endpointColA κ (-ν) β = endpointColA κ ν β := fun β ↦ by
    funext Λ; rw [endpointColA, endpointColA, hF, hG]
  have h4 : ∀ α, endpointColB κ (-ν) α = endpointColB κ ν α := fun α ↦ by
    funext Λ; rw [endpointColB, endpointColB, hF, hG]
  funext ξ
  simp only [endpointP, endpointSol, endpointLow, endpointMid, endpointUp, h1, h2, h3, h4]

/-- The gauge symmetry `P(ξ; c s₊, s₋ / c) = c^(-σ₃/2) P(ξ; s₊, s₋) c^(σ₃/2)`, entry by entry. -/
theorem endpointP_gauge (κ ν sp sm ξ : ℂ) {c : ℂ} (hc : c ≠ 0) :
    endpointP κ ν (c * sp) (c⁻¹ * sm) ξ =
      !![endpointP κ ν sp sm ξ 0 0, c⁻¹ * endpointP κ ν sp sm ξ 0 1;
        c * endpointP κ ν sp sm ξ 1 0, endpointP κ ν sp sm ξ 1 1] := by
  have h1 : endpointAlpha κ ν (c * sp) = c⁻¹ * endpointAlpha κ ν sp := by
    rw [endpointAlpha, endpointAlpha, div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc]
    rcases eq_or_ne sp 0 with rfl | h
    · simp
    · field_simp
  have h2 : endpointBeta κ ν (c⁻¹ * sm) = c * endpointBeta κ ν sm := by
    rw [endpointBeta, endpointBeta, div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc]
    rcases eq_or_ne sm 0 with rfl | h
    · simp
    · field_simp
  rw [endpointP, endpointP, h1, h2]
  unfold endpointSol
  ext i j
  split_ifs <;> fin_cases i <;> fin_cases j <;>
    simp [endpointLow, endpointMid, endpointUp, endpointColA, endpointColB] <;> ring

end RiemannHilbert
