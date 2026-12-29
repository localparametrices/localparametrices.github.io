module

public import LocalParametrices.Model.Airy
public import LocalParametrices.RiemannHilbert.LaxFamily
public import LocalParametrices.RiemannHilbert.ExpGauge

/-!
# The right factor `ζ ^ (-σ₃/4) M exp (-θ σ₃)`

Model problems at a soft edge are normalized at infinity by `airyLeft ζ * exp (-θ σ₃)`, where
`θ = ζ ^ (1/2) p(s, ζ)` with an entire function `p`. The Painlevé I problem has `p = 4/5 ζ² + s`,
and the next member of its hierarchy has `p = ζ³/105 - t ζ/3 + s`.

* `hasDerivAt_sqrtGauge`, `hasDerivAt_sqrtGauge_param`: the linear equations of this factor.
* `sqrtG_rotate`: its jump on the negative axis is `[[0, -1], [1, 0]]`.
* `isLaxProblem_sqrtGauge`: the conditions for the Lax pair, for problems whose jumps on the other
  rays are damped by `exp (-θ σ₃)`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {p pz ps : ℂ → ℂ → ℂ} {s : ℂ}

/-- The phase `ζ ^ (1/2) p(s, ζ)`. -/
noncomputable def sqrtPhase (p : ℂ → ℂ → ℂ) (s ζ : ℂ) : ℂ := ζ ^ (1 / 2 : ℂ) * p s ζ

/-- The right factor `ζ ^ (-σ₃/4) M exp (-θ σ₃)`. -/
noncomputable def sqrtGauge (p : ℂ → ℂ → ℂ) (s ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  airyLeft ζ * !![exp (-sqrtPhase p s ζ), 0; 0, exp (sqrtPhase p s ζ)]

theorem sqrtGauge_diag (p : ℂ → ℂ → ℂ) (s ζ : ℂ) : sqrtGauge p s ζ = airyLeft ζ *
    Matrix.diagonal fun i ↦ exp ((![-sqrtPhase p s ζ, sqrtPhase p s ζ] : Fin 2 → ℂ) i) := by
  rw [sqrtGauge]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem det_sqrtGauge {ζ : ℂ} (h : ζ ≠ 0) : (sqrtGauge p s ζ).det = 1 := by
  rw [sqrtGauge, Matrix.det_mul, det_airyLeft h, Matrix.det_fin_two_of, ← exp_add]; simp

/-- The right factor in terms of `x = ζ ^ (1/4)`. -/
noncomputable def sqrtG (p : ℂ → ℂ → ℂ) (s x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt 2 : ℂ)⁻¹ * x⁻¹ * exp (-(x ^ 2 * p s (x ^ 4))),
    (Real.sqrt 2 : ℂ)⁻¹ * (I * x⁻¹) * exp (x ^ 2 * p s (x ^ 4));
    (Real.sqrt 2 : ℂ)⁻¹ * (I * x) * exp (-(x ^ 2 * p s (x ^ 4))),
    (Real.sqrt 2 : ℂ)⁻¹ * x * exp (x ^ 2 * p s (x ^ 4))]

theorem sqrtPhase_eq (p : ℂ → ℂ → ℂ) (s ζ : ℂ) :
    sqrtPhase p s ζ = (ζ ^ (1 / 4 : ℂ)) ^ 2 * p s ((ζ ^ (1 / 4 : ℂ)) ^ 4) := by
  rw [sqrtPhase, quarter_pow_four, ← cpow_nat_mul]
  norm_num

theorem sqrtGauge_eq (p : ℂ → ℂ → ℂ) (s ζ : ℂ) :
    sqrtGauge p s ζ = sqrtG p s (ζ ^ (1 / 4 : ℂ)) := by
  have h : ζ ^ (-1 / 4 : ℂ) = (ζ ^ (1 / 4 : ℂ))⁻¹ := by rw [← cpow_neg]; norm_num
  rw [sqrtGauge, sqrtPhase_eq, airyLeft_eq, h, sqrtG]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem det_sqrtG {x : ℂ} (h : x ≠ 0) : (sqrtG p s x).det = 1 := by
  have e : exp (-(x ^ 2 * p s (x ^ 4))) * exp (x ^ 2 * p s (x ^ 4)) = 1 := by
    rw [← exp_add]; simp
  have hx : x⁻¹ * x = 1 := inv_mul_cancel₀ h
  rw [sqrtG, Matrix.det_fin_two_of]
  linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * (1 - I ^ 2)) * (x⁻¹ * x) * e +
    ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * (1 - I ^ 2)) * hx + (1 - I ^ 2) * sqrt_two_inv_sq
      - (1 / 2) * I_sq

/-! ### The linear equations -/

/-- The matrix of `∂_ζ R = Q R`, with `a = p` and `b = ∂_ζ p`. -/
noncomputable def sqrtQ (a b ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(1 / 4) * ζ⁻¹, I * (b + a / 2 * ζ⁻¹); -I * (ζ * b + a / 2), 1 / 4 * ζ⁻¹]

/-- The matrix of `∂_s R = Q R`, with `a = ∂_s p`. -/
noncomputable def sqrtQs (a ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, I * a; -I * ζ * a, 0]

theorem hasDerivAt_sqrtG (hz : ∀ s z, HasDerivAt (p s) (pz s z) z) {x : ℂ} (hx : x ≠ 0) :
    HasDerivAt (sqrtG p s)
      ((4 * x ^ 3) • (sqrtQ (p s (x ^ 4)) (pz s (x ^ 4)) (x ^ 4) * sqrtG p s x)) x := by
  have h1 : HasDerivAt (fun x ↦ x ^ 2 * p s (x ^ 4))
      (2 * x * p s (x ^ 4) + 4 * x ^ 5 * pz s (x ^ 4)) x := by
    have h4 : HasDerivAt (fun x : ℂ ↦ x ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
    have h2 : HasDerivAt (fun x : ℂ ↦ x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine (h2.mul ((hz s (x ^ 4)).comp x h4)).congr_deriv ?_
    simp only [Function.comp_apply]; ring
  have h1' : HasDerivAt (fun x ↦ -(x ^ 2 * p s (x ^ 4)))
      (-(2 * x * p s (x ^ 4) + 4 * x ^ 5 * pz s (x ^ 4))) x := h1.neg
  have h2 := hasDerivAt_inv hx
  have h3 := hasDerivAt_id' x
  refine hasDerivAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    refine ((h2.const_mul (Real.sqrt 2 : ℂ)⁻¹).mul h1'.cexp).congr_deriv ?_
    simp only [sqrtQ, sqrtG, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  | 0, 1 =>
    refine (((h2.const_mul I).const_mul (Real.sqrt 2 : ℂ)⁻¹).mul h1.cexp).congr_deriv ?_
    simp only [sqrtQ, sqrtG, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    field_simp
    ring_nf
  | 1, 0 =>
    refine (((h3.const_mul I).const_mul (Real.sqrt 2 : ℂ)⁻¹).mul h1'.cexp).congr_deriv ?_
    simp only [sqrtQ, sqrtG, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    field_simp
    ring_nf
  | 1, 1 =>
    refine ((h3.const_mul (Real.sqrt 2 : ℂ)⁻¹).mul h1.cexp).congr_deriv ?_
    simp only [sqrtQ, sqrtG, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    field_simp
    ring_nf
    simp only [I_sq]
    ring

theorem hasDerivAt_sqrtG_param (hs : ∀ s z, HasDerivAt (fun s ↦ p s z) (ps s z) s) {x : ℂ}
    (hx : x ≠ 0) (s : ℂ) :
    HasDerivAt (fun s ↦ sqrtG p s x) (sqrtQs (ps s (x ^ 4)) (x ^ 4) * sqrtG p s x) s := by
  have h1 : HasDerivAt (fun s ↦ x ^ 2 * p s (x ^ 4)) (x ^ 2 * ps s (x ^ 4)) s :=
    (hs s (x ^ 4)).const_mul (x ^ 2)
  have h1' : HasDerivAt (fun s ↦ -(x ^ 2 * p s (x ^ 4))) (-(x ^ 2 * ps s (x ^ 4))) s := h1.neg
  refine hasDerivAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    refine (h1'.cexp.const_mul ((Real.sqrt 2 : ℂ)⁻¹ * x⁻¹)).congr_deriv ?_
    simp only [sqrtQs, sqrtG, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  | 0, 1 =>
    refine (h1.cexp.const_mul ((Real.sqrt 2 : ℂ)⁻¹ * (I * x⁻¹))).congr_deriv ?_
    simp only [sqrtQs, sqrtG, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring_nf
  | 1, 0 =>
    refine (h1'.cexp.const_mul ((Real.sqrt 2 : ℂ)⁻¹ * (I * x))).congr_deriv ?_
    simp only [sqrtQs, sqrtG, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring_nf
  | 1, 1 =>
    refine (h1.cexp.const_mul ((Real.sqrt 2 : ℂ)⁻¹ * x)).congr_deriv ?_
    simp only [sqrtQs, sqrtG, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring_nf
    simp only [I_sq]
    ring

theorem hasDerivAt_sqrtGauge (hz : ∀ s z, HasDerivAt (p s) (pz s z) z) {ζ : ℂ}
    (h : ζ ∈ slitPlane) :
    HasDerivAt (sqrtGauge p s) (sqrtQ (p s ζ) (pz s ζ) ζ * sqrtGauge p s ζ) ζ := by
  have h0 := slitPlane_ne_zero h
  have hx := quarter_ne_zero h0
  have h4 := quarter_pow_four ζ
  have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ ^ (1 / 4 : ℂ)) (ζ ^ (1 / 4 : ℂ) / (4 * ζ)) ζ := by
    refine ((hasDerivAt_id ζ).cpow_const h).congr_deriv ?_
    rw [id, cpow_sub _ _ h0, cpow_one, mul_one]; field_simp
  have h2 := (hasDerivAt_sqrtG (s := s) hz hx).scomp ζ h1
  rw [funext (sqrtGauge_eq p s)]
  refine h2.congr_deriv ?_
  rw [h4, smul_smul]
  have : ζ ^ (1 / 4 : ℂ) / (4 * ζ) * (4 * (ζ ^ (1 / 4 : ℂ)) ^ 3) = 1 := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq (by simpa using h0)]
    linear_combination 4 * h4
  rw [this, one_smul]

theorem hasDerivAt_sqrtGauge_param (hs : ∀ s z, HasDerivAt (fun s ↦ p s z) (ps s z) s) {ζ : ℂ}
    (h : ζ ≠ 0) (s : ℂ) :
    HasDerivAt (fun s ↦ sqrtGauge p s ζ) (sqrtQs (ps s ζ) ζ * sqrtGauge p s ζ) s := by
  simp only [sqrtGauge_eq]
  have := hasDerivAt_sqrtG_param hs (quarter_ne_zero h) s
  rwa [quarter_pow_four] at this

/-- Rotation of `x` by a quarter turn is multiplication by the jump on the negative axis. -/
theorem sqrtG_rotate (p : ℂ → ℂ → ℂ) (s x : ℂ) :
    sqrtG p s (-I * x) = sqrtG p s x * !![0, -1; 1, 0] := by
  have h2 : (-I * x) ^ 2 = -x ^ 2 := by linear_combination x ^ 2 * I_sq
  have h4 : (-I * x) ^ 4 = x ^ 4 := by
    rw [show (-I * x) ^ 4 = ((-I * x) ^ 2) ^ 2 by ring, h2]; ring
  have h1 : (-I * x)⁻¹ = I * x⁻¹ := by
    rw [mul_inv, inv_neg, inv_I, neg_neg]
  rw [sqrtG, sqrtG, h4, h2, h1, neg_mul, neg_neg]
  set e₁ := exp (x ^ 2 * p s (x ^ 4))
  set e₂ := exp (-(x ^ 2 * p s (x ^ 4)))
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨⟨by ring, ?_⟩, ?_, by ring⟩
  · linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * x⁻¹ * e₂) * I_sq
  · linear_combination (-(Real.sqrt 2 : ℂ)⁻¹ * x * e₁) * I_sq

/-! ### The conditions on the rays -/

/-- A ray other than the negative axis, on which the jump is damped. -/
theorem rayGauge_sqrtGauge (hz : ∀ s z, HasDerivAt (p s) (pz s z) z) {γ : Ray} (h0 : γ.base = 0)
    (hs : γ.dir ∈ slitPlane) {J : Matrix (Fin 2) (Fin 2) ℂ} (N : ℝ)
    (h : ∀ i j, (J - 1) i j ≠ 0 ∨ (J⁻¹ - 1) i j ≠ 0 →
      ∀ M : ℝ, (fun w ↦ exp (((![-1, 1] : Fin 2 → ℂ) i - (![-1, 1] : Fin 2 → ℂ) j) *
        sqrtPhase p s w)) =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier)] fun w ↦ ‖w‖ ^ M) :
    RayGauge γ (sqrtGauge p s) J 1 N (sqrtGauge p s) (sqrtGauge p s) := by
  have hsl := Ray.eventually_slitPlane h0 1 hs
  obtain ⟨h1, h2⟩ := isBigO_airyLeft
    (l := cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier)) inf_le_left
  have e : ∀ w, ∀ i : Fin 2, (![-sqrtPhase p s w, sqrtPhase p s w] : Fin 2 → ℂ) i =
      (![-1, 1] : Fin 2 → ℂ) i * sqrtPhase p s w := by
    intro w i; fin_cases i <;> simp
  refine .of_isBigO (P := airyLeft)
    (φ := fun i w ↦ (![-sqrtPhase p s w, sqrtPhase p s w] : Fin 2 → ℂ) i)
    (b := 1 / 4) N (sqrtGauge_diag p s) ?_ h1 h2 ?_
    fun i j hij ↦ (h i j hij _).congr_left fun w ↦ by rw [e, e, ← sub_mul]
  · filter_upwards [hsl] with w hw
    exact ⟨(hasDerivAt_sqrtGauge hz hw).differentiableAt, det_sqrtGauge (slitPlane_ne_zero hw)⟩
  · filter_upwards [hsl] with w hw using det_airyLeft (slitPlane_ne_zero hw)

/-- The negative axis. -/
theorem rayGauge_sqrtGauge_pi (hz : ∀ s z, HasDerivAt (p s) (pz s z) z) (N : ℝ) (s : ℂ) :
    ∃ Rr Rl, RayGauge (Ray.ofAngle π) (sqrtGauge p s) !![0, -1; 1, 0] 1 N Rr Rl := by
  have hneg : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle π).carrier),
      -w ∈ slitPlane := by
    filter_upwards [Ray.eventually_strip (Ray.base_ofAngle π) 1 1] with w hw
    have h1 := hw.1
    rw [Ray.dir_ofAngle_pi, map_neg, map_one, mul_neg_one] at h1
    exact Or.inl (by linarith)
  set ε := exp ((π / 4 : ℂ) * I) with hε
  have hε0 : ε ≠ 0 := exp_ne_zero _
  have hε2 : ε⁻¹ = -I * ε := by
    have : ε * ε = I := by
      rw [hε, ← exp_add, show (π / 4 : ℂ) * I + π / 4 * I = π / 2 * I by ring,
        exp_pi_div_two_mul_I]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (-I) * this - I_sq
  have hd : ∀ {a : ℂ}, a ≠ 0 → ∀ {w : ℂ}, -w ∈ slitPlane →
      DifferentiableAt ℂ (fun w ↦ sqrtG p s (a * (-w) ^ (1 / 4 : ℂ))) w ∧
        (sqrtG p s (a * (-w) ^ (1 / 4 : ℂ))).det = 1 := by
    intro a ha w hw
    have h1 : a * (-w) ^ (1 / 4 : ℂ) ≠ 0 := mul_ne_zero ha (quarter_ne_zero (slitPlane_ne_zero hw))
    refine ⟨?_, det_sqrtG h1⟩
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ a * (-w) ^ (1 / 4 : ℂ)) w :=
      (differentiableAt_id.neg.cpow_const hw).const_mul a
    exact DifferentiableAt.comp (g := sqrtG p s) w (hasDerivAt_sqrtG hz h1).differentiableAt h2
  refine ⟨fun w ↦ sqrtG p s (ε * (-w) ^ (1 / 4 : ℂ)), fun w ↦ sqrtG p s (ε⁻¹ * (-w) ^ (1 / 4 : ℂ)),
    .of_exact N (by simp [Matrix.det_fin_two]) ?_ ?_ ?_⟩
  · filter_upwards [hneg] with w hw
    refine ⟨(hd hε0 hw).1, (hd hε0 hw).2, fun h ↦ ?_⟩
    rw [sqrtGauge_eq, neg_cpow_of_im_pos (Ray.mem_right_pi.1 h), ← mul_assoc, hε, ← exp_add]
    rw [show (π / 4 : ℂ) * I + -(π * (1 / 4) * I) = 0 by ring, exp_zero, one_mul]
  · filter_upwards [hneg] with w hw
    refine ⟨(hd (inv_ne_zero hε0) hw).1, (hd (inv_ne_zero hε0) hw).2, fun h ↦ ?_⟩
    have h1 : 0 < (-w).im := by rw [neg_im]; exact neg_pos.2 (Ray.mem_left_pi.1 h)
    have h2 := neg_cpow_of_im_pos h1 (1 / 4)
    rw [neg_neg] at h2
    change sqrtG p s _ = _
    rw [sqrtGauge_eq, h2, hε, ← exp_neg]
    congr 3; ring
  · refine .of_forall fun w ↦ ?_
    rw [← sqrtG_rotate, hε2, mul_assoc]

theorem continuousAt_sqrtGauge (hc : Continuous fun q : ℂ × ℂ ↦ p q.1 q.2) (s : ℂ) {ζ : ℂ}
    (h : ζ ∈ slitPlane) : ContinuousAt (fun q : ℂ × ℂ ↦ sqrtGauge p q.1 q.2) (s, ζ) := by
  have h1 : ContinuousAt (fun q : ℂ × ℂ ↦ q.2 ^ (1 / 4 : ℂ)) (s, ζ) :=
    ContinuousAt.comp (f := Prod.snd) (continuousAt_cpow_const h) continuousAt_snd
  have h0 : (s, ζ).2 ^ (1 / 4 : ℂ) ≠ 0 := quarter_ne_zero (slitPlane_ne_zero h)
  have h2 := hc.continuousAt (x := (s, ζ))
  simp only [sqrtGauge_eq]
  refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [sqrtG, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
    Fin.mk_one, quarter_pow_four] <;> fun_prop (disch := exact h0)

/-- **The conditions for the Lax pair.** The jump on the negative axis is `[[0, -1], [1, 0]]`, and
the jumps on the other rays are damped by `exp (-θ σ₃)`. -/
theorem isLaxProblem_sqrtGauge {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : IsSectorAngles θ)
    {D : JumpData (Fin 2) (Fin (n + 1))} (hD : ∀ k, D.ray k = Ray.ofAngle (θ k))
    {J : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ} {R : ℂ → ModelRHP (Fin 2) (Fin (n + 1))}
    {U : Set ℂ} (hU : IsOpen U) (hRD : ∀ s, (R s).toJumpData = D)
    (hadm : ∀ s ∈ U, (R s).Admissible)
    (hJ : ∀ k z, D.jump k z = J k)
    (hJ1 : ∀ k, (J k).det = 1) (hL : ∀ s z, (R s).leftFactor z = 1)
    (hE : ∀ s z, (R s).expansion z = 1) (hR : ∀ s z, (R s).rightFactor z = sqrtGauge p s z)
    (hz : ∀ s z, HasDerivAt (p s) (pz s z) z)
    (hs : ∀ s z, HasDerivAt (fun s ↦ p s z) (ps s z) s)
    (hc : Continuous fun q : ℂ × ℂ ↦ p q.1 q.2) (hlast : J (Fin.last n) = !![0, -1; 1, 0])
    (hdecay : ∀ s ∈ U, ∀ k : Fin n, ∀ i j,
      (J k.castSucc - 1) i j ≠ 0 ∨ ((J k.castSucc)⁻¹ - 1) i j ≠ 0 →
      ∀ M : ℝ, (fun w ↦ exp (((![-1, 1] : Fin 2 → ℂ) i - (![-1, 1] : Fin 2 → ℂ) j) *
        sqrtPhase p s w)) =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * 1)
          (Ray.ofAngle (θ k.castSucc)).carrier)] fun w ↦ ‖w‖ ^ M) :
    IsLaxProblem R D J U (fun s z ↦ sqrtQ (p s z) (pz s z) z) fun s z ↦ sqrtQs (ps s z) z := by
  have hR' : ∀ s, (R s).rightFactor = sqrtGauge p s := fun s ↦ funext (hR s)
  have hoff : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, z ∈ slitPlane := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using hθ.mem_slitPlane hD hz
  refine ⟨hU, hRD, hadm, .of_const hJ hJ1, hL, hE, JumpData.separated_of_base_zero
    (fun k ↦ by rw [hD]; rfl) (by simpa only [hD] using hθ.disjoint) 1, fun s hs' N k ↦ ?_, ?_, ?_,
    ?_, ?_, fun s₀ _ ↦ ?_⟩
  · rw [hR', hD]
    induction k using Fin.lastCases with
    | last => rw [hθ.last, hlast]; exact rayGauge_sqrtGauge_pi hz N s
    | cast k =>
      have h1 : (Ray.ofAngle (θ k.castSucc)).dir ∈ slitPlane := by
        have h2 : arg (exp (θ k.castSucc * I)) = θ k.castSucc := by
          rw [arg_exp_mul_I, toIocMod_eq_self]
          exact ⟨(hθ.mem _).1, by linarith [(hθ.mem k.castSucc).2]⟩
        rw [Ray.dir_ofAngle, mem_slitPlane_iff_arg, h2]
        exact ⟨(hθ.lt_pi k).ne, exp_ne_zero _⟩
      exact ⟨_, _, rayGauge_sqrtGauge hz (Ray.base_ofAngle _) h1 N (hdecay s hs' k)⟩
  · filter_upwards [hoff] with z hz' s _
    rw [hR']; exact det_sqrtGauge (slitPlane_ne_zero hz')
  · filter_upwards [hoff] with z hz' s _
    rw [hR']; exact hasDerivAt_sqrtGauge hz hz'
  · filter_upwards [hoff] with z hz' s _
    simp only [hR]; exact hasDerivAt_sqrtGauge_param hs (slitPlane_ne_zero hz') s
  · filter_upwards [hoff] with z hz' s _
    simp only [hR]; exact continuousAt_sqrtGauge hc s hz'
  · simp only [hR]
    obtain ⟨h1, h2⟩ := isBigO_airyLeft (l := cobounded ℂ ⊓ 𝓟 D.contourᶜ) inf_le_left
    refine exists_ratio_bound (P := airyLeft)
      (φ := fun i s z ↦ (![-sqrtPhase p s z, sqrtPhase p s z] : Fin 2 → ℂ) i) (by norm_num)
      (sqrtGauge_diag p) h1 h2 fun r ↦ ?_
    have hK : IsCompact (closedBall s₀ 1 ×ˢ closedBall (0 : ℂ) r) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨C, hC⟩ : ∃ C, ∀ q ∈ closedBall s₀ 1 ×ˢ closedBall (0 : ℂ) r,
        ‖p q.1 q.2 - p s₀ q.2‖ ≤ C :=
      hK.exists_bound_of_continuousOn
        (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).continuousOn
    refine ⟨|r| ^ (1 / 2 : ℝ) * |C|, ?_⟩
    filter_upwards [closedBall_mem_nhds s₀ one_pos] with s hs i z hz
    have h3 : ‖sqrtPhase p s z - sqrtPhase p s₀ z‖ ≤ |r| ^ (1 / 2 : ℝ) * |C| := by
      have e : sqrtPhase p s z - sqrtPhase p s₀ z =
          z ^ ((1 / 2 : ℝ) : ℂ) * (p s z - p s₀ z) := by
        rw [sqrtPhase, sqrtPhase]; push_cast; ring
      rw [e, norm_mul, norm_cpow_real]
      gcongr
      · exact hz.trans (le_abs_self r)
      · exact (hC (s, z) ⟨hs, by simpa using hz⟩).trans (le_abs_self C)
    fin_cases i
    · change ‖-sqrtPhase p s z - -sqrtPhase p s₀ z‖ ≤ _
      rw [neg_sub_neg, norm_sub_rev]; exact h3
    · exact h3

/-! ### Upper and lower triangular jumps -/

/-- The decay condition for an upper triangular jump. -/
theorem damped_upper {l : Filter ℂ} {t : ℂ} (h : ∀ᶠ w in l, (-2 * sqrtPhase p s w).re ≤ -‖w‖)
    (i j : Fin 2) (hij : ((!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0 ∨
      ((!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ - 1) i j ≠ 0) :
    ∀ᶠ w in l,
      (((![-1, 1] : Fin 2 → ℂ) i - (![-1, 1] : Fin 2 → ℂ) j) * sqrtPhase p s w).re ≤ -‖w‖ := by
  rw [upper_inv] at hij
  have : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  obtain ⟨rfl, rfl⟩ := this
  convert h using 5
  change (-1 : ℂ) - 1 = -2
  norm_num

/-- The decay condition for a lower triangular jump. -/
theorem damped_lower {l : Filter ℂ} {t : ℂ} (h : ∀ᶠ w in l, (2 * sqrtPhase p s w).re ≤ -‖w‖)
    (i j : Fin 2) (hij : ((!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0 ∨
      ((!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ - 1) i j ≠ 0) :
    ∀ᶠ w in l,
      (((![-1, 1] : Fin 2 → ℂ) i - (![-1, 1] : Fin 2 → ℂ) j) * sqrtPhase p s w).re ≤ -‖w‖ := by
  rw [lower_inv] at hij
  have : i = 1 ∧ j = 0 := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  obtain ⟨rfl, rfl⟩ := this
  convert h using 5
  change (1 : ℂ) - -1 = 2
  norm_num

end RiemannHilbert
