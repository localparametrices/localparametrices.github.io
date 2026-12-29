module

public import LocalParametrices.Model.PainleveVEquation

/-!
# Special cases of the Painlevé V model problem

* `pvSplit`: the matrix which is `!![1, -1; 0, 1]` in the upper region `Ω₊`, `!![1, 0; -1, 1]` in
  the lower region `Ω₋`, and `1` in the other regions.
* `pvTrivial_isSolution`: for `α₁ = α₂ = β₁ = β₂ = 0`, the function
  `exp (i s ζ σ₃ / 2) * pvSplit ζ` solves the model problem. By `pvTrivial_isBigO` all its
  coefficients `Ψ₁, Ψ₂, …` are zero.
* `pvPure`: the case `α₁ = α₂ = 0`, `β₁ = -β₀`, `β₂ = β₀` of the sine kernel, with
  `γ = 1 - exp (2πi β₀)`. The jumps are `pvPure_J`.
* `pvIIKS_hasJump_segment`, `pvIIKS_no_jump`: the function `σ₃ Ψ H exp (-i s ζ σ₃ / 2) σ₃` of Its,
  Izergin, Korepin and Slavnov, where `H = pvSplit⁻¹`, has a jump on `(-1, 1)` only, and it is
  the one of the sine kernel.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

variable {s ζ : ℂ}

/-! ### The regions -/

/-- The matrix `!![1, -1; 0, 1]` in the upper region, `!![1, 0; -1, 1]` in the lower region, and
`1` elsewhere. -/
noncomputable def pvSplit (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if |ζ.re| < 1 + |ζ.im| then
    if 0 < ζ.im then !![1, -1; 0, 1] else if ζ.im < 0 then !![1, 0; -1, 1] else 1
  else 1

theorem pvSplit_upper (h : 0 < ζ.im) (h1 : |ζ.re| < 1 + ζ.im) : pvSplit ζ = !![1, -1; 0, 1] := by
  rw [pvSplit, ite_eq_left (by rwa [abs_of_pos h]), ite_eq_left h]

theorem pvSplit_lower (h : ζ.im < 0) (h1 : |ζ.re| < 1 - ζ.im) : pvSplit ζ = !![1, 0; -1, 1] := by
  rw [pvSplit, ite_eq_left (by rwa [abs_of_neg h, ← sub_eq_add_neg]), ite_eq_right h.not_gt,
    ite_eq_left h]

theorem pvSplit_outer (h : 1 + |ζ.im| ≤ |ζ.re|) : pvSplit ζ = 1 := by
  rw [pvSplit, ite_eq_right h.not_gt]

theorem det_pvSplit (ζ : ℂ) : (pvSplit ζ).det = 1 := by
  unfold pvSplit
  split_ifs <;> simp [Matrix.det_fin_two]

/-- The value of `pvSplit` on the right side of `Γₖ`. -/
noncomputable def pvSplitRight (k : Fin 6) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![if 1 ≤ z.re then 1 else !![1, 0; -1, 1], 1, !![1, -1; 0, 1], 1, 1, !![1, 0; -1, 1]] k

/-- The value of `pvSplit` on the left side of `Γₖ`. -/
noncomputable def pvSplitLeft (k : Fin 6) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![if 1 ≤ z.re then 1 else !![1, -1; 0, 1], !![1, -1; 0, 1], 1, 1, !![1, 0; -1, 1], 1] k

private theorem pv_side (k : Fin 6) (w : ℂ) : ((w - (pvRay k).base) * conj (pvRay k).dir).im =
    (w.im - (pvBase k).im) * Real.cos (pvAngle k) -
      (w.re - (pvBase k).re) * Real.sin (pvAngle k) := by
  rw [pvRay, Ray.dir_ofAngleAt, Ray.base_ofAngleAt, mul_im, conj_re, conj_im,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, sub_re, sub_im]
  ring

private theorem mul_neg_iff_right {a b : ℝ} (h : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h1 ↦ by by_contra! h2; exact h1.not_ge (mul_nonneg h.le h2), mul_neg_of_pos_of_neg h⟩

private theorem cos_aux : Real.cos (3 * π / 4) = -(√2 / 2) ∧ Real.sin (3 * π / 4) = √2 / 2 := by
  rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact ⟨rfl, rfl⟩

/-- The values of `pvSplit` on both sides of each ray. -/
theorem pvSplit_side {k : Fin 6} {z : ℂ} (hz : z ∈ (pvRay k).carrier) (hz1 : z ≠ 1) :
    (∀ᶠ w in 𝓝[(pvRay k).right] z, pvSplit w = pvSplitRight k z) ∧
      ∀ᶠ w in 𝓝[(pvRay k).left] z, pvSplit w = pvSplitLeft k z := by
  have hpos := pvRay_position hz
  have h2 : (0 : ℝ) < √2 / 2 := by positivity
  obtain ⟨hc, hs⟩ := cos_aux
  have hre : Continuous fun w : ℂ ↦ w.re := continuous_re
  have him : Continuous fun w : ℂ ↦ w.im := continuous_im
  have key : ∀ {S : Set ℂ} {p : ℂ → Prop}, (∀ᶠ w in 𝓝 z, w ∈ S → p w) → ∀ᶠ w in 𝓝[S] z, p w :=
    fun h ↦ eventually_nhdsWithin_iff.2 h
  have gt : ∀ {f : ℂ → ℝ} (c : ℝ), Continuous f → c < f z → ∀ᶠ w in 𝓝 z, c < f w :=
    fun c hf h ↦ hf.continuousAt.eventually_const_lt h
  have lt : ∀ {f : ℂ → ℝ} (c : ℝ), Continuous f → f z < c → ∀ᶠ w in 𝓝 z, f w < c :=
    fun c hf h ↦ hf.continuousAt.eventually_lt_const h
  match k with
  | 0 =>
    obtain ⟨h3, h4⟩ : z.im = 0 ∧ -1 < z.re := hpos
    have hside : ∀ w, ((w - (pvRay 0).base) * conj (pvRay 0).dir).im = w.im := fun w ↦ by
      rw [pv_side]; simp [pvBase, pvAngle]
    rcases lt_trichotomy z.re 1 with h5 | h5 | h5
    · constructor <;> refine key ?_ <;> filter_upwards [gt _ hre h4, lt _ hre h5] with w h6 h7 hw
      · have hw : ((w - _) * conj _).im < 0 := hw
        rw [hside] at hw
        rw [pvSplit_lower hw (by rw [abs_lt]; constructor <;> linarith)]
        simp [pvSplitRight, h5.not_ge]
      · have hw : 0 < ((w - _) * conj _).im := hw
        rw [hside] at hw
        rw [pvSplit_upper hw (by rw [abs_lt]; constructor <;> linarith)]
        simp [pvSplitLeft, h5.not_ge]
    · exact absurd (Complex.ext h5 h3) hz1
    · have h8 : ∀ᶠ w in 𝓝 z, 1 + |w.im| < |w.re| := by
        have : 1 + |z.im| < |z.re| := by
          rw [h3, abs_zero, add_zero]; exact h5.trans_le (le_abs_self _)
        exact (by fun_prop : ContinuousAt (fun w : ℂ ↦ 1 + |w.im|) z).eventually_lt
          (by fun_prop) this
      constructor <;> refine key ?_ <;> filter_upwards [h8] with w h9 _
      · rw [pvSplit_outer h9.le]; simp [pvSplitRight, h5.le]
      · rw [pvSplit_outer h9.le]; simp [pvSplitLeft, h5.le]
  | 1 =>
    obtain ⟨h3, h4⟩ : 0 < z.im ∧ 1 < z.re := hpos
    have hside : ∀ w, ((w - (pvRay 1).base) * conj (pvRay 1).dir).im =
        √2 / 2 * (w.im - (w.re - 1)) := fun w ↦ by
      rw [pv_side]; simp [pvBase, pvAngle]; ring
    constructor <;> refine key ?_ <;> filter_upwards [gt _ him h3, gt _ hre h4] with w h6 h7 hw
    · have hw : ((w - _) * conj _).im < 0 := hw
      rw [hside, mul_neg_iff_right h2] at hw
      refine pvSplit_outer ?_
      rw [abs_of_pos h6, abs_of_pos (by linarith)]; linarith
    · have hw : 0 < ((w - _) * conj _).im := hw
      rw [hside, mul_pos_iff_of_pos_left h2] at hw
      exact pvSplit_upper h6 (by rw [abs_lt]; constructor <;> linarith)
  | 2 =>
    obtain ⟨h3, h4⟩ : 0 < z.im ∧ z.re < -1 := hpos
    have hside : ∀ w, ((w - (pvRay 2).base) * conj (pvRay 2).dir).im =
        √2 / 2 * (-w.im - (w.re + 1)) := fun w ↦ by
      rw [pv_side]; simp [pvBase, pvAngle, hc, hs]; ring
    constructor <;> refine key ?_ <;> filter_upwards [gt _ him h3, lt _ hre h4] with w h6 h7 hw
    · have hw : ((w - _) * conj _).im < 0 := hw
      rw [hside, mul_neg_iff_right h2] at hw
      exact pvSplit_upper h6 (by rw [abs_lt]; constructor <;> linarith)
    · have hw : 0 < ((w - _) * conj _).im := hw
      rw [hside, mul_pos_iff_of_pos_left h2] at hw
      refine pvSplit_outer ?_
      rw [abs_of_pos h6, abs_of_neg (by linarith)]; linarith
  | 3 =>
    obtain ⟨h3, h4⟩ : z.im = 0 ∧ z.re < -1 := hpos
    have h8 : ∀ᶠ w in 𝓝 z, 1 + |w.im| < |w.re| := by
      have : 1 + |z.im| < |z.re| := by
        rw [h3, abs_zero, add_zero, abs_of_neg (by linarith)]; linarith
      exact (by fun_prop : ContinuousAt (fun w : ℂ ↦ 1 + |w.im|) z).eventually_lt
        (by fun_prop) this
    constructor <;> refine key ?_ <;> filter_upwards [h8] with w h9 _ using pvSplit_outer h9.le
  | 4 =>
    obtain ⟨h3, h4⟩ : z.im < 0 ∧ z.re < -1 := hpos
    have hside : ∀ w, ((w - (pvRay 4).base) * conj (pvRay 4).dir).im =
        √2 / 2 * (-w.im + (w.re + 1)) := fun w ↦ by
      rw [pv_side]; simp [pvBase, pvAngle, hc, hs]; ring
    constructor <;> refine key ?_ <;> filter_upwards [lt _ him h3, lt _ hre h4] with w h6 h7 hw
    · have hw : ((w - _) * conj _).im < 0 := hw
      rw [hside, mul_neg_iff_right h2] at hw
      refine pvSplit_outer ?_
      rw [abs_of_neg h6, abs_of_neg (by linarith)]; linarith
    · have hw : 0 < ((w - _) * conj _).im := hw
      rw [hside, mul_pos_iff_of_pos_left h2] at hw
      exact pvSplit_lower h6 (by rw [abs_lt]; constructor <;> linarith)
  | 5 =>
    obtain ⟨h3, h4⟩ : z.im < 0 ∧ 1 < z.re := hpos
    have hside : ∀ w, ((w - (pvRay 5).base) * conj (pvRay 5).dir).im =
        √2 / 2 * (w.im + (w.re - 1)) := fun w ↦ by
      rw [pv_side]; simp [pvBase, pvAngle]; ring
    constructor <;> refine key ?_ <;> filter_upwards [lt _ him h3, gt _ hre h4] with w h6 h7 hw
    · have hw : ((w - _) * conj _).im < 0 := hw
      rw [hside, mul_neg_iff_right h2] at hw
      exact pvSplit_lower h6 (by rw [abs_lt]; constructor <;> linarith)
    · have hw : 0 < ((w - _) * conj _).im := hw
      rw [hside, mul_pos_iff_of_pos_left h2] at hw
      refine pvSplit_outer ?_
      rw [abs_of_neg h6, abs_of_pos (by linarith)]; linarith

/-! ### The trivial case -/

/-- The parameters `α₁ = α₂ = β₁ = β₂ = 0`. -/
def pvZero : PVParam := ⟨0, 0, 0, 0⟩

/-- The matrix `exp (i s ζ σ₃ / 2)`. -/
noncomputable def pvPhase (s ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (I * s * ζ / 2), 0; 0, exp (-(I * s * ζ / 2))]

/-- The solution for `α₁ = α₂ = β₁ = β₂ = 0`. -/
noncomputable def pvTrivial (s ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := pvPhase s ζ * pvSplit ζ

theorem differentiable_pvPhase (s : ℂ) : Differentiable ℂ (pvPhase s) := by
  intro ζ
  rw [← differentiableWithinAt_univ]
  refine ModelRHP.differentiableWithinAt_matrix fun i j ↦ ?_
  rw [differentiableWithinAt_univ]
  fin_cases i <;> fin_cases j <;> simp only [pvPhase, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    fun_prop

theorem det_pvPhase (s ζ : ℂ) : (pvPhase s ζ).det = 1 := by
  simp [pvPhase, Matrix.det_fin_two, ← exp_add]

theorem inv_pvPhase (s ζ : ℂ) : (pvPhase s ζ)⁻¹ =
    !![exp (-(I * s * ζ / 2)), 0; 0, exp (I * s * ζ / 2)] := by
  rw [Matrix.inv_def, det_pvPhase, Ring.inverse_one, one_smul, pvPhase, Matrix.adjugate_fin_two_of]
  simp

theorem pvZero_J : pvZero.J = ![!![1, -1; 1, 0], !![1, -1; 0, 1], !![1, 1; 0, 1], 1,
    !![1, 0; -1, 1], !![1, 0; 1, 1]] := by
  simp [PVParam.J, pvZero, PVParam.α, PVParam.β, Matrix.one_fin_two]

private theorem trivial_jump (k : Fin 6) (z : ℂ) :
    pvSplitLeft k z = pvSplitRight k z * (pvJumpData pvZero).jump k z := by
  change _ = _ * if k = 0 ∧ 1 ≤ z.re then 1 else pvZero.J k
  rw [pvZero_J]
  by_cases h : 1 ≤ z.re <;> fin_cases k <;>
    simp [pvSplitLeft, pvSplitRight, h, Matrix.one_fin_two]

private theorem pv_ne_one {q : PVParam} {z : ℂ} (h : z ∉ (pvJumpData q).basePoints) : z ≠ 1 := by
  rintro rfl
  exact h (by rw [pv_basePoints]; simp)

theorem pvTrivial_hasJump (s : ℂ) : (pvJumpData pvZero).HasJump (pvTrivial s) := by
  intro k z hz hzb
  obtain ⟨h1, h2⟩ := pvSplit_side hz (pv_ne_one hzb)
  have hE : Tendsto (pvPhase s) (𝓝 z) (𝓝 (pvPhase s z)) := (differentiable_pvPhase s z).continuousAt
  refine ⟨pvPhase s z * pvSplitRight k z, ?_, ?_⟩
  · refine ((hE.mono_left nhdsWithin_le_nhds).mul_const _).congr' ?_
    filter_upwards [h1] with w hw
    rw [pvTrivial, hw]
  · rw [Matrix.mul_assoc, ← trivial_jump]
    refine ((hE.mono_left nhdsWithin_le_nhds).mul_const _).congr' ?_
    filter_upwards [h2] with w hw
    rw [pvTrivial, hw]

private theorem im_sub_re {ξ : ℂ} : ξ.im - ξ.re = √2 * ‖ξ‖ * Real.sin (arg ξ - π / 4) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination (-(1 / 2) * (‖ξ‖ * Real.sin (arg ξ) - ‖ξ‖ * Real.cos (arg ξ))) * h2 -
    norm_mul_sin_arg ξ + norm_mul_cos_arg ξ

private theorem im_add_re {ξ : ℂ} : ξ.im + ξ.re = √2 * ‖ξ‖ * Real.sin (arg ξ + π / 4) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination (-(1 / 2) * (‖ξ‖ * Real.sin (arg ξ) + ‖ξ‖ * Real.cos (arg ξ))) * h2 -
    norm_mul_sin_arg ξ - norm_mul_cos_arg ξ

private theorem sin_neg' {x : ℝ} (h : π < x) (h' : x < 2 * π) : Real.sin x < 0 := by
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

private theorem sin_pos' {x : ℝ} (h : -(2 * π) < x) (h' : x < -π) : 0 < Real.sin x := by
  rw [← Real.sin_add_two_pi]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- The matrix `pvSplit * (local form)⁻¹`. -/
private def pvK : Matrix (Fin 2) (Fin 2) ℂ := !![-1, -1; 1, 0]

private theorem zero_c : pvZero.c₁ = 0 ∧ pvZero.c₂ = 0 := by
  constructor <;> simp [PVParam.c₁, PVParam.c₂, pvZero]

private theorem logPow_zero (ℓ : ℂ) : logPow 0 (-pvMu 0 0) ℓ = 1 := by
  have : pvMu 0 0 = 0 := by simp [pvMu]
  rw [this, logPow, Matrix.one_fin_two]; simp

private theorem conn_zero : pvConn 0 0 = !![0, 1; -1, 0] := by simp [pvConn, pvKappa]

private theorem connLeft_zero (k : Fin 4) : pvK * pvZero.connLeft k =
    ![1, !![1, 0; -1, 1], !![1, -1; 0, 1], 1] k := by
  have h1 : pvConn pvZero.α₁ pvZero.c₁ = !![0, 1; -1, 0] := by rw [zero_c.1]; exact conn_zero
  fin_cases k <;>
    simp [PVParam.connLeft, h1, pvZero_J, pvK, Matrix.inv_def, Matrix.det_fin_two,
      Matrix.adjugate_fin_two, Matrix.one_fin_two]

private theorem connRight_zero (k : Fin 3) : pvK * pvZero.connRight k =
    ![!![1, 0; -1, 1], 1, !![1, -1; 0, 1]] k := by
  have h1 : pvConn pvZero.α₂ pvZero.c₂ = !![0, 1; -1, 0] := by rw [zero_c.2]; exact conn_zero
  fin_cases k <;>
    simp [PVParam.connRight, h1, pvZero_J, pvK, Matrix.inv_def, Matrix.det_fin_two,
      Matrix.adjugate_fin_two, Matrix.one_fin_two]

theorem pvTrivial_localLeft (s : ℂ) : HasLocalForm (fun ζ ↦ pvLocalLeft pvZero (ζ - (-1)))
    (pvTrivial s) (pvJumpData pvZero).contour (-1) := by
  have hπ := Real.pi_pos
  refine ⟨fun ζ ↦ pvPhase s ζ * pvK, .of_forall fun ζ ↦
    (differentiable_pvPhase s ζ).mul (differentiableAt_const _), ?_⟩
  have h0 : ∀ᶠ ζ : ℂ in 𝓝 (-1), ζ.re < 0 :=
    continuous_re.continuousAt.eventually_lt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h0] with ζ hζ hre
  obtain ⟨h1, k, hk⟩ := pvAngleLeft_sector.exists_sector (fun _ ↦ rfl) (pv_mem_left hζ)
  rw [pvLocalLeft, sectorForm_isSectorial pvAngleLeft_sector _ _ k _ h1 hk, zero_c.1,
    show pvZero.α₁ = 0 from rfl]
  beta_reduce
  rw [logPow_zero, Matrix.one_mul, Matrix.mul_assoc, connLeft_zero, pvTrivial]
  congr 1
  have e1 := im_sub_re (ξ := ζ - (-1))
  have e2 := im_add_re (ξ := ζ - (-1))
  have e3 := norm_mul_sin_arg (ζ - (-1))
  have hn : 0 < ‖ζ - (-1)‖ := norm_pos_iff.2 h1
  have hn2 : 0 < √2 * ‖ζ - (-1)‖ := by positivity
  simp only [sub_neg_eq_add, add_re, add_im, one_re, one_im, add_zero] at e1 e2 e3 hn hn2 hk
  generalize arg (ζ + 1) = x at e1 e2 e3 hk
  match k with
  | 0 =>
    obtain ⟨h3, h4⟩ : -π < x ∧ x < -(3 * π / 4) := hk
    have h5 := mul_neg_of_pos_of_neg hn (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h3)
    have h6 := mul_pos hn2 (sin_pos' (x := x - π / 4) (by linarith) (by linarith))
    refine pvSplit_outer ?_
    rw [abs_of_neg (by linarith), abs_of_neg hre]; linarith
  | 1 =>
    obtain ⟨h3, h4⟩ : -(3 * π / 4) < x ∧ x < 0 := hk
    have h5 := mul_neg_of_pos_of_neg hn (Real.sin_neg_of_neg_of_neg_pi_lt h4 (by linarith))
    have h6 := mul_neg_of_pos_of_neg hn2 (Real.sin_neg_of_neg_of_neg_pi_lt (x := x - π / 4)
      (by linarith) (by linarith))
    exact pvSplit_lower (by linarith) (by rw [abs_of_neg hre]; linarith)
  | 2 =>
    obtain ⟨h3, h4⟩ : 0 < x ∧ x < 3 * π / 4 := hk
    have h5 := mul_pos hn (Real.sin_pos_of_pos_of_lt_pi h3 (by linarith))
    have h6 := mul_pos hn2 (Real.sin_pos_of_pos_of_lt_pi (x := x + π / 4)
      (by linarith) (by linarith))
    exact pvSplit_upper (by linarith) (by rw [abs_of_neg hre]; linarith)
  | 3 =>
    obtain ⟨h3, h4⟩ : 3 * π / 4 < x ∧ x < π := hk
    have h5 := mul_pos hn (Real.sin_pos_of_pos_of_lt_pi (by linarith) h4)
    have h6 := mul_neg_of_pos_of_neg hn2 (sin_neg' (x := x + π / 4) (by linarith) (by linarith))
    refine pvSplit_outer ?_
    rw [abs_of_pos (by linarith), abs_of_neg hre]; linarith

theorem pvTrivial_localRight (s : ℂ) : HasLocalForm (fun ζ ↦ pvLocalRight pvZero (ζ - 1))
    (pvTrivial s) (pvJumpData pvZero).contour 1 := by
  have hπ := Real.pi_pos
  refine ⟨fun ζ ↦ pvPhase s ζ * pvK, .of_forall fun ζ ↦
    (differentiable_pvPhase s ζ).mul (differentiableAt_const _), ?_⟩
  have h0 : ∀ᶠ ζ : ℂ in 𝓝 1, 0 < ζ.re :=
    continuous_re.continuousAt.eventually_const_lt (by simp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h0] with ζ hζ hre
  obtain ⟨h1, k, hk⟩ := pvAngleRight_sector.exists_sector (fun _ ↦ rfl) (pv_mem_right hζ)
  rw [pvLocalRight, sectorForm_isSectorial pvAngleRight_sector _ _ k _ h1 hk, zero_c.2,
    show pvZero.α₂ = 0 from rfl]
  beta_reduce
  rw [logPow_zero, Matrix.one_mul, Matrix.mul_assoc, connRight_zero, pvTrivial]
  congr 1
  have e1 := im_sub_re (ξ := ζ - 1)
  have e2 := im_add_re (ξ := ζ - 1)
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
    exact pvSplit_lower (by linarith) (by rw [abs_of_pos hre]; linarith)
  | 1 =>
    obtain ⟨h3, h4⟩ : -(π / 4) < x ∧ x < π / 4 := hk
    have h5 := mul_pos hn2 (Real.sin_pos_of_pos_of_lt_pi (x := x + π / 4)
      (by linarith) (by linarith))
    have h6 := mul_neg_of_pos_of_neg hn2 (Real.sin_neg_of_neg_of_neg_pi_lt (x := x - π / 4)
      (by linarith) (by linarith))
    refine pvSplit_outer ?_
    rw [abs_of_pos hre, ← le_sub_iff_add_le', abs_le]
    constructor <;> linarith
  | 2 =>
    obtain ⟨h3, h4⟩ : π / 4 < x ∧ x < π := hk
    have h5 := mul_pos hn (Real.sin_pos_of_pos_of_lt_pi (by linarith) h4)
    have h6 := mul_pos hn2 (Real.sin_pos_of_pos_of_lt_pi (x := x - π / 4)
      (by linarith) (by linarith))
    exact pvSplit_upper (by linarith) (by rw [abs_of_pos hre]; linarith)

/-- The exponential is small in the upper region. -/
private theorem exp_decay (hs : s ∈ pvSector) (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ζ : ℂ, ζ ≠ 0 →
    0 < ζ.im → |ζ.re| < 1 + ζ.im → ‖exp (I * s * ζ)‖ ≤ K * ‖ζ‖ ^ (-(N : ℝ)) := by
  have hs : |s.im| < s.re := hs
  set δ := (s.re - |s.im|) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨Real.exp (|s.im| + δ) * (N.factorial / δ ^ N), by positivity, fun ζ h0 h1 h2 ↦ ?_⟩
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  have h3 : ‖ζ‖ ≤ 1 + 2 * ζ.im := by
    have := norm_le_abs_re_add_abs_im ζ
    rw [abs_of_pos h1] at this; linarith
  have h4 : (I * s * ζ).re ≤ |s.im| + δ + -(δ * ‖ζ‖) := by
    have h5 : (I * s * ζ).re = -(s.re * ζ.im) - s.im * ζ.re := by simp; ring
    have h6 : -(s.im * ζ.re) ≤ |s.im| * (1 + ζ.im) :=
      (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
    have h7 := mul_le_mul_of_nonneg_left h3 hδ0.le
    rw [h5]; rw [hδ] at h7 ⊢; linarith
  have h8 := Real.pow_div_factorial_le_exp (δ * ‖ζ‖) (by positivity) N
  have h9 : Real.exp (-(δ * ‖ζ‖)) ≤ N.factorial / δ ^ N * ‖ζ‖ ^ (-(N : ℝ)) := by
    rw [Real.exp_neg, Real.rpow_neg hn.le, Real.rpow_natCast]
    refine (inv_anti₀ (by positivity) h8).trans (le_of_eq ?_)
    rw [inv_div, mul_pow]; field_simp
  rw [norm_exp, mul_assoc (Real.exp _)]
  refine (Real.exp_le_exp.2 h4).trans ?_
  rw [Real.exp_add]
  gcongr

/-- `Ψ R⁻¹ = 1 + O(ζ⁻ᴺ)` for every `N`: all the coefficients `Ψ₁, Ψ₂, …` are zero. -/
theorem pvTrivial_isBigO (hs : s ∈ pvSector) (N : ℕ) :
    (fun ζ ↦ pvTrivial s ζ * (pvRight 0 s ζ)⁻¹ - 1)
      =O[cobounded ℂ ⊓ 𝓟 (pvJumpData pvZero).contourᶜ] fun ζ ↦ ‖ζ‖ ^ (-(N : ℝ)) := by
  obtain ⟨K, hK, h⟩ := exp_decay hs N
  refine .of_bound (K * (‖(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ +
    ‖(!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖)) ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
  have him := pv_im_ne_zero hζ
  have h0 : ζ ≠ 0 := fun e ↦ him (by rw [e, zero_im])
  have hR : pvRight 0 s ζ = pvPhase s ζ := by rw [pvRight_eq h0]; simp [pvPhase]
  have hp : 0 ≤ ‖ζ‖ ^ (-(N : ℝ)) := by positivity
  rw [hR, inv_pvPhase, pvTrivial, pvPhase, Real.norm_of_nonneg hp]
  by_cases h1 : |ζ.re| < 1 + |ζ.im|
  · rcases him.lt_or_gt with h2 | h2
    · rw [abs_of_neg h2, ← sub_eq_add_neg] at h1
      have h3 := h (-ζ) (neg_ne_zero.2 h0) (by simpa using h2)
        (by rwa [neg_re, abs_neg, neg_im, ← sub_eq_add_neg])
      have e1 : !![exp (I * s * ζ / 2), 0; 0, exp (-(I * s * ζ / 2))] * pvSplit ζ *
          !![exp (-(I * s * ζ / 2)), 0; 0, exp (I * s * ζ / 2)] - 1 =
          (-exp (I * s * -ζ)) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [pvSplit_lower h2 h1, show I * s * -ζ = -(I * s * ζ / 2) + -(I * s * ζ / 2) by ring]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [← exp_add]
      rw [e1, norm_smul, norm_neg]
      rw [norm_neg] at h3
      calc _ ≤ K * ‖ζ‖ ^ (-(N : ℝ)) * _ := by gcongr
        _ ≤ K * ‖ζ‖ ^ (-(N : ℝ)) * (‖(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ +
            ‖(!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖) := by
          gcongr; exact le_add_of_nonneg_left (norm_nonneg _)
        _ = _ := by ring
    · rw [abs_of_pos h2] at h1
      have h3 := h ζ h0 h2 h1
      have e1 : !![exp (I * s * ζ / 2), 0; 0, exp (-(I * s * ζ / 2))] * pvSplit ζ *
          !![exp (-(I * s * ζ / 2)), 0; 0, exp (I * s * ζ / 2)] - 1 =
          (-exp (I * s * ζ)) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [pvSplit_upper h2 h1, show I * s * ζ = I * s * ζ / 2 + I * s * ζ / 2 by ring]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [← exp_add]
      rw [e1, norm_smul, norm_neg]
      calc _ ≤ K * ‖ζ‖ ^ (-(N : ℝ)) * _ := by gcongr
        _ ≤ K * ‖ζ‖ ^ (-(N : ℝ)) * (‖(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ +
            ‖(!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖) := by
          gcongr; exact le_add_of_nonneg_right (norm_nonneg _)
        _ = _ := by ring
  · have e1 : !![exp (I * s * ζ / 2), 0; 0, exp (-(I * s * ζ / 2))] * pvSplit ζ *
        !![exp (-(I * s * ζ / 2)), 0; 0, exp (I * s * ζ / 2)] - 1 = 0 := by
      rw [pvSplit_outer (not_lt.1 h1)]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← exp_add]
    rw [e1, norm_zero]; positivity

private theorem pv_abs_ne {q : PVParam} (h : ζ ∈ (pvJumpData q).contourᶜ) :
    |ζ.re| ≠ 1 + |ζ.im| := by
  intro h1
  have h0 := pv_im_ne_zero h
  obtain ⟨hc, hs⟩ := cos_aux
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : 0 < √2 * |ζ.im| := by positivity
  suffices ∃ k, ζ.re = (pvBase k).re + √2 * |ζ.im| * Real.cos (pvAngle k) ∧
      ζ.im = (pvBase k).im + √2 * |ζ.im| * Real.sin (pvAngle k) by
    obtain ⟨k, h4, h5⟩ := this
    refine h (mem_iUnion.2 ⟨k, (pvRay k).closure_carrier ▸ subset_closure ?_⟩)
    refine ⟨√2 * |ζ.im|, h3, Complex.ext ?_ ?_⟩
    · rw [pvRay, Ray.dir_ofAngleAt, Ray.base_ofAngleAt, add_re, re_ofReal_mul,
        exp_ofReal_mul_I_re, ← h4]
    · rw [pvRay, Ray.dir_ofAngleAt, Ray.base_ofAngleAt, add_im, im_ofReal_mul,
        exp_ofReal_mul_I_im, ← h5]
  rcases h0.lt_or_gt with h4 | h4
  · rw [abs_of_neg h4] at h1 ⊢
    rcases le_or_gt 0 ζ.re with h5 | h5
    · rw [abs_of_nonneg h5] at h1
      refine ⟨5, ?_, ?_⟩ <;> simp [pvBase, pvAngle]
      · linear_combination h1 + ζ.im / 2 * h2
      · linear_combination (-(ζ.im / 2)) * h2
    · rw [abs_of_neg h5] at h1
      refine ⟨4, ?_, ?_⟩ <;> simp [pvBase, pvAngle, hc, hs]
      · linear_combination -h1 - ζ.im / 2 * h2
      · linear_combination (-(ζ.im / 2)) * h2
  · rw [abs_of_pos h4] at h1 ⊢
    rcases le_or_gt 0 ζ.re with h5 | h5
    · rw [abs_of_nonneg h5] at h1
      refine ⟨1, ?_, ?_⟩ <;> simp [pvBase, pvAngle]
      · linear_combination h1 - ζ.im / 2 * h2
      · linear_combination (-(ζ.im / 2)) * h2
    · rw [abs_of_neg h5] at h1
      refine ⟨2, ?_, ?_⟩ <;> simp [pvBase, pvAngle, hc, hs]
      · linear_combination -h1 + ζ.im / 2 * h2
      · linear_combination (-(ζ.im / 2)) * h2

/-- Off the contour, `pvSplit` is locally constant. -/
theorem pvSplit_eventuallyEq {q : PVParam} (h : ζ ∈ (pvJumpData q).contourᶜ) :
    ∀ᶠ w in 𝓝 ζ, pvSplit w = pvSplit ζ := by
  have h0 := pv_im_ne_zero h
  have ha : ContinuousAt (fun w : ℂ ↦ |w.re|) ζ := by fun_prop
  have hb : ContinuousAt (fun w : ℂ ↦ 1 + |w.im|) ζ := by fun_prop
  rcases (pv_abs_ne h).lt_or_gt with h1 | h1
  · rcases h0.lt_or_gt with h2 | h2
    · filter_upwards [ha.eventually_lt hb h1,
        continuous_im.continuousAt.eventually_lt_const h2] with w h3 h4
      rw [pvSplit, pvSplit, ite_eq_left h3, ite_eq_left h1, ite_eq_right h4.not_gt,
        ite_eq_right h2.not_gt, ite_eq_left h4, ite_eq_left h2]
    · filter_upwards [ha.eventually_lt hb h1,
        continuous_im.continuousAt.eventually_const_lt h2] with w h3 h4
      rw [pvSplit, pvSplit, ite_eq_left h3, ite_eq_left h1, ite_eq_left h4, ite_eq_left h2]
  · filter_upwards [hb.eventually_lt ha h1] with w h3
    rw [pvSplit_outer h3.le, pvSplit_outer h1.le]

/-- **The trivial case**: the explicit solution for `α₁ = α₂ = β₁ = β₂ = 0`. -/
theorem pvTrivial_isSolution (hs : s ∈ pvSector) : (pvRHP pvZero s).IsSolution (pvTrivial s) where
  differentiableOn := by
    intro ζ hζ
    have hζ : ζ ∈ (pvJumpData pvZero).contourᶜ := hζ
    have h1 := pvSplit_eventuallyEq hζ
    refine DifferentiableAt.differentiableWithinAt ?_
    refine ((differentiable_pvPhase s ζ).mul (differentiableAt_const (pvSplit ζ))
      ).congr_of_eventuallyEq ?_
    filter_upwards [h1] with w hw
    rw [pvTrivial, hw]; rfl
  hasJump := pvTrivial_hasJump s
  localBehavior := ⟨pvTrivial_localLeft s, pvTrivial_localRight s⟩
  isBigO := by
    have h1 := pvTrivial_isBigO hs 1
    have h2 : pvZero.β = 0 := add_zero _
    change (fun ζ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pvTrivial s ζ * (pvRight pvZero.β s ζ)⁻¹ - 1)
      =O[_] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ))
    simp only [h2, inv_one, Matrix.one_mul]
    rw [Nat.cast_one] at h1
    exact h1

/-! ### The sine kernel -/

/-- The parameters `α₁ = α₂ = 0`, `β₁ = -β₀`, `β₂ = β₀`. -/
def pvPure (β₀ : ℂ) : PVParam := ⟨0, 0, -β₀, β₀⟩

theorem pvPure_β (β₀ : ℂ) : (pvPure β₀).β = 0 := neg_add_cancel _

/-- The jumps for the sine kernel, with `γ = 1 - exp (2πi β₀)`. -/
theorem pvPure_J {β₀ γ : ℂ} (hγ : γ = 1 - exp (2 * π * I * β₀)) : (pvPure β₀).J =
    ![!![1 - γ, -1; 1, 0], !![1, -1; 0, 1], !![1, 1; 0, 1], 1,
      !![1, 0; -1, 1], !![1, 0; 1, 1]] := by
  simp [PVParam.J, pvPure, PVParam.α, PVParam.β, Matrix.one_fin_two, hγ]

/-- The function `σ₃ Ψ H exp (-i s ζ σ₃ / 2) σ₃`, where `H = pvSplit⁻¹`. In the variable
`l = s ζ / 2` it is the function of Its, Izergin, Korepin and Slavnov. -/
noncomputable def pvIIKS (s : ℂ) (Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := pauli₃ * Ψ ζ * (pvSplit ζ)⁻¹ * (pvPhase s ζ)⁻¹ * pauli₃

/-- The jump `1 - 2πi γ f gᵀ` of the sine kernel, with `f = (exp (i l), exp (-i l)) / (2πi)` and
`g = (exp (-i l), -exp (i l))`. -/
theorem pvIIKS_matrix (γ l : ℂ) :
    !![1 - γ, γ * exp (2 * I * l); -(γ * exp (-(2 * I * l))), 1 + γ] =
      1 - (2 * π * I * γ) • Matrix.vecMulVec
        ((1 / (2 * π * I)) • ![exp (I * l), exp (-(I * l))]) ![exp (-(I * l)), -exp (I * l)] := by
  have h1 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have h2 : exp (2 * I * l) = exp (I * l) * exp (I * l) := by rw [← exp_add]; ring_nf
  have h3 : exp (-(2 * I * l)) = exp (-(I * l)) * exp (-(I * l)) := by rw [← exp_add]; ring_nf
  have h4 : exp (I * l) * exp (-(I * l)) = 1 := by rw [← exp_add]; simp
  rw [h2, h3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_true, ite_false,
      one_ne_zero, zero_ne_one] <;> field_simp <;> 
    first | ring1 | linear_combination γ * h4 | linear_combination -γ * h4

private theorem iiks_boundary {q : PVParam} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (pvJumpData q).HasJump Ψ) {k : Fin 6} {z : ℂ} (hz : z ∈ (pvRay k).carrier)
    (hzb : z ∉ (pvJumpData q).basePoints) : ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
    HasBoundaryValue (pvIIKS s Ψ) (pvRay k).right z
      (pauli₃ * A * (pvSplitRight k z)⁻¹ * (pvPhase s z)⁻¹ * pauli₃) ∧
    HasBoundaryValue (pvIIKS s Ψ) (pvRay k).left z
      (pauli₃ * (A * (pvJumpData q).jump k z) * (pvSplitLeft k z)⁻¹ * (pvPhase s z)⁻¹ *
        pauli₃) := by
  obtain ⟨A, hA, hA'⟩ := hΨ k z hz hzb
  obtain ⟨h1, h2⟩ := pvSplit_side hz (pv_ne_one hzb)
  have hE : Tendsto (fun w ↦ (pvPhase s w)⁻¹) (𝓝 z) (𝓝 (pvPhase s z)⁻¹) :=
    ((differentiable_pvPhase s z).matrix_inv_of_ne
      (by rw [det_pvPhase]; exact one_ne_zero)).continuousAt
  refine ⟨A, ?_, ?_⟩
  · refine ((((tendsto_const_nhds.mul hA).mul_const _).mul
      (hE.mono_left nhdsWithin_le_nhds)).mul_const _).congr' ?_
    filter_upwards [h1] with w hw
    rw [pvIIKS, hw]
  · refine ((((tendsto_const_nhds.mul hA').mul_const _).mul
      (hE.mono_left nhdsWithin_le_nhds)).mul_const _).congr' ?_
    filter_upwards [h2] with w hw
    rw [pvIIKS, hw]

/-- **The jump of the sine kernel** on the segment `(-1, 1)`. -/
theorem pvIIKS_hasJump_segment {β₀ γ : ℂ} (hγ : γ = 1 - exp (2 * π * I * β₀))
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : (pvJumpData (pvPure β₀)).HasJump Ψ) {z : ℂ}
    (hz : z ∈ (pvRay 0).carrier) (hz1 : z.re < 1) : ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
    HasBoundaryValue (pvIIKS s Ψ) (pvRay 0).right z A ∧
    HasBoundaryValue (pvIIKS s Ψ) (pvRay 0).left z
      (A * !![1 - γ, γ * exp (I * s * z); -(γ * exp (-(I * s * z))), 1 + γ]) := by
  have hzb : z ∉ (pvJumpData (pvPure β₀)).basePoints := by
    rw [pv_basePoints]
    rintro (rfl | h)
    · have := (pvRay_position hz).2; simp at this
    · rw [mem_singleton_iff.1 h] at hz1; simp at hz1
  obtain ⟨A, h1, h2⟩ := iiks_boundary (s := s) hΨ hz hzb
  refine ⟨_, h1, ?_⟩
  convert h2 using 1
  have e1 : (pvJumpData (pvPure β₀)).jump 0 z = !![1 - γ, -1; 1, 0] := by
    change (if (0 : Fin 6) = 0 ∧ 1 ≤ z.re then 1 else (pvPure β₀).J 0) = _
    rw [ite_eq_right (by simp [hz1]), pvPure_J hγ]; rfl
  have e2 : (pvSplitRight 0 z)⁻¹ = !![1, 0; 1, 1] := by
    simp [pvSplitRight, hz1.not_ge, Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]
  have e3 : (pvSplitLeft 0 z)⁻¹ = !![1, 1; 0, 1] := by
    simp [pvSplitLeft, hz1.not_ge, Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]
  rw [e1, e2, e3, inv_pvPhase]
  have h3 : exp (I * s * z) = exp (I * s * z / 2) * exp (I * s * z / 2) := by
    rw [← exp_add]; ring_nf
  have h4 : exp (-(I * s * z)) = exp (-(I * s * z / 2)) * exp (-(I * s * z / 2)) := by
    rw [← exp_add]; ring_nf
  have h5 : exp (I * s * z / 2) * exp (-(I * s * z / 2)) = 1 := by rw [← exp_add]; simp
  rw [h3, h4]
  generalize exp (I * s * z / 2) = a at h5
  generalize exp (-(I * s * z / 2)) = b at h5
  simp only [Matrix.mul_assoc]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli₃] <;> grind

/-- There is no jump on the other parts of the contour. -/
theorem pvIIKS_no_jump {β₀ : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (pvJumpData (pvPure β₀)).HasJump Ψ) {k : Fin 6} {z : ℂ} (hz : z ∈ (pvRay k).carrier)
    (hzb : z ∉ (pvJumpData (pvPure β₀)).basePoints) (hk : k = 0 → 1 ≤ z.re) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, HasBoundaryValue (pvIIKS s Ψ) (pvRay k).right z A ∧
      HasBoundaryValue (pvIIKS s Ψ) (pvRay k).left z A := by
  obtain ⟨A, h1, h2⟩ := iiks_boundary (s := s) hΨ hz hzb
  refine ⟨_, h1, ?_⟩
  convert h2 using 1
  have e : (pvSplitRight k z)⁻¹ = (pvJumpData (pvPure β₀)).jump k z * (pvSplitLeft k z)⁻¹ := by
    change _ = (if k = 0 ∧ 1 ≤ z.re then 1 else (pvPure β₀).J k) * _
    rw [pvPure_J rfl]
    fin_cases k
    · have := hk rfl
      simp [pvSplitRight, pvSplitLeft, this]
    all_goals simp [pvSplitRight, pvSplitLeft, Matrix.inv_def, Matrix.det_fin_two,
      Matrix.adjugate_fin_two, Matrix.one_fin_two]
  rw [e]
  simp only [Matrix.mul_assoc]

end RiemannHilbert
