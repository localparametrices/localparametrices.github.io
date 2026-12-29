module

public import LocalParametrices.Model.TacnodeGauge
public import LocalParametrices.Model.SqrtProblem
public import LocalParametrices.RiemannHilbert.EssentialForm

/-!
# The tacnode model problem

The four by four problem on ten rays which describes two touching groups of nonintersecting paths.

* `tacAngle φ₁ φ₂`, `tacJump`: the rays and the constant jumps.
* `tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l`: the problem, normalized so that the right factor
  `B A exp (-Θ)` has determinant one. The exponents are
  `θ₁, θ₃ = ± (2/3 r₁ (-ζ)^(3/2) + 2 s₁ (-ζ)^(1/2)) - l ζ` and
  `θ₂, θ₄ = ± (2/3 r₂ ζ^(3/2) + 2 s₂ ζ^(1/2)) + l ζ`.
* `tac_admissible`: determinant one and uniqueness.
* `isLaxProblem_tac`: the conditions for the Lax pair, along any holomorphic curve
  `t ↦ (s₁ t, s₂ t, l t)`.
* `tacShiftRHP`: the problem with the exponents `-r₁² τ ζ`, `r₂² τ ζ` instead of `-l ζ`, `l ζ`.
  Its solutions are `exp ((r₁² - r₂²) τ ζ / 2)` times the solutions of `tacRHP` for
  `l = (r₁² + r₂²) τ / 2`, so they are unique with determinant `exp (2 (r₁² - r₂²) τ ζ)`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The data -/

/-- The angles of the ten rays, in increasing order. The last ray is the negative axis. -/
noncomputable def tacAngle (φ₁ φ₂ : ℝ) : Fin 10 → ℝ :=
  ![-π + φ₁, -π + φ₂, -φ₂, -φ₁, 0, φ₁, φ₂, π - φ₂, π - φ₁, π]

/-- The jumps on the ten rays. -/
def tacJump : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, 0, 1],
    !![1, -1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 1, 1],
    !![1, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1],
    !![0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1],
    !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, -1, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, 0, 1],
    !![1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0]]

/-- The rays with their jumps. -/
noncomputable def tacData (φ₁ φ₂ : ℝ) : JumpData (Fin 4) (Fin 10) where
  ray k := Ray.ofAngle (tacAngle φ₁ φ₂ k)
  jump k _ := tacJump k

/-- `2/3 r z + 2 s`, so that `z ^ (1/2)` times it is `2/3 r z^(3/2) + 2 s z^(1/2)`. -/
noncomputable def tacP (r : ℝ) (s : ℂ → ℂ) (t z : ℂ) : ℂ := 2 / 3 * r * z + 2 * s t

/-- The tacnode model problem. -/
noncomputable def tacRHP (φ₁ φ₂ r₁ r₂ : ℝ) (s₁ s₂ l : ℂ) : ModelRHP (Fin 4) (Fin 10) where
  toJumpData := tacData φ₁ φ₂
  localBehavior Ψ := Ψ =O[𝓝[(tacData φ₁ φ₂).contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor := tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0
  expansion _ := 1
  decay := 1

variable {φ₁ φ₂ r₁ r₂ : ℝ} {s₁ s₂ l g₁ g₂ g₃ : ℂ → ℂ} {t z : ℂ}

theorem tacRHP_rightFactor (t : ℂ) : (tacRHP φ₁ φ₂ r₁ r₂ (s₁ t) (s₂ t) (l t)).rightFactor =
    tacGauge (tacP r₁ s₁) (tacP r₂ s₂) l t := rfl

/-- The conditions on the angles. -/
structure IsTacAngles (φ₁ φ₂ : ℝ) : Prop where
  pos : 0 < φ₁
  lt : φ₁ < φ₂
  lt_pi : φ₂ < π / 3

theorem tacAngle_four : tacAngle φ₁ φ₂ 4 = 0 := rfl

theorem IsTacAngles.sector (h : IsTacAngles φ₁ φ₂) : IsSectorAngles (tacAngle φ₁ φ₂) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_, by simp [tacAngle, h1], rfl⟩
  fin_cases i <;> simp [tacAngle] <;> linarith

theorem det_tacJump (k : Fin 10) : (tacJump k).det = 1 := by
  fin_cases k <;> simp [tacJump, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The product of the jumps around the origin is one. -/
theorem tacJump_cyclic : partialProd tacJump (Fin.last _) * tacJump (Fin.last _) = 1 := by
  change ((((((((1 * tacJump 0) * tacJump 1) * tacJump 2) * tacJump 3) * tacJump 4) * tacJump 5) *
    tacJump 6) * tacJump 7) * tacJump 8 * tacJump 9 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tacJump, Matrix.mul_apply, Fin.sum_univ_four]

theorem tac_mem_slitPlane (h : IsTacAngles φ₁ φ₂) (hz : z ∈ (tacData φ₁ φ₂).contourᶜ) :
    z ∈ slitPlane ∧ -z ∈ slitPlane := by
  obtain ⟨h0, h1⟩ := (h.sector.mem_contour_compl (D := tacData φ₁ φ₂) fun _ ↦ rfl).1 hz
  refine ⟨mem_slitPlane_iff_arg.2 ⟨h.sector.last ▸ h1 (Fin.last 9), h0⟩, ?_⟩
  have h2 : arg z ≠ 0 := by simpa only [tacAngle_four] using h1 4
  rw [mem_slitPlane_iff, neg_re, neg_im, neg_pos, neg_ne_zero]
  by_contra! h3
  exact h2 (arg_eq_zero_iff.2 h3)

/-! ### Determinant and uniqueness -/

/-- **Determinant one and uniqueness.** -/
theorem tac_admissible (h : IsTacAngles φ₁ φ₂) (r₁ r₂ : ℝ) (s₁ s₂ l : ℂ) :
    (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).Admissible := by
  refine .of_isBigO_one (F := fun _ ↦ 1) h.sector.disjoint
    (basePoints_of_angles (θ := tacAngle φ₁ φ₂) fun _ ↦ rfl) (fun k _ ↦ det_tacJump k)
    (fun _ ↦ rfl) ?_ (fun _ ↦ rfl) one_pos (fun Ψ hΨ ↦ ?_) (.of_forall fun _ ↦ Matrix.det_one)
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    have hz' : z ∈ (tacData φ₁ φ₂).contourᶜ := hz
    have h0 := slitPlane_ne_zero (tac_mem_slitPlane h hz').1
    simp only [tacRHP]
    exact det_tacGauge h0
  · simp only [inv_one, Matrix.mul_one]
    exact hΨ

/-! ### Decay of the jumps -/

/-- Near a ray from the origin off the real axis, the imaginary part has the sign of the
direction. -/
theorem Ray.eventually_im_pos {γ : Ray} (h0 : γ.base = 0) (ρ : ℝ) :
    (0 < γ.dir.im → ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening ρ γ.carrier), 0 < w.im) ∧
      (γ.dir.im < 0 → ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening ρ γ.carrier), w.im < 0) := by
  have key : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening ρ γ.carrier),
      ∃ r : ℝ, ‖w‖ - ρ ≤ r ∧ |w.im - r * γ.dir.im| ≤ ρ := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    obtain ⟨x, ⟨r, hr, rfl⟩, hx⟩ := mem_thickening_iff.1 hw
    rw [h0, zero_add, dist_eq_norm] at hx
    refine ⟨r, ?_, ?_⟩
    · have h1 := norm_sub_norm_le w (r * γ.dir)
      rw [norm_mul, γ.norm_dir, mul_one, norm_real, Real.norm_of_nonneg hr.le] at h1
      linarith
    · have h1 := abs_im_le_norm (w - r * γ.dir)
      rw [sub_im, im_ofReal_mul] at h1
      exact h1.trans hx.le
  have hn : ∀ M : ℝ, ∀ᶠ w : ℂ in cobounded ℂ ⊓ 𝓟 (thickening ρ γ.carrier), M < ‖w‖ := fun M ↦
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop M).filter_mono inf_le_left
  constructor
  · intro hd
    filter_upwards [key, hn (ρ + ρ / γ.dir.im)] with w ⟨r, h1, h2⟩ h3
    have h4 : ρ / γ.dir.im < r := by linarith
    rw [div_lt_iff₀ hd] at h4
    linarith [(abs_le.1 h2).1]
  · intro hd
    filter_upwards [key, hn (ρ + ρ / (-γ.dir.im))] with w ⟨r, h1, h2⟩ h3
    have h4 : ρ / (-γ.dir.im) < r := by linarith
    rw [div_lt_iff₀ (neg_pos.2 hd)] at h4
    linarith [(abs_le.1 h2).2]

theorem neg_cpow_half {w : ℂ} (h : w.im ≠ 0) :
    (-w) ^ (1 / 2 : ℂ) = (if 0 < w.im then -I else I) * w ^ (1 / 2 : ℂ) := by
  have h0 : w ≠ 0 := by rintro rfl; exact h rfl
  rw [cpow_def_of_ne_zero (neg_ne_zero.2 h0), cpow_def_of_ne_zero h0, log, log, norm_neg]
  split_ifs with h1
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos h1, ← exp_neg_pi_div_two_mul_I, ← exp_add]
    congr 1; push_cast; ring
  · rw [arg_neg_eq_arg_add_pi_of_im_neg (lt_of_le_of_ne (not_lt.1 h1) h)]
    nth_rw 2 [← exp_pi_div_two_mul_I]
    rw [← exp_add]
    congr 1; push_cast; ring

/-- The combinations of the exponents which occur in the jumps are damped along a ray, if the
leading coefficient has the right sign. -/
theorem tac_re_le {φ : ℝ} (hφ : φ ∈ Ioo (-π) π) (hφ0 : φ ≠ 0) (a b : ℝ) (m : ℂ)
    (h : b * r₂ * Real.cos (3 / 2 * |φ|) < a * r₁ * Real.sin (3 / 2 * |φ|)) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle φ).carrier),
      (a * sqrtPhase (tacP r₁ s₁) t (-w) + b * sqrtPhase (tacP r₂ s₂) t w + m * w).re ≤ -‖w‖ := by
  have h1 : arg (exp (φ * I)) = φ := by
    rw [arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨hφ.1, by linarith [hφ.2]⟩
  have hsl : (Ray.ofAngle φ).dir ∈ slitPlane := by
    rw [Ray.dir_ofAngle]
    exact mem_slitPlane_iff_arg.2 ⟨by rw [h1]; exact hφ.2.ne, exp_ne_zero _⟩
  have hpow : (Ray.ofAngle φ).dir ^ ((3 / 2 : ℝ) : ℂ) = exp ((3 / 2 * φ : ℝ) * I) := by
    have h2 : log (exp (φ * I)) = φ * I := by
      rw [log_exp] <;> simp [hφ.1, hφ.2.le]
    rw [Ray.dir_ofAngle, cpow_def_of_ne_zero (exp_ne_zero _), h2]
    congr 1; push_cast; ring
  have him : (Ray.ofAngle φ).dir.im = Real.sin φ := by
    rw [Ray.dir_ofAngle, exp_ofReal_mul_I_im]
  obtain ⟨ε, hε, hc⟩ : ∃ ε : ℂ, (∀ᶠ w in cobounded ℂ ⊓
      𝓟 (thickening (2 * 1) (Ray.ofAngle φ).carrier), (-w) ^ (1 / 2 : ℂ) = ε * w ^ (1 / 2 : ℂ)) ∧
      ((2 / 3 * (-ε * (a * r₁) + b * r₂)) * exp ((3 / 2 * φ : ℝ) * I)).re < 0 := by
    rcases hφ0.lt_or_gt with h0 | h0
    · refine ⟨I, ?_, ?_⟩
      · filter_upwards [(Ray.eventually_im_pos (Ray.base_ofAngle φ) (2 * 1)).2
          (by rw [him]; exact Real.sin_neg_of_neg_of_neg_pi_lt h0 hφ.1)] with w hw
        rw [neg_cpow_half hw.ne, ite_eq_right hw.not_gt]
      · rw [abs_of_neg h0, mul_neg, Real.cos_neg, Real.sin_neg] at h
        rw [show (2 / 3 * (-I * (a * r₁) + b * r₂) : ℂ) =
          ((2 / 3 * (b * r₂) : ℝ) : ℂ) + ((-(2 / 3 * (a * r₁)) : ℝ) : ℂ) * I by push_cast; ring,
          mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
        simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im]
        linarith
    · refine ⟨-I, ?_, ?_⟩
      · filter_upwards [(Ray.eventually_im_pos (Ray.base_ofAngle φ) (2 * 1)).1
          (by rw [him]; exact Real.sin_pos_of_pos_of_lt_pi h0 hφ.2)] with w hw
        rw [neg_cpow_half hw.ne', ite_eq_left hw]
      · rw [abs_of_pos h0] at h
        rw [show (2 / 3 * (-(-I) * (a * r₁) + b * r₂) : ℂ) =
          ((2 / 3 * (b * r₂) : ℝ) : ℂ) + ((2 / 3 * (a * r₁) : ℝ) : ℂ) * I by push_cast; ring,
          mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
        simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im]
        linarith
  have hpo : ∀ {x y : ℝ}, x < y → (fun w : ℂ ↦ ‖w‖ ^ x) =o[cobounded ℂ] fun w ↦ ‖w‖ ^ y :=
    fun hxy ↦ isLittleO_norm_rpow hxy le_rfl
  have hg : (fun w : ℂ ↦ w ^ (1 / 2 : ℂ) * (ε * a * (2 * s₁ t) + b * (2 * s₂ t)) + m * w)
      =o[cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle φ).carrier)]
      fun w ↦ ‖w‖ ^ (3 / 2 : ℝ) := by
    have h3 : (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) =O[cobounded ℂ] fun w ↦ ‖w‖ ^ (1 / 2 : ℝ) := by
      refine IsBigO.of_bound 1 (.of_forall fun w ↦ ?_)
      have := norm_cpow_real w (1 / 2)
      push_cast at this
      rw [this, one_mul]
      exact le_abs_self _
    have h4 : (fun w : ℂ ↦ w) =O[cobounded ℂ] fun w ↦ ‖w‖ ^ (1 : ℝ) :=
      IsBigO.of_bound 1 (.of_forall fun w ↦ by simp)
    refine IsLittleO.mono (.add ?_ ?_) inf_le_left
    · have := (h3.trans_isLittleO (hpo (show (1 / 2 : ℝ) < 3 / 2 by norm_num))).const_mul_left
        (ε * a * (2 * s₁ t) + b * (2 * s₂ t))
      exact this.congr_left fun w ↦ mul_comm _ _
    · exact (h4.trans_isLittleO (hpo (by norm_num))).const_mul_left m
  have key := Ray.re_le_of_isLittleO (Ray.base_ofAngle φ) 1 hsl (r := 3 / 2) (by norm_num)
    (c := 2 / 3 * (-ε * (a * r₁) + b * r₂)) (by rw [hpow]; exact hc) hg
  filter_upwards [key, hε, Ray.eventually_slitPlane (Ray.base_ofAngle φ) 1 hsl]
    with w hw hw1 hw0
  convert hw using 2
  rw [sqrtPhase, sqrtPhase, hw1, tacP, tacP,
    show ((3 / 2 : ℝ) : ℂ) = 1 / 2 + 1 by push_cast; ring, cpow_add _ _ (slitPlane_ne_zero hw0),
    cpow_one]
  ring

/-! ### The conditions for the Lax pair -/

theorem tacJump_inv_sub_one {k : Fin 10} (h4 : k ≠ 4) (h9 : k ≠ 9) :
    (tacJump k)⁻¹ - 1 = -(tacJump k - 1) := by
  have h : tacJump k * (1 - (tacJump k - 1)) = 1 := by
    ext i j
    fin_cases k <;> first
      | exact absurd rfl h4
      | exact absurd rfl h9
      | (fin_cases i <;> fin_cases j <;> simp [tacJump, Matrix.mul_apply, Fin.sum_univ_four])
  rw [Matrix.inv_eq_right_inv h]; abel

/-- The entries of the jumps off the real axis. -/
theorem tacJump_support {k : Fin 10} (h4 : k ≠ 4) (h9 : k ≠ 9) {i j : Fin 4}
    (h : (tacJump k - 1) i j ≠ 0 ∨ ((tacJump k)⁻¹ - 1) i j ≠ 0) :
    ((k = 3 ∨ k = 5) ∧ i = 2 ∧ j = 0) ∨
      ((k = 2 ∨ k = 6) ∧ (i = 1 ∧ j = 0 ∨ i = 2 ∧ j = 3)) ∨
      ((k = 1 ∨ k = 7) ∧ (i = 0 ∧ j = 1 ∨ i = 3 ∧ j = 2)) ∨
      ((k = 0 ∨ k = 8) ∧ i = 3 ∧ j = 1) := by
  rw [tacJump_inv_sub_one h4 h9, Matrix.neg_apply, neg_ne_zero, or_self] at h
  revert h
  fin_cases k <;> first
    | exact absurd rfl h4
    | exact absurd rfl h9
    | (fin_cases i <;> fin_cases j <;> simp [tacJump])

/-- The rays off the real axis. -/
theorem tacAngle_off (h : IsTacAngles φ₁ φ₂) {k : Fin 10} (h4 : k ≠ 4) (h9 : k ≠ 9) :
    tacAngle φ₁ φ₂ k ∈ Ioo (-π) π ∧ tacAngle φ₁ φ₂ k ≠ 0 := by
  have h1 := h.sector
  exact ⟨⟨(h1.mem k).1, h1.last ▸ h1.strictMono (lt_of_le_of_ne (Fin.le_last k) h9)⟩,
    fun h2 ↦ h4 (h1.strictMono.injective (h2.trans tacAngle_four.symm))⟩

theorem tac_damped (h : IsTacAngles φ₁ φ₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {k : Fin 10}
    (h4 : k ≠ 4) (h9 : k ≠ 9) (i j : Fin 4)
    (hij : (tacJump k - 1) i j ≠ 0 ∨ ((tacJump k)⁻¹ - 1) i j ≠ 0) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle (tacAngle φ₁ φ₂ k)).carrier),
      (tacPhase (tacP r₁ s₁) (tacP r₂ s₂) l i t w -
        tacPhase (tacP r₁ s₁) (tacP r₂ s₂) l j t w).re ≤ -‖w‖ := by
  obtain ⟨h1, h2, h3⟩ := h
  have key := tac_re_le (r₁ := r₁) (r₂ := r₂) (s₁ := s₁) (s₂ := s₂) (t := t)
    (tacAngle_off ⟨h1, h2, h3⟩ h4 h9).1 (tacAngle_off ⟨h1, h2, h3⟩ h4 h9).2
  have hπ := Real.pi_pos
  have a₁ : k = 3 ∨ k = 5 → |tacAngle φ₁ φ₂ k| = φ₁ := by
    rintro (rfl | rfl)
    · change |-φ₁| = _; rw [abs_neg, abs_of_pos h1]
    · change |φ₁| = _; rw [abs_of_pos h1]
  have a₂ : k = 2 ∨ k = 6 → |tacAngle φ₁ φ₂ k| = φ₂ := by
    rintro (rfl | rfl)
    · change |-φ₂| = _; rw [abs_neg, abs_of_pos (h1.trans h2)]
    · change |φ₂| = _; rw [abs_of_pos (h1.trans h2)]
  have a₃ : k = 1 ∨ k = 7 → |tacAngle φ₁ φ₂ k| = π - φ₂ := by
    rintro (rfl | rfl)
    · change |-π + φ₂| = _; rw [abs_of_neg (by linarith)]; ring
    · change |π - φ₂| = _; rw [abs_of_pos (by linarith)]
  have a₄ : k = 0 ∨ k = 8 → |tacAngle φ₁ φ₂ k| = π - φ₁ := by
    rintro (rfl | rfl)
    · change |-π + φ₁| = _; rw [abs_of_neg (by linarith)]; ring
    · change |π - φ₁| = _; rw [abs_of_pos (by linarith)]
  have hcos : ∀ x : ℝ, Real.cos (3 / 2 * (π - x)) = -Real.sin (3 / 2 * x) := fun x ↦ by
    rw [show 3 / 2 * (π - x) = π - 3 / 2 * x + π / 2 by ring, Real.cos_add_pi_div_two,
      Real.sin_pi_sub]
  have hsin : ∀ x : ℝ, Real.sin (3 / 2 * (π - x)) = -Real.cos (3 / 2 * x) := fun x ↦ by
    rw [show 3 / 2 * (π - x) = π - 3 / 2 * x + π / 2 by ring, Real.sin_add_pi_div_two,
      Real.cos_pi_sub]
  have hs : ∀ x, 0 < x → x < π / 3 → 0 < Real.sin (3 / 2 * x) ∧ 0 < Real.cos (3 / 2 * x) :=
    fun x hx hx' ↦ ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
  obtain ⟨b₁, b₂⟩ := hs φ₁ h1 (h2.trans h3)
  obtain ⟨b₃, b₄⟩ := hs φ₂ (h1.trans h2) h3
  have c₁ := mul_pos hr₁ b₁
  have c₂ := mul_pos hr₂ b₁
  have c₃ := mul_pos hr₁ b₃
  have c₄ := mul_pos hr₂ b₄
  have c₅ := mul_pos hr₁ b₄
  have c₆ := mul_pos hr₂ b₃
  rcases tacJump_support h4 h9 hij with ⟨hk, rfl, rfl⟩ | ⟨hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hk, rfl, rfl⟩
  · refine (key 2 0 0 (by rw [a₁ hk]; linarith)).mono fun w hw ↦ ?_
    convert hw using 2; simp [tacPhase]; ring
  · refine (key 1 (-1) (-2 * l t) (by rw [a₂ hk]; linarith)).mono fun w hw ↦ ?_
    convert hw using 2; simp [tacPhase]; ring
  · refine (key 1 (-1) (2 * l t) (by rw [a₂ hk]; linarith)).mono fun w hw ↦ ?_
    convert hw using 2; simp [tacPhase]; ring
  · refine (key (-1) 1 (2 * l t) (by rw [a₃ hk, hcos, hsin]; linarith)).mono fun w hw ↦ ?_
    convert hw using 2; simp [tacPhase]; ring
  · refine (key (-1) 1 (-2 * l t) (by rw [a₃ hk, hcos, hsin]; linarith)).mono fun w hw ↦ ?_
    convert hw using 2; simp [tacPhase]; ring
  · refine (key 0 2 0 (by rw [a₄ hk, hcos, hsin]; linarith)).mono fun w hw ↦ ?_
    convert hw using 2; simp [tacPhase]; ring

theorem hasDerivAt_tacP (r : ℝ) (s : ℂ → ℂ) (t z : ℂ) :
    HasDerivAt (tacP r s t) (2 / 3 * r) z := by
  exact (((hasDerivAt_id' z).const_mul (2 / 3 * r : ℂ)).add_const (2 * s t)).congr_deriv (mul_one _)

theorem hasDerivAt_tacP_param (r : ℝ) {s g : ℂ → ℂ} (hs : ∀ t, HasDerivAt s (g t) t) (t z : ℂ) :
    HasDerivAt (fun t ↦ tacP r s t z) (2 * g t) t :=
  ((hs t).const_mul 2).const_add (2 / 3 * r * z)

theorem continuous_tacP (r : ℝ) {s : ℂ → ℂ} (hs : Continuous s) :
    Continuous fun q : ℂ × ℂ ↦ tacP r s q.1 q.2 := by
  simp only [tacP]; fun_prop

/-- The gauge conditions on the ten rays. -/
theorem exists_rayGauge_tac (h : IsTacAngles φ₁ φ₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (t : ℂ) (N : ℝ)
    (k : Fin 10) : ∃ Rr Rl, RayGauge ((tacData φ₁ φ₂).ray k)
      (tacGauge (tacP r₁ s₁) (tacP r₂ s₂) l t) (tacJump k) 1 N Rr Rl := by
  have d₁ := hasDerivAt_tacP r₁ s₁
  have d₂ := hasDerivAt_tacP r₂ s₂
  by_cases h4 : k = 4
  · subst h4
    have e : tacJump 4 = tacBlock !![0, 1; -1, 0] 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [tacJump, tacBlock]
    rw [e]
    exact rayGauge_tacGauge_zero d₁ d₂ N t
  by_cases h9 : k = 9
  · subst h9
    have e : tacJump 9 = tacBlock 1 !![0, -1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [tacJump, tacBlock]
    rw [e]
    exact rayGauge_tacGauge_pi d₁ d₂ N t
  obtain ⟨⟨h1, h2⟩, h3⟩ := tacAngle_off h h4 h9
  refine ⟨_, _, rayGauge_tacGauge d₁ d₂ (Ray.base_ofAngle _) ?_ N
    (tac_damped h hr₁ hr₂ h4 h9)⟩
  rw [Ray.dir_ofAngle, exp_ofReal_mul_I_im]
  exact fun h5 ↦ h3 ((Real.sin_eq_zero_iff_of_lt_of_lt h1 h2).1 h5)

/-- **The conditions for the Lax pair**, along a curve `t ↦ (s₁ t, s₂ t, l t)`. -/
theorem isLaxProblem_tac (h : IsTacAngles φ₁ φ₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {U : Set ℂ}
    (hU : IsOpen U) (hs₁ : ∀ t, HasDerivAt s₁ (g₁ t) t) (hs₂ : ∀ t, HasDerivAt s₂ (g₂ t) t)
    (hl : ∀ t, HasDerivAt l (g₃ t) t) :
    IsLaxProblem (fun t ↦ tacRHP φ₁ φ₂ r₁ r₂ (s₁ t) (s₂ t) (l t)) (tacData φ₁ φ₂) tacJump U
      (tacQ (tacP r₁ s₁) (tacP r₂ s₂) (fun _ _ ↦ 2 / 3 * r₁) (fun _ _ ↦ 2 / 3 * r₂) l)
      (tacQs (fun t _ ↦ 2 * g₁ t) (fun t _ ↦ 2 * g₂ t) g₃) := by
  have hc₁ : Continuous s₁ := continuous_iff_continuousAt.2 fun t ↦ (hs₁ t).continuousAt
  have hc₂ : Continuous s₂ := continuous_iff_continuousAt.2 fun t ↦ (hs₂ t).continuousAt
  have hc₃ : Continuous l := continuous_iff_continuousAt.2 fun t ↦ (hl t).continuousAt
  have hoff : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ, z ∈ slitPlane ∧ -z ∈ slitPlane := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using tac_mem_slitPlane h hz
  refine ⟨hU, fun _ ↦ rfl, fun t _ ↦ tac_admissible h _ _ _ _ _,
    .of_const (fun _ _ ↦ rfl) det_tacJump, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    JumpData.separated_of_base_zero (fun _ ↦ rfl) h.sector.disjoint 1, fun t _ N k ↦ ?_, ?_, ?_, ?_,
    ?_, fun t₀ _ ↦ ?_⟩
  · exact exists_rayGauge_tac h hr₁ hr₂ t N k
  · filter_upwards [hoff] with z hz t _
    rw [tacRHP_rightFactor]; exact det_tacGauge (slitPlane_ne_zero hz.1)
  · filter_upwards [hoff] with z hz t _
    rw [tacRHP_rightFactor]
    exact hasDerivAt_tacGauge (hasDerivAt_tacP r₁ s₁) (hasDerivAt_tacP r₂ s₂) hz.1 hz.2
  · filter_upwards [hoff] with z hz t _
    simp only [tacRHP_rightFactor]
    exact hasDerivAt_tacGauge_param (hasDerivAt_tacP_param r₁ hs₁) (hasDerivAt_tacP_param r₂ hs₂) hl
      (slitPlane_ne_zero hz.1) t
  · filter_upwards [hoff] with z hz t _
    simp only [tacRHP_rightFactor]
    exact continuousAt_tacGauge (continuous_tacP r₁ hc₁) (continuous_tacP r₂ hc₂) hc₃ hz.1 hz.2
  · simp only [tacRHP_rightFactor]
    obtain ⟨h1, h2⟩ := isBigO_tacLeft (F := cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ) inf_le_left
    exact exists_ratio_bound (P := tacLeft) (φ := tacPhase (tacP r₁ s₁) (tacP r₂ s₂) l)
      (by norm_num) tacGauge_diag h1 h2
      (exists_tacPhase_bound (continuous_tacP r₁ hc₁) (continuous_tacP r₂ hc₂) hc₃ t₀)

/-- The logarithmic derivative of a solution is bounded at the origin. -/
theorem isBigO_logDeriv_tac (h : IsTacAngles φ₁ φ₂) {s₁ s₂ l : ℂ}
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hΨ : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution Ψ) :
    (fun z ↦ deriv Ψ z * (Ψ z)⁻¹) =O[𝓝[(tacData φ₁ φ₂).contourᶜ] 0] fun _ ↦ (1 : ℝ) :=
  isBigO_logDeriv_of_bounded (n := 8) h.sector (fun _ ↦ rfl) (fun _ _ ↦ rfl) det_tacJump
    tacJump_cyclic hΨ.differentiableOn hΨ.hasJump hΨ.localBehavior
    ((tac_admissible h _ _ _ _ _).det_eq_one hΨ)

/-! ### The problem with a shift -/

/-- The problem with the exponents of the literature,
`θ₁, θ₃ = ± (2/3 r₁ (-ζ)^(3/2) + 2 s₁ (-ζ)^(1/2)) - r₁² τ ζ` and
`θ₂, θ₄ = ± (2/3 r₂ ζ^(3/2) + 2 s₂ ζ^(1/2)) + r₂² τ ζ`. -/
noncomputable def tacShiftRHP (φ₁ φ₂ r₁ r₂ : ℝ) (s₁ s₂ τ : ℂ) : ModelRHP (Fin 4) (Fin 10) where
  toJumpData := tacData φ₁ φ₂
  localBehavior Ψ := Ψ =O[𝓝[(tacData φ₁ φ₂).contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor z := tacLeft z * Matrix.diagonal fun i ↦ exp (-(
    ![2 / 3 * r₁ * (-z) ^ (3 / 2 : ℂ) + 2 * s₁ * (-z) ^ (1 / 2 : ℂ) - r₁ ^ 2 * τ * z,
      2 / 3 * r₂ * z ^ (3 / 2 : ℂ) + 2 * s₂ * z ^ (1 / 2 : ℂ) + r₂ ^ 2 * τ * z,
      -(2 / 3 * r₁ * (-z) ^ (3 / 2 : ℂ)) - 2 * s₁ * (-z) ^ (1 / 2 : ℂ) - r₁ ^ 2 * τ * z,
      -(2 / 3 * r₂ * z ^ (3 / 2 : ℂ)) - 2 * s₂ * z ^ (1 / 2 : ℂ) + r₂ ^ 2 * τ * z] i))
  expansion _ := 1
  decay := 1

/-- The scalar factor between the two problems. -/
noncomputable def tacScalar (r₁ r₂ : ℝ) (τ z : ℂ) : ℂ := exp ((r₁ ^ 2 - r₂ ^ 2) * τ / 2 * z)

theorem tacShiftRHP_rightFactor {s₁ s₂ τ : ℂ} (hz : z ≠ 0) :
    (tacShiftRHP φ₁ φ₂ r₁ r₂ s₁ s₂ τ).rightFactor z = tacScalar r₁ r₂ τ z •
      (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ ((r₁ ^ 2 + r₂ ^ 2) * τ / 2)).rightFactor z := by
  have h32 : ∀ {w : ℂ}, w ≠ 0 → w ^ (3 / 2 : ℂ) = w ^ (1 / 2 : ℂ) * w := fun hw ↦ by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, cpow_add _ _ hw, cpow_one]
  simp only [tacShiftRHP, tacRHP]
  rw [tacGauge_diag, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 2
  ext i
  rw [Pi.smul_apply, smul_eq_mul, tacScalar, ← exp_add]
  congr 1
  fin_cases i <;> simp [tacPhase, sqrtPhase, tacP, h32 hz, h32 (neg_ne_zero.2 hz)] <;> ring

theorem matrix_inv_smul {n : Type*} [Fintype n] [DecidableEq n] {c : ℂ} (hc : c ≠ 0)
    (A : Matrix n n ℂ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ h]
  · have h' : ¬IsUnit (c • A).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, not_not]
      rw [isUnit_iff_ne_zero, not_not] at h
      rw [h, mul_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      smul_zero]

/-- Multiplication of a solution by an entire scalar function without zeros. -/
theorem ModelRHP.IsSolution.smul {n ι : Type*} [Fintype n] [DecidableEq n] {R R' : ModelRHP n ι}
    {Ψ : ℂ → Matrix n n ℂ} (h : R.IsSolution Ψ) {e : ℂ → ℂ} (he : Differentiable ℂ e)
    (he0 : ∀ z, e z ≠ 0) (hD : R'.toJumpData = R.toJumpData)
    (hL : ∀ z, R'.leftFactor z = R.leftFactor z)
    (hR : ∀ᶠ z in R.atInfinity, R'.rightFactor z = e z • R.rightFactor z)
    (hE : ∀ z, R'.expansion z = R.expansion z) (hdec : R'.decay = R.decay)
    (hloc : R'.localBehavior fun z ↦ e z • Ψ z) : R'.IsSolution fun z ↦ e z • Ψ z where
  differentiableOn := by rw [hD]; exact he.differentiableOn.smul h.differentiableOn
  hasJump := by
    rw [hD]
    intro k z hz hz'
    obtain ⟨A, h1, h2⟩ := h.hasJump k z hz hz'
    have h3 : ∀ S : Set ℂ, Tendsto e (𝓝[S] z) (𝓝 (e z)) := fun S ↦
      (he z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ⟨e z • A, (h3 _).smul h1, by rw [Matrix.smul_mul]; exact (h3 _).smul h2⟩
  localBehavior := hloc
  isBigO := by
    have e1 : R'.atInfinity = R.atInfinity := by rw [ModelRHP.atInfinity, hD]; rfl
    rw [e1, hdec]
    refine h.isBigO.congr' ?_ .rfl
    filter_upwards [hR] with z hz
    rw [hL, hE, hz, matrix_inv_smul (he0 z), Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, inv_mul_cancel₀ (he0 z), one_smul]

theorem tacScalar_ne_zero (r₁ r₂ : ℝ) (τ z : ℂ) : tacScalar r₁ r₂ τ z ≠ 0 := exp_ne_zero _

theorem differentiable_tacScalar (r₁ r₂ : ℝ) (τ : ℂ) : Differentiable ℂ (tacScalar r₁ r₂ τ) := by
  unfold tacScalar; fun_prop

private theorem isBigO_smul {l : Filter ℂ} (hl : l ≤ 𝓝 0) {e : ℂ → ℂ} (he : Differentiable ℂ e)
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (h : Ψ =O[l] fun _ ↦ (1 : ℝ)) :
    (fun z ↦ e z • Ψ z) =O[l] fun _ ↦ (1 : ℝ) := by
  simpa using ((he.continuous.tendsto 0).mono_left hl).isBigO_one ℝ |>.smul h

/-- **The two problems are equivalent.** -/
theorem tacShift_isSolution_iff {s₁ s₂ τ : ℂ} {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ} :
    (tacShiftRHP φ₁ φ₂ r₁ r₂ s₁ s₂ τ).IsSolution (fun z ↦ tacScalar r₁ r₂ τ z • Ψ z) ↔
      (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ ((r₁ ^ 2 + r₂ ^ 2) * τ / 2)).IsSolution Ψ := by
  have he := differentiable_tacScalar r₁ r₂ τ
  have h0 := tacScalar_ne_zero r₁ r₂ τ
  have hz : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ, z ≠ 0 :=
    (eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left
  constructor
  · intro h
    have h1 := h.smul (R' := tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ ((r₁ ^ 2 + r₂ ^ 2) * τ / 2))
      (e := fun z ↦ (tacScalar r₁ r₂ τ z)⁻¹) (he.inv h0) (fun z ↦ inv_ne_zero (h0 z)) rfl
      (fun _ ↦ rfl) (hz.mono fun z hz ↦ by
        rw [tacShiftRHP_rightFactor hz, smul_smul, inv_mul_cancel₀ (h0 z), one_smul])
      (fun _ ↦ rfl) rfl (isBigO_smul nhdsWithin_le_nhds (he.inv h0) h.localBehavior)
    simpa only [smul_smul, inv_mul_cancel₀ (h0 _), one_smul] using h1
  · intro h
    exact h.smul he h0 rfl (fun _ ↦ rfl) (hz.mono fun z hz ↦ tacShiftRHP_rightFactor hz)
      (fun _ ↦ rfl) rfl (isBigO_smul nhdsWithin_le_nhds he h.localBehavior)

/-- Every solution of the problem with a shift comes from a solution of `tacRHP`. -/
theorem tacShift_isSolution {s₁ s₂ τ : ℂ} {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (h : (tacShiftRHP φ₁ φ₂ r₁ r₂ s₁ s₂ τ).IsSolution Ψ) :
    (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ ((r₁ ^ 2 + r₂ ^ 2) * τ / 2)).IsSolution
      fun z ↦ (tacScalar r₁ r₂ τ z)⁻¹ • Ψ z := by
  rw [← tacShift_isSolution_iff]
  simpa only [smul_smul, mul_inv_cancel₀ (tacScalar_ne_zero _ _ _ _), one_smul] using h

/-- **The determinant**: `det M = exp (2 (r₁² - r₂²) τ ζ)`. -/
theorem tacShift_det (hφ : IsTacAngles φ₁ φ₂) {s₁ s₂ τ : ℂ} {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (h : (tacShiftRHP φ₁ φ₂ r₁ r₂ s₁ s₂ τ).IsSolution Ψ) {z : ℂ}
    (hz : z ∈ (tacData φ₁ φ₂).contourᶜ) :
    (Ψ z).det = exp (2 * (r₁ ^ 2 - r₂ ^ 2) * τ * z) := by
  have h1 := (tac_admissible hφ _ _ _ _ _).det_eq_one (tacShift_isSolution h) z hz
  rw [Matrix.det_smul, Fintype.card_fin, inv_pow,
    inv_mul_eq_one₀ (pow_ne_zero _ (tacScalar_ne_zero _ _ _ _)), tacScalar, ← exp_natCast_mul] at h1
  rw [← h1]; congr 1; push_cast; ring

/-- **Uniqueness** for the problem with a shift. -/
theorem tacShift_unique (hφ : IsTacAngles φ₁ φ₂) {s₁ s₂ τ : ℂ}
    {Ψ Ψ' : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (h : (tacShiftRHP φ₁ φ₂ r₁ r₂ s₁ s₂ τ).IsSolution Ψ)
    (h' : (tacShiftRHP φ₁ φ₂ r₁ r₂ s₁ s₂ τ).IsSolution Ψ') : EqOn Ψ Ψ'
    (tacData φ₁ φ₂).contourᶜ := by
  intro z hz
  have h1 := (tac_admissible hφ _ _ _ _ _).unique (tacShift_isSolution h) (tacShift_isSolution h')
    z hz
  exact smul_right_injective _ (inv_ne_zero (tacScalar_ne_zero r₁ r₂ τ z)) h1

end RiemannHilbert
