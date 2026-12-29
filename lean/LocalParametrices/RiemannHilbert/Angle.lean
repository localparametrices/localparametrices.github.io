module

public import LocalParametrices.RiemannHilbert.Basic
public import LocalParametrices.SpecialFunctions.Powers

/-!
# Rays from the origin and sectors

`Ray.ofAngle θ` is the ray `arg z = θ`, oriented outward. For `θ ∈ (-π, π)` its left side is locally
`θ < arg z` and its right side is locally `arg z < θ`. For `θ = π`, the negative real axis, the left
side is the lower half-plane, where `arg z` is close to `-π`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped ComplexConjugate Real

namespace RiemannHilbert

/-- The ray `{r * exp (iθ) | 0 < r}`, oriented outward. -/
noncomputable def Ray.ofAngle (θ : ℝ) : Ray where
  base := 0
  dir := exp (θ * I)
  norm_dir := norm_exp_ofReal_mul_I θ

namespace Ray

@[simp] theorem base_ofAngle (θ : ℝ) : (ofAngle θ).base = 0 := rfl

theorem dir_ofAngle (θ : ℝ) : (ofAngle θ).dir = exp (θ * I) := rfl

theorem rotate_ofAngle (θ : ℝ) (w : ℂ) : (w - (ofAngle θ).base) * conj (ofAngle θ).dir =
    ‖w‖ * exp ((arg w - θ : ℝ) * I) := by
  rw [base_ofAngle, sub_zero, dir_ofAngle, ← exp_conj]
  conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
  rw [mul_assoc, ← exp_add]
  congr 2
  simp; ring

theorem re_rotate_ofAngle (θ : ℝ) (w : ℂ) :
    ((w - (ofAngle θ).base) * conj (ofAngle θ).dir).re = ‖w‖ * Real.cos (arg w - θ) := by
  rw [rotate_ofAngle, re_ofReal_mul, exp_ofReal_mul_I_re]

theorem im_rotate_ofAngle (θ : ℝ) (w : ℂ) :
    ((w - (ofAngle θ).base) * conj (ofAngle θ).dir).im = ‖w‖ * Real.sin (arg w - θ) := by
  rw [rotate_ofAngle, im_ofReal_mul, exp_ofReal_mul_I_im]

theorem mem_carrier_ofAngle {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) {z : ℂ} :
    z ∈ (ofAngle θ).carrier ↔ z ≠ 0 ∧ arg z = θ := by
  constructor
  · rintro ⟨r, hr, h⟩
    have h' : z = r * (Complex.cos θ + Complex.sin θ * I) := by
      rw [h, base_ofAngle, zero_add, dir_ofAngle, exp_mul_I]
    rw [h']
    refine ⟨?_, arg_mul_cos_add_sin_mul_I hr hθ⟩
    rw [← exp_mul_I]
    exact mul_ne_zero (by exact_mod_cast hr.ne') (exp_ne_zero _)
  · rintro ⟨h0, h⟩
    refine ⟨‖z‖, norm_pos_iff.2 h0, ?_⟩
    rw [base_ofAngle, zero_add, dir_ofAngle, ← h, norm_mul_exp_arg_mul_I]

theorem disjoint_ofAngle {θ φ : ℝ} (hθ : θ ∈ Ioc (-π) π) (hφ : φ ∈ Ioc (-π) π) (h : θ ≠ φ) :
    Disjoint (ofAngle θ).carrier (ofAngle φ).carrier := by
  rw [disjoint_left]
  intro z h1 h2
  exact h (((mem_carrier_ofAngle hθ).1 h1).2.symm.trans ((mem_carrier_ofAngle hφ).1 h2).2)

theorem mem_closedCarrier_ofAngle {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) {z : ℂ} :
    z ∈ (ofAngle θ).closedCarrier ↔ z = 0 ∨ arg z = θ := by
  rw [closedCarrier_eq, mem_insert_iff, mem_carrier_ofAngle hθ, base_ofAngle]
  tauto

private theorem eventually_arg_near {θ ε : ℝ} (hθ : θ ∈ Ioo (-π) π) (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ (ofAngle θ).carrier) :
    ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ arg w ∈ Ioo (θ - min ε π) (θ + min ε π) := by
  obtain ⟨h0, h⟩ := (mem_carrier_ofAngle ⟨hθ.1, hθ.2.le⟩).1 hz
  have hs : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨by rw [h]; exact hθ.2.ne, h0⟩
  have hm : 0 < min ε π := lt_min hε Real.pi_pos
  have := (continuousAt_arg hs).eventually (Ioo_mem_nhds (a := θ - min ε π) (b := θ + min ε π)
    (by linarith) (by linarith))
  exact Filter.Eventually.and (isOpen_ne.mem_nhds h0) this

/-- The left side of the ray `arg z = θ`, `-π < θ < π`, is locally the sector just above. -/
theorem eventually_left_ofAngle {θ ε : ℝ} (hθ : θ ∈ Ioo (-π) π) (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ (ofAngle θ).carrier) :
    ∀ᶠ w in 𝓝[(ofAngle θ).left] z, w ≠ 0 ∧ arg w ∈ Ioo θ (θ + ε) := by
  filter_upwards [nhdsWithin_le_nhds (eventually_arg_near hθ hε hz), self_mem_nhdsWithin]
    with w ⟨h0, h1, h2⟩ hw
  change 0 < ((w - (ofAngle θ).base) * conj (ofAngle θ).dir).im at hw
  rw [im_rotate_ofAngle] at hw
  refine ⟨h0, ?_, h2.trans_le (by linarith [min_le_left ε π])⟩
  by_contra! hle
  have : Real.sin (arg w - θ) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
    (by linarith [min_le_right ε π])
  nlinarith [norm_nonneg w]

/-- The right side of the ray `arg z = θ`, `-π < θ < π`, is locally the sector just below. -/
theorem eventually_right_ofAngle {θ ε : ℝ} (hθ : θ ∈ Ioo (-π) π) (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ (ofAngle θ).carrier) :
    ∀ᶠ w in 𝓝[(ofAngle θ).right] z, w ≠ 0 ∧ arg w ∈ Ioo (θ - ε) θ := by
  filter_upwards [nhdsWithin_le_nhds (eventually_arg_near hθ hε hz), self_mem_nhdsWithin]
    with w ⟨h0, h1, h2⟩ hw
  change ((w - (ofAngle θ).base) * conj (ofAngle θ).dir).im < 0 at hw
  rw [im_rotate_ofAngle] at hw
  refine ⟨h0, lt_of_le_of_lt (by linarith [min_le_left ε π]) h1, ?_⟩
  by_contra! hle
  have : 0 ≤ Real.sin (arg w - θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [min_le_right ε π])
  nlinarith [norm_nonneg w]

theorem dir_ofAngle_pi : (ofAngle π).dir = -1 := by rw [dir_ofAngle, exp_pi_mul_I]

theorem mem_left_pi {w : ℂ} : w ∈ (ofAngle π).left ↔ w.im < 0 := by
  simp [left, dir_ofAngle_pi]

theorem mem_right_pi {w : ℂ} : w ∈ (ofAngle π).right ↔ 0 < w.im := by
  simp [right, dir_ofAngle_pi]

theorem re_neg_of_mem_pi {z : ℂ} (hz : z ∈ (ofAngle π).carrier) : z.re < 0 ∧ z.im = 0 :=
  arg_eq_pi_iff.1 ((mem_carrier_ofAngle ⟨by linarith [Real.pi_pos], le_rfl⟩).1 hz).2

/-- The left side of the negative axis, oriented from `0` to `-∞`, is the lower half-plane. -/
theorem eventually_left_pi {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ (ofAngle π).carrier) :
    ∀ᶠ w in 𝓝[(ofAngle π).left] z, w ≠ 0 ∧ arg w ∈ Ioo (-π) (-π + ε) := by
  obtain ⟨h1, h2⟩ := re_neg_of_mem_pi hz
  have e : (ofAngle π).left = {w : ℂ | w.im < 0} := by ext w; exact mem_left_pi
  rw [e]
  have h := (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero h1 h2).eventually
    (Iio_mem_nhds (show -π < -π + ε by linarith))
  filter_upwards [h, self_mem_nhdsWithin] with w hw hw'
  exact ⟨fun h ↦ by simp [h] at hw', neg_pi_lt_arg w, hw⟩

/-- The right side of the negative axis, oriented from `0` to `-∞`, is the upper half-plane. -/
theorem eventually_right_pi {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ (ofAngle π).carrier) :
    ∀ᶠ w in 𝓝[(ofAngle π).right] z, w ≠ 0 ∧ arg w ∈ Ioo (π - ε) π := by
  obtain ⟨h1, h2⟩ := re_neg_of_mem_pi hz
  have e : (ofAngle π).right = {w : ℂ | 0 < w.im} := by ext w; exact mem_right_pi
  rw [e]
  have h3 : ContinuousWithinAt arg {w : ℂ | 0 < w.im} z :=
    (continuousWithinAt_arg_of_re_neg_of_im_zero h1 h2).mono fun w hw ↦
      le_of_lt (show 0 < w.im from hw)
  have hz' : arg z = π := arg_eq_pi_iff.2 ⟨h1, h2⟩
  have h := h3.eventually (Ioi_mem_nhds (show π - ε < arg z by rw [hz']; linarith))
  filter_upwards [h, self_mem_nhdsWithin] with w hw hw'
  refine ⟨fun h ↦ by simp [h] at hw', hw, lt_of_le_of_ne (arg_le_pi w) fun h ↦ ?_⟩
  have := (arg_eq_pi_iff.1 h).2
  simp [this] at hw'

end Ray

/-- Inside an open sector which avoids the negative axis, `arg` stays in the sector. -/
theorem eventually_arg_mem {a b : ℝ} (hb : b ≤ π) {z : ℂ} (h0 : z ≠ 0) (hz : arg z ∈ Ioo a b) :
    ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ arg w ∈ Ioo a b := by
  have hs : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨(hz.2.trans_le hb).ne, h0⟩
  exact Filter.Eventually.and (isOpen_ne.mem_nhds h0)
    ((continuousAt_arg hs).eventually (Ioo_mem_nhds hz.1 hz.2))

/-! ### Bounded functions -/

/-- A bounded function has at most a weak singularity. -/
theorem HasWeakSingularity.of_isBigO_one {E : Type*} [NormedAddCommGroup E] {Φ : ℂ → E}
    {Γ : Set ℂ} {s : ℂ} [(𝓝[Γᶜ] s).NeBot] (hs : s ∈ Γ) (h : Φ =O[𝓝[Γᶜ] s] fun _ ↦ (1 : ℝ)) :
    HasWeakSingularity Φ Γ s := by
  refine .of_isLittleO (h.trans_isLittleO ?_)
  have hle : 𝓝[Γᶜ] s ≤ 𝓝[≠] s := nhdsWithin_mono _ fun w hw h ↦ hw (h ▸ hs)
  have h1 : Tendsto (fun z ↦ ‖(z - s)⁻¹‖) (𝓝[Γᶜ] s) atTop := by
    have h2 : Tendsto (fun z ↦ z - s) (𝓝[≠] s) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun z ↦ z - s) (𝓝 s) (𝓝 (s - s)) :=
          (continuous_id.sub continuous_const).tendsto s
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.2 hz
    exact (tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero.comp h2)).mono_left hle
  exact (isLittleO_const_left.2 (Or.inr h1))

end RiemannHilbert
