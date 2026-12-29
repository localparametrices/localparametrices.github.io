module

public import LocalParametrices.RiemannHilbert.EssentialForm

/-!
# Contours with several base points

The rays of a model problem may start at different points, and a finite segment `[b, b']` of a
contour is the part of a ray from `b` where the jump matrix is not `1`
(`JumpData.IsPiecewiseConst`). This file moves the estimates for rays from the origin to other
starting points.

* `Ray.ofAngleAt b θ`: the ray from `b` in the direction `exp (iθ)`.
* `rayGauge_expRight_at`, `rayGauge_expRight_pi_at`: the conditions at infinity for the diagonal
  right factors `diag (z ^ (a i) exp (φ i s z))`.
* `hasExpansion_inv_sub`: the expansion of `1 / (z - b)` at infinity.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

namespace Ray

/-- The ray from `b` in the direction `exp (iθ)`. -/
noncomputable def ofAngleAt (b : ℂ) (θ : ℝ) : Ray where
  base := b
  dir := exp (θ * I)
  norm_dir := norm_exp_ofReal_mul_I θ

@[simp] theorem base_ofAngleAt (b : ℂ) (θ : ℝ) : (ofAngleAt b θ).base = b := rfl

theorem dir_ofAngleAt (b : ℂ) (θ : ℝ) : (ofAngleAt b θ).dir = exp (θ * I) := rfl

theorem mem_ofAngleAt {b z : ℂ} {θ : ℝ} :
    z ∈ (ofAngleAt b θ).carrier ↔ z - b ∈ (ofAngle θ).carrier := by
  rw [mem_carrier_iff, mem_carrier_iff, base_ofAngleAt, base_ofAngle, sub_zero, dir_ofAngleAt,
    dir_ofAngle]

theorem mem_closed_ofAngleAt {b z : ℂ} {θ : ℝ} :
    z ∈ (ofAngleAt b θ).closedCarrier ↔ z - b ∈ (ofAngle θ).closedCarrier := by
  simp only [closedCarrier, mem_ofPred_eq, base_ofAngleAt, base_ofAngle, sub_zero, dir_ofAngleAt,
    dir_ofAngle]

/-- A strip around a ray is contained in a strip around the parallel ray from the origin. -/
theorem thickening_ofAngleAt_subset (b : ℂ) (θ ρ : ℝ) :
    thickening (2 * ρ) (ofAngleAt b θ).carrier ⊆
      thickening (2 * (ρ + ‖b‖)) (ofAngle θ).carrier := by
  intro w hw
  obtain ⟨x, hx, hxw⟩ := mem_thickening_iff.1 hw
  refine mem_thickening_iff.2 ⟨x - b, mem_ofAngleAt.1 hx, ?_⟩
  have h1 : dist w (x - b) ≤ dist w x + ‖b‖ := by
    refine (dist_triangle w x (x - b)).trans (le_of_eq ?_)
    rw [dist_eq_norm x, sub_sub_cancel]
  linarith [norm_nonneg b]

end Ray

/-- The gauge condition for a ray gives the condition for a part of it. -/
theorem RayGauge.mono {n : Type*} [Fintype n] [DecidableEq n] {γ γ' : Ray} {J : Matrix n n ℂ}
    {R Rr Rl : ℂ → Matrix n n ℂ} {ρ m : ℝ} (h : RayGauge γ R J ρ m Rr Rl)
    (hc : γ'.carrier ⊆ γ.carrier) (hl : γ'.left = γ.left) (hr : γ'.right = γ.right) :
    RayGauge γ' R J ρ m Rr Rl := by
  have h1 := thickening_subset_of_subset (2 * ρ) hc
  have h2 := inf_le_inf_left (cobounded ℂ) (principal_mono.2 h1)
  refine ⟨h.right_diff.filter_mono h2, h.left_diff.filter_mono h2, ?_, ?_, ?_, ?_⟩
  · rw [hr]; exact h.right_eq.filter_mono h2
  · rw [hl]; exact h.left_eq.filter_mono h2
  · rw [hl]; exact h.right_jump.mono
      (inf_le_inf_left _ (principal_mono.2 (inter_subset_inter_left _ h1)))
  · rw [hr]; exact h.left_jump.mono
      (inf_le_inf_left _ (principal_mono.2 (inter_subset_inter_left _ h1)))

section ExpRight

variable {m : Type*} [Fintype m] [DecidableEq m] {a : m → ℂ} {φ φz : m → ℂ → ℂ → ℂ} {s : ℂ}

/-- A ray which is not parallel to the negative axis, on which the jump is damped. -/
theorem rayGauge_expRight_at (ha : ∑ i, a i = 0) (hφ : ∀ s z, ∑ i, φ i s z = 0)
    (hz : ∀ i s z, HasDerivAt (φ i s) (φz i s z) z) (b : ℂ) {θ : ℝ} (hθ : θ ∈ Ioo (-π) π)
    {J : Matrix m m ℂ} (N : ℝ)
    (h : ∀ i j, (J - 1) i j ≠ 0 ∨ (J⁻¹ - 1) i j ≠ 0 → ∀ M : ℝ,
      (fun w ↦ exp ((a i * log w + φ i s w) - (a j * log w + φ j s w)))
        =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * (1 + ‖b‖)) (Ray.ofAngle θ).carrier)]
          fun w ↦ ‖w‖ ^ M) :
    RayGauge (Ray.ofAngleAt b θ) (expRight a φ s) J 1 N (expRight a φ s) (expRight a φ s) := by
  have hle := inf_le_inf_left (cobounded ℂ)
    (principal_mono.2 (Ray.thickening_ofAngleAt_subset b θ 1))
  have hs : (Ray.ofAngle θ).dir ∈ slitPlane := by
    rw [Ray.dir_ofAngle, mem_slitPlane_iff_arg, arg_exp_mul_I, (toIocMod_eq_self _).2
      ⟨hθ.1, by linarith [hθ.2]⟩]
    exact ⟨hθ.2.ne, exp_ne_zero _⟩
  refine .of_isBigO (P := fun _ ↦ 1) (φ := fun i w ↦ a i * log w + φ i s w) (b := 0) N
    (fun w ↦ by rw [Matrix.one_mul]; rfl) ?_ ?_ ?_ (.of_forall fun _ ↦ Matrix.det_one)
    fun i j hij ↦ (h i j hij _).mono hle
  · filter_upwards [(Ray.eventually_slitPlane (Ray.base_ofAngle θ) _ hs).filter_mono hle] with w hw
    exact ⟨(hasDerivAt_expRight hz hw).differentiableAt, det_expRight ha hφ s w⟩
  · simp only [Real.rpow_zero]; exact isBigO_const_const _ one_ne_zero _
  · simp only [Real.rpow_zero]; exact isBigO_const_const _ one_ne_zero _

/-- The part `(-∞, b)` of the negative axis. -/
theorem rayGauge_expRight_pi_at (ha : ∑ i, a i = 0) (hφ : ∀ s z, ∑ i, φ i s z = 0)
    (hz : ∀ i s z, HasDerivAt (φ i s) (φz i s z) z) {b : ℝ} (hb : b ≤ 0) (N : ℝ) (s : ℂ) :
    ∃ Rr Rl, RayGauge (Ray.ofAngleAt b π) (expRight a φ s)
      (Matrix.diagonal fun i ↦ exp (-(2 * π * I * a i))) 1 N Rr Rl := by
  obtain ⟨Rr, Rl, h⟩ := rayGauge_expRight_pi ha hφ hz N s
  have hd : (Ray.ofAngleAt b π).dir = -1 := by rw [Ray.dir_ofAngleAt, exp_pi_mul_I]
  refine ⟨Rr, Rl, h.mono (fun z hz ↦ ?_) ?_ ?_⟩
  · rw [Ray.mem_carrier_iff, hd] at hz
    rw [Ray.mem_carrier_iff, Ray.dir_ofAngle_pi]
    simp only [Ray.base_ofAngleAt, map_neg, map_one, mul_neg, mul_one, neg_re, sub_re, ofReal_re,
      neg_im, sub_im, ofReal_im, sub_zero, Ray.base_ofAngle] at hz ⊢
    exact ⟨by linarith [hz.1], hz.2⟩
  · ext z; simp [Ray.left, hd, Ray.dir_ofAngle_pi]
  · ext z; simp [Ray.right, hd, Ray.dir_ofAngle_pi]

end ExpRight

/-- The coefficients `0, 1, b, b², …` of `1 / (z - b)` at infinity. -/
def poleCoeff (b : ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => b ^ k

theorem hasExpansion_inv_sub {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (b : ℂ) (N : ℕ) :
    HasExpansion l N (poleCoeff b) fun z ↦ (z - b)⁻¹ := by
  have h1 : ∀ N : ℕ, ∀ z : ℂ, z ≠ 0 → z - b ≠ 0 →
      (z - b)⁻¹ - ∑ k ∈ Finset.range (N + 1), (z ^ k)⁻¹ • poleCoeff b k =
        b ^ N * (z ^ N)⁻¹ * (z - b)⁻¹ := by
    intro N z h0 hb
    induction N with
    | zero => simp [poleCoeff]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih, poleCoeff, smul_eq_mul]
      field_simp
      ring
  have h2 : HasExpansion l (N + 1) (poleCoeff b) fun z ↦ (z - b)⁻¹ := by
    refine .of_bound (2 * ‖b‖ ^ N) ?_
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop (2 * ‖b‖ + 1)).filter_mono hl]
      with z hz
    have hn := norm_nonneg b
    have h3 : ‖z‖ / 2 ≤ ‖z - b‖ := by linarith [norm_sub_norm_le z b]
    have h0 : 0 < ‖z‖ := by linarith
    have h4 : 0 < ‖z - b‖ := by linarith
    rw [h1 N z (norm_pos_iff.1 h0) (norm_pos_iff.1 h4), norm_mul, norm_mul, norm_pow, norm_inv,
      norm_inv, norm_pow, norm_inv, norm_pow, norm_norm, pow_succ, mul_inv]
    have h5 : ‖z - b‖⁻¹ ≤ 2 * ‖z‖⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_comm₀ h4 (by positivity), inv_div]; exact h3
    calc _ ≤ ‖b‖ ^ N * (‖z‖ ^ N)⁻¹ * (2 * ‖z‖⁻¹) := by gcongr
      _ = _ := by ring
  exact h2.mono N.le_succ hl

theorem HasExpansion.smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter ℂ} {N : ℕ} {c : ℕ → ℂ} {f : ℂ → ℂ} (h : HasExpansion l N c f) (x : E) :
    HasExpansion l N (fun k ↦ c k • x) fun z ↦ f z • x :=
  h.map ((ContinuousLinearMap.id ℂ ℂ).smulRight x)

end RiemannHilbert
