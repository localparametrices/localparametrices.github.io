module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import LocalParametrices.RiemannHilbert.LaxFamily
public import LocalParametrices.RiemannHilbert.LogForm

/-!
# Diagonal right factors

The right factor `diag (z ^ (a i) exp (φ i s z))`, with `φ i` holomorphic in both variables, on rays
from the origin whose last member is the negative axis.

* `expRight a φ s z`: the right factor.
* `Ray.re_le_of_isLittleO`: decay of `exp (c z ^ m + o(|z| ^ m))` along a ray.
* `isLaxProblem_expRight`: the conditions for the Lax pair. The jump on the negative axis has to be
  `diag (exp (-2πi a i))`, and the other jumps have to be damped by the exponentials.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype m] in
/-- The right factor `diag (z ^ (a i) exp (φ i s z))`. -/
noncomputable def expRight (a : m → ℂ) (φ : m → ℂ → ℂ → ℂ) (s z : ℂ) : Matrix m m ℂ :=
  Matrix.diagonal fun i ↦ exp (a i * log z + φ i s z)

variable {a : m → ℂ} {φ φz φs : m → ℂ → ℂ → ℂ} {s z : ℂ}

theorem det_expRight (ha : ∑ i, a i = 0) (hφ : ∀ s z, ∑ i, φ i s z = 0) (s z : ℂ) :
    (expRight a φ s z).det = 1 := by
  rw [expRight, Matrix.det_diagonal, ← exp_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ha, hφ]
  simp

theorem hasDerivAt_expRight (h : ∀ i s z, HasDerivAt (φ i s) (φz i s z) z) (hz : z ∈ slitPlane) :
    HasDerivAt (expRight a φ s)
      (Matrix.diagonal (fun i ↦ a i / z + φz i s z) * expRight a φ s z) z := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  rw [expRight, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp only [expRight, Matrix.diagonal_apply_eq]
    have h1 : HasDerivAt (fun z ↦ a i * log z + φ i s z) (a i * z⁻¹ + φz i s z) z :=
      ((hasDerivAt_log hz).const_mul (a i)).add (h i s z)
    refine h1.cexp.congr_deriv ?_
    rw [div_eq_mul_inv]; ring
  · simp only [expRight, Matrix.diagonal_apply_ne _ hij]
    exact hasDerivAt_const z 0

theorem hasDerivAt_expRight_param (h : ∀ i s z, HasDerivAt (fun s ↦ φ i s z) (φs i s z) s)
    (s z : ℂ) : HasDerivAt (fun s ↦ expRight a φ s z)
      (Matrix.diagonal (fun i ↦ φs i s z) * expRight a φ s z) s := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  rw [expRight, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp only [expRight, Matrix.diagonal_apply_eq]
    refine ((h i s z).const_add (a i * log z)).cexp.congr_deriv ?_
    ring
  · simp only [expRight, Matrix.diagonal_apply_ne _ hij]
    exact hasDerivAt_const s 0

omit [Fintype m] in
theorem continuousAt_expRight (h : ∀ i, Continuous fun p : ℂ × ℂ ↦ φ i p.1 p.2)
    (hz : z ∈ slitPlane) : ContinuousAt (fun p : ℂ × ℂ ↦ expRight a φ p.1 p.2) (s, z) := by
  have h1 : ContinuousAt (fun p : ℂ × ℂ ↦ log p.2) (s, z) :=
    ContinuousAt.comp (f := Prod.snd) (continuousAt_clog hz) continuousAt_snd
  refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [expRight, Matrix.diagonal_apply_eq]
    exact ((h1.const_mul (a i)).add (h i).continuousAt).cexp
  · simp only [expRight, Matrix.diagonal_apply_ne _ hij]
    exact continuousAt_const

/-! ### Decay along a ray -/

/-- `c z ^ m + o(|z| ^ m)` has real part at most `-|z|` far out along a ray with direction `d`, if
`re (c d ^ m) < 0` and `m > 1`. -/
theorem Ray.re_le_of_isLittleO {γ : Ray} (h0 : γ.base = 0) (ρ : ℝ) (hs : γ.dir ∈ slitPlane)
    {r : ℝ} (hr : 1 < r) {c : ℂ} (hc : (c * γ.dir ^ (r : ℂ)).re < 0) {g : ℂ → ℂ}
    (hg : g =o[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)] fun w ↦ ‖w‖ ^ r) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier),
      (c * w ^ (r : ℂ) + g w).re ≤ -‖w‖ := by
  refine eventually_re_le inf_le_left hr ?_ hc
  have h1 : Tendsto (fun w ↦ g w / (‖w‖ ^ r : ℝ))
      (cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)) (𝓝 0) := by
    refine (hg.trans_isBigO (IsBigO.of_bound 1 (.of_forall fun w ↦ ?_))).tendsto_div_nhds_zero
    rw [norm_real, one_mul]
  have h2 := ((Ray.tendsto_cpow_div h0 ρ hs r).const_mul c).add h1
  rw [add_zero] at h2
  refine h2.congr fun w ↦ ?_
  ring

theorem isLittleO_log_cobounded {r : ℝ} (hr : 0 < r) :
    log =o[cobounded ℂ] fun w ↦ ‖w‖ ^ r := by
  have hn := tendsto_norm_cobounded_atTop (E := ℂ)
  have h1 := (isLittleO_log_rpow_atTop hr).comp_tendsto hn
  have h2 : (fun _ : ℂ ↦ π) =o[cobounded ℂ] fun w ↦ ‖w‖ ^ r :=
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
      ((tendsto_rpow_atTop hr).comp hn))))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun w ↦ ?_)) (h1.norm_left.add h2)
  rw [one_mul, Function.comp_apply, Real.norm_of_nonneg (by positivity)]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re, log_im, Real.norm_eq_abs]
  gcongr
  exact abs_arg_le_pi w

/-! ### The gauge conditions -/

/-- A ray other than the negative axis, on which the jump is damped. -/
theorem rayGauge_expRight (ha : ∑ i, a i = 0) (hφ : ∀ s z, ∑ i, φ i s z = 0)
    (hz : ∀ i s z, HasDerivAt (φ i s) (φz i s z) z) {γ : Ray} (h0 : γ.base = 0)
    (hs : γ.dir ∈ slitPlane) {J : Matrix m m ℂ} (N : ℝ)
    (h : ∀ i j, (J - 1) i j ≠ 0 ∨ (J⁻¹ - 1) i j ≠ 0 →
      ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier),
        ((a i * log w + φ i s w) - (a j * log w + φ j s w)).re ≤ -‖w‖) :
    RayGauge γ (expRight a φ s) J 1 N (expRight a φ s) (expRight a φ s) := by
  refine .of_exp (P := fun _ ↦ 1) (φ := fun i w ↦ a i * log w + φ i s w) (b := 0) N
    (fun w ↦ by rw [Matrix.one_mul]; rfl) ?_ ?_ ?_ (.of_forall fun _ ↦ Matrix.det_one)
    (fun i j hij ↦ h i j (Or.inl hij)) fun i j hij ↦ h i j (Or.inr hij)
  · filter_upwards [Ray.eventually_slitPlane h0 1 hs] with w hw
    exact ⟨(hasDerivAt_expRight hz hw).differentiableAt, det_expRight ha hφ s w⟩
  · simp only [Real.rpow_zero]; exact isBigO_const_const _ one_ne_zero _
  · simp only [Real.rpow_zero]; exact isBigO_const_const _ one_ne_zero _

/-- The negative axis. -/
theorem rayGauge_expRight_pi (ha : ∑ i, a i = 0) (hφ : ∀ s z, ∑ i, φ i s z = 0)
    (hz : ∀ i s z, HasDerivAt (φ i s) (φz i s z) z) (N : ℝ) (s : ℂ) :
    ∃ Rr Rl, RayGauge (Ray.ofAngle π) (expRight a φ s)
      (Matrix.diagonal fun i ↦ exp (-(2 * π * I * a i))) 1 N Rr Rl := by
  have hneg : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle π).carrier),
      -w ∈ slitPlane := by
    filter_upwards [Ray.eventually_strip (Ray.base_ofAngle π) 1 1] with w hw
    have h1 := hw.1
    rw [Ray.dir_ofAngle_pi, map_neg, map_one, mul_neg_one] at h1
    exact Or.inl (by linarith)
  -- the continuations of the right factor from the two sides
  let F : ℂ → ℂ → Matrix m m ℂ := fun t w ↦
    Matrix.diagonal fun i ↦ exp (a i * (log (-w) + t) + φ i s w)
  have hF : ∀ t w, -w ∈ slitPlane → DifferentiableAt ℂ (F t) w ∧ (F t w).det = 1 := by
    intro t w hw
    constructor
    · refine (hasDerivAt_matrix (F' := Matrix.diagonal fun i ↦
        exp (a i * (log (-w) + t) + φ i s w) * (a i * (-1 / -w) + φz i s w))
        fun i j ↦ ?_).differentiableAt
      by_cases hij : i = j
      · subst hij
        simp only [F, Matrix.diagonal_apply_eq]
        exact ((((hasDerivAt_neg w).clog hw).add_const t).const_mul (a i) |>.add (hz i s w)).cexp
      · simp only [F, Matrix.diagonal_apply_ne _ hij]
        exact hasDerivAt_const w 0
    · simp only [F]
      rw [Matrix.det_diagonal, ← exp_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ha, hφ]
      simp
  refine ⟨F (π * I), F (-(π * I)), .of_exact N ?_ ?_ ?_ ?_⟩
  · rw [Matrix.det_diagonal, ← exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, ha]; simp
  · filter_upwards [hneg] with w hw
    refine ⟨(hF _ w hw).1, (hF _ w hw).2, fun h ↦ ?_⟩
    have h1 : log (-w) + π * I = log w := by
      rw [log, log, arg_neg_eq_arg_sub_pi_of_im_pos (Ray.mem_right_pi.1 h), norm_neg]
      push_cast; ring
    simp only [F, expRight, h1]
  · filter_upwards [hneg] with w hw
    refine ⟨(hF _ w hw).1, (hF _ w hw).2, fun h ↦ ?_⟩
    have h1 : log (-w) + -(π * I) = log w := by
      rw [log, log, arg_neg_eq_arg_add_pi_of_im_neg (Ray.mem_left_pi.1 h), norm_neg]
      push_cast; ring
    simp only [F, expRight, h1]
  · refine .of_forall fun w ↦ ?_
    simp only [F]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← exp_add]; congr 1; ring

/-- **The conditions for the Lax pair** of a problem with a diagonal right factor, on rays with
arbitrary starting points. -/
theorem isLaxProblem_expRight_of_gauge {ι : Type*} [Finite ι] {D : JumpData m ι}
    {J : ι → Matrix m m ℂ} {R : ℂ → ModelRHP m ι} {U : Set ℂ}
    (hU : IsOpen U) (hRD : ∀ s, (R s).toJumpData = D) (hadm : ∀ s ∈ U, (R s).Admissible)
    (hJ : D.IsPiecewiseConst J) (hL : ∀ s z, (R s).leftFactor z = 1)
    (hE : ∀ s z, (R s).expansion z = 1) (hR : ∀ s z, (R s).rightFactor z = expRight a φ s z)
    (ha : ∑ i, a i = 0) (hφ : ∀ s z, ∑ i, φ i s z = 0)
    (hz : ∀ i s z, HasDerivAt (φ i s) (φz i s z) z)
    (hs : ∀ i s z, HasDerivAt (fun s ↦ φ i s z) (φs i s z) s)
    (hc : ∀ i, Continuous fun p : ℂ × ℂ ↦ φ i p.1 p.2)
    (hslit : ∀ z ∈ D.contourᶜ, z ∈ slitPlane) (hsep : D.Separated 1)
    (hg : ∀ s ∈ U, ∀ N : ℕ, ∀ k, ∃ Rr Rl, RayGauge (D.ray k) (expRight a φ s) (J k) 1 N Rr Rl) :
    IsLaxProblem R D J U (fun s z ↦ Matrix.diagonal fun i ↦ a i / z + φz i s z)
      fun s z ↦ Matrix.diagonal fun i ↦ φs i s z := by
  have hR' : ∀ s, (R s).rightFactor = expRight a φ s := fun s ↦ funext (hR s)
  have hoff : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, z ∈ slitPlane := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using hslit z hz
  refine ⟨hU, hRD, hadm, hJ, hL, hE, hsep, fun s hs' N k ↦ by rw [hR']; exact hg s hs' N k, ?_, ?_,
    ?_, ?_, fun s₀ _ ↦ ?_⟩
  · exact .of_forall fun z s _ ↦ by rw [hR']; exact det_expRight ha hφ s z
  · filter_upwards [hoff] with z hz' s _
    rw [hR']; exact hasDerivAt_expRight hz hz'
  · refine .of_forall fun z s _ ↦ ?_
    simp only [hR]; exact hasDerivAt_expRight_param hs s z
  · filter_upwards [hoff] with z hz' s _
    simp only [hR]; exact continuousAt_expRight hc hz'
  · simp only [hR]
    refine exists_ratio_bound (P := fun _ ↦ 1) (φ := fun i s z ↦ a i * log z + φ i s z) (b := 0)
      le_rfl (fun s w ↦ by rw [Matrix.one_mul]; rfl) ?_ ?_ fun r ↦ ?_
    · simp only [Real.rpow_zero]; exact isBigO_const_const _ one_ne_zero _
    · simp only [Real.rpow_zero]; exact isBigO_const_const _ one_ne_zero _
    · have hK : IsCompact (closedBall s₀ 1 ×ˢ closedBall (0 : ℂ) r) :=
        (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
      have h1 : ∀ i, ∃ C, ∀ p ∈ closedBall s₀ 1 ×ˢ closedBall (0 : ℂ) r,
          ‖φ i p.1 p.2 - φ i s₀ p.2‖ ≤ C := fun i ↦ by
        refine hK.exists_bound_of_continuousOn (Continuous.continuousOn ?_)
        exact (hc i).sub ((hc i).comp (continuous_const.prodMk continuous_snd))
      choose C hC using h1
      refine ⟨∑ i, |C i|, ?_⟩
      filter_upwards [closedBall_mem_nhds s₀ one_pos] with s hs i z hz
      rw [add_sub_add_left_eq_sub]
      refine (hC i (s, z) ⟨hs, by simpa using hz⟩).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- **The conditions for the Lax pair** for rays from the origin. -/
theorem isLaxProblem_expRight {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : IsSectorAngles θ)
    {D : JumpData m (Fin (n + 1))} (hD : ∀ k, D.ray k = Ray.ofAngle (θ k))
    {J : Fin (n + 1) → Matrix m m ℂ} {R : ℂ → ModelRHP m (Fin (n + 1))} {U : Set ℂ}
    (hU : IsOpen U) (hRD : ∀ s, (R s).toJumpData = D) (hadm : ∀ s ∈ U, (R s).Admissible)
    (hJ : ∀ k z, D.jump k z = J k)
    (hJ1 : ∀ k, (J k).det = 1) (hL : ∀ s z, (R s).leftFactor z = 1)
    (hE : ∀ s z, (R s).expansion z = 1) (hR : ∀ s z, (R s).rightFactor z = expRight a φ s z)
    (ha : ∑ i, a i = 0) (hφ : ∀ s z, ∑ i, φ i s z = 0)
    (hz : ∀ i s z, HasDerivAt (φ i s) (φz i s z) z)
    (hs : ∀ i s z, HasDerivAt (fun s ↦ φ i s z) (φs i s z) s)
    (hc : ∀ i, Continuous fun p : ℂ × ℂ ↦ φ i p.1 p.2)
    (hlast : J (Fin.last n) = Matrix.diagonal fun i ↦ exp (-(2 * π * I * a i)))
    (hdecay : ∀ s ∈ U, ∀ k : Fin n, ∀ i j,
      (J k.castSucc - 1) i j ≠ 0 ∨ ((J k.castSucc)⁻¹ - 1) i j ≠ 0 →
      ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle (θ k.castSucc)).carrier),
        ((a i * log w + φ i s w) - (a j * log w + φ j s w)).re ≤ -‖w‖) :
    IsLaxProblem R D J U (fun s z ↦ Matrix.diagonal fun i ↦ a i / z + φz i s z)
      fun s z ↦ Matrix.diagonal fun i ↦ φs i s z := by
  refine isLaxProblem_expRight_of_gauge hU hRD hadm (.of_const hJ hJ1) hL hE hR ha hφ hz hs hc
    (fun z hz ↦ hθ.mem_slitPlane hD hz) (JumpData.separated_of_base_zero
      (fun k ↦ by rw [hD]; rfl) (by simpa only [hD] using hθ.disjoint) 1) fun s hs' N k ↦ ?_
  rw [hD]
  induction k using Fin.lastCases with
  | last => rw [hθ.last, hlast]; exact rayGauge_expRight_pi ha hφ hz N s
  | cast k =>
    have h1 : (Ray.ofAngle (θ k.castSucc)).dir ∈ slitPlane := by
      have h2 : arg (exp (θ k.castSucc * I)) = θ k.castSucc := by
        rw [arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨(hθ.mem _).1, by linarith [(hθ.mem k.castSucc).2]⟩
      rw [Ray.dir_ofAngle, mem_slitPlane_iff_arg, h2]
      exact ⟨(hθ.lt_pi k).ne, exp_ne_zero _⟩
    exact ⟨_, _, rayGauge_expRight ha hφ hz (Ray.base_ofAngle _) h1 N (hdecay s hs' k)⟩

end RiemannHilbert
