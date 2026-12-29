module

public import LocalParametrices.SpecialFunctions.BesselGeneral
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Bessel functions of the second kind and Hankel functions

Mathlib defines `Complex.besselJ`. We add the other standard solutions of Bessel's equation, for
complex order:

* `besselY ν z`, the limit of `(J_μ(z) cos (πμ) - J_{-μ}(z)) / sin (πμ)` as `μ → ν`, `μ ≠ ν`
  [DLMF 10.2.3]. The limit always exists for `z ≠ 0` (`tendsto_besselY`). For non-integer `ν` it is
  the quotient itself (`besselY_eq_div`).
* `hankelH1 ν z = J_ν(z) + i Y_ν(z)` and `hankelH2 ν z = J_ν(z) - i Y_ν(z)` [DLMF 10.4.3].

For real order, integers included, `besselK_I_mul` and `besselK_neg_I_mul` relate them to the
function `besselK`, which is defined by an integral [DLMF 10.27.8].
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Complex

/-! ### Dependence of `J_ν(z)` on the order -/

private theorem exists_norm_inv_Gamma_le (c : ℂ) :
    ∃ C : ℝ, ∀ u ∈ Metric.ball c 1, ∀ n : ℕ, ‖(Gamma (u + n))⁻¹‖ ≤ C := by
  obtain ⟨m, hm⟩ := exists_nat_ge (‖c‖ + 2)
  have hcont : Continuous fun v : ℂ ↦ (Gamma v)⁻¹ := differentiable_one_div_Gamma.continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (2 * m)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨C, fun u hu n ↦ ?_⟩
  have hu1 : ‖u‖ ≤ ‖c‖ + 1 := by
    have h1 : ‖u - c‖ < 1 := by simpa [dist_eq_norm] using hu
    have h2 := norm_add_le (u - c) c
    rw [sub_add_cancel] at h2
    linarith
  rcases le_total n m with hn | hn
  · refine hC _ (mem_closedBall_zero_iff.2 ?_)
    have h1 := norm_add_le u n
    have h2 : (n : ℝ) ≤ m := by exact_mod_cast hn
    rw [norm_natCast] at h1
    linarith
  · induction n, hn using Nat.le_induction with
    | base =>
      refine hC _ (mem_closedBall_zero_iff.2 ?_)
      have h1 := norm_add_le u m
      rw [norm_natCast] at h1
      linarith
    | succ n hn ih =>
      have h2 : (m : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : 1 ≤ ‖u + n‖ := by
        have h1 := norm_sub_le (u + n) u
        rw [add_sub_cancel_left, norm_natCast] at h1
        linarith
      have h4 : u + n ≠ 0 := norm_pos_iff.1 (by linarith)
      rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ h4, mul_inv, norm_mul, norm_inv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h3)).trans ih

/-- `₀F₁(; u; x) / Γ(u)` is entire in the parameter `u`. -/
theorem differentiable_regularizedHGFun_param (x : ℂ) :
    Differentiable ℂ fun u : ℂ ↦ regularizedHGFun 0 {u} x := by
  intro c
  obtain ⟨C, hC⟩ := exists_norm_inv_Gamma_le c
  have hG : Differentiable ℂ fun v : ℂ ↦ (Gamma v)⁻¹ := differentiable_one_div_Gamma
  have e : (fun u : ℂ ↦ regularizedHGFun 0 {u} x) =
      fun u ↦ ∑' n : ℕ, (Gamma (u + n))⁻¹ * (x ^ n / n.factorial) := by
    funext u
    simp only [regularizedHGFun, FormalMultilinearSeries.sum]
    refine tsum_congr fun n ↦ ?_
    simp [regularizedHGFunSeries, regularizedHGFunCoeff]
    ring
  rw [e]
  refine (differentiableOn_tsum_of_summable_norm (u := fun n ↦ C * (‖x‖ ^ n / n.factorial))
    ((Real.summable_pow_div_factorial ‖x‖).mul_left C) (fun n ↦ ?_) Metric.isOpen_ball
    fun n u hu ↦ ?_).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
  · exact ((hG.comp (differentiable_id.add_const _)).mul_const _).differentiableOn
  · rw [norm_mul, norm_div, norm_pow, norm_natCast]
    exact mul_le_mul_of_nonneg_right (hC u hu n) (by positivity)

/-- `J_ν(z)` is entire in the order `ν`. -/
theorem differentiable_besselJ_order {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν ↦ besselJ ν z := by
  have h1 : Differentiable ℂ fun ν : ℂ ↦ (z / 2) ^ ν := fun ν ↦
    (hasStrictDerivAt_const_cpow (Or.inl (half_ne_zero hz))).hasDerivAt.differentiableAt
  exact h1.mul ((differentiable_regularizedHGFun_param (-(z / 2) ^ 2)).comp
    (differentiable_id.add_const 1))

/-! ### Definitions -/

/-- The quotient in the definition of `Y_ν`, valid for non-integer order. -/
noncomputable def besselYQuot (z μ : ℂ) : ℂ :=
  (besselJ μ z * cos (π * μ) - besselJ (-μ) z) / sin (π * μ)

/-- The Bessel function of the second kind, as a limit in the order [DLMF 10.2.3]. -/
noncomputable def besselY (ν z : ℂ) : ℂ := limUnder (𝓝[≠] ν) (besselYQuot z)

/-- The first Hankel function [DLMF 10.4.3]. -/
noncomputable def hankelH1 (ν z : ℂ) : ℂ := besselJ ν z + I * besselY ν z

/-- The second Hankel function [DLMF 10.4.3]. -/
noncomputable def hankelH2 (ν z : ℂ) : ℂ := besselJ ν z - I * besselY ν z

/-- [DLMF 10.4.4]. -/
theorem besselJ_eq_hankel (ν z : ℂ) : besselJ ν z = (hankelH1 ν z + hankelH2 ν z) / 2 := by
  rw [hankelH1, hankelH2]; ring

/-- [DLMF 10.4.4]. -/
theorem besselY_eq_hankel (ν z : ℂ) :
    besselY ν z = (hankelH1 ν z - hankelH2 ν z) / (2 * I) := by
  have := I_ne_zero
  rw [hankelH1, hankelH2]; field_simp; ring

/-! ### Existence of the limit -/

private theorem differentiable_numerator {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun μ ↦ besselJ μ z * cos (π * μ) - besselJ (-μ) z := by
  have h1 := differentiable_besselJ_order hz
  have h2 : Differentiable ℂ fun μ : ℂ ↦ cos (π * μ) := by fun_prop
  exact (h1.mul h2).sub (h1.comp differentiable_neg)

private theorem hasDerivAt_sin_pi (ν : ℂ) :
    HasDerivAt (fun μ : ℂ ↦ sin (π * μ)) (cos (π * ν) * π) ν := by
  have h : HasDerivAt (fun μ : ℂ ↦ (π : ℂ) * μ) π ν := by
    simpa using (hasDerivAt_id ν).const_mul (π : ℂ)
  exact h.csin

private theorem exists_int_of_sin_eq_zero {ν : ℂ} (h : sin (π * ν) = 0) : ∃ n : ℤ, ν = n := by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
  refine ⟨n, mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) ?_⟩
  rw [hn, mul_comm]

private theorem cos_pi_int (n : ℤ) : cos (π * (n : ℂ)) = (-1) ^ n := by
  have h := congrArg ofReal (Real.cos_int_mul_pi n)
  push_cast at h
  rw [mul_comm, h]

private theorem exists_tendsto_besselYQuot {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    ∃ L, Tendsto (besselYQuot z) (𝓝[≠] ν) (𝓝 L) := by
  by_cases h : sin (π * ν) = 0
  · obtain ⟨n, rfl⟩ := exists_int_of_sin_eq_zero h
    have h1 := (differentiable_numerator hz (n : ℂ)).hasDerivAt.tendsto_slope
    have h2 := (hasDerivAt_sin_pi (n : ℂ)).tendsto_slope
    have hc : cos (π * (n : ℂ)) * π ≠ 0 := by
      rw [cos_pi_int]
      exact mul_ne_zero (zpow_ne_zero _ (by simp)) (ofReal_ne_zero.2 Real.pi_ne_zero)
    refine ⟨_, (h1.div h2 hc).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    have h3 : μ - (n : ℂ) ≠ 0 := sub_ne_zero.2 hμ
    have h4 : besselJ n z * cos (π * n) - besselJ (-n) z = 0 := by
      rw [besselJ_neg_int, cos_pi_int]; ring
    simp only [Pi.div_apply, slope_def_field, h, h4, sub_zero, besselYQuot]
    exact div_div_div_cancel_right₀ h3 _ _
  · exact ⟨_, (((differentiable_numerator hz).continuous.continuousAt.div
      (hasDerivAt_sin_pi ν).continuousAt h).tendsto).mono_left nhdsWithin_le_nhds⟩

/-- The limit which defines `Y_ν(z)` exists for every complex order. -/
theorem tendsto_besselY {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    Tendsto (besselYQuot z) (𝓝[≠] ν) (𝓝 (besselY ν z)) :=
  tendsto_nhds_limUnder (exists_tendsto_besselYQuot hz ν)

/-- For non-integer order `Y_ν` is given by the usual quotient [DLMF 10.2.3]. -/
theorem besselY_eq_div {z : ℂ} (hz : z ≠ 0) {ν : ℂ} (h : sin (π * ν) ≠ 0) : besselY ν z =
    (besselJ ν z * cos (π * ν) - besselJ (-ν) z) / sin (π * ν) :=
  tendsto_nhds_unique (tendsto_besselY hz ν)
    ((((differentiable_numerator hz).continuous.continuousAt.div
      (hasDerivAt_sin_pi ν).continuousAt h).tendsto).mono_left nhdsWithin_le_nhds)

/-! ### `I_{-ν}`, `I_ν` and `K_ν` for all real orders -/

/-- [DLMF 10.27.4], for every real order. -/
theorem besselI_neg_order_real (ν : ℝ) {w : ℂ} (hw : w ∈ besselSector) :
    besselI (-ν) w = besselI ν w + 2 / π * sin (π * ν) * besselK ν w := by
  have key : ∀ n : ℕ, ∀ ν : ℝ, 0 ≤ ν → ν < n + 1 → ∀ w ∈ besselSector,
      besselI (-ν) w = besselI ν w + 2 / π * sin (π * ν) * besselK ν w := by
    intro n
    induction n with
    | zero =>
      intro ν h0 h1 w hw
      rcases h0.eq_or_lt with rfl | h0
      · simp
      · exact besselI_neg_order h0 (by simpa using h1) hw
    | succ n ih =>
      intro ν h0 h1 w hw
      rcases lt_or_ge ν (n + 1) with h | h
      · exact ih ν h0 h w hw
      -- differentiate the formula of order `ν - 1`
      obtain ⟨a, rfl⟩ : ∃ a, ν = a + 1 := ⟨ν - 1, by ring⟩
      have ha : 0 ≤ a := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
      have hs := mem_slitPlane_of_mem_besselSector hw
      have d0 := (besselSystem_I_neg (a : ℂ) w hs).1
      have d1 := (besselSystem_I (a : ℂ) w hs).1
      have d2 := (besselSystem_K ha w hw).1
      have e : besselI (-a) =ᶠ[𝓝 w]
          fun w ↦ besselI a w + 2 / π * sin (π * a) * besselK a w := by
        filter_upwards [isOpen_besselSector.mem_nhds hw] with z hz
        exact ih a ha (by push_cast at h1; linarith) z hz
      have d3 := d0.unique ((d1.add (d2.const_mul (2 / π * sin (π * a)))).congr_of_eventuallyEq e)
      have e1 := e.self_of_nhds
      have hsin : sin (π * ((a + 1 : ℝ) : ℂ)) = -sin (π * a) := by
        push_cast; rw [mul_add, mul_one, sin_add_pi]
      rw [hsin]
      push_cast
      rw [show -((a : ℂ) + 1) = -a - 1 by ring]
      simp only at e1
      linear_combination d3 - a / w * e1
  obtain ⟨n, hn⟩ := exists_nat_gt |ν|
  have h := key n |ν| (abs_nonneg ν) (by linarith) w hw
  rcases abs_choice ν with h1 | h1
  · rwa [h1] at h
  · rw [h1, besselK_neg] at h
    push_cast at h
    rw [neg_neg, mul_neg, sin_neg] at h
    linear_combination -h

/-! ### Continuity of `K_ν(w)` in the order -/

private theorem rpow_le_add {x b₀ b b₁ : ℝ} (hx : 0 < x) (h0 : b₀ ≤ b) (h1 : b ≤ b₁) :
    x ^ b ≤ x ^ b₀ + x ^ b₁ := by
  have p0 := (Real.rpow_pos_of_pos hx b₀).le
  have p1 := (Real.rpow_pos_of_pos hx b₁).le
  rcases le_total 1 x with h | h
  · linarith [Real.rpow_le_rpow_of_exponent_le h h1]
  · linarith [Real.rpow_le_rpow_of_exponent_ge hx h h0]

private theorem continuousAt_besselLaplace_order {a : ℝ} (ha : -1 / 2 ≤ a) {w : ℂ}
    (hw : w ∈ besselSector) : ContinuousAt (fun s : ℝ ↦ besselLaplace s s w) a := by
  have i := fun s (hs : -1 < s) b ↦ (integrableOn_besselLaplace (a := s) hs b hw).norm
  refine continuousAt_of_dominated
    (.of_forall fun s ↦ aestronglyMeasurable_besselLaplace s s hw) ?_
    (((i (a - 1 / 4) (by linarith) (a - 1 / 4)).add (i (a - 1 / 4) (by linarith) (a + 1 / 4))).add
      ((i (a + 1 / 4) (by linarith) (a - 1 / 4)).add (i (a + 1 / 4) (by linarith) (a + 1 / 4)))) ?_
  · filter_upwards [Icc_mem_nhds (show a - 1 / 4 < a by linarith) (show a < a + 1 / 4 by linarith)]
      with s hs
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun p hp ↦ ?_)
    have hp : 0 < p := hp
    have hx : 0 < ‖2 * w + p‖ :=
      norm_pos_iff.2 (slitPlane_ne_zero (two_mul_add_mem_slitPlane hw hp.le))
    have h1 := rpow_le_add hp hs.1 hs.2
    have h2 := rpow_le_add hx hs.1 hs.2
    have he := (Real.exp_pos (-p)).le
    have n : ∀ s t : ℝ, ‖((Real.exp (-p) * p ^ s : ℝ) : ℂ) * (2 * w + p) ^ (t : ℂ)‖ =
        Real.exp (-p) * p ^ s * ‖2 * w + p‖ ^ t := fun s t ↦ by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_cpow_real]
    simp only [Pi.add_apply, n]
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 he
    linarith
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun p hp ↦ ?_)
    have hp : 0 < p := hp
    have h0 := slitPlane_ne_zero (two_mul_add_mem_slitPlane hw hp.le)
    have h1 : ContinuousAt (fun s : ℝ ↦ Real.exp (-p) * p ^ s) a :=
      continuousAt_const.mul (Real.continuousAt_const_rpow hp.ne')
    have h2 : ContinuousAt (fun s : ℝ ↦ (2 * w + p) ^ (s : ℂ)) a :=
      (continuousAt_const_cpow h0).comp continuous_ofReal.continuousAt
    exact (continuous_ofReal.continuousAt.comp h1).mul h2

/-- `K_ν(w)` is continuous in the real order `ν`. -/
theorem continuous_besselK_order {w : ℂ} (hw : w ∈ besselSector) :
    Continuous fun ν : ℝ ↦ besselK ν w := by
  refine continuous_iff_continuousAt.2 fun ν ↦ ?_
  have hν := abs_nonneg ν
  have h0 := ne_zero_of_mem_besselSector hw
  have ha : ContinuousAt (fun ν : ℝ ↦ |ν|) ν := continuous_abs.continuousAt
  have h1 : ContinuousAt (fun ν : ℝ ↦ besselLaplace (|ν| - 1 / 2) (|ν| - 1 / 2) w) ν :=
    ContinuousAt.comp (g := fun s : ℝ ↦ besselLaplace s s w) (f := fun ν : ℝ ↦ |ν| - 1 / 2)
      (continuousAt_besselLaplace_order (by linarith) hw) (ha.sub continuousAt_const)
  have hG : 0 < Real.Gamma (|ν| + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : ContinuousAt (fun ν : ℝ ↦ Real.Gamma (|ν| + 1 / 2)) ν :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun ν : ℝ ↦ |ν| + 1 / 2)
      (Real.differentiableAt_Gamma fun m ↦ by
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        linarith).continuousAt (ha.add continuousAt_const)
  have h3 : ContinuousAt (fun ν : ℝ ↦ (2 * w) ^ (-|ν| : ℂ)) ν :=
    ContinuousAt.comp (g := fun a : ℂ ↦ (2 * w) ^ a) (f := fun ν : ℝ ↦ (-|ν| : ℂ))
      (continuousAt_const_cpow (mul_ne_zero two_ne_zero h0))
      (continuous_ofReal.continuousAt.comp ha).neg
  exact (((continuous_ofReal.continuousAt.comp
    (continuousAt_const.div h2 hG.ne')).mul h3).mul continuousAt_const).mul h1

/-! ### Hankel functions and `K` -/

/-- `I_a(iu) = exp (iπa/2) J_a(u)` [DLMF 10.27.6]. -/
theorem besselI_I_mul (a : ℂ) {u : ℂ} (hu : 0 < u.re) :
    besselI a (I * u) = exp (π / 2 * a * I) * besselJ a u := by
  have h0 : u ≠ 0 := by rintro rfl; simp at hu
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hu))
  have h3 : arg (u / 2) = arg u := by
    rw [← arg_ofReal_mul (r := 1 / 2) (by norm_num) u]; congr 1; push_cast; ring
  have h := exp_mul_cpow (half_ne_zero h0) (γ := π / 2) (by rw [h3]; constructor <;> linarith) a
  have e : exp ((π / 2 : ℝ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  rw [e] at h
  rw [besselI, besselJ, show I * u / 2 = I * (u / 2) by ring, h, mul_pow, I_sq]
  push_cast
  rw [neg_one_mul, mul_assoc]

/-- `I_a(-iu) = exp (-iπa/2) J_a(u)` [DLMF 10.27.6]. -/
theorem besselI_neg_I_mul (a : ℂ) {u : ℂ} (hu : 0 < u.re) :
    besselI a (-(I * u)) = exp (-(π / 2 * a * I)) * besselJ a u := by
  have h0 : u ≠ 0 := by rintro rfl; simp at hu
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hu))
  have h3 : arg (u / 2) = arg u := by
    rw [← arg_ofReal_mul (r := 1 / 2) (by norm_num) u]; congr 1; push_cast; ring
  have h := exp_mul_cpow (half_ne_zero h0) (γ := -(π / 2)) (by rw [h3]; constructor <;> linarith) a
  have e : exp ((-(π / 2) : ℝ) * I) = -I := by
    push_cast; rw [neg_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]
  rw [e] at h
  rw [besselI, besselJ, show -(I * u) / 2 = -I * (u / 2) by ring, h, mul_pow, neg_sq, I_sq]
  push_cast
  rw [neg_one_mul, mul_assoc]
  congr 2; ring

private theorem eventually_sin_ne_zero (ν : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[≠] ν, sin (π * (μ : ℂ)) ≠ 0 := by
  have ht : Tendsto (fun μ : ℝ ↦ (μ : ℂ)) (𝓝[≠] ν) (𝓝[≠] (ν : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto ν).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with μ hμ using fun h ↦ hμ (ofReal_injective h)⟩
  refine ht.eventually (p := fun μ : ℂ ↦ sin (π * μ) ≠ 0) ?_
  by_cases h : cos (π * (ν : ℂ)) = 0
  · have h1 : sin (π * (ν : ℂ)) ≠ 0 := fun h2 ↦ by
      have := sin_sq_add_cos_sq (π * (ν : ℂ))
      simp [h, h2] at this
    exact ((hasDerivAt_sin_pi ν).continuousAt.eventually_ne h1).filter_mono nhdsWithin_le_nhds
  · exact (hasDerivAt_sin_pi ν).eventually_ne
      (mul_ne_zero h (ofReal_ne_zero.2 Real.pi_ne_zero))

/-- The common argument: an identity `K_μ(w) = c(μ) (J_μ(u) + s Y_μ(u))` with continuous `c`
passes from non-integer orders to all real orders. -/
private theorem besselK_eq_of_quot {u w s : ℂ} (hu : u ≠ 0) (hw : w ∈ besselSector) {c : ℝ → ℂ}
    (hc : Continuous c) (h : ∀ μ : ℝ, sin (π * (μ : ℂ)) ≠ 0 →
      besselK μ w = c μ * (besselJ μ u + s * besselYQuot u μ)) (ν : ℝ) :
    besselK ν w = c ν * (besselJ ν u + s * besselY ν u) := by
  have ht : Tendsto (fun μ : ℝ ↦ (μ : ℂ)) (𝓝[≠] ν) (𝓝[≠] (ν : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto ν).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with μ hμ using fun h ↦ hμ (ofReal_injective h)⟩
  have hJ : Continuous fun μ : ℝ ↦ besselJ μ u :=
    (differentiable_besselJ_order hu).continuous.comp continuous_ofReal
  have h1 := ((hc.tendsto ν).mono_left nhdsWithin_le_nhds).mul
    (((hJ.tendsto ν).mono_left nhdsWithin_le_nhds).add
      (((tendsto_besselY hu (ν : ℂ)).comp ht).const_mul s))
  have h2 := ((continuous_besselK_order hw).tendsto ν).mono_left (nhdsWithin_le_nhds (s := {ν}ᶜ))
  refine tendsto_nhds_unique h2 (h1.congr' ?_)
  filter_upwards [eventually_sin_ne_zero ν] with μ hμ
  exact (h μ hμ).symm

private theorem exp_facts (μ : ℝ) : ∃ X : ℂ, X ≠ 0 ∧ exp (π / 2 * μ * I) = X ∧
    exp (-(π / 2 * μ * I)) = X⁻¹ ∧ 2 * cos (π * μ) = X ^ 2 + (X⁻¹) ^ 2 ∧
    2 * I * sin (π * μ) = X ^ 2 - (X⁻¹) ^ 2 := by
  refine ⟨_, exp_ne_zero _, rfl, exp_neg _, ?_, ?_⟩
  · rw [← exp_neg, ← exp_natCast_mul, ← exp_natCast_mul, two_cos]
    congr 2 <;> push_cast <;> ring
  · have h := two_sin (π * μ : ℂ)
    rw [← exp_neg, ← exp_natCast_mul, ← exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (π / 2 * μ * I) = π * μ * I by push_cast; ring,
      show ((2 : ℕ) : ℂ) * -(π / 2 * μ * I) = -(π * μ) * I by push_cast; ring]
    linear_combination I * h + (exp (-(π * μ) * I) - exp (π * μ * I)) * I_sq

/-- `K_ν(iu) = -(πi/2) exp (-iπν/2) H⁽²⁾_ν(u)` for every real order [DLMF 10.27.8]. -/
theorem besselK_I_mul (ν : ℝ) {u : ℂ} (hu : 0 < u.re) (hw : I * u ∈ besselSector) :
    besselK ν (I * u) = -(π * I / 2) * exp (-(π / 2 * ν * I)) * hankelH2 ν u := by
  have h0 : u ≠ 0 := by rintro rfl; simp at hu
  have h := besselK_eq_of_quot (s := -I) h0 hw
    (c := fun ν ↦ -(π * I / 2) * exp (-(π / 2 * ν * I))) (by fun_prop) (fun μ hμ ↦ ?_) ν
  · rw [h, hankelH2]; ring
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := besselI_neg_order_real μ hw
  rw [besselI_I_mul _ hu, besselI_I_mul _ hu,
    show (π : ℂ) / 2 * -μ * I = -(π / 2 * μ * I) by ring] at h1
  obtain ⟨X, hX, e1, e2, e3, e4⟩ := exp_facts μ
  simp only [besselYQuot]
  rw [e1, e2] at h1
  rw [e2]
  generalize sin (π * (μ : ℂ)) = S at *
  generalize cos (π * (μ : ℂ)) = D at *
  generalize besselK μ (I * u) = K at *
  generalize besselJ μ u = A at *
  generalize besselJ (-μ) u = B at *
  have hY : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  generalize X⁻¹ = Y at *
  have h2 : 2 * S * K = π * (Y * B - X * A) := by
    field_simp at h1
    linear_combination -h1
  have e5 : S = -I * (X ^ 2 - Y ^ 2) / 2 := by linear_combination (-I / 2) * e4 + S * I_sq
  have e6 : D = (X ^ 2 + Y ^ 2) / 2 := by linear_combination e3 / 2
  refine mul_right_cancel₀ hμ ?_
  rw [mul_assoc _ _ S, show (A + -I * ((A * D - B) / S)) * S = A * S - I * (A * D - B) by
    field_simp; ring]
  linear_combination h2 / 2 + (π * I / 2) * Y * A * e5 -
    (π * I ^ 2 / 2) * Y * A * e6 + ((π / 2) * Y * B - (π / 2) * Y * A * X ^ 2) * I_sq +
    (π / 2) * X * A * hY

/-- `K_ν(-iu) = (πi/2) exp (iπν/2) H⁽¹⁾_ν(u)` for every real order [DLMF 10.27.8]. -/
theorem besselK_neg_I_mul (ν : ℝ) {u : ℂ} (hu : 0 < u.re) (hw : -(I * u) ∈ besselSector) :
    besselK ν (-(I * u)) = π * I / 2 * exp (π / 2 * ν * I) * hankelH1 ν u := by
  have h0 : u ≠ 0 := by rintro rfl; simp at hu
  have h := besselK_eq_of_quot (s := I) h0 hw
    (c := fun ν ↦ π * I / 2 * exp (π / 2 * ν * I)) (by fun_prop) (fun μ hμ ↦ ?_) ν
  · rw [h, hankelH1]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := besselI_neg_order_real μ hw
  rw [besselI_neg_I_mul _ hu, besselI_neg_I_mul _ hu,
    show -((π : ℂ) / 2 * -μ * I) = π / 2 * μ * I by ring] at h1
  obtain ⟨X, hX, e1, e2, e3, e4⟩ := exp_facts μ
  simp only [besselYQuot]
  rw [e1, e2] at h1
  rw [e1]
  generalize sin (π * (μ : ℂ)) = S at *
  generalize cos (π * (μ : ℂ)) = D at *
  generalize besselK μ (-(I * u)) = K at *
  generalize besselJ μ u = A at *
  generalize besselJ (-μ) u = B at *
  have hY : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  generalize X⁻¹ = Y at *
  have h2 : 2 * S * K = π * (X * B - Y * A) := by
    field_simp at h1
    linear_combination -h1
  have e5 : S = -I * (X ^ 2 - Y ^ 2) / 2 := by linear_combination (-I / 2) * e4 + S * I_sq
  have e6 : D = (X ^ 2 + Y ^ 2) / 2 := by linear_combination e3 / 2
  refine mul_right_cancel₀ hμ ?_
  rw [mul_assoc _ _ S, show (A + I * ((A * D - B) / S)) * S = A * S + I * (A * D - B) by field_simp]
  linear_combination h2 / 2 - (π * I / 2) * X * A * e5 -
    (π * I ^ 2 / 2) * X * A * e6 + ((π / 2) * X * B - (π / 2) * X * A * Y ^ 2) * I_sq +
    (π / 2) * Y * A * hY

/-! ### Derivatives -/

private theorem theta_of_eq {f : ℂ → ℂ} {ν : ℝ} {k C : ℂ} {u : ℂ} (hw : k * u ∈ besselSector)
    (h : ∀ᶠ z in 𝓝 u, besselK ν (k * z) = C * f z) :
    besselKTheta ν (k * u) = C * (u * deriv f u) := by
  have h1 : HasDerivAt (fun z : ℂ ↦ k * z) k u := by simpa using (hasDerivAt_id u).const_mul k
  have h2 := HasDerivAt.comp (h₂ := besselK ν) (h := fun z : ℂ ↦ k * z) u
    (hasDerivAt_besselK ν hw).differentiableAt.hasDerivAt h1
  have h3 := h2.deriv
  have h4 : besselK ν ∘ (fun z : ℂ ↦ k * z) =ᶠ[𝓝 u] fun z ↦ C * f z := h
  rw [h4.deriv_eq, deriv_const_mul_field] at h3
  rw [besselKTheta]
  linear_combination -u * h3

private theorem eventually_mem {k u : ℂ} (hu : 0 < u.re) (hw : k * u ∈ besselSector) :
    ∀ᶠ z in 𝓝 u, 0 < z.re ∧ k * z ∈ besselSector :=
  Filter.inter_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hu)
    ((isOpen_besselSector.preimage (continuous_const_mul k)).mem_nhds hw)

/-- Derivative version of `besselK_I_mul`. -/
theorem besselKTheta_I_mul (ν : ℝ) {u : ℂ} (hu : 0 < u.re) (hw : I * u ∈ besselSector) :
    besselKTheta ν (I * u) =
      -(π * I / 2) * exp (-(π / 2 * ν * I)) * (u * deriv (hankelH2 ν) u) :=
  theta_of_eq hw ((eventually_mem hu hw).mono fun _ hz ↦ besselK_I_mul ν hz.1 hz.2)

/-- Derivative version of `besselK_neg_I_mul`. -/
theorem besselKTheta_neg_I_mul (ν : ℝ) {u : ℂ} (hu : 0 < u.re) (hw : -(I * u) ∈ besselSector) :
    besselKTheta ν (-(I * u)) =
      π * I / 2 * exp (π / 2 * ν * I) * (u * deriv (hankelH1 ν) u) := by
  rw [← neg_mul] at hw ⊢
  refine theta_of_eq hw ((eventually_mem hu hw).mono fun z hz ↦ ?_)
  have h := hz.2
  rw [neg_mul] at h ⊢
  exact besselK_neg_I_mul ν hz.1 h

end Complex
