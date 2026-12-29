module

public import LocalParametrices.SpecialFunctions.HardEdgePearceyInfinity
public import LocalParametrices.SpecialFunctions.HardEdgePearceyLaplace
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The hard-edge Pearcey integrals at infinity

With `ℓ = log ζ`, let `hepMode` be the formal solution on the sheet of `ℓ`, and `hepSize` the bound
of the error. Then

* `exists_hepP_sub_le`: `P` is asymptotic to the mode of `ℓ`, for `|im ℓ| ≤ 3 π / 2`;
* `exists_hepN_sub_le`: the integral which ends at `-∞` is asymptotic to the mode of `ℓ ± 2 π i`;
* `exists_hepV_sub_le`: the integrals from `-∞` to `+∞` are asymptotic to these modes too.
-/

@[expose] public section

open Filter Topology Set Complex
open scoped Real

namespace RiemannHilbert

/-! ### The system for the derivatives -/

/-- The derivatives of the first integral, without the exponential factor and the power. -/
noncomputable def hepQ (α σ : ℝ) (j : ℕ) (t : ℂ) : ℂ :=
  hepP (α - j) σ (3 * log t) * exp (3 / 2 * t ^ 2 - σ * t + (j + 1 - α) * log t)

theorem hepQ_isHepSystem (α σ : ℝ) : IsHepSystem σ α (hepQ α σ) slitPlane := by
  have h3 : ∀ {t : ℂ}, t ∈ slitPlane → exp (3 * log t) = t ^ 3 := fun ht ↦ by
    rw [show (3 : ℂ) = (3 : ℕ) by norm_num, exp_natCast_mul, exp_log (slitPlane_ne_zero ht)]
  have h4 : ∀ {t : ℂ}, t ∈ slitPlane → ∀ (E c : ℂ), exp (E + (c + 1) * log t) =
      t * exp (E + c * log t) := fun {t} ht E c ↦ by
    rw [show E + (c + 1) * log t = log t + (E + c * log t) by ring, exp_add,
      exp_log (slitPlane_ne_zero ht)]
  constructor
  · intro t ht j
    have ht0 := slitPlane_ne_zero ht
    have a1 := (hasDerivAt_hepP (α - j) σ (3 * log t)).comp t
      ((hasStrictDerivAt_log ht).hasDerivAt.const_mul (3 : ℂ))
    have a2 : HasDerivAt (fun t ↦ 3 / 2 * t ^ 2 - σ * t + (j + 1 - α) * log t)
        (3 * t - σ + (j + 1 - α) * t⁻¹) t := by
      refine ((((hasDerivAt_pow 2 t).const_mul (3 / 2 : ℂ)).sub
        ((hasDerivAt_id t).const_mul (σ : ℂ))).add
        ((hasStrictDerivAt_log ht).hasDerivAt.const_mul (j + 1 - α : ℂ))).congr_deriv ?_
      norm_num
      ring
    refine (a1.mul a2.cexp).congr_deriv ?_
    have a3 : (α - (j + 1 : ℕ) : ℝ) = α - j - 1 := by push_cast; ring
    have a4 : (((j + 1 : ℕ) : ℂ) + 1 - α) = (j + 1 - α) + 1 := by push_cast; ring
    rw [hepQ, hepQ, a3, a4, h4 ht, h3 ht]
    simp only [Function.comp]
    have a5 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    generalize hepP (α - j - 1) σ (3 * log t) = A
    generalize hepP (α - j) σ (3 * log t) = B
    generalize exp (3 / 2 * t ^ 2 - σ * t + (j + 1 - α) * log t) = D
    linear_combination (-3 * t ^ 2 * A * D) * a5
  · intro t ht
    have ht0 := slitPlane_ne_zero ht
    have b1 := hepP_recurrence (α - 2) σ (3 * log t)
    have e0 : α - 2 + 2 = α - (0 : ℕ) := by push_cast; ring
    have e1 : α - 2 + 1 = α - (1 : ℕ) := by push_cast; ring
    have e2 : α - 2 = α - (2 : ℕ) := by push_cast; ring
    have e3 : α - 2 - 1 = α - (3 : ℕ) := by push_cast; ring
    rw [e0, e1, e3, e2, h3 ht] at b1
    simp only [hepQ]
    set E := 3 / 2 * t ^ 2 - σ * t
    have c1 : exp (E + (((1 : ℕ) : ℂ) + 1 - α) * log t) =
        t * exp (E + (((0 : ℕ) : ℂ) + 1 - α) * log t) := by
      rw [← h4 ht]; congr 2; push_cast; ring
    have c2 : exp (E + (((2 : ℕ) : ℂ) + 1 - α) * log t) =
        t * exp (E + (((1 : ℕ) : ℂ) + 1 - α) * log t) := by
      rw [← h4 ht]; congr 2; push_cast; ring
    have c3 : exp (E + (((3 : ℕ) : ℂ) + 1 - α) * log t) =
        t * exp (E + (((2 : ℕ) : ℂ) + 1 - α) * log t) := by
      rw [← h4 ht]; congr 2; push_cast; ring
    rw [c3, c2, c1]
    generalize exp (E + (((0 : ℕ) : ℂ) + 1 - α) * log t) = D
    have a5 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    push_cast at b1 ⊢
    generalize t⁻¹ = s at a5 ⊢
    linear_combination D * b1 + (σ * hepP (α - 1) σ (3 * log t) * D - (2 - α) * (t * s + 1) *
      hepP (α - 2) σ (3 * log t) * D) * a5

/-- The constant `√(2 π / 3) exp (σ² / 6)`. -/
noncomputable def hepConst (σ : ℝ) : ℂ := ((√(2 * π / 3) * Real.exp (σ ^ 2 / 6) : ℝ) : ℂ)

theorem tendsto_hepQ (α σ : ℝ) (j : ℕ) :
    Tendsto (fun x : ℝ ↦ hepQ α σ j x) atTop (𝓝 (hepConst σ)) := by
  refine (tendsto_hepP (α - j) σ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [hepQ, ← ofReal_log hx.le, ofReal_mul, Real.rpow_def_of_pos hx, ← Real.exp_add]
  rw [ofReal_exp]
  congr 1
  congr 1
  push_cast; ring

/-! ### The modes -/

/-- The exponent `θ` as a function of `ℓ = log ζ`. -/
noncomputable def hepTheta (σ : ℝ) (ℓ : ℂ) : ℂ := -(3 / 2) * exp (2 * ℓ / 3) + σ * exp (ℓ / 3)

/-- The formal solution and its derivatives, without signs. -/
noncomputable def hepMode (α σ : ℝ) (S : Polynomial ℂ) (j : ℕ) (ℓ : ℂ) : ℂ :=
  exp (hepTheta σ ℓ) * exp ((α - 1 - j) * ℓ / 3) * (hepS σ α S j).eval (exp (-(ℓ / 3)))

/-- The bound of the error. The first argument `ℓ₀` determines the exponential factor. -/
noncomputable def hepSize (α σ : ℝ) (j : ℕ) (ℓ₀ : ℂ) (x : ℝ) : ℝ :=
  Real.exp (hepTheta σ ℓ₀).re * Real.exp ((α - 7 - j) * x / 3)

variable {α σ : ℝ} {S : Polynomial ℂ}

/-- **The expansion of the recessive solution.** -/
theorem exists_hepP_sub_le (hS : IsHepSeries σ α 8 S) : ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧ ∀ ℓ : ℂ,
    |ℓ.im| ≤ 3 * π / 2 → T ≤ ℓ.re → ∀ j : Fin 3, ‖hepP (α - j) σ ℓ -
      hepConst σ * hepMode α σ S j ℓ‖ ≤ C * hepSize α σ j ℓ ℓ.re := by
  obtain ⟨C, T, hC, hT, h⟩ := (hepQ_isHepSystem α σ).exists_norm_sub_le hS (tendsto_hepQ α σ)
  refine ⟨C, 3 * Real.log T, hC, mul_nonneg (by norm_num) (Real.log_nonneg hT), ?_⟩
  -- the open strip
  have key : ∀ ℓ : ℂ, |ℓ.im| < 3 * π / 2 → 3 * Real.log T ≤ ℓ.re → ∀ j : Fin 3,
      ‖hepP (α - j) σ ℓ - hepConst σ * hepMode α σ S j ℓ‖ ≤ C * hepSize α σ j ℓ ℓ.re := by
    intro ℓ hℓ hre j
    have hπ := Real.pi_pos
    have him : (ℓ / 3).im = ℓ.im / 3 := by simp
    have hre3 : (ℓ / 3).re = ℓ.re / 3 := by simp
    obtain ⟨h1, h2⟩ := abs_lt.1 hℓ
    set t := exp (ℓ / 3)
    have ht1 : 0 < t.re := by
      rw [exp_re, him]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    have hn : ‖t‖ = Real.exp (ℓ.re / 3) := by rw [norm_exp, hre3]
    have ht2 : T ≤ ‖t‖ := by
      rw [hn, ← Real.log_le_iff_le_exp (by linarith)]; linarith
    have hlog : log t = ℓ / 3 :=
      log_exp (by rw [him]; linarith) (by rw [him]; linarith)
    have h3 := h t ht1 ht2 j
    set E := exp (hepTheta σ ℓ + (α - 1 - (j : ℕ)) * ℓ / 3)
    have h4 : hepP (α - j) σ ℓ - hepConst σ * hepMode α σ S j ℓ =
        (hepQ α σ j t - hepConst σ * (hepS σ α S j).eval t⁻¹) * E := by
      have e1 : t ^ 2 = exp (2 * ℓ / 3) := by
        rw [← exp_natCast_mul]; congr 1; push_cast; ring
      have e2 : exp (3 / 2 * t ^ 2 - σ * t + ((j : ℕ) + 1 - α) * log t) * E = 1 := by
        rw [← exp_add, e1, hlog, hepTheta]
        convert exp_zero using 2
        ring
      have e3 : hepMode α σ S j ℓ = E * (hepS σ α S j).eval t⁻¹ := by
        rw [hepMode, ← exp_add, exp_neg]
      have e4 : 3 * log t = ℓ := by rw [hlog]; ring
      rw [hepQ, e3, e4]
      linear_combination -hepP (α - (j : ℕ)) σ ℓ * e2
    have h5 : ‖E‖ = Real.exp (hepTheta σ ℓ).re * Real.exp ((α - 1 - j) * ℓ.re / 3) := by
      rw [norm_exp, add_re, Real.exp_add]
      congr 2
      rw [show ((α : ℂ) - 1 - (j : ℕ)) * ℓ / 3 = (((α - 1 - (j : ℕ)) / 3 : ℝ) : ℂ) * ℓ by
        push_cast; ring, re_ofReal_mul]
      ring
    rw [h4, norm_mul, h5]
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    have h6 : ‖t‖ ^ 6 = Real.exp (2 * ℓ.re) := by
      rw [hn, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h6, hepSize, div_eq_mul_inv, ← Real.exp_neg]
    have h7 : Real.exp ((α - 7 - j) * ℓ.re / 3) =
        Real.exp (-(2 * ℓ.re)) * Real.exp ((α - 1 - j) * ℓ.re / 3) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h7]; ring
  -- the closed strip
  intro ℓ hℓ hre j
  set f : ℝ → ℂ := fun s ↦ ⟨ℓ.re, s * ℓ.im⟩
  have hf : Continuous f := by
    have : f = fun s : ℝ ↦ (ℓ.re : ℂ) + ((s * ℓ.im : ℝ) : ℂ) * I := by
      funext s; apply Complex.ext <;> simp [f]
    rw [this]; fun_prop
  have hf1 : f 1 = ℓ := by simp [f]
  have hc1 : Continuous fun s ↦ ‖hepP (α - j) σ (f s) - hepConst σ * hepMode α σ S j (f s)‖ := by
    have a1 := (differentiable_hepP (α - j) σ).continuous.comp hf
    have a2 : Continuous fun s ↦ (hepS σ α S j).eval (exp (-(f s / 3))) :=
      (hepS σ α S j).differentiable.continuous.comp (by fun_prop)
    have a3 : Continuous fun s ↦ exp (hepTheta σ (f s)) * exp ((α - 1 - (j : ℕ)) * f s / 3) := by
      unfold hepTheta; fun_prop
    exact (a1.sub ((a3.mul a2).const_mul (hepConst σ))).norm
  have hc2 : Continuous fun s ↦ C * hepSize α σ j (f s) (f s).re := by
    unfold hepSize hepTheta
    fun_prop
  have h1 := le_of_tendsto_of_tendsto (b := 𝓝[<] (1 : ℝ))
    ((hc1.tendsto 1).mono_left nhdsWithin_le_nhds)
    ((hc2.tendsto 1).mono_left nhdsWithin_le_nhds) (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
      refine key (f s) ?_ hre j
      change |s * ℓ.im| < _
      have hπ := Real.pi_pos
      rw [abs_mul, abs_of_pos hs.1]
      rcases (abs_nonneg ℓ.im).lt_or_eq with h | h
      · exact (mul_lt_of_lt_one_left h hs.2).trans_le hℓ
      · rw [← h, mul_zero]; positivity)
  simp only [hf1] at h1
  exact h1

/-! ### Bounds -/

theorem exists_hepMode_le (α σ : ℝ) (S : Polynomial ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℂ, 0 ≤ ℓ.re →
    ∀ j : Fin 3, ‖hepMode α σ S j ℓ‖ ≤
      C * (Real.exp (hepTheta σ ℓ).re * Real.exp ((α - 1 - j) * ℓ.re / 3)) := by
  have h1 : ∀ j : Fin 3, ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : ℂ) 1, ‖(hepS σ α S j).eval x‖ ≤ C :=
    fun j ↦ (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hepS σ α S j).differentiable.continuous.continuousOn
  choose C hC using h1
  have hC0 : ∀ j, 0 ≤ C j := fun j ↦
    (norm_nonneg _).trans (hC j 0 (Metric.mem_closedBall_self zero_le_one))
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ ↦ hC0 j, fun ℓ hℓ j ↦ ?_⟩
  have h2 : ‖exp ((α - 1 - (j : ℕ)) * ℓ / 3)‖ = Real.exp ((α - 1 - j) * ℓ.re / 3) := by
    rw [norm_exp, show ((α : ℂ) - 1 - (j : ℕ)) * ℓ / 3 = (((α - 1 - (j : ℕ)) / 3 : ℝ) : ℂ) * ℓ by
      push_cast; ring, re_ofReal_mul]
    congr 1; ring
  have h3 : exp (-(ℓ / 3)) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_exp, Real.exp_le_one_iff]
    have : (ℓ / 3).re = ℓ.re / 3 := by simp
    rw [neg_re, this]; linarith
  have h4 := (hC j _ h3).trans (Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ j))
  rw [hepMode, norm_mul, norm_mul, h2, norm_exp, mul_comm (∑ j, C j)]
  gcongr

theorem hepSize_le {j : ℕ} {ℓ₀ : ℂ} {x : ℝ} (hx : 0 ≤ x) : hepSize α σ j ℓ₀ x ≤
    Real.exp (hepTheta σ ℓ₀).re * Real.exp ((α - 1 - j) * x / 3) := by
  rw [hepSize]; gcongr; norm_num

/-- The recessive solution is bounded by its mode. -/
theorem exists_hepP_le (hS : IsHepSeries σ α 8 S) : ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧ ∀ ℓ : ℂ,
    |ℓ.im| ≤ 3 * π / 2 → T ≤ ℓ.re → ∀ j : Fin 3, ‖hepP (α - j) σ ℓ‖ ≤
      C * (Real.exp (hepTheta σ ℓ).re * Real.exp ((α - 1 - j) * ℓ.re / 3)) := by
  obtain ⟨C, T, hC, hT, h⟩ := exists_hepP_sub_le hS
  obtain ⟨C', hC', h'⟩ := exists_hepMode_le α σ S
  refine ⟨C + ‖hepConst σ‖ * C', T, by positivity, hT, fun ℓ hℓ hre j ↦ ?_⟩
  have h0 := hT.trans hre
  have h1 := norm_add_le (hepP (α - j) σ ℓ - hepConst σ * hepMode α σ S j ℓ)
    (hepConst σ * hepMode α σ S j ℓ)
  rw [sub_add_cancel, norm_mul] at h1
  have h2 := (h ℓ hℓ hre j).trans (mul_le_mul_of_nonneg_left (hepSize_le (j := j) h0) hC)
  have h3 := mul_le_mul_of_nonneg_left (h' ℓ h0 j) (norm_nonneg (hepConst σ))
  linarith

/-! ### The integral which ends at `-∞` -/

/-- The function `-p₋`: minus the integral from `0` to infinity along the line `im v = im a`. -/
noncomputable def hepN (β σ : ℝ) (a ℓ : ℂ) : ℂ := -(exp (a * β) * hepP β (-σ) (ℓ - a))

theorem hepTheta_shift (σ : ℝ) {a : ℂ} (ha : exp a = -1) (ℓ : ℂ) :
    hepTheta (-σ) (ℓ - a) = hepTheta σ (ℓ + 2 * a) := by
  have h1 : exp (2 * (ℓ + 2 * a) / 3) = exp (2 * (ℓ - a) / 3) := by
    rw [show 2 * (ℓ + 2 * a) / 3 = 2 * (ℓ - a) / 3 + a + a by ring, exp_add, exp_add, ha]; ring
  have h2 : exp ((ℓ + 2 * a) / 3) = -exp ((ℓ - a) / 3) := by
    rw [show (ℓ + 2 * a) / 3 = (ℓ - a) / 3 + a by ring, exp_add, ha]; ring
  rw [hepTheta, hepTheta, h1, h2]; push_cast; ring

theorem hepMode_shift (α σ : ℝ) (S : Polynomial ℂ) (j : ℕ) {a : ℂ} (ha : exp a = -1) (ℓ : ℂ) :
    -(exp (a * ((α - j : ℝ) : ℂ)) * hepMode α (-σ) (S.comp (-Polynomial.X)) j (ℓ - a)) =
      hepMode α σ S j (ℓ + 2 * a) := by
  have h0 : exp (-a) = -1 := by rw [exp_neg, ha]; norm_num
  have h1 : exp (-((ℓ + 2 * a) / 3)) = -exp (-((ℓ - a) / 3)) := by
    rw [show -((ℓ + 2 * a) / 3) = -((ℓ - a) / 3) + -a by ring, exp_add, h0]; ring
  have h2 : exp ((α - 1 - j) * (ℓ + 2 * a) / 3) =
      -(exp (a * ((α - j : ℝ) : ℂ)) * exp ((α - 1 - j) * (ℓ - a) / 3)) := by
    rw [← exp_add, neg_eq_neg_one_mul, ← h0, ← exp_add]; congr 1; push_cast; ring
  rw [hepMode, hepMode, hepTheta_shift σ ha, h2, h1, ofReal_neg, hepS_comp_neg,
    Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
  ring

theorem hepConst_neg (σ : ℝ) : hepConst (-σ) = hepConst σ := by rw [hepConst, hepConst, neg_sq]

theorem hepSize_shift (α σ : ℝ) (j : ℕ) {a : ℂ} (ha : exp a = -1) (ℓ : ℂ) (x : ℝ) :
    hepSize α (-σ) j (ℓ - a) x = hepSize α σ j (ℓ + 2 * a) x := by
  rw [hepSize, hepSize, hepTheta_shift σ ha]

theorem norm_exp_mul_ofReal {a : ℂ} (ha : a.re = 0) (β : ℝ) : ‖exp (a * β)‖ = 1 := by
  rw [norm_exp, re_mul_ofReal, ha, zero_mul, Real.exp_zero]

theorem exists_hepN_sub_le (hS : IsHepSeries σ α 8 S) : ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧ ∀ a : ℂ,
    a.re = 0 → exp a = -1 → ∀ ℓ : ℂ, |(ℓ - a).im| ≤ 3 * π / 2 → T ≤ ℓ.re → ∀ j : Fin 3,
      ‖hepN (α - j) σ a ℓ - hepConst σ * hepMode α σ S j (ℓ + 2 * a)‖ ≤
        C * hepSize α σ j (ℓ + 2 * a) ℓ.re := by
  have hS' := hS.comp_neg
  rw [← ofReal_neg] at hS'
  obtain ⟨C, T, hC, hT, h⟩ := exists_hepP_sub_le hS'
  refine ⟨C, T, hC, hT, fun a ha0 ha ℓ hℓ hre j ↦ ?_⟩
  have hre' : (ℓ - a).re = ℓ.re := by rw [sub_re, ha0, sub_zero]
  have h1 := h (ℓ - a) hℓ (by rwa [hre']) j
  rw [hre', hepSize_shift α σ j ha, hepConst_neg] at h1
  have h2 : hepN (α - j) σ a ℓ - hepConst σ * hepMode α σ S j (ℓ + 2 * a) =
      -exp (a * ((α - (j : ℕ) : ℝ) : ℂ)) * (hepP (α - j) (-σ) (ℓ - a) -
        hepConst σ * hepMode α (-σ) (S.comp (-Polynomial.X)) j (ℓ - a)) := by
    rw [hepN, ← hepMode_shift α σ S j ha]; ring
  rw [h2, norm_mul, norm_neg, norm_exp_mul_ofReal ha0, one_mul]
  exact h1

theorem exists_hepN_le (hS : IsHepSeries σ α 8 S) : ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧ ∀ a : ℂ,
    a.re = 0 → exp a = -1 → ∀ ℓ : ℂ, |(ℓ - a).im| ≤ 3 * π / 2 → T ≤ ℓ.re → ∀ j : Fin 3,
      ‖hepN (α - j) σ a ℓ‖ ≤
        C * (Real.exp (hepTheta σ (ℓ + 2 * a)).re * Real.exp ((α - 1 - j) * ℓ.re / 3)) := by
  have hS' := hS.comp_neg
  rw [← ofReal_neg] at hS'
  obtain ⟨C, T, hC, hT, h⟩ := exists_hepP_le hS'
  refine ⟨C, T, hC, hT, fun a ha0 ha ℓ hℓ hre j ↦ ?_⟩
  have hre' : (ℓ - a).re = ℓ.re := by rw [sub_re, ha0, sub_zero]
  have h1 := h (ℓ - a) hℓ (by rwa [hre']) j
  rw [hre', hepTheta_shift σ ha] at h1
  rw [hepN, norm_neg, norm_mul, norm_exp_mul_ofReal ha0, one_mul]
  exact h1

/-! ### The entire integrals -/

theorem two_ninths_le_sin {x : ℝ} (h1 : π / 9 ≤ x) (h2 : x ≤ 8 * π / 9) : 2 / 9 ≤ Real.sin x := by
  have hπ := Real.pi_pos
  have key : ∀ y, π / 9 ≤ y → y ≤ π / 2 → 2 / 9 ≤ Real.sin y := fun y h h' ↦ by
    refine le_trans ?_ (Real.mul_le_sin (by linarith) h')
    calc (2 / 9 : ℝ) = 2 / π * (π / 9) := by field_simp
      _ ≤ _ := by gcongr
  rcases le_total x (π / 2) with h | h
  · exact key x h1 h
  · rw [← Real.sin_pi_sub]; exact key _ (by linarith) (by linarith)

theorem re_hepTheta (σ : ℝ) (ℓ : ℂ) : (hepTheta σ ℓ).re =
    -(3 / 2) * (Real.exp (ℓ.re / 3) ^ 2 * Real.cos (2 * ℓ.im / 3)) +
      σ * (Real.exp (ℓ.re / 3) * Real.cos (ℓ.im / 3)) := by
  have h1 : (2 * ℓ / 3).re = ((2 : ℕ) : ℝ) * (ℓ.re / 3) ∧ (2 * ℓ / 3).im = 2 * ℓ.im / 3 := by
    rw [show 2 * ℓ / 3 = ((2 / 3 : ℝ) : ℂ) * ℓ by push_cast; ring, re_ofReal_mul, im_ofReal_mul]
    constructor <;> push_cast <;> ring
  have h2 : (ℓ / 3).re = ℓ.re / 3 ∧ (ℓ / 3).im = ℓ.im / 3 := by constructor <;> simp
  rw [hepTheta, add_re, show (-(3 / 2) : ℂ) = ((-(3 / 2) : ℝ) : ℂ) by push_cast; ring,
    re_ofReal_mul, re_ofReal_mul, exp_re, exp_re, h1.1, h1.2, h2.1, h2.2, Real.exp_natCast_mul]

/-- Comparison of two exponential factors. -/
theorem exists_exp_hepTheta_le (σ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ₁ ℓ₂ : ℂ, ℓ₁.re = ℓ₂.re → 0 ≤ ℓ₁.re →
    1 / 3 ≤ Real.cos (2 * ℓ₁.im / 3) - Real.cos (2 * ℓ₂.im / 3) →
      Real.exp (hepTheta σ ℓ₁).re ≤ C * Real.exp (hepTheta σ ℓ₂).re * Real.exp (-(2 * ℓ₁.re)) := by
  refine ⟨Real.exp (2 * (|σ| + 3) ^ 2), (Real.exp_pos _).le, fun ℓ₁ ℓ₂ h h0 hc ↦ ?_⟩
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, re_hepTheta, re_hepTheta, ← h]
  set u := Real.exp (ℓ₁.re / 3)
  have hu : ℓ₁.re / 3 ≤ u := by linarith [Real.add_one_le_exp (ℓ₁.re / 3)]
  have hu0 : 0 < u := Real.exp_pos _
  have h1 : σ * (u * Real.cos (ℓ₁.im / 3)) - σ * (u * Real.cos (ℓ₂.im / 3)) ≤ 2 * |σ| * u := by
    have h2 : |Real.cos (ℓ₁.im / 3) - Real.cos (ℓ₂.im / 3)| ≤ 2 := by
      have := abs_sub (Real.cos (ℓ₁.im / 3)) (Real.cos (ℓ₂.im / 3))
      linarith [Real.abs_cos_le_one (ℓ₁.im / 3), Real.abs_cos_le_one (ℓ₂.im / 3)]
    have h3 := le_abs_self (σ * (Real.cos (ℓ₁.im / 3) - Real.cos (ℓ₂.im / 3)))
    rw [abs_mul] at h3
    have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg σ))
    have h5 := mul_le_mul_of_nonneg_right h4 hu0.le
    linarith
  have h6 := mul_le_mul_of_nonneg_left hc (sq_nonneg u)
  nlinarith [sq_nonneg (u - 2 * (|σ| + 3))]

theorem im_add_mul (ℓ : ℂ) (s c : ℝ) : (ℓ + c * (s * π * I)).im = ℓ.im + c * (s * π) := by
  rw [show ℓ + c * (s * π * I) = ℓ + ((c * (s * π) : ℝ) : ℂ) * I by push_cast; ring]; simp

theorem cos_mul_sign {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) : Real.cos (s * x) = Real.cos x := by
  rcases hs with rfl | rfl <;> simp

/-- **The expansion of the entire solutions.** For `s = 1` this is the integral through the upper
half plane, and for `s = -1` through the lower half plane. -/
theorem exists_hepV_sub_le (hS : IsHepSeries σ α 8 S) : ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧ ∀ s : ℝ,
    s = 1 ∨ s = -1 → ∀ ℓ : ℂ, -π ≤ s * ℓ.im → s * ℓ.im ≤ π / 3 → T ≤ ℓ.re → ∀ j : Fin 3,
      ‖hepV (α - j) σ (s * π * I) (exp ℓ) - hepConst σ * hepMode α σ S j (ℓ + 2 * (s * π * I))‖ ≤
        C * hepSize α σ j (ℓ + 2 * (s * π * I)) ℓ.re := by
  obtain ⟨C₁, T₁, hC₁, hT₁, h₁⟩ := exists_hepP_sub_le hS
  obtain ⟨C₂, T₂, hC₂, hT₂, h₂⟩ := exists_hepP_le hS
  obtain ⟨C₃, T₃, hC₃, hT₃, h₃⟩ := exists_hepN_sub_le hS
  obtain ⟨C₄, T₄, hC₄, hT₄, h₄⟩ := exists_hepN_le hS
  obtain ⟨D, hD, h₅⟩ := exists_exp_hepTheta_le σ
  refine ⟨C₁ + C₂ * D + C₃ + C₄ * D, T₁ + T₂ + T₃ + T₄, by positivity, by positivity, ?_⟩
  intro s hs ℓ hl hu hre j
  have hπ := Real.pi_pos
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  set a : ℂ := s * π * I with ha
  have ha0 : a.re = 0 := by
    rw [ha, show (s * π * I : ℂ) = ((s * π : ℝ) : ℂ) * I by push_cast; ring]; simp
  have ha1 : exp a = -1 := by
    rcases hs with rfl | rfl
    · rw [ha, ofReal_one, one_mul, exp_pi_mul_I]
    · rw [ha, show ((-1 : ℝ) : ℂ) * π * I = -(π * I) by push_cast; ring, exp_neg, exp_pi_mul_I]
      norm_num
  have h0 : 0 ≤ ℓ.re := by linarith
  have habs : ∀ x : ℝ, |x| = |s * x| := fun x ↦ by
    rcases hs with rfl | rfl <;> simp
  have him : ∀ c : ℝ, (ℓ + c * a).im = ℓ.im + c * (s * π) := im_add_mul ℓ s
  have hre2 : ∀ c : ℝ, (ℓ + c * a).re = ℓ.re := fun c ↦ by
    rw [add_re, re_ofReal_mul, ha0, mul_zero, add_zero]
  have hcast : ∀ ℓ : ℂ, ℓ + 2 * a = ℓ + ((2 : ℝ) : ℂ) * a := fun ℓ ↦ by push_cast; rfl
  have hsize : ∀ ℓ₀ : ℂ, Real.exp (hepTheta σ ℓ₀).re * Real.exp (-(2 * ℓ.re)) *
      Real.exp ((α - 1 - j) * ℓ.re / 3) = hepSize α σ j ℓ₀ ℓ.re := fun ℓ₀ ↦ by
    rw [hepSize, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsq : (17 / 10 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs0 : 0 ≤ hepSize α σ j (ℓ + 2 * a) ℓ.re := by unfold hepSize; positivity
  have hcos : ∀ x : ℝ, Real.cos (2 * x / 3) = Real.cos (2 * (s * x) / 3) := fun x ↦ by
    rw [show 2 * (s * x) / 3 = s * (2 * x / 3) by ring, cos_mul_sign hs]
  rcases le_total (-(π / 2)) (s * ℓ.im) with hy | hy
  · -- the first formula
    have e : hepV (α - j) σ a (exp ℓ) = hepP (α - j) σ ℓ + hepN (α - j) σ a ℓ := by
      rw [← hepP_sub_shift _ σ ha1, hepN]; ring
    have b1 := h₂ ℓ (by rw [habs, abs_le]; constructor <;> linarith) (by linarith) j
    have b2 := h₃ a ha0 ha1 ℓ (by
      have := him (-1)
      rw [show ℓ - a = ℓ + ((-1 : ℝ) : ℂ) * a by push_cast; ring, this, habs,
        show s * (ℓ.im + -1 * (s * π)) = s * ℓ.im - s * s * π by ring, hs2, abs_le]
      constructor <;> linarith) (by linarith) j
    have b3 := h₅ ℓ (ℓ + 2 * a) (by rw [hcast, hre2]) h0 (by
      rw [hcast, him, hcos ℓ.im, hcos (ℓ.im + _),
        show 2 * (s * (ℓ.im + 2 * (s * π))) / 3 = 2 * (s * ℓ.im) / 3 + 4 * (s * s) * π / 3 by ring,
        hs2, Real.cos_sub_cos,
        show (2 * (s * ℓ.im) / 3 - (2 * (s * ℓ.im) / 3 + 4 * 1 * π / 3)) / 2 = -(π - π / 3) by ring,
        Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
      have := two_ninths_le_sin
        (x := (2 * (s * ℓ.im) / 3 + (2 * (s * ℓ.im) / 3 + 4 * 1 * π / 3)) / 2)
        (by linarith) (by linarith)
      nlinarith)
    have b4 : ‖hepP (α - j) σ ℓ‖ ≤ C₂ * D * hepSize α σ j (ℓ + 2 * a) ℓ.re := by
      refine b1.trans ?_
      rw [← hsize]
      calc _ ≤ C₂ * (D * Real.exp (hepTheta σ (ℓ + 2 * a)).re * Real.exp (-(2 * ℓ.re)) *
            Real.exp ((α - 1 - j) * ℓ.re / 3)) := by gcongr
        _ = _ := by ring
    rw [e, add_sub_assoc]
    refine (norm_add_le _ _).trans ((add_le_add b4 b2).trans ?_)
    have : 0 ≤ (C₁ + C₄ * D) * hepSize α σ j (ℓ + 2 * a) ℓ.re := by positivity
    linarith
  · -- the second formula
    set ℓ' := ℓ + 2 * a
    have hre' : ℓ'.re = ℓ.re := by simp only [ℓ']; rw [hcast, hre2]
    have him' : ℓ'.im = ℓ.im + 2 * (s * π) := by simp only [ℓ']; rw [hcast, him]
    have e0 : exp ℓ' = exp ℓ := by
      simp only [ℓ']; rw [two_mul, exp_add, exp_add, ha1]; ring
    have e : hepV (α - j) σ a (exp ℓ) = hepP (α - j) σ ℓ' + hepN (α - j) σ a ℓ' := by
      rw [← e0, ← hepP_sub_shift _ σ ha1, hepN]; ring
    have b1 := h₁ ℓ' (by
      rw [him', habs, show s * (ℓ.im + 2 * (s * π)) = s * ℓ.im + 2 * (s * s) * π by ring, hs2,
        abs_le]
      constructor <;> linarith) (by rw [hre']; linarith) j
    have b2 := h₄ a ha0 ha1 ℓ' (by
      rw [sub_im, him', habs, show s * (ℓ.im + 2 * (s * π) - a.im) =
        s * ℓ.im + 2 * (s * s) * π - s * a.im by ring, hs2, show a.im = s * π by
          rw [ha, show (s * π * I : ℂ) = ((s * π : ℝ) : ℂ) * I by push_cast; ring]; simp,
        show s * (s * π) = s * s * π by ring, hs2, abs_le]
      constructor <;> linarith) (by rw [hre']; linarith) j
    rw [hre'] at b1 b2
    have b3 := h₅ (ℓ' + 2 * a) ℓ' (by rw [hcast, add_re, re_ofReal_mul, ha0]; ring) (by
      rw [hcast, add_re, re_ofReal_mul, ha0, hre']; linarith) (by
      have q1 : (ℓ' + 2 * a).im = ℓ.im + 4 * (s * π) := by
        have : ℓ' + 2 * a = ℓ + ((4 : ℝ) : ℂ) * a := by simp only [ℓ']; push_cast; ring
        rw [this, him]
      rw [q1, him', hcos (ℓ.im + _), hcos (ℓ.im + 2 * _),
        show 2 * (s * (ℓ.im + 2 * (s * π))) / 3 = 2 * (s * ℓ.im) / 3 + 4 * (s * s) * π / 3 by ring,
        show 2 * (s * (ℓ.im + 4 * (s * π))) / 3 = 2 * (s * ℓ.im) / 3 + 8 * (s * s) * π / 3 by ring,
        hs2, Real.cos_sub_cos,
        show (2 * (s * ℓ.im) / 3 + 8 * 1 * π / 3 + (2 * (s * ℓ.im) / 3 + 4 * 1 * π / 3)) / 2 =
          2 * (s * ℓ.im) / 3 + 2 * π by ring,
        show (2 * (s * ℓ.im) / 3 + 8 * 1 * π / 3 - (2 * (s * ℓ.im) / 3 + 4 * 1 * π / 3)) / 2 =
          π - π / 3 by ring, Real.sin_add_two_pi, Real.sin_pi_sub, Real.sin_pi_div_three]
      have := two_ninths_le_sin (x := -(2 * (s * ℓ.im) / 3)) (by linarith) (by linarith)
      rw [Real.sin_neg] at this
      nlinarith)
    have hre'' : (ℓ' + 2 * a).re = ℓ.re := by rw [hcast, add_re, re_ofReal_mul, ha0, hre']; ring
    rw [hre''] at b3
    have b4 : ‖hepN (α - j) σ a ℓ'‖ ≤ C₄ * D * hepSize α σ j ℓ' ℓ.re := by
      refine b2.trans ?_
      rw [← hsize]
      calc _ ≤ C₄ * (D * Real.exp (hepTheta σ ℓ').re * Real.exp (-(2 * ℓ.re)) *
            Real.exp ((α - 1 - j) * ℓ.re / 3)) := by gcongr
        _ = _ := by ring
    rw [e, add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add b1 b4).trans ?_)
    have : 0 ≤ (C₃ + C₂ * D) * hepSize α σ j ℓ' ℓ.re := by positivity
    linarith

end RiemannHilbert
