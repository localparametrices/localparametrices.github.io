module

public import LocalParametrices.SpecialFunctions.Airy
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Contour integral and asymptotics of the Airy function

We prove, for `0 < re s`,
`Ai (s ^ 2) = π⁻¹ * exp (-(2 / 3) * s ^ 3) * ∫ v in (0, ∞), exp (-s v²) cos (v³ / 3)`
and deduce the leading asymptotics of `Ai` and `Ai'` with a uniform error term.

The contour is moved by an affine homotopy of two rays (`integral_twoRays_eq`): the derivative of
the integral with respect to the homotopy parameter is the integral of a total derivative.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory

namespace Complex

/-! ### Moving a pair of rays -/

theorem integrableOn_one_add_mul_exp_neg :
    IntegrableOn (fun v : ℝ ↦ (1 + v) * Real.exp (-v)) (Ioi 0) := by
  have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := 1)
    (by norm_num) one_pos one_pos
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 1)
    (by norm_num) one_pos one_pos
  refine (h0.add h1).congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Real.rpow_zero, Real.rpow_one]; ring_nf

theorem tendsto_one_add_mul_exp_neg :
    Tendsto (fun v : ℝ ↦ (1 + v) * Real.exp (-v)) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine (by simpa using h0.add h1 : Tendsto _ _ (𝓝 (0 : ℝ))).congr fun v ↦ ?_
  ring

/-- A pair of rays `p + v d`, `p + v e`, `0 < v`, moving affinely in `σ ∈ [0, 1]` inside a region
where `F` and `F'` decay exponentially, carries a constant integral `∫ F(t) dt`. -/
theorem integral_twoRays_eq {F F' : ℂ → ℂ} (hF : ∀ t, HasDerivAt F (F' t) t)
    (hF' : Continuous F') {p d e : ℝ → ℂ} {p' d' e' : ℂ}
    (hp : ∀ σ, HasDerivAt p p' σ) (hd : ∀ σ, HasDerivAt d d' σ) (he : ∀ σ, HasDerivAt e e' σ)
    {K : ℝ}
    (hKd : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, 0 ≤ v → ‖F (p σ + v * d σ)‖ ≤ K * Real.exp (-v) ∧
      ‖F' (p σ + v * d σ)‖ ≤ K * Real.exp (-v))
    (hKe : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, 0 ≤ v → ‖F (p σ + v * e σ)‖ ≤ K * Real.exp (-v) ∧
      ‖F' (p σ + v * e σ)‖ ≤ K * Real.exp (-v)) :
    ∫ v in Ioi (0 : ℝ), (d 0 * F (p 0 + v * d 0) - e 0 * F (p 0 + v * e 0)) =
      ∫ v in Ioi (0 : ℝ), (d 1 * F (p 1 + v * d 1) - e 1 * F (p 1 + v * e 1)) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t ↦ (hF t).continuousAt
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t ↦ (hp t).continuousAt
  have hdc : Continuous d := continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
  have hec : Continuous e := continuous_iff_continuousAt.2 fun t ↦ (he t).continuousAt
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hKd 0 (by simp) 0 le_rfl).1
    simpa using this
  obtain ⟨M, hM⟩ : ∃ M, ∀ σ ∈ Icc (0 : ℝ) 1, ‖d σ‖ ≤ M ∧ ‖e σ‖ ≤ M := by
    obtain ⟨M1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hdc.continuousOn (s := Icc 0 1))
    obtain ⟨M2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hec.continuousOn (s := Icc 0 1))
    exact ⟨max M1 M2, fun σ hσ ↦ ⟨(h1 σ hσ).trans (le_max_left _ _),
      (h2 σ hσ).trans (le_max_right _ _)⟩⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp)).1
  set Φ : ℝ → ℝ → ℂ := fun σ v ↦ d σ * F (p σ + v * d σ) - e σ * F (p σ + v * e σ) with hΦ
  set P : ℝ → ℝ → ℂ := fun σ v ↦ F (p σ + v * d σ) * (p' + v * d') -
    F (p σ + v * e σ) * (p' + v * e') with hP
  set Φ' : ℝ → ℝ → ℂ := fun σ v ↦
    (d' * F (p σ + v * d σ) + d σ * (F' (p σ + v * d σ) * (p' + v * d'))) -
    (e' * F (p σ + v * e σ) + e σ * (F' (p σ + v * e σ) * (p' + v * e'))) with hΦ'
  set C : ℝ := (2 * M + ‖d'‖ + ‖e'‖ + 2 * ‖p'‖ + M * (2 * ‖p'‖ + ‖d'‖ + ‖e'‖)) * K with hC
  -- the three elementary bounds
  have hlin : ∀ a : ℂ, ∀ v : ℝ, 0 ≤ v → ‖p' + v * a‖ ≤ (‖p'‖ + ‖a‖) * (1 + v) := by
    intro a v hv
    calc ‖p' + v * a‖ ≤ ‖p'‖ + ‖(v : ℂ) * a‖ := norm_add_le _ _
      _ = ‖p'‖ + v * ‖a‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg hv]
      _ ≤ _ := by nlinarith [norm_nonneg p', norm_nonneg a, mul_nonneg (norm_nonneg p') hv]
  have hbound : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, 0 ≤ v → ‖Φ σ v‖ ≤ C * ((1 + v) * Real.exp (-v)) ∧
      ‖Φ' σ v‖ ≤ C * ((1 + v) * Real.exp (-v)) ∧ ‖P σ v‖ ≤ C * ((1 + v) * Real.exp (-v)) := by
    intro σ hσ v hv
    obtain ⟨a1, a2⟩ := hKd σ hσ v hv
    obtain ⟨b1, b2⟩ := hKe σ hσ v hv
    obtain ⟨m1, m2⟩ := hM σ hσ
    have l1 := hlin d' v hv
    have l2 := hlin e' v hv
    set E := K * Real.exp (-v) with hE
    have hE0 : 0 ≤ E := by positivity
    have hEv : E ≤ (1 + v) * E := by nlinarith
    have hCE : C * ((1 + v) * Real.exp (-v)) = (2 * M + ‖d'‖ + ‖e'‖ + 2 * ‖p'‖ +
        M * (2 * ‖p'‖ + ‖d'‖ + ‖e'‖)) * ((1 + v) * E) := by rw [hC, hE]; ring
    have np := norm_nonneg p'
    have nd := norm_nonneg d'
    have ne := norm_nonneg e'
    set W := (1 + v) * E with hW
    have hW0 : 0 ≤ W := by positivity
    rw [hCE]
    refine ⟨?_, ?_, ?_⟩
    · calc ‖Φ σ v‖ ≤ ‖d σ‖ * ‖F (p σ + v * d σ)‖ + ‖e σ‖ * ‖F (p σ + v * e σ)‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
        _ ≤ M * E + M * E := by gcongr
        _ ≤ 2 * M * W := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by nlinarith [mul_nonneg hM0 np, mul_nonneg hM0 nd, mul_nonneg hM0 ne]) hW0
    · calc ‖Φ' σ v‖ ≤ (‖d'‖ * ‖F (p σ + v * d σ)‖ + ‖d σ‖ * (‖F' (p σ + v * d σ)‖ *
              ‖p' + v * d'‖)) + (‖e'‖ * ‖F (p σ + v * e σ)‖ + ‖e σ‖ * (‖F' (p σ + v * e σ)‖ *
              ‖p' + v * e'‖)) := by
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
            · refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul, norm_mul]
        _ ≤ (‖d'‖ * E + M * (E * ((‖p'‖ + ‖d'‖) * (1 + v)))) +
              (‖e'‖ * E + M * (E * ((‖p'‖ + ‖e'‖) * (1 + v)))) := by gcongr
        _ = (‖d'‖ + ‖e'‖) * E + M * (2 * ‖p'‖ + ‖d'‖ + ‖e'‖) * W := by rw [hW]; ring
        _ ≤ (‖d'‖ + ‖e'‖) * W + M * (2 * ‖p'‖ + ‖d'‖ + ‖e'‖) * W := by gcongr
        _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hW0
    · calc ‖P σ v‖ ≤ ‖F (p σ + v * d σ)‖ * ‖p' + v * d'‖ +
              ‖F (p σ + v * e σ)‖ * ‖p' + v * e'‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
        _ ≤ E * ((‖p'‖ + ‖d'‖) * (1 + v)) + E * ((‖p'‖ + ‖e'‖) * (1 + v)) := by gcongr
        _ = (‖d'‖ + ‖e'‖ + 2 * ‖p'‖) * W := by rw [hW]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
            nlinarith [mul_nonneg hM0 np, mul_nonneg hM0 nd, mul_nonneg hM0 ne]) hW0
  have hgi : IntegrableOn (fun v : ℝ ↦ C * ((1 + v) * Real.exp (-v))) (Ioi 0) :=
    integrableOn_one_add_mul_exp_neg.const_mul C
  have hΦc : ∀ σ, Continuous (Φ σ) := fun σ ↦ by simp only [hΦ]; fun_prop
  have hΦ'c : ∀ σ, Continuous (Φ' σ) := fun σ ↦ by simp only [hΦ']; fun_prop
  have hΦd : ∀ σ v, HasDerivAt (fun σ ↦ Φ σ v) (Φ' σ v) σ := by
    intro σ v
    have k : ∀ {a : ℝ → ℂ} {a' : ℂ}, (∀ σ, HasDerivAt a a' σ) →
        HasDerivAt (fun σ ↦ a σ * F (p σ + v * a σ))
          (a' * F (p σ + v * a σ) + a σ * (F' (p σ + v * a σ) * (p' + v * a'))) σ := fun ha ↦
      (ha σ).mul ((hF _).comp_of_eq σ ((hp σ).add ((ha σ).const_mul (v : ℂ))) rfl)
    exact (k hd).sub (k he)
  have hPd : ∀ σ v, HasDerivAt (P σ) (Φ' σ v) v := by
    intro σ v
    have hv : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 v := ofRealCLM.hasDerivAt
    have k : ∀ a a' : ℂ, HasDerivAt (fun v : ℝ ↦ F (p σ + v * a) * (p' + v * a'))
        (a' * F (p σ + v * a) + a * (F' (p σ + v * a) * (p' + v * a'))) v := by
      intro a a'
      have h1 : HasDerivAt (fun v : ℝ ↦ F (p σ + v * a)) (F' (p σ + v * a) * (1 * a)) v :=
        (hF _).comp_of_eq v ((hv.mul_const a).const_add (p σ)) rfl
      refine (h1.mul ((hv.mul_const a').const_add p')).congr_deriv (by ring)
    exact (k _ _).sub (k _ _)
  have hI : ∀ σ ∈ Icc (0 : ℝ) 1, IntegrableOn (Φ' σ) (Ioi 0) := fun σ hσ ↦
    hgi.mono' (hΦ'c σ).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun v hv ↦
        (hbound σ hσ v (le_of_lt hv)).2.1))
  have hzero : ∀ σ ∈ Icc (0 : ℝ) 1, ∫ v in Ioi (0 : ℝ), Φ' σ v = 0 := by
    intro σ hσ
    have ht : Tendsto (P σ) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using tendsto_one_add_mul_exp_neg.const_mul C)
      filter_upwards [eventually_ge_atTop 0] with v hv using (hbound σ hσ v hv).2.2
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ ↦ hPd σ v) (hI σ hσ) ht]
    simp [hP]
  have hderiv : ∀ σ ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun σ ↦ ∫ v in Ioi (0 : ℝ), Φ σ v) 0 σ := by
    intro σ hσ
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := Φ) (F' := Φ') (bound := fun v ↦ C * ((1 + v) * Real.exp (-v)))
      (Ioo_mem_nhds hσ.1 hσ.2) (.of_forall fun σ ↦ (hΦc σ).aestronglyMeasurable)
      (hgi.mono' (hΦc σ).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
        (.of_forall fun v hv ↦ (hbound σ (Ioo_subset_Icc_self hσ) v (le_of_lt hv)).1)))
      (hΦ'c σ).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun v hv σ hσ ↦
        (hbound σ (Ioo_subset_Icc_self hσ) v (le_of_lt hv)).2.1)) hgi
      (.of_forall fun v σ _ ↦ hΦd σ v)).2
    rwa [hzero σ (Ioo_subset_Icc_self hσ)] at h
  have hcont : ContinuousOn (fun σ ↦ ∫ v in Ioi (0 : ℝ), Φ σ v) (Icc 0 1) :=
    continuousOn_of_dominated (fun σ _ ↦ (hΦc σ).aestronglyMeasurable)
      (fun σ hσ ↦ (ae_restrict_iff' measurableSet_Ioi).2
        (.of_forall fun v hv ↦ (hbound σ hσ v (le_of_lt hv)).1)) hgi
      (.of_forall fun v ↦
        (continuous_iff_continuousAt.2 fun σ ↦ (hΦd σ v).continuousAt).continuousOn)
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcont
    (fun σ hσ ↦ (hderiv σ hσ).hasDerivWithinAt) (by simp)
  simp only [intervalIntegral.integral_zero] at this
  exact (sub_eq_zero.1 this.symm).symm

/-! ### The integrand of the Airy integral -/

/-- The integrand `t ^ k * exp (t³ / 3 - z t)`. -/
noncomputable def airyIntegrand (k : ℕ) (z t : ℂ) : ℂ := t ^ k * exp (t ^ 3 / 3 - z * t)

@[fun_prop]
theorem continuous_airyIntegrand (k : ℕ) (z : ℂ) : Continuous (airyIntegrand k z) := by
  unfold airyIntegrand; fun_prop

theorem hasDerivAt_airyIntegrand_zero (z t : ℂ) :
    HasDerivAt (airyIntegrand 0 z) (airyIntegrand 2 z t - z * airyIntegrand 0 z t) t := by
  have h : HasDerivAt (fun t ↦ t ^ 3 / 3 - z * t) (t ^ 2 - z) t := by
    refine (((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_id t).const_mul z)).congr_deriv ?_
    push_cast; ring
  have h2 : airyIntegrand 0 z = fun t ↦ exp (t ^ 3 / 3 - z * t) := by
    funext t; simp [airyIntegrand]
  rw [h2]
  refine h.cexp.congr_deriv ?_
  simp only [airyIntegrand]; ring

theorem hasDerivAt_airyIntegrand_one (z t : ℂ) : HasDerivAt (airyIntegrand 1 z)
    (airyIntegrand 0 z t + airyIntegrand 3 z t - z * airyIntegrand 1 z t) t := by
  have h2 : airyIntegrand 1 z = fun t ↦ t * airyIntegrand 0 z t := by
    funext t; simp [airyIntegrand]
  rw [h2]
  refine ((hasDerivAt_id t).mul (hasDerivAt_airyIntegrand_zero z t)).congr_deriv ?_
  simp only [airyIntegrand, id]; ring

/-- Exponential decay of the integrand along admissible rays, uniformly in the parameters. -/
theorem exists_norm_airyIntegrand_le (k : ℕ) (R M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z p d : ℂ, ‖z‖ ≤ R → ‖p‖ ≤ M → ‖d‖ ≤ M → ∀ v : ℝ, 0 ≤ v →
      v ^ 2 * (p * d ^ 2).re + v ^ 3 * (d ^ 3).re / 3 ≤ 4 / 3 - m * v ^ 2 →
      ‖airyIntegrand k z (p + v * d)‖ ≤ K * Real.exp (-v) := by
  set A := M ^ 3 / 3 + R * M + 4 / 3 with hA
  set B := M * (M ^ 2 + R) with hB
  refine ⟨M ^ k * (k.factorial * Real.exp 1) * Real.exp (A + (B + 2) ^ 2 / (4 * m)),
    by positivity, fun z p d hz hp hd v hv h ↦ ?_⟩
  have e1 : (p + v * d) ^ 3 / 3 - z * (p + v * d) = (p ^ 3 / 3 - z * p) + v * (d * (p ^ 2 - z)) +
      ((v ^ 2 : ℝ) * (p * d ^ 2) + (v ^ 3 / 3 : ℝ) * d ^ 3) := by push_cast; ring
  have b1 : (p ^ 3 / 3 - z * p).re ≤ M ^ 3 / 3 + R * M := by
    calc _ ≤ ‖p ^ 3 / 3 - z * p‖ := re_le_norm _
      _ ≤ ‖p ^ 3 / 3‖ + ‖z * p‖ := norm_sub_le _ _
      _ = ‖p‖ ^ 3 / 3 + ‖z‖ * ‖p‖ := by simp
      _ ≤ _ := by gcongr
  have b2 : ((v : ℂ) * (d * (p ^ 2 - z))).re ≤ v * B := by
    rw [re_ofReal_mul]
    gcongr
    calc _ ≤ ‖d * (p ^ 2 - z)‖ := re_le_norm _
      _ ≤ ‖d‖ * (‖p‖ ^ 2 + ‖z‖) := by
        rw [norm_mul]; gcongr; refine (norm_sub_le _ _).trans ?_; rw [norm_pow]
      _ ≤ _ := by rw [hB]; gcongr
  have b3 : (((v ^ 2 : ℝ) : ℂ) * (p * d ^ 2) + ((v ^ 3 / 3 : ℝ) : ℂ) * d ^ 3).re ≤
      4 / 3 - m * v ^ 2 := by
    rw [add_re, re_ofReal_mul, re_ofReal_mul]; linarith
  have b4 : ((p + v * d) ^ 3 / 3 - z * (p + v * d)).re ≤
      A + (B + 2) ^ 2 / (4 * m) - 2 * v := by
    rw [e1, add_re, add_re]
    have : (B + 2) * v - m * v ^ 2 ≤ (B + 2) ^ 2 / (4 * m) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (B + 2 - 2 * m * v)]
    linarith
  have b5 : ‖p + v * d‖ ^ k ≤ M ^ k * (k.factorial * (Real.exp 1 * Real.exp v)) := by
    have : ‖p + v * d‖ ≤ M * (1 + v) := by
      calc _ ≤ ‖p‖ + ‖(v : ℂ) * d‖ := norm_add_le _ _
        _ = ‖p‖ + v * ‖d‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg hv]
        _ ≤ M + v * M := by gcongr
        _ = _ := by ring
    calc _ ≤ (M * (1 + v)) ^ k := by gcongr
      _ = M ^ k * (1 + v) ^ k := mul_pow _ _ _
      _ ≤ _ := by
        gcongr
        have := Real.pow_div_factorial_le_exp (1 + v) (by linarith) k
        rw [div_le_iff₀ (by positivity), Real.exp_add] at this
        linarith
  rw [airyIntegrand, norm_mul, norm_pow, norm_exp]
  calc _ ≤ (M ^ k * (k.factorial * (Real.exp 1 * Real.exp v))) *
        Real.exp (A + (B + 2) ^ 2 / (4 * m) - 2 * v) := by gcongr
    _ = _ := by
      have : Real.exp (A + (B + 2) ^ 2 / (4 * m) - 2 * v) =
          Real.exp (A + (B + 2) ^ 2 / (4 * m)) * (Real.exp (-v) * Real.exp (-v)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
      rw [this]
      linear_combination (M ^ k * (k.factorial * Real.exp 1) *
        Real.exp (A + (B + 2) ^ 2 / (4 * m)) * Real.exp (-v)) * h2

/-- The condition on a base point `p` and direction `d` for decay of the Airy integrand. -/
def AiryAdmissible (m : ℝ) (p d : ℂ) : Prop :=
  ∀ v : ℝ, 0 ≤ v → v ^ 2 * (p * d ^ 2).re + v ^ 3 * (d ^ 3).re / 3 ≤ 4 / 3 - m * v ^ 2

/-- The integral of `t ^ k * exp (t³ / 3 - z t)` in along `p + v e` and out along `p + v d`. -/
noncomputable def airyRays (k : ℕ) (z p d e : ℂ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), (d * airyIntegrand k z (p + v * d) - e * airyIntegrand k z (p + v * e))

/-- The pair of rays may be moved through admissible positions. -/
theorem airyRays_eq {k : ℕ} (hk : k = 0 ∨ k = 1) (z p₀ p₁ d₀ d₁ e₀ e₁ : ℂ) {m : ℝ} (hm : 0 < m)
    (hd : ∀ σ ∈ Icc (0 : ℝ) 1, AiryAdmissible m (p₀ + σ * (p₁ - p₀)) (d₀ + σ * (d₁ - d₀)))
    (he : ∀ σ ∈ Icc (0 : ℝ) 1, AiryAdmissible m (p₀ + σ * (p₁ - p₀)) (e₀ + σ * (e₁ - e₀))) :
    airyRays k z p₀ d₀ e₀ = airyRays k z p₁ d₁ e₁ := by
  have haff : ∀ a b : ℂ, ∀ σ : ℝ, HasDerivAt (fun σ : ℝ ↦ a + σ * (b - a)) (b - a) σ := by
    intro a b σ
    have hv : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 σ := ofRealCLM.hasDerivAt
    simpa using (hv.mul_const (b - a)).const_add a
  have hle : ∀ a b : ℂ, ∀ σ ∈ Icc (0 : ℝ) 1, ‖a + σ * (b - a)‖ ≤ ‖a‖ + ‖b - a‖ := by
    intro a b σ hσ
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg hσ.1]
    nlinarith [hσ.2, norm_nonneg (b - a)]
  set M := (‖p₀‖ + ‖p₁ - p₀‖) + (‖d₀‖ + ‖d₁ - d₀‖) + (‖e₀‖ + ‖e₁ - e₀‖) with hM
  have hM0 : 0 ≤ M := by positivity
  have hMp : ∀ σ ∈ Icc (0 : ℝ) 1, ‖p₀ + σ * (p₁ - p₀)‖ ≤ M := fun σ hσ ↦
    (hle _ _ σ hσ).trans (by
      rw [hM]
      linarith [norm_nonneg d₀, norm_nonneg (d₁ - d₀),
        norm_nonneg e₀, norm_nonneg (e₁ - e₀)])
  have hMd : ∀ σ ∈ Icc (0 : ℝ) 1, ‖d₀ + σ * (d₁ - d₀)‖ ≤ M := fun σ hσ ↦
    (hle _ _ σ hσ).trans (by
      rw [hM]
      linarith [norm_nonneg p₀, norm_nonneg (p₁ - p₀),
        norm_nonneg e₀, norm_nonneg (e₁ - e₀)])
  have hMe : ∀ σ ∈ Icc (0 : ℝ) 1, ‖e₀ + σ * (e₁ - e₀)‖ ≤ M := fun σ hσ ↦
    (hle _ _ σ hσ).trans (by
      rw [hM]
      linarith [norm_nonneg p₀, norm_nonneg (p₁ - p₀),
        norm_nonneg d₀, norm_nonneg (d₁ - d₀)])
  choose K hK0 hK using fun k ↦ exists_norm_airyIntegrand_le k ‖z‖ M m hm hM0 (norm_nonneg z)
  obtain ⟨F', hF, hFc, L, hL⟩ : ∃ F' : ℂ → ℂ, (∀ t, HasDerivAt (airyIntegrand k z) (F' t) t) ∧
      Continuous F' ∧ ∃ L, ∀ p d : ℂ, ‖p‖ ≤ M → ‖d‖ ≤ M → AiryAdmissible m p d → ∀ v : ℝ, 0 ≤ v →
        ‖airyIntegrand k z (p + v * d)‖ ≤ L * Real.exp (-v) ∧
        ‖F' (p + v * d)‖ ≤ L * Real.exp (-v) := by
    rcases hk with rfl | rfl
    · refine ⟨_, hasDerivAt_airyIntegrand_zero z, by fun_prop, K 0 + K 2 + ‖z‖ * K 0, ?_⟩
      intro p d hp hd h v hv
      have h0 := hK 0 z p d le_rfl hp hd v hv (h v hv)
      have h2 := hK 2 z p d le_rfl hp hd v hv (h v hv)
      have hE := Real.exp_pos (-v)
      have q0 := mul_nonneg (hK0 0) hE.le
      have q2 := mul_nonneg (hK0 2) hE.le
      have qz := mul_nonneg (norm_nonneg z) q0
      refine ⟨by nlinarith, (norm_sub_le _ _).trans ?_⟩
      rw [norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left h0 (norm_nonneg z)]
    · refine ⟨_, hasDerivAt_airyIntegrand_one z, by fun_prop,
        K 0 + K 3 + K 1 + ‖z‖ * K 1, ?_⟩
      intro p d hp hd h v hv
      have h0 := hK 0 z p d le_rfl hp hd v hv (h v hv)
      have h1 := hK 1 z p d le_rfl hp hd v hv (h v hv)
      have h3 := hK 3 z p d le_rfl hp hd v hv (h v hv)
      have hE := Real.exp_pos (-v)
      have q0 := mul_nonneg (hK0 0) hE.le
      have q1 := mul_nonneg (hK0 1) hE.le
      have q3 := mul_nonneg (hK0 3) hE.le
      have qz := mul_nonneg (norm_nonneg z) q1
      refine ⟨by nlinarith, (norm_sub_le _ _).trans ?_⟩
      have := norm_add_le (airyIntegrand 0 z (p + v * d)) (airyIntegrand 3 z (p + v * d))
      rw [norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg z)]
  have := integral_twoRays_eq hF hFc (haff p₀ p₁) (haff d₀ d₁) (haff e₀ e₁) (K := L)
    (fun σ hσ v hv ↦ hL _ _ (hMp σ hσ) (hMd σ hσ) (hd σ hσ) v hv)
    (fun σ hσ v hv ↦ hL _ _ (hMp σ hσ) (hMe σ hσ) (he σ hσ) v hv)
  simpa [airyRays] using this

theorem airyAdmissible_I {m : ℝ} {p : ℂ} (h : m ≤ p.re) : AiryAdmissible m p I := by
  intro v hv
  have h2 : (p * I ^ 2).re = -p.re := by simp
  have h3 : (I ^ 3).re = 0 := by simp [pow_succ]
  rw [h2, h3]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg v)]

theorem airyAdmissible_neg_I {m : ℝ} {p : ℂ} (h : m ≤ p.re) : AiryAdmissible m p (-I) := by
  intro v hv
  have h2 : (p * (-I) ^ 2).re = -p.re := by simp
  have h3 : ((-I) ^ 3).re = 0 := by simp [pow_succ]
  rw [h2, h3]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg v)]

/-! ### Identification with `Ai` -/

/-- The integral along the vertical line `re t = 1`. -/
noncomputable def airyLine (k : ℕ) (z : ℂ) : ℂ := airyRays k z 1 I (-I)

private theorem exists_bound_line (k : ℕ) (R : ℝ) (hR : 0 ≤ R) : ∃ K, 0 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ R →
    ∀ v : ℝ, 0 ≤ v → ‖I * airyIntegrand k z (1 + v * I) - -I * airyIntegrand k z (1 + v * -I)‖ ≤
      K * Real.exp (-v) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_airyIntegrand_le k R 1 1 one_pos zero_le_one hR
  refine ⟨2 * K, by positivity, fun z hz v hv ↦ ?_⟩
  have h1 := hK z 1 I hz (by simp) (by simp) v hv (airyAdmissible_I (by simp) v hv)
  have h2 := hK z 1 (-I) hz (by simp) (by simp) v hv (airyAdmissible_neg_I (by simp) v hv)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul, one_mul]
  linarith

theorem integrableOn_exp_neg_Ioi : IntegrableOn (fun v : ℝ ↦ Real.exp (-v)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := 1)
    (by norm_num) one_pos one_pos

theorem hasDerivAt_airyLine (k : ℕ) (z : ℂ) : HasDerivAt (airyLine k) (-airyLine (k + 1) z) z := by
  obtain ⟨K, -, hK⟩ := exists_bound_line k (‖z‖ + 1) (by positivity)
  obtain ⟨K', -, hK'⟩ := exists_bound_line (k + 1) (‖z‖ + 1) (by positivity)
  have hz : ∀ w ∈ Metric.ball z 1, ‖w‖ ≤ ‖z‖ + 1 := by
    intro w hw
    have h1 : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using hw
    have := norm_le_norm_add_norm_sub z w
    rw [norm_sub_rev] at this
    linarith
  have hd : ∀ w t : ℂ, HasDerivAt (fun w ↦ airyIntegrand k w t) (-airyIntegrand (k + 1) w t) w := by
    intro w t
    have h := (((hasDerivAt_id w).mul_const t).const_sub (t ^ 3 / 3)).cexp.const_mul (t ^ k)
    refine h.congr_deriv ?_
    simp only [airyIntegrand, id, pow_succ]; ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (w : ℂ) (v : ℝ) ↦
      I * airyIntegrand k w (1 + v * I) - -I * airyIntegrand k w (1 + v * -I))
    (F' := fun (w : ℂ) (v : ℝ) ↦
      -(I * airyIntegrand (k + 1) w (1 + v * I) - -I * airyIntegrand (k + 1) w (1 + v * -I)))
    (bound := fun v ↦ K' * Real.exp (-v)) (Metric.ball_mem_nhds z one_pos)
    (.of_forall fun w ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    ((integrableOn_exp_neg_Ioi.const_mul K).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun v hv ↦
        hK z (by linarith) v (le_of_lt hv))))
    (by fun_prop : Continuous _).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun v hv w hw ↦ by
      rw [norm_neg]; exact hK' w (hz w hw) v (le_of_lt hv)))
    (integrableOn_exp_neg_Ioi.const_mul K')
    (.of_forall fun v w _ ↦ (((hd w _).const_mul I).sub ((hd w _).const_mul (-I))).congr_deriv
      (by ring))).2
  rw [integral_neg] at h
  exact h

theorem airyLine_two (z : ℂ) : airyLine 2 z = z * airyLine 0 z := by
  obtain ⟨K0, -, hK0⟩ := exists_bound_line 0 ‖z‖ (by positivity)
  obtain ⟨K2, -, hK2⟩ := exists_bound_line 2 ‖z‖ (by positivity)
  obtain ⟨K, hK, hKb⟩ := exists_norm_airyIntegrand_le 0 ‖z‖ 1 1 one_pos zero_le_one (norm_nonneg z)
  have hint : ∀ k, IntegrableOn (fun v : ℝ ↦
      I * airyIntegrand k z (1 + v * I) - -I * airyIntegrand k z (1 + v * -I)) (Ioi 0) := by
    intro k
    obtain ⟨K, -, hK⟩ := exists_bound_line k ‖z‖ (by positivity)
    exact (integrableOn_exp_neg_Ioi.const_mul K).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun v hv ↦ hK z le_rfl v (le_of_lt hv)))
  have hd : ∀ v : ℝ, HasDerivAt
      (fun v : ℝ ↦ airyIntegrand 0 z (1 + v * I) - airyIntegrand 0 z (1 + v * -I))
      ((I * airyIntegrand 2 z (1 + v * I) - -I * airyIntegrand 2 z (1 + v * -I)) -
        z * (I * airyIntegrand 0 z (1 + v * I) - -I * airyIntegrand 0 z (1 + v * -I))) v := by
    intro v
    have hv : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 v := ofRealCLM.hasDerivAt
    have k : ∀ a : ℂ, HasDerivAt (fun v : ℝ ↦ airyIntegrand 0 z (1 + v * a)) _ v := fun a ↦
      (hasDerivAt_airyIntegrand_zero z _).comp_of_eq v ((hv.mul_const a).const_add 1) rfl
    exact ((k I).sub (k (-I))).congr_deriv (by ring)
  have ht : Tendsto (fun v : ℝ ↦ airyIntegrand 0 z (1 + v * I) - airyIntegrand 0 z (1 + v * -I))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun v : ℝ ↦ 2 * K * Real.exp (-v)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * K))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 0] with v hv
    have h1 := hKb z 1 I le_rfl (by simp) (by simp) v hv (airyAdmissible_I (by simp) v hv)
    have h2 := hKb z 1 (-I) le_rfl (by simp) (by simp) v hv (airyAdmissible_neg_I (by simp) v hv)
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ ↦ hd v)
    ((hint 2).sub ((hint 0).const_mul z)) ht
  rw [integral_sub (hint 2) ((hint 0).const_mul z), integral_const_mul] at h
  simp only [ofReal_zero, zero_mul, add_zero, sub_self] at h
  exact sub_eq_zero.1 h

/-! ### Values at the origin -/

private theorem integral_exp_neg_mul_pow_three {b : ℝ} (hb : 0 < b) :
    ∫ v in Ioi (0 : ℝ), Real.exp (-b * v ^ 3) =
      b ^ (-1 / 3 : ℝ) * (1 / 3 * Real.Gamma (1 / 3)) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := 0) (b := b)
    (by norm_num) (by norm_num) hb
  rw [show (-(0 + 1) / 3 : ℝ) = -1 / 3 by norm_num,
    show ((0 + 1) / 3 : ℝ) = 1 / 3 by norm_num, mul_assoc] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  have hv : v ^ (3 : ℝ) = v ^ 3 := by exact_mod_cast Real.rpow_natCast v 3
  simp [hv]

private theorem integral_mul_exp_neg_mul_pow_three {b : ℝ} (hb : 0 < b) :
    ∫ v in Ioi (0 : ℝ), v * Real.exp (-b * v ^ 3) =
      b ^ (-2 / 3 : ℝ) * (1 / 3 * Real.Gamma (2 / 3)) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := 1) (b := b)
    (by norm_num) (by norm_num) hb
  rw [show (-(1 + 1) / 3 : ℝ) = -2 / 3 by norm_num,
    show ((1 + 1) / 3 : ℝ) = 2 / 3 by norm_num, mul_assoc] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  have hv : v ^ (3 : ℝ) = v ^ 3 := by exact_mod_cast Real.rpow_natCast v 3
  simp [hv]

/-- `c = 1 / √3`, so that `c + i` has argument `π / 3`. -/
private noncomputable def c₀ : ℝ := Real.sqrt 3 / 3

private theorem c₀_sq : c₀ ^ 2 = 1 / 3 := by
  rw [c₀, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem c₀_pos : 0 < c₀ := by unfold c₀; positivity

private theorem c₀_gt : 3 / 8 < c₀ := by nlinarith [c₀_sq, c₀_pos]

private theorem airyLine_zero_eq {k : ℕ} (hk : k = 0 ∨ k = 1) :
    airyLine k 0 = airyRays k 0 0 (c₀ + I) (c₀ - I) := by
  have hc := c₀_sq
  have hc0 := c₀_pos
  have hc1 := c₀_gt
  have e1 : ∀ a b : ℝ, (((a : ℂ) + b * I) ^ 2).re = a ^ 2 - b ^ 2 := by
    intro a b; simp [pow_succ]
  have e3 : ∀ a b : ℝ, (((a : ℂ) + b * I) ^ 3).re = a ^ 3 - 3 * a * b ^ 2 := by
    intro a b; simp [pow_succ]; ring
  have key1 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ b : ℝ, b ^ 2 = 1 →
      AiryAdmissible (2 / 3) 1 (((σ * c₀ : ℝ) : ℂ) + b * I) := by
    intro σ hσ b hb v hv
    rw [one_mul, e1, e3, hb]
    have h1 : (σ * c₀) ^ 2 ≤ 1 / 3 := by
      rw [mul_pow, hc]; nlinarith [hσ.1, hσ.2]
    have h2 : 0 ≤ σ * c₀ := mul_nonneg hσ.1 hc0.le
    have h3 : (σ * c₀) ^ 3 - 3 * (σ * c₀) * 1 ≤ 0 := by nlinarith
    have h4 : v ^ 3 * ((σ * c₀) ^ 3 - 3 * (σ * c₀) * 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg v)]
  have key2 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ b : ℝ, b ^ 2 = 1 →
      AiryAdmissible 1 (((1 - σ : ℝ) : ℂ)) ((c₀ : ℂ) + b * I) := by
    intro σ hσ b hb v hv
    rw [re_ofReal_mul, e1, e3, hb, hc]
    have h1 : (c₀ ^ 3 - 3 * c₀ * 1) ≤ -1 := by
      have : c₀ ^ 3 = c₀ / 3 := by rw [pow_succ, hc]; ring
      rw [this]; linarith
    have h2 : v ^ 3 * (c₀ ^ 3 - 3 * c₀ * 1) ≤ v ^ 3 * (-1) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : v ^ 2 * ((1 - σ) * (1 / 3 - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v) (by nlinarith [hσ.2])
    nlinarith [mul_nonneg (sq_nonneg (v - 2)) (by linarith : (0 : ℝ) ≤ v + 1)]
  have s1 : airyRays k 0 1 I (-I) = airyRays k 0 1 (c₀ + I) (c₀ - I) := by
    refine airyRays_eq hk 0 1 1 I _ (-I) _ (m := 2 / 3) (by norm_num) (fun σ hσ ↦ ?_)
      (fun σ hσ ↦ ?_)
    · convert key1 σ hσ 1 (by norm_num) using 1 <;> push_cast <;> ring
    · convert key1 σ hσ (-1) (by norm_num) using 1 <;> push_cast <;> ring
  have s2 : airyRays k 0 1 (c₀ + I) (c₀ - I) = airyRays k 0 0 (c₀ + I) (c₀ - I) := by
    refine airyRays_eq hk 0 1 0 _ _ _ _ (m := 1) (by norm_num) (fun σ hσ ↦ ?_)
      (fun σ hσ ↦ ?_)
    · convert key2 σ hσ 1 (by norm_num) using 1 <;> push_cast <;> ring
    · convert key2 σ hσ (-1) (by norm_num) using 1 <;> push_cast <;> ring
  exact s1.trans s2

private theorem c₀_add_cube (v : ℂ) : (v * ((c₀ : ℂ) + I)) ^ 3 / 3 = -(8 * c₀ / 9) * v ^ 3 := by
  have hc : (c₀ : ℂ) ^ 2 = 1 / 3 := by
    rw [← ofReal_pow, c₀_sq]; norm_num
  linear_combination v ^ 3 / 3 * ((c₀ : ℂ) + 3 * I) * hc + v ^ 3 / 3 * (3 * c₀ + I) * I_sq

private theorem c₀_sub_cube (v : ℂ) : (v * ((c₀ : ℂ) - I)) ^ 3 / 3 = -(8 * c₀ / 9) * v ^ 3 := by
  have hc : (c₀ : ℂ) ^ 2 = 1 / 3 := by
    rw [← ofReal_pow, c₀_sq]; norm_num
  linear_combination v ^ 3 / 3 * ((c₀ : ℂ) - 3 * I) * hc + v ^ 3 / 3 * (3 * c₀ - I) * I_sq

private theorem airyLine_zero_zero : airyLine 0 0 =
    2 * I * ((8 * c₀ / 9) ^ (-1 / 3 : ℝ) * (1 / 3 * Real.Gamma (1 / 3)) : ℝ) := by
  rw [airyLine_zero_eq (Or.inl rfl), airyRays,
    ← integral_exp_neg_mul_pow_three (by have := c₀_pos; positivity), ← integral_complex_ofReal,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  simp only [airyIntegrand, zero_add, zero_mul, sub_zero, pow_zero, one_mul, c₀_add_cube,
    c₀_sub_cube]
  push_cast; ring

private theorem airyLine_one_zero : airyLine 1 0 =
    4 * c₀ * I * ((8 * c₀ / 9) ^ (-2 / 3 : ℝ) * (1 / 3 * Real.Gamma (2 / 3)) : ℝ) := by
  rw [airyLine_zero_eq (Or.inr rfl), airyRays,
    ← integral_mul_exp_neg_mul_pow_three (by have := c₀_pos; positivity), ← integral_complex_ofReal,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  simp only [airyIntegrand, zero_add, zero_mul, sub_zero, pow_one, c₀_add_cube, c₀_sub_cube]
  push_cast; ring

private theorem c₀_rpow : 8 * c₀ / 9 = 8 * (3 : ℝ) ^ (-5 / 2 : ℝ) := by
  have h : (3 : ℝ) ^ (-5 / 2 : ℝ) = Real.sqrt 3 * (1 / 27) := by
    rw [Real.sqrt_eq_rpow, show (1 / 27 : ℝ) = 3 ^ (-3 : ℝ) by
      rw [Real.rpow_neg (by norm_num)]; norm_num, ← Real.rpow_add (by norm_num)]
    norm_num
  rw [h, c₀]; ring

private theorem c₀_rpow_one : (8 * c₀ / 9) ^ (-1 / 3 : ℝ) = 3 ^ (5 / 6 : ℝ) / 2 := by
  rw [c₀_rpow, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
    show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]; ring

private theorem c₀_rpow_two : (8 * c₀ / 9) ^ (-2 / 3 : ℝ) = 3 ^ (5 / 3 : ℝ) / 4 := by
  rw [c₀_rpow, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
    show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg]; ring

private theorem three_cpow (x : ℝ) : (3 : ℂ) ^ (x : ℂ) = ((3 : ℝ) ^ x : ℝ) := by
  rw [ofReal_cpow (by norm_num)]; norm_num

private theorem real_Gamma_mul :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
  have h := Gamma_one_third_mul_Gamma_two_thirds
  have h1 : (Gamma (1 / 3) : ℂ) = Real.Gamma (1 / 3) := by rw [← Gamma_ofReal]; norm_num
  have h2 : (Gamma (2 / 3) : ℂ) = Real.Gamma (2 / 3) := by rw [← Gamma_ofReal]; norm_num
  rw [h1, h2] at h
  have h3 : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = Real.pi / (Real.sqrt 3 / 2) := by
    exact_mod_cast h
  rw [h3]; field_simp

theorem airyLine_zero_eq_airyAi : airyLine 0 0 = 2 * Real.pi * I * airyAi 0 := by
  have hG : (Gamma (2 / 3) : ℂ) = Real.Gamma (2 / 3) := by rw [← Gamma_ofReal]; norm_num
  have h3 : (3 : ℂ) ^ (-2 / 3 : ℂ) = ((3 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) := by
    rw [← three_cpow]; norm_num
  rw [airyLine_zero_zero, airyAi_zero, hG, h3, c₀_rpow_one]
  have hne : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have e : (3 : ℝ) ^ (5 / 6 : ℝ) = 3 ^ (-2 / 3 : ℝ) * (Real.sqrt 3 * 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  have : (3 : ℝ) ^ (5 / 6 : ℝ) / 2 * (1 / 3 * Real.Gamma (1 / 3)) =
      Real.pi * (3 ^ (-2 / 3 : ℝ) * (Real.Gamma (2 / 3))⁻¹) := by
    rw [e]
    have h := real_Gamma_mul
    field_simp at h ⊢
    linear_combination h
  rw [this]; push_cast; ring

theorem airyLine_one_eq_deriv_airyAi : airyLine 1 0 = -(2 * Real.pi * I * deriv airyAi 0) := by
  have hG : (Gamma (1 / 3) : ℂ) = Real.Gamma (1 / 3) := by rw [← Gamma_ofReal]; norm_num
  have h3 : (3 : ℂ) ^ (-1 / 3 : ℂ) = ((3 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) := by
    rw [← three_cpow]; norm_num
  rw [airyLine_one_zero, deriv_airyAi_zero, hG, h3, c₀_rpow_two]
  have hne : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have e : (3 : ℝ) ^ (5 / 3 : ℝ) = 3 ^ (-1 / 3 : ℝ) * 9 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
    norm_num
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : 2 * c₀ * ((3 : ℝ) ^ (5 / 3 : ℝ) / 4 * (1 / 3 * Real.Gamma (2 / 3))) =
      Real.pi * (3 ^ (-1 / 3 : ℝ) * (Real.Gamma (1 / 3))⁻¹) := by
    rw [e, c₀]
    have h := real_Gamma_mul
    field_simp at h ⊢
    linear_combination 18 * h
  have h4 : (2 : ℂ) * c₀ * (((3 : ℝ) ^ (5 / 3 : ℝ) / 4 * (1 / 3 * Real.Gamma (2 / 3)) : ℝ) : ℂ) =
      ((Real.pi * (3 ^ (-1 / 3 : ℝ) * (Real.Gamma (1 / 3))⁻¹) : ℝ) : ℂ) := by
    rw [← this]; push_cast; ring
  push_cast at h4 ⊢
  linear_combination 2 * I * h4

/-- The integral along the vertical line is the Airy function: `airyLine 0 z = 2πi Ai z`. -/
theorem airyLine_eq (z : ℂ) : airyLine 0 z = 2 * Real.pi * I * airyAi z ∧
    airyLine 1 z = -(2 * Real.pi * I * deriv airyAi z) := by
  have h : ∀ z, airyLine 0 z - 2 * Real.pi * I * airyAi z = 0 := by
    refine eq_zero_of_airy_equation
      (f' := fun z ↦ -airyLine 1 z - 2 * Real.pi * I * deriv airyAi z)
      (fun z ↦ (hasDerivAt_airyLine 0 z).sub ((hasDerivAt_airyAi z).const_mul _)) (fun z ↦ ?_)
      ?_ ?_
    · refine ((hasDerivAt_airyLine 1 z).neg.sub
        ((hasDerivAt_deriv_airyAi z).const_mul _)).congr_deriv ?_
      rw [airyLine_two]; ring
    · rw [airyLine_zero_eq_airyAi]; ring
    · simp only [airyLine_one_eq_deriv_airyAi]; ring
  have h' : airyLine 0 = fun z ↦ 2 * Real.pi * I * airyAi z := funext fun z ↦ sub_eq_zero.1 (h z)
  refine ⟨congrFun h' z, ?_⟩
  have h1 := hasDerivAt_airyLine 0 z
  rw [h'] at h1
  have := h1.unique ((hasDerivAt_airyAi z).const_mul _)
  linear_combination -this

/-! ### The integral through the saddle point -/

/-- **Laplace-type representation**: for `0 < re s`, `2πi Ai (s²)` and `-2πi Ai' (s²)` are integrals
along the vertical line through the saddle point `s`. -/
private theorem airyRays_saddle {k : ℕ} (hk : k = 0 ∨ k = 1) {s : ℂ} (hs : 0 < s.re) :
    airyLine k (s ^ 2) = airyRays k (s ^ 2) s I (-I) := by
  have hm : 0 < min 1 s.re := lt_min one_pos hs
  have key : ∀ σ ∈ Icc (0 : ℝ) 1, min 1 s.re ≤ (1 + σ * (s - 1) : ℂ).re := by
    intro σ hσ
    have e : (1 + σ * (s - 1) : ℂ).re = (1 - σ) * 1 + σ * s.re := by simp; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (min_le_left 1 s.re) (sub_nonneg.2 hσ.2)
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 1 s.re) hσ.1
    linarith
  refine airyRays_eq hk (s ^ 2) 1 s I I (-I) (-I) hm (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
  · simpa using airyAdmissible_I (key σ hσ)
  · simpa using airyAdmissible_neg_I (key σ hσ)

theorem airyAi_sq {s : ℂ} (hs : 0 < s.re) : (Real.pi : ℂ) * exp (2 / 3 * s ^ 3) * airyAi (s ^ 2) =
    ∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) * (Real.cos (v ^ 3 / 3) : ℝ) := by
  have h := (airyLine_eq (s ^ 2)).1
  rw [airyRays_saddle (Or.inl rfl) hs, airyRays] at h
  have h2 : ∀ v : ℝ, I * airyIntegrand 0 (s ^ 2) (s + v * I) -
      -I * airyIntegrand 0 (s ^ 2) (s + v * -I) = (2 * I * exp (-(2 / 3 * s ^ 3))) *
        (exp (-s * (v : ℂ) ^ 2) * (Real.cos (v ^ 3 / 3) : ℝ)) := by
    intro v
    have e1 : (s + v * I) ^ 3 / 3 - s ^ 2 * (s + v * I) =
        -(2 / 3 * s ^ 3) + (-s * (v : ℂ) ^ 2 + -((v ^ 3 / 3 : ℝ) : ℂ) * I) := by
      push_cast
      linear_combination (s * v ^ 2 + v ^ 3 * I / 3) * I_sq
    have e2 : (s + v * -I) ^ 3 / 3 - s ^ 2 * (s + v * -I) =
        -(2 / 3 * s ^ 3) + (-s * (v : ℂ) ^ 2 + ((v ^ 3 / 3 : ℝ) : ℂ) * I) := by
      push_cast
      linear_combination (s * v ^ 2 - v ^ 3 * I / 3) * I_sq
    simp only [airyIntegrand, pow_zero, one_mul]
    rw [e1, e2, exp_add, exp_add, exp_add (-(2 / 3 * s ^ 3)), exp_add (-s * (v : ℂ) ^ 2),
      ofReal_cos, Complex.cos]
    ring
  simp only [h2] at h
  rw [integral_const_mul] at h
  have hE : exp (2 / 3 * s ^ 3) * exp (-(2 / 3 * s ^ 3)) = 1 := by rw [← exp_add]; simp
  have h3 : 2 * I * ((Real.pi : ℂ) * exp (2 / 3 * s ^ 3) * airyAi (s ^ 2)) =
      2 * I * ∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) * (Real.cos (v ^ 3 / 3) : ℝ) := by
    linear_combination -exp (2 / 3 * s ^ 3) * h + 2 * I *
      (∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) * (Real.cos (v ^ 3 / 3) : ℝ)) * hE
  exact mul_left_cancel₀ (by simp) h3

theorem deriv_airyAi_sq {s : ℂ} (hs : 0 < s.re) :
    -((Real.pi : ℂ) * exp (2 / 3 * s ^ 3) * deriv airyAi (s ^ 2)) =
    ∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) *
      (s * (Real.cos (v ^ 3 / 3) : ℝ) + v * (Real.sin (v ^ 3 / 3) : ℝ)) := by
  have h := (airyLine_eq (s ^ 2)).2
  rw [airyRays_saddle (Or.inr rfl) hs, airyRays] at h
  have h2 : ∀ v : ℝ, I * airyIntegrand 1 (s ^ 2) (s + v * I) -
      -I * airyIntegrand 1 (s ^ 2) (s + v * -I) = (2 * I * exp (-(2 / 3 * s ^ 3))) *
        (exp (-s * (v : ℂ) ^ 2) *
          (s * (Real.cos (v ^ 3 / 3) : ℝ) + v * (Real.sin (v ^ 3 / 3) : ℝ))) := by
    intro v
    have e1 : (s + v * I) ^ 3 / 3 - s ^ 2 * (s + v * I) =
        -(2 / 3 * s ^ 3) + (-s * (v : ℂ) ^ 2 + -((v ^ 3 / 3 : ℝ) : ℂ) * I) := by
      push_cast
      linear_combination (s * v ^ 2 + v ^ 3 * I / 3) * I_sq
    have e2 : (s + v * -I) ^ 3 / 3 - s ^ 2 * (s + v * -I) =
        -(2 / 3 * s ^ 3) + (-s * (v : ℂ) ^ 2 + ((v ^ 3 / 3 : ℝ) : ℂ) * I) := by
      push_cast
      linear_combination (s * v ^ 2 - v ^ 3 * I / 3) * I_sq
    simp only [airyIntegrand, pow_one]
    rw [e1, e2, exp_add, exp_add, exp_add (-(2 / 3 * s ^ 3)), exp_add (-s * (v : ℂ) ^ 2),
      ofReal_cos, ofReal_sin, Complex.cos, Complex.sin]
    ring
  simp only [h2] at h
  rw [integral_const_mul] at h
  have hE : exp (2 / 3 * s ^ 3) * exp (-(2 / 3 * s ^ 3)) = 1 := by rw [← exp_add]; simp
  have h3 : 2 * I * -((Real.pi : ℂ) * exp (2 / 3 * s ^ 3) * deriv airyAi (s ^ 2)) =
      2 * I * ∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) *
        (s * (Real.cos (v ^ 3 / 3) : ℝ) + v * (Real.sin (v ^ 3 / 3) : ℝ)) := by
    linear_combination -exp (2 / 3 * s ^ 3) * h + 2 * I *
      (∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) *
        (s * (Real.cos (v ^ 3 / 3) : ℝ) + v * (Real.sin (v ^ 3 / 3) : ℝ))) * hE
  exact mul_left_cancel₀ (by simp) h3

/-! ### Asymptotics -/

theorem integral_pow_mul_gaussian (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b →
    IntegrableOn (fun v : ℝ ↦ v ^ n * Real.exp (-b * v ^ 2)) (Ioi 0) ∧
    ∫ v in Ioi (0 : ℝ), v ^ n * Real.exp (-b * v ^ 2) = C * b ^ (-((n : ℝ) + 1) / 2) := by
  have hn : (-1 : ℝ) < n := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have e : ∀ b v : ℝ, v ^ (n : ℝ) * Real.exp (-b * v ^ (2 : ℝ)) =
      v ^ n * Real.exp (-b * v ^ 2) := by
    intro b v
    have : v ^ (2 : ℝ) = v ^ 2 := by exact_mod_cast Real.rpow_natCast v 2
    rw [this, Real.rpow_natCast]
  refine ⟨1 / 2 * Real.Gamma (((n : ℝ) + 1) / 2), ?_, fun b hb ↦ ⟨?_, ?_⟩⟩
  · have := Real.Gamma_pos_of_pos (s := ((n : ℝ) + 1) / 2) (by linarith)
    positivity
  · simpa only [e] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) hn two_pos hb
  · have := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) two_pos hn hb
    simp only [e] at this
    rw [this]; ring

private theorem norm_exp_gaussian (s : ℂ) (v : ℝ) :
    ‖exp (-s * (v : ℂ) ^ 2)‖ = Real.exp (-s.re * v ^ 2) := norm_cexp_neg_mul_sq s v

theorem gaussian_perturbation {n : ℕ} {C : ℝ} (hC : ∀ b : ℝ, 0 < b →
    IntegrableOn (fun v : ℝ ↦ v ^ n * Real.exp (-b * v ^ 2)) (Ioi 0) ∧
    ∫ v in Ioi (0 : ℝ), v ^ n * Real.exp (-b * v ^ 2) = C * b ^ (-((n : ℝ) + 1) / 2))
    {f : ℝ → ℝ} (hf : Continuous f) (hfb : ∀ v, 0 ≤ v → |f v| ≤ v ^ n) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun v : ℝ ↦ exp (-s * (v : ℂ) ^ 2) * (f v : ℂ)) (Ioi 0) ∧
    ‖∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) * (f v : ℂ)‖ ≤
      C * s.re ^ (-((n : ℝ) + 1) / 2) := by
  obtain ⟨h1, h2⟩ := hC s.re hs
  have hb : ∀ᵐ v : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖exp (-s * (v : ℂ) ^ 2) * (f v : ℂ)‖ ≤ v ^ n * Real.exp (-s.re * v ^ 2) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun v hv ↦ ?_)
    rw [norm_mul, norm_exp_gaussian, norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hfb v (le_of_lt hv)) (Real.exp_pos _).le
  exact ⟨h1.mono' (by fun_prop : Continuous _).aestronglyMeasurable hb,
    (norm_integral_le_of_norm_le h1 hb).trans h2.le⟩

/-- The leading term `½ √(π / s)` of both integrals. -/
theorem gaussian_leading {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun v : ℝ ↦ exp (-s * (v : ℂ) ^ 2)) (Ioi 0) ∧
    2 * s ^ (1 / 2 : ℂ) * ∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) = (Real.sqrt Real.pi : ℝ) := by
  refine ⟨(integrable_cexp_neg_mul_sq hs).integrableOn, ?_⟩
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have harg : s.arg ≠ Real.pi := by
    intro h
    have := (Complex.arg_eq_pi_iff.1 h).1
    linarith
  rw [integral_gaussian_complex_Ioi hs, div_eq_mul_inv (Real.pi : ℂ) s,
    ofReal_mul_cpow Real.pi_pos.le, inv_cpow _ _ harg]
  have h0 : s ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hs0]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℝ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; norm_num
  rw [h1]; field_simp

/-- **Leading asymptotics of `Ai`** [DLMF 9.7.5], uniformly in closed subsectors of `0 < re s`,
with `z = s²`. -/
theorem exists_airyAi_asymptotics : ∃ C : ℝ, ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ 2 * s.re →
    ‖2 * (Real.sqrt Real.pi : ℝ) * s ^ (1 / 2 : ℂ) * exp (2 / 3 * s ^ 3) * airyAi (s ^ 2) - 1‖ ≤
      C * ‖s‖ ^ (-3 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := integral_pow_mul_gaussian 6
  refine ⟨2 * C * 2 ^ (7 / 2 : ℝ), fun s hs hs2 ↦ ?_⟩
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  obtain ⟨i1, l1⟩ := gaussian_leading hs
  obtain ⟨i2, l2⟩ := gaussian_perturbation hC (f := fun v ↦ Real.cos (v ^ 3 / 3) - 1)
    (by fun_prop) (fun v hv ↦ by
      rw [abs_le]
      have h1 := Real.one_sub_sq_div_two_le_cos (x := v ^ 3 / 3)
      have h2 := Real.cos_le_one (v ^ 3 / 3)
      have h3 : 0 ≤ v ^ 6 := by positivity
      constructor <;> nlinarith) hs
  have hsum : ∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) * (Real.cos (v ^ 3 / 3) : ℝ) =
      (∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2)) +
      ∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) * ((Real.cos (v ^ 3 / 3) - 1 : ℝ) : ℂ) := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    push_cast; ring
  have hpi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = Real.pi := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsp : (1 : ℝ) ≤ Real.sqrt Real.pi := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  have hsp0 : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    rw [ne_eq, ofReal_eq_zero]; linarith
  set E := ∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) * ((Real.cos (v ^ 3 / 3) - 1 : ℝ) : ℂ)
  have key : 2 * (Real.sqrt Real.pi : ℝ) * s ^ (1 / 2 : ℂ) * exp (2 / 3 * s ^ 3) *
      airyAi (s ^ 2) - 1 = 2 * s ^ (1 / 2 : ℂ) * E / (Real.sqrt Real.pi : ℝ) := by
    have h := airyAi_sq hs
    rw [hsum] at h
    rw [eq_div_iff hsp0]
    linear_combination 2 * s ^ (1 / 2 : ℂ) * h + l1 +
      2 * s ^ (1 / 2 : ℂ) * exp (2 / 3 * s ^ 3) * airyAi (s ^ 2) * hpi
  rw [key, norm_div, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  have hhalf : ‖s ^ (1 / 2 : ℂ)‖ = ‖s‖ ^ (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  have hre : s.re ^ (-((6 : ℕ) + 1 : ℝ) / 2) ≤ 2 ^ (7 / 2 : ℝ) * ‖s‖ ^ (-7 / 2 : ℝ) := by
    have h1 : (‖s‖ / 2) ^ (-7 / 2 : ℝ) = 2 ^ (7 / 2 : ℝ) * ‖s‖ ^ (-7 / 2 : ℝ) := by
      rw [Real.div_rpow hn.le (by norm_num), show (-7 / 2 : ℝ) = -(7 / 2) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    rw [← h1]
    norm_num
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  calc _ ≤ ‖(2 : ℂ)‖ * ‖s ^ (1 / 2 : ℂ)‖ * ‖E‖ := div_le_self (by positivity) hsp
    _ ≤ 2 * ‖s‖ ^ (1 / 2 : ℝ) * (C * (2 ^ (7 / 2 : ℝ) * ‖s‖ ^ (-7 / 2 : ℝ))) := by
      rw [hhalf]
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]
      gcongr
      exact l2.trans (mul_le_mul_of_nonneg_left hre hC0)
    _ = _ := by
      have : ‖s‖ ^ (-3 : ℝ) = ‖s‖ ^ (1 / 2 : ℝ) * ‖s‖ ^ (-7 / 2 : ℝ) := by
        rw [← Real.rpow_add hn]; norm_num
      rw [this]; ring

/-- **Leading asymptotics of `Ai'`** [DLMF 9.7.6], uniformly in closed subsectors of `0 < re s`,
with `z = s²`. -/
theorem exists_deriv_airyAi_asymptotics : ∃ C : ℝ, ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ 2 * s.re →
    ‖-(2 * (Real.sqrt Real.pi : ℝ) * s ^ (1 / 2 : ℂ) / s * exp (2 / 3 * s ^ 3) *
      deriv airyAi (s ^ 2)) - 1‖ ≤ C * ‖s‖ ^ (-3 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := integral_pow_mul_gaussian 6
  obtain ⟨D, hD0, hD⟩ := integral_pow_mul_gaussian 4
  refine ⟨2 * C * 2 ^ (7 / 2 : ℝ) + 2 * D * 2 ^ (5 / 2 : ℝ), fun s hs hs2 ↦ ?_⟩
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  obtain ⟨i1, l1⟩ := gaussian_leading hs
  obtain ⟨i2, l2⟩ := gaussian_perturbation hC (f := fun v ↦ Real.cos (v ^ 3 / 3) - 1)
    (by fun_prop) (fun v hv ↦ by
      rw [abs_le]
      have h1 := Real.one_sub_sq_div_two_le_cos (x := v ^ 3 / 3)
      have h2 := Real.cos_le_one (v ^ 3 / 3)
      have h3 : 0 ≤ v ^ 6 := by positivity
      constructor <;> nlinarith) hs
  obtain ⟨i3, l3⟩ := gaussian_perturbation hD (f := fun v ↦ v * Real.sin (v ^ 3 / 3))
    (by fun_prop) (fun v hv ↦ by
      rw [abs_mul, abs_of_nonneg hv]
      have h1 : |Real.sin (v ^ 3 / 3)| ≤ |v ^ 3 / 3| := Real.abs_sin_le_abs
      rw [abs_of_nonneg (show 0 ≤ v ^ 3 / 3 by positivity)] at h1
      have h3 : 0 ≤ v ^ 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hv]) hs
  have hsum : ∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) *
      (s * (Real.cos (v ^ 3 / 3) : ℝ) + v * (Real.sin (v ^ 3 / 3) : ℝ)) =
      s * (∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2)) +
      s * (∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) * ((Real.cos (v ^ 3 / 3) - 1 : ℝ) : ℂ)) +
      ∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) * ((v * Real.sin (v ^ 3 / 3) : ℝ) : ℂ) := by
    have i12 : IntegrableOn (fun v : ℝ ↦ s * exp (-s * (v : ℂ) ^ 2) +
        s * (exp (-s * (v : ℂ) ^ 2) * ((Real.cos (v ^ 3 / 3) - 1 : ℝ) : ℂ))) (Ioi 0) :=
      (i1.const_mul s).add (i2.const_mul s)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul s)
      (i2.const_mul s), ← integral_add i12 i3]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    push_cast; ring
  have hpi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = Real.pi := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsp : (1 : ℝ) ≤ Real.sqrt Real.pi := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  have hsp0 : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    rw [ne_eq, ofReal_eq_zero]; linarith
  set E := ∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) * ((Real.cos (v ^ 3 / 3) - 1 : ℝ) : ℂ)
  set G := ∫ v in Ioi (0 : ℝ), exp (-s * (v : ℂ) ^ 2) * ((v * Real.sin (v ^ 3 / 3) : ℝ) : ℂ)
  have key : -(2 * (Real.sqrt Real.pi : ℝ) * s ^ (1 / 2 : ℂ) / s * exp (2 / 3 * s ^ 3) *
      deriv airyAi (s ^ 2)) - 1 =
      (2 * s ^ (1 / 2 : ℂ) * E + 2 * (s ^ (1 / 2 : ℂ) / s) * G) / (Real.sqrt Real.pi : ℝ) := by
    have h := deriv_airyAi_sq hs
    rw [hsum] at h
    rw [eq_div_iff hsp0]
    generalize exp (2 / 3 * s ^ 3) = X at h ⊢
    field_simp
    linear_combination 2 * s ^ (1 / 2 : ℂ) * h + s * l1 -
      2 * s ^ (1 / 2 : ℂ) * X * deriv airyAi (s ^ 2) * hpi
  have hhalf : ‖s ^ (1 / 2 : ℂ)‖ = ‖s‖ ^ (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  have hrpow : ∀ a : ℝ, 0 ≤ a → s.re ^ (-a) ≤ 2 ^ a * ‖s‖ ^ (-a) := by
    intro a ha
    have h1 : (‖s‖ / 2) ^ (-a) = 2 ^ a * ‖s‖ ^ (-a) := by
      rw [Real.div_rpow hn.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hre6 := hrpow (7 / 2) (by norm_num)
  have hre4 := hrpow (5 / 2) (by norm_num)
  rw [show (-((6 : ℕ) + 1 : ℝ) / 2) = -(7 / 2) by norm_num] at l2
  rw [show (-((4 : ℕ) + 1 : ℝ) / 2) = -(5 / 2) by norm_num] at l3
  have n2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [key, norm_div, norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ ‖2 * s ^ (1 / 2 : ℂ) * E + 2 * (s ^ (1 / 2 : ℂ) / s) * G‖ :=
        div_le_self (by positivity) hsp
    _ ≤ 2 * ‖s‖ ^ (1 / 2 : ℝ) * ‖E‖ + 2 * (‖s‖ ^ (1 / 2 : ℝ) / ‖s‖) * ‖G‖ := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_div, hhalf, n2]
      exact le_rfl
    _ ≤ 2 * ‖s‖ ^ (1 / 2 : ℝ) * (C * (2 ^ (7 / 2 : ℝ) * ‖s‖ ^ (-(7 / 2) : ℝ))) +
        2 * (‖s‖ ^ (1 / 2 : ℝ) / ‖s‖) * (D * (2 ^ (5 / 2 : ℝ) * ‖s‖ ^ (-(5 / 2) : ℝ))) := by
      gcongr
      · exact l2.trans (mul_le_mul_of_nonneg_left hre6 hC0)
      · exact l3.trans (mul_le_mul_of_nonneg_left hre4 hD0)
    _ = _ := by
      have h1 : ‖s‖ ^ (-3 : ℝ) = ‖s‖ ^ (1 / 2 : ℝ) * ‖s‖ ^ (-(7 / 2) : ℝ) := by
        rw [← Real.rpow_add hn]; norm_num
      have h2 : ‖s‖ ^ (-3 : ℝ) = ‖s‖ ^ (1 / 2 : ℝ) / ‖s‖ * ‖s‖ ^ (-(5 / 2) : ℝ) := by
        rw [← Real.rpow_sub_one hn.ne', ← Real.rpow_add hn]; norm_num
      rw [add_mul]
      nth_rewrite 1 [h1]
      rw [h2]; ring

end Complex
