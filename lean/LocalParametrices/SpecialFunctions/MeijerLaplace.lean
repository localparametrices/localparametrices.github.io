module

public import LocalParametrices.SpecialFunctions.GammaLaplace

/-!
# Laplace's method for the Meijer function `G^{q,0}_{0,q}`

* `meijerG_univ_eq_vertical`: for real `ℓ = log z` the loop can be replaced by a vertical line.
* `tendsto_meijerG_univ`: the leading asymptotics of `G` and of all its derivatives on the
  positive real axis, `G ~ (2π) ^ ((q - 1) / 2) / √q * z ^ γ * exp (-q z ^ (1 / q))`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace RiemannHilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Super-exponential decay of a product of Gamma functions, together with a cubic decay in the
vertical direction. -/
theorem exists_norm_prod_Gamma_le [Nonempty ι] (b : ι → ℝ) (c x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ |s.im| → s.re ≤ c →
      ‖(∏ j, Gamma (b j + s)) * exp (-s * x)‖ ≤ C / |s.im| ^ 3 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨C₀, hC₀, h0⟩ := exists_norm_Gamma_le_exp (b i + c) x 3 one_pos
  have h1 : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ |s.im| → s.re ≤ c → ‖Gamma (b j + s)‖ ≤ C := by
    intro j
    obtain ⟨C, hC, h2⟩ := exists_norm_Gamma_le_exp (b j + c) 0 0 one_pos
    exact ⟨C, hC, fun s h3 h4 ↦ by simpa using h2 (b j + s) (by simpa using h3) (by simpa using h4)⟩
  choose C hC h1 using h1
  refine ⟨(∏ j ∈ Finset.univ.erase i, C j) * C₀ * Real.exp (x * b i),
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ ↦ hC j) hC₀) (Real.exp_nonneg _),
    fun s h3 h4 ↦ ?_⟩
  have h5 := h0 (b i + s) (by simpa using h3) (by simpa using h4)
  simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add] at h5
  have h6 : ∏ j ∈ Finset.univ.erase i, ‖Gamma (b j + s)‖ ≤ ∏ j ∈ Finset.univ.erase i, C j :=
    Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ h1 j s h3 h4
  have h7 : ‖exp (-s * x)‖ = Real.exp (-(x * s.re)) := by
    rw [norm_exp]; simp; ring
  rw [norm_mul, norm_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), h7]
  calc _ ≤ (∏ j ∈ Finset.univ.erase i, C j) * (C₀ * Real.exp (x * (b i + s.re)) / |s.im| ^ 3) *
        Real.exp (-(x * s.re)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul h6 h5 (norm_nonneg _)
          (Finset.prod_nonneg fun j _ ↦ hC j)) (Real.exp_nonneg _)
    _ = (∏ j ∈ Finset.univ.erase i, C j) * C₀ *
        (Real.exp (x * (b i + s.re)) * Real.exp (-(x * s.re))) / |s.im| ^ 3 := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- The Mellin-Barnes integral along a vertical line, on the positive real axis. -/
theorem meijerG_univ_eq_vertical [Nonempty ι] (b : ι → ℝ) {c : ℝ} (hc : meijerBase b ≤ c)
    (x : ℝ) : meijerG b Finset.univ x =
      (2 * π : ℂ)⁻¹ * ∫ v : ℝ, (∏ j, Gamma (b j + (c + v * I))) * exp (-(c + v * I) * x) := by
  obtain ⟨c₀, h1, h2, h3⟩ := exists_isLoopKernel_meijerKernel b
  have hc' : c₀ < c := h1.trans_le hc
  have hK : ∀ s, meijerKernel b Finset.univ s = ∏ j, Gamma (b j + s) := fun s ↦ by
    simp [meijerKernel]
  set g : ℂ → ℂ := fun s ↦ meijerKernel b Finset.univ s * exp (-s * x)
  have hg : DifferentiableOn ℂ g (cutPlane c₀) := (h3 _).differentiableOn.mul (by fun_prop)
  obtain ⟨C, hC, h4⟩ := exists_norm_prod_Gamma_le b c x
  have hb : ∀ s : ℂ, 1 ≤ |s.im| → s.re ≤ c → ‖g s‖ ≤ C / |s.im| ^ 3 := fun s h5 h6 ↦ by
    simp only [g, hK]; exact h4 s h5 h6
  have hcont : Continuous fun v : ℝ ↦ g (c + v * I) := by
    refine hg.continuousOn.comp_continuous (by fun_prop) fun v ↦ ?_
    by_cases hv : v = 0
    · right; simpa [hv] using hc'
    · left; simpa using hv
  have hi : Integrable fun v : ℝ ↦ g (c + v * I) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine (integrable_inv_one_add_sq.const_mul (2 * (|M| + C))).mono' hcont.aestronglyMeasurable
      (.of_forall fun v ↦ ?_)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rcases le_total |v| 1 with hv | hv
    · have h5 := (hM v (abs_le.1 hv)).trans (le_abs_self M)
      have h6 : v ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg v) hv
      nlinarith [norm_nonneg (g (c + v * I)), abs_nonneg M]
    · have h5 := hb (c + v * I) (by simpa using hv) (by simp)
      have h6 : (c + v * I : ℂ).im = v := by simp
      rw [h6] at h5
      have h7 : C / |v| ^ 3 ≤ C / v ^ 2 := by
        rw [← sq_abs]
        gcongr
        · norm_num
      have h8 : 0 < v ^ 2 := by rw [← sq_abs]; positivity
      have h9 : (1 : ℝ) ≤ v ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hv
      calc _ ≤ C / v ^ 2 * (1 + v ^ 2) := by gcongr; exact h5.trans h7
        _ ≤ C / v ^ 2 * (v ^ 2 + v ^ 2) := by gcongr
        _ = 2 * C := by rw [← two_mul, mul_left_comm, div_mul_cancel₀ _ h8.ne']
        _ ≤ _ := by linarith [abs_nonneg M]
  have h5 := integral_loopPt_eq_vertical hg hc' hb ((h3 _).integrable hc' x) (hi.mul_const I)
  rw [meijerG, (h3 _).loopInt_eq h1 hc', loopInt]
  refine (congrArg _ h5).trans ?_
  rw [integral_mul_const]
  simp only [g, hK]
  generalize ∫ v : ℝ, (∏ j, Gamma (b j + (c + v * I))) * exp (-(c + v * I) * x) = A
  field_simp

/-- The sum of the exponents, `q γ = ∑ b j - (q - 1) / 2`. -/
noncomputable def meijerGamma (b : ι → ℝ) : ℝ := ∑ j, b j - ((Fintype.card ι : ℝ) - 1) / 2

/-- The constant `(2π) ^ ((q - 1) / 2) / √q`. -/
noncomputable def meijerConst (q : ℕ) : ℝ := √(2 * π) ^ (q - 1) / √q

omit [DecidableEq ι] in
theorem prod_gammaSaddle (b : ι → ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∏ j, gammaSaddle (b j) t y = √t * (exp (Fintype.card ι * t - meijerGamma b * Real.log t) *
      ((∏ j, Gamma (b j + (t + (√t * y : ℝ) * I))) *
        exp (-(t + (√t * y : ℝ) * I) * (Fintype.card ι * Real.log t : ℝ)))) := by
  have hs : (√t : ℂ) = exp (Real.log t / 2) := by
    rw [← ofReal_ofNat, ← ofReal_div, ← ofReal_exp, ← Real.log_sqrt ht.le,
      Real.exp_log (Real.sqrt_pos.2 ht)]
  have h1 : ∏ j, gammaSaddle (b j) t y = (∏ j, Gamma (b j + (t + √t * y * I))) *
      exp (∑ j, (t + (1 / 2 - b j) * Real.log t - (t + √t * y * I) * Real.log t)) := by
    rw [Complex.exp_sum, ← Finset.prod_mul_distrib]; rfl
  have h2 : exp (∑ j, (t + (1 / 2 - b j) * Real.log t - (t + √t * y * I) * Real.log t)) =
      √t * (exp (Fintype.card ι * t - meijerGamma b * Real.log t) *
        exp (-(t + √t * y * I) * (Fintype.card ι * Real.log t))) := by
    nth_rw 2 [hs]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      meijerGamma]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast; ring
  rw [h1, h2]
  push_cast; ring

theorem normalized_meijerG_eq [Nonempty ι] (b : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (ht' : meijerBase b ≤ t) :
    exp (Fintype.card ι * t - meijerGamma b * Real.log t) *
      meijerG b Finset.univ (Fintype.card ι * Real.log t : ℝ) =
        (2 * π : ℂ)⁻¹ * ∫ y : ℝ, ∏ j, gammaSaddle (b j) t y := by
  have hs := Real.sqrt_pos.2 ht
  simp only [prod_gammaSaddle b ht]
  rw [integral_const_mul, integral_const_mul, meijerG_univ_eq_vertical b ht',
    Measure.integral_comp_mul_left (fun v : ℝ ↦ (∏ j, Gamma (b j + (t + v * I))) *
      exp (-(t + v * I) * (Fintype.card ι * Real.log t : ℝ))) (√t),
    abs_of_pos (inv_pos.2 hs), real_smul, ofReal_inv]
  have : (√t : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  generalize ∫ v : ℝ, (∏ j, Gamma (b j + (t + v * I))) *
    exp (-(t + v * I) * (Fintype.card ι * Real.log t : ℝ)) = A
  field_simp

private theorem tendsto_meijerG_univ_aux [Nonempty ι] (b : ι → ℝ) :
    Tendsto (fun t : ℝ ↦ exp (Fintype.card ι * t - meijerGamma b * Real.log t) *
      meijerG b Finset.univ (Fintype.card ι * Real.log t : ℝ)) atTop
      (𝓝 (meijerConst (Fintype.card ι))) := by
  set q := Fintype.card ι
  have hq : 0 < q := Fintype.card_pos
  choose C T hC hT h1 using fun j ↦ exists_norm_gammaSaddle_le (b j)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi : Nonempty ι := ⟨i⟩
  -- dominated convergence
  have h2 : Tendsto (fun t : ℝ ↦ ∫ y : ℝ, ∏ j, gammaSaddle (b j) t y) atTop
      (𝓝 (∫ y : ℝ, ∏ _j : ι, (√(2 * π) * exp (-y ^ 2 / 2) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ (∏ j, C j) * (1 + y ^ 2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul _)
      (.of_forall fun y ↦ tendsto_finsetProd _ fun j _ ↦ tendsto_gammaSaddle (b j) y)
    · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (meijerBase b)] with t ht ht'
      refine Continuous.aestronglyMeasurable (continuous_finsetProd _ fun j _ ↦ ?_)
      unfold gammaSaddle
      refine Continuous.mul (continuous_iff_continuousAt.2 fun y ↦ ?_) (by fun_prop)
      refine ContinuousAt.comp (g := Gamma) (differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt
        (by fun_prop)
      have h3 := congrArg re hm
      simp at h3
      have := m.cast_nonneg (α := ℝ)
      linarith [neg_lt_meijerBase b j]
    · have h3 : ∀ᶠ t : ℝ in atTop, ∀ j, T j ≤ t := eventually_all.2 fun j ↦ eventually_ge_atTop _
      filter_upwards [h3] with t ht
      refine .of_forall fun y ↦ ?_
      have h4 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])
      have h5 : ∀ j ∈ Finset.univ.erase i, ‖gammaSaddle (b j) t y‖ ≤ C j := fun j _ ↦
        (h1 j t (ht j) y).trans (mul_le_of_le_one_right (hC j) h4)
      rw [norm_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
        ← Finset.prod_erase_mul _ C (Finset.mem_univ i), mul_assoc]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) h5) (h1 i t (ht i) y)
        (norm_nonneg _) (Finset.prod_nonneg fun j _ ↦ hC j)
  -- the Gaussian integral
  have h3 : ∫ y : ℝ, ∏ _j : ι, (√(2 * π) * exp (-y ^ 2 / 2) : ℂ) =
      (√(2 * π) ^ q * √(π / (q / 2)) : ℝ) := by
    have e : ∀ y : ℝ, ∏ _j : ι, (√(2 * π) * exp (-y ^ 2 / 2) : ℂ) =
        ((√(2 * π) ^ q * Real.exp (-(q / 2) * y ^ 2) : ℝ) : ℂ) := fun y ↦ by
      rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Complex.exp_natCast_mul,
        show Fintype.card ι = q from rfl]
      push_cast; ring_nf
    simp only [e]
    rw [integral_complex_ofReal, integral_const_mul, integral_gaussian]
  have h4 := h2.const_mul (2 * π : ℂ)⁻¹
  have h5 : (2 * π : ℂ)⁻¹ * ∫ y : ℝ, ∏ _j : ι, (√(2 * π) * exp (-y ^ 2 / 2) : ℂ) =
      meijerConst q := by
    rw [h3]
    have h6 : √(π / (q / 2)) = √(2 * π) / √q := by
      rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp
    have h7 : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
    have h8 : (2 * π)⁻¹ * (√(2 * π) ^ q * √(π / (q / 2))) = meijerConst q := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      rw [h6, meijerConst, hm, Nat.succ_sub_one, pow_succ]
      calc _ = (2 * π)⁻¹ * (√(2 * π) * √(2 * π)) * (√(2 * π) ^ m / √((m.succ : ℕ) : ℝ)) := by ring
        _ = _ := by rw [h7, inv_mul_cancel₀ (by positivity), one_mul]
    exact_mod_cast h8
  rw [h5] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (meijerBase b)] with t ht ht'
  exact (normalized_meijerG_eq b ht ht').symm

/-- The derivative in terms of the function with one parameter increased by one. -/
theorem deriv_meijerG_univ [Nonempty ι] (b : ι → ℝ) (i : ι) (ℓ : ℂ) :
    deriv (meijerG b Finset.univ) ℓ = b i * meijerG b Finset.univ ℓ -
      meijerG (Function.update b i (b i + 1)) Finset.univ ℓ := by
  obtain ⟨c₀, h1, h2, h3⟩ := exists_isLoopKernel_meijerKernel b
  set b' := Function.update b i (b i + 1)
  have h4 : ∀ j, -b' j ≤ c₀ := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [b', Function.update_self]; linarith [h2 j]
    · simp only [b', Function.update_of_ne hj]; exact h2 j
  have h5 : IsLoopKernel c₀ (meijerKernel b' Finset.univ) :=
    isLoopKernel_meijerKernel fun j _ ↦ h4 j
  have e : EqOn (fun s ↦ eulerFactor [b i] s * meijerKernel b Finset.univ s)
      (fun s ↦ -1 * meijerKernel b' Finset.univ s) (cutPlane c₀) := by
    intro s hs
    simp only [meijerKernel, Finset.mem_univ, ite_true, eulerFactor, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j ↦ Gamma (b' j + s)) (Finset.mem_univ i)]
    have h6 : ∏ j ∈ Finset.univ.erase i, Gamma (b' j + s) =
        ∏ j ∈ Finset.univ.erase i, Gamma (b j + s) := Finset.prod_congr rfl fun j hj ↦ by
      simp only [b', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h7 := Gamma_add_one (b i + s) (by simpa using add_ne_neg_of_mem_cutPlane (h2 i) hs 0)
    rw [h6, show ((b' i : ℝ) : ℂ) + s = b i + s + 1 by simp [b']; ring, h7]
    ring
  obtain ⟨c₁, h8, h9, _⟩ := exists_isLoopKernel_meijerKernel b'
  have h10 := congrFun (eulerProd_meijerG_eq b Finset.univ [b i]) ℓ
  rw [IsLoopKernel.loopInt_congr h1 e, loopInt_const_mul,
    h5.loopInt_eq h1 (c' := max (meijerBase b) (meijerBase b')) (h1.trans_le (le_max_left _ _)),
    ← (isLoopKernel_meijerKernel fun j _ ↦ h9 j).loopInt_eq h8 (h8.trans_le (le_max_right _ _)),
    eulerProd_cons, eulerProd_nil, eulerOp] at h10
  rw [meijerG, meijerG]
  rw [meijerG] at h10
  linear_combination h10

omit [DecidableEq ι] in
theorem meijerGamma_update [DecidableEq ι] (b : ι → ℝ) (i : ι) :
    meijerGamma (Function.update b i (b i + 1)) = meijerGamma b + 1 := by
  rw [meijerGamma, meijerGamma, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ b (Finset.mem_univ i), Function.update_self,
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
  ring

theorem iteratedDeriv_meijerG_succ [Nonempty ι] (b : ι → ℝ) (i : ι) (m : ℕ) (ℓ : ℂ) :
    iteratedDeriv (m + 1) (meijerG b Finset.univ) ℓ =
      b i * iteratedDeriv m (meijerG b Finset.univ) ℓ -
        iteratedDeriv m (meijerG (Function.update b i (b i + 1)) Finset.univ) ℓ := by
  have h1 := (differentiable_meijerG b Finset.univ).contDiff (n := m)
  have h2 := (differentiable_meijerG (Function.update b i (b i + 1)) Finset.univ).contDiff (n := m)
  rw [iteratedDeriv_succ', funext (deriv_meijerG_univ b i),
    iteratedDeriv_fun_sub (contDiff_const.mul h1).contDiffAt h2.contDiffAt,
    iteratedDeriv_const_mul_field]

/-- **The leading asymptotics of `G^{q,0}_{0,q}` on the positive real axis**, with all
derivatives. -/
theorem tendsto_meijerG_univ [Nonempty ι] (b : ι → ℝ) (m : ℕ) :
    Tendsto (fun t : ℝ ↦ exp (Fintype.card ι * t - meijerGamma b * Real.log t) *
      iteratedDeriv m (meijerG b Finset.univ) (Fintype.card ι * Real.log t : ℝ) / (-t) ^ m) atTop
      (𝓝 (meijerConst (Fintype.card ι))) := by
  induction m generalizing b with
  | zero => simpa using tendsto_meijerG_univ_aux b
  | succ m ih =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h1 : Tendsto (fun t : ℝ ↦ (((-t)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) := by
      refine (continuous_ofReal.tendsto _).comp ?_
      simpa only [inv_neg, neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    have h2 := ((h1.const_mul (b i : ℂ)).mul (ih b)).add (ih (Function.update b i (b i + 1)))
    rw [ofReal_zero, mul_zero, zero_mul, zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have h3 : exp (Fintype.card ι * t - meijerGamma (Function.update b i (b i + 1)) *
        Real.log t) = exp (Fintype.card ι * t - meijerGamma b * Real.log t) / t := by
      have h4 : exp (Real.log t : ℂ) = t := by rw [← ofReal_exp, Real.exp_log ht]
      have h5 : exp (Fintype.card ι * t - meijerGamma (Function.update b i (b i + 1)) *
          Real.log t) * exp (Real.log t : ℂ) =
          exp (Fintype.card ι * t - meijerGamma b * Real.log t) := by
        rw [← Complex.exp_add, meijerGamma_update]
        push_cast; ring_nf
      rw [eq_div_iff ht', ← h5, h4]
    rw [h3, iteratedDeriv_meijerG_succ b i]
    generalize iteratedDeriv m (meijerG b Finset.univ) _ = A
    generalize iteratedDeriv m (meijerG (Function.update b i (b i + 1)) Finset.univ) _ = B
    generalize exp (Fintype.card ι * t - meijerGamma b * Real.log t) = E
    have h5 : (-t : ℂ) ^ m ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 ht')
    rw [pow_succ]
    push_cast
    generalize (-t : ℂ) ^ m = P at *
    field_simp
    ring

end RiemannHilbert
