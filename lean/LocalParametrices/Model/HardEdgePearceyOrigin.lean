module

public import LocalParametrices.Model.HardEdgePearceyInfinity

/-!
# Chapter 22: the behaviour at the origin

* `exists_hepP_origin_le`: `p₀ = O (ζ ^ min (β, 0) log ζ)`.
* `exists_hepP_sub_origin_le`: `p₀ (ζ) - p₀ (ζ e^(2 π i)) = O (ζ ^ β)`.
* `hpPsi_localBehavior`: the explicit solution satisfies the condition at the origin.
* `hp_admissible`: the model problem is admissible, for every real `α`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics MeasureTheory
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### Bounds of the integrals -/

theorem norm_hepM_le {β σ : ℝ} {ζ b a : ℂ} {K : ℝ}
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖hepF β σ ζ (b + x * (a - b))‖ ≤ K) :
    ‖hepM β σ ζ b a‖ ≤ K * ‖a - b‖ := by
  have h1 : hepM β σ ζ b a = ∫ x in (0 : ℝ)..1, (a - b) * hepF β σ ζ (b + x * (a - b)) := by
    simp [hepM, starPrimitive]
  rw [h1]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := K * ‖a - b‖) (f := fun x : ℝ ↦ (a - b) * hepF β σ ζ (b + x * (a - b))) fun x hx ↦ by
      rw [uIoc_of_le zero_le_one] at hx
      rw [norm_mul, mul_comm]
      gcongr
      exact h x hx.1.le hx.2
  simpa using h2

/-- The integrand between `ζ` and `1`. -/
theorem norm_hepF_le_of_re (β σ : ℝ) {ℓ v : ℂ} (h1 : ℓ.re ≤ v.re) (h2 : v.re ≤ 0) :
    ‖hepF β σ (exp ℓ) v‖ ≤ Real.exp (2 + |σ|) * Real.exp (β * v.re) := by
  rw [hepF, norm_exp, ← Real.exp_add, Real.exp_le_exp, sub_re, add_re, sub_re, re_ofReal_mul]
  have a1 : ‖exp v‖ ≤ 1 := by rw [norm_exp, Real.exp_le_one_iff]; exact h2
  have a2 : -(exp (2 * v) / 2).re ≤ 1 := by
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ?_)
    rw [two_mul, exp_add, norm_div, norm_mul, norm_ofNat]
    nlinarith [norm_nonneg (exp v)]
  have a3 : ((σ : ℂ) * exp v).re ≤ |σ| := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) a1
  have a4 : -(exp ℓ * exp (-v)).re ≤ 1 := by
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ?_)
    rw [← exp_add, norm_exp, Real.exp_le_one_iff, add_re, neg_re]; linarith
  linarith

theorem exists_hepL_le (β σ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℂ, ℓ.re ≤ 0 →
    ‖hepL β σ ℓ‖ ≤ C * Real.exp (β * ℓ.re) := by
  obtain ⟨C, hC, h⟩ := exists_hepF_left_le β σ 0
  refine ⟨C, hC, fun ℓ hℓ ↦ ?_⟩
  have h1 := norm_integral_le_of_norm_le (hep_integrable_bound (C * Real.exp (β * ℓ.re)))
    (f := fun y : ℝ ↦ hepF β σ (exp ℓ) (ℓ - y)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact h ℓ hℓ y (le_of_lt hy))
  rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at h1
  exact h1

theorem exists_hepR_le (β σ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖hepR β σ ζ 0‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun ζ ↦ hepR β σ ζ 0) fun ζ _ ↦
      (hasDerivAt_hepR β σ ζ (a := 0) rfl (by simp)).continuousAt.continuousWithinAt
  exact ⟨max C 0, le_max_right _ _, fun ζ hζ ↦ (hC ζ (by simpa using hζ)).trans (le_max_left _ _)⟩

/-- **The recessive solution at the origin.** -/
theorem exists_hepP_origin_le (β σ B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℂ, ℓ.re ≤ 0 → |ℓ.im| ≤ B →
    ‖hepP β σ ℓ‖ ≤ C * (Real.exp (min 0 β * ℓ.re) * (1 + |ℓ.re|)) := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_hepL_le β σ
  obtain ⟨C₂, h₂, H₂⟩ := exists_hepR_le β σ
  refine ⟨C₁ + Real.exp (2 + |σ|) * (1 + |B|) + C₂, by positivity, fun ℓ hℓ hB ↦ ?_⟩
  set E := Real.exp (min 0 β * ℓ.re)
  have e1 : 1 ≤ E := Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (min_le_left _ _) hℓ)
  have e2 : Real.exp (β * ℓ.re) ≤ E :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right (min_le_right _ _) hℓ)
  have e3 : 1 ≤ 1 + |ℓ.re| := by linarith [abs_nonneg ℓ.re]
  have a1 : ‖hepL β σ ℓ‖ ≤ C₁ * (E * (1 + |ℓ.re|)) := by
    refine (H₁ ℓ hℓ).trans ?_
    gcongr
    exact e2.trans (le_mul_of_one_le_right (by positivity) e3)
  have a2 : ‖hepR β σ (exp ℓ) 0‖ ≤ C₂ * (E * (1 + |ℓ.re|)) := by
    refine (H₂ _ (by rw [norm_exp, Real.exp_le_one_iff]; exact hℓ)).trans ?_
    exact le_mul_of_one_le_right h₂ (one_le_mul_of_one_le_of_one_le e1 e3)
  have a3 : ‖hepM β σ (exp ℓ) ℓ 0‖ ≤ Real.exp (2 + |σ|) * E * ‖0 - ℓ‖ := by
    refine norm_hepM_le fun x h0 h1 ↦ ?_
    have hre : (ℓ + x * (0 - ℓ)).re = (1 - x) * ℓ.re := by
      rw [add_re, re_ofReal_mul, zero_sub, neg_re]; ring
    refine (norm_hepF_le_of_re β σ (by rw [hre]; nlinarith) (by rw [hre]; nlinarith)).trans ?_
    rw [hre]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    rcases le_total 0 β with h | h
    · rw [min_eq_left h, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos h (mul_nonpos_of_nonneg_of_nonpos (by linarith) hℓ)
    · rw [min_eq_right h]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h hℓ]
  have a4 : ‖0 - ℓ‖ ≤ (1 + |B|) * (1 + |ℓ.re|) := by
    rw [zero_sub, norm_neg]
    refine (norm_le_abs_re_add_abs_im ℓ).trans ?_
    have := hB.trans (le_abs_self B)
    nlinarith [mul_nonneg (abs_nonneg B) (abs_nonneg ℓ.re)]
  rw [hepP]
  refine (norm_add₃_le).trans ?_
  calc _ ≤ C₁ * (E * (1 + |ℓ.re|)) + Real.exp (2 + |σ|) * E * ((1 + |B|) * (1 + |ℓ.re|)) +
        C₂ * (E * (1 + |ℓ.re|)) := by gcongr; exact a3.trans (by gcongr)
    _ = _ := by ring

/-- **The difference of two branches of the recessive solution.** -/
theorem exists_hepP_sub_origin_le (β σ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℂ, ℓ.re ≤ 0 →
    ‖hepP β σ ℓ - hepP β σ (ℓ + 2 * π * I)‖ ≤ C * Real.exp (β * ℓ.re) := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_hepL_le β σ
  refine ⟨C₁ + C₁ + Real.exp (2 + |σ|) * (2 * π), by positivity, fun ℓ hℓ ↦ ?_⟩
  have h0 : exp (ℓ + 2 * π * I) = exp ℓ := by rw [exp_add, exp_two_pi_mul_I, mul_one]
  have hre : (ℓ + 2 * π * I).re = ℓ.re := by simp
  have e : hepP β σ ℓ - hepP β σ (ℓ + 2 * π * I) = hepL β σ ℓ - hepL β σ (ℓ + 2 * π * I) +
      hepM β σ (exp ℓ) ℓ (ℓ + 2 * π * I) := by
    obtain ⟨g, hg⟩ := exists_primitive (differentiable_hepF β σ (exp ℓ))
    rw [hepP, hepP, h0, hepM_eq_sub hg, hepM_eq_sub hg, hepM_eq_sub hg]; ring
  have a1 := H₁ ℓ hℓ
  have a2 := H₁ (ℓ + 2 * π * I) (by rw [hre]; exact hℓ)
  rw [hre] at a2
  have a3 : ‖hepM β σ (exp ℓ) ℓ (ℓ + 2 * π * I)‖ ≤
      Real.exp (2 + |σ|) * Real.exp (β * ℓ.re) * ‖ℓ + 2 * π * I - ℓ‖ := by
    refine norm_hepM_le fun x _ _ ↦ ?_
    have hv : (ℓ + x * (ℓ + 2 * π * I - ℓ)).re = ℓ.re := by
      rw [add_re, re_ofReal_mul, add_sub_cancel_left]; simp
    have := norm_hepF_le_of_re β σ (ℓ := ℓ) (v := ℓ + x * (ℓ + 2 * π * I - ℓ))
      hv.ge (hv.le.trans hℓ)
    rwa [hv] at this
  have a4 : ‖ℓ + 2 * π * I - ℓ‖ = 2 * π := by
    rw [add_sub_cancel_left]; simp [abs_of_pos Real.pi_pos]
  rw [a4] at a3
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  linarith

/-! ### The local condition -/

/-- In all three sectors `Ψ K` is given by the frame `p₀, p_u, p_l`. -/
theorem hpW_mul_K (α σ : ℝ) (k : Fin 3) (ℓ : ℂ) : hpW α σ k ℓ * hpK k = hpW α σ 1 ℓ := by
  fin_cases k
  · exact (hpW_J3 α σ ℓ).symm
  · exact Matrix.mul_one _
  · change hpW α σ 2 ℓ * !![1, 1, 0; 0, 1, 0; 0, 0, 1] = _
    rw [hpW_J1, Matrix.mul_assoc]
    have : hpJ1 * !![1, 1, 0; 0, 1, 0; 0, 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hpJ1, Matrix.mul_apply, Fin.sum_univ_three]
    rw [this, Matrix.mul_one]

theorem exists_hpFactor_le (α σ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : ℂ, ζ ≠ 0 →
    ‖hpFactor α σ (log ζ)‖ = C * ‖ζ‖ ^ ((2 - α) / 3) := by
  refine ⟨‖(exp (-(I * π / 6)) * √(2 * π) * Real.exp (σ ^ 2 / 6))⁻¹‖, norm_nonneg _,
    fun ζ hζ ↦ ?_⟩
  rw [hpFactor, div_eq_inv_mul, norm_mul, norm_exp, show (2 - (α : ℂ)) / 3 =
    (((2 - α) / 3 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul, log_re,
    Real.rpow_def_of_pos (norm_pos_iff.2 hζ), mul_comm (Real.log _)]

theorem hpK_bounds {α σ : ℝ} {l : Filter ℂ} (hl : l ≤ 𝓝[≠] 0) (i : Fin 3) :
    ((fun ζ ↦ hpW α σ 1 (log ζ) i 0) =O[l]
      fun ζ ↦ ‖ζ‖ ^ ((2 - α) / 3 + min 0 (α - 2)) * (1 + |Real.log ‖ζ‖|)) ∧
    ((fun ζ ↦ hpW α σ 1 (log ζ) i 1) =O[l] fun ζ ↦ ‖ζ‖ ^ ((2 - α) / 3)) ∧
    ((fun ζ ↦ hpW α σ 1 (log ζ) i 2) =O[l] fun ζ ↦ ‖ζ‖ ^ ((2 - α) / 3)) ∧
    (fun ζ ↦ (1 - exp (2 * π * I * α)) * hpW α σ 1 (log ζ) i 0 - hpW α σ 1 (log ζ) i 1 +
      exp (2 * π * I * α) * hpW α σ 1 (log ζ) i 2) =O[l] fun ζ ↦ ‖ζ‖ ^ (2 * (α - 2) / 3) := by
  obtain ⟨F, hF, hF'⟩ := exists_hpFactor_le α σ
  have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := hl self_mem_nhdsWithin
  have h1 : ∀ᶠ ζ in l, ‖ζ‖ ≤ 1 := eventually_norm_le_one hl
  have hi : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
  have hs : ∀ n : ℕ, ‖((-1 : ℂ)) ^ n‖ = 1 := fun n ↦ by rw [norm_pow, norm_neg, norm_one, one_pow]
  have hre : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → (log ζ).re ≤ 0 := fun ζ hz hz1 ↦ by
    rw [log_re]; exact Real.log_nonpos (norm_nonneg _) hz1
  have hpw : ∀ ζ : ℂ, ζ ≠ 0 → ∀ c : ℝ, Real.exp (c * (log ζ).re) = ‖ζ‖ ^ c := fun ζ hz c ↦ by
    rw [Real.rpow_def_of_pos (norm_pos_iff.2 hz), log_re, mul_comm]
  -- the entire solutions
  have hV : ∀ a : ℂ, a.re = 0 → exp (2 * a) = 1 → (fun ζ ↦ hpFactor α σ (log ζ) *
      ((-1) ^ (i : ℕ) * hepV (α - (i : ℕ)) σ a (exp (log ζ)))) =O[l]
        fun ζ ↦ ‖ζ‖ ^ ((2 - α) / 3) := fun a ha ha2 ↦ by
    have hd := differentiable_hepV (α - (i : ℕ)) σ ha ha2
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hd.continuous.continuousOn
    refine .of_bound (F * C) ?_
    filter_upwards [h0, h1] with ζ hz hz1
    rw [norm_mul, norm_mul, hs, one_mul, hF' ζ hz, exp_log hz, Real.norm_of_nonneg (by positivity)]
    have := hC ζ (by simpa using hz1)
    calc _ ≤ F * ‖ζ‖ ^ ((2 - α) / 3) * C := by gcongr
      _ = _ := by ring
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := hp_shift_facts
  refine ⟨?_, hV _ r1 r2, hV _ r3 r4, ?_⟩
  · obtain ⟨C, hC, h⟩ := exists_hepP_origin_le (α - (i : ℕ)) σ π
    refine .of_bound (F * C) ?_
    filter_upwards [h0, h1] with ζ hz hz1
    change ‖hpFactor α σ (log ζ) * ((-1) ^ (i : ℕ) * hepP (α - (i : ℕ)) σ (log ζ))‖ ≤ _
    have h2 := h (log ζ) (hre ζ hz hz1) (by rw [log_im]; exact abs_arg_le_pi ζ)
    have h3 : Real.exp (min 0 (α - (i : ℕ)) * (log ζ).re) ≤ ‖ζ‖ ^ min 0 (α - 2) := by
      rw [← hpw ζ hz, Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_right (min_le_min le_rfl (by linarith)) (hre ζ hz hz1)
    rw [norm_mul, norm_mul, hs, one_mul, hF' ζ hz, Real.norm_of_nonneg (by positivity),
      Real.rpow_add (norm_pos_iff.2 hz)]
    rw [log_re] at h2 h3
    calc _ ≤ F * ‖ζ‖ ^ ((2 - α) / 3) *
          (C * (‖ζ‖ ^ min 0 (α - 2) * (1 + |Real.log ‖ζ‖|))) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = _ := by ring
  · obtain ⟨C, hC, h⟩ := exists_hepP_sub_origin_le (α - (i : ℕ)) σ
    refine .of_bound (F * C) ?_
    filter_upwards [h0, h1] with ζ hz hz1
    have hq : exp (2 * π * I * ((α - (i : ℕ) : ℝ) : ℂ)) = exp (2 * π * I * α) := by
      have := congrArg (·⁻¹) (exp_two_pi_sub_nat α i)
      simpa only [exp_neg, inv_inv] using this
    have h4 := hepP_add_two_pi (α - (i : ℕ)) σ (log ζ)
    rw [hq] at h4
    have e : (1 - exp (2 * π * I * α)) * hpW α σ 1 (log ζ) i 0 - hpW α σ 1 (log ζ) i 1 +
        exp (2 * π * I * α) * hpW α σ 1 (log ζ) i 2 = hpFactor α σ (log ζ) * ((-1) ^ (i : ℕ) *
          (hepP (α - (i : ℕ)) σ (log ζ) - hepP (α - (i : ℕ)) σ (log ζ + 2 * π * I))) := by
      rw [h4]
      change (1 - _) * (_ * (_ * hepP _ σ _)) - _ * (_ * hepV _ σ (π * I) _) +
        _ * (_ * (_ * hepV _ σ (-(π * I)) _)) = _
      ring
    have h2 := h (log ζ) (hre ζ hz hz1)
    have h3 : Real.exp ((α - (i : ℕ)) * (log ζ).re) ≤ ‖ζ‖ ^ (α - 2) := by
      rw [← hpw ζ hz, Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_right (by linarith) (hre ζ hz hz1)
    rw [e, norm_mul, norm_mul, hs, one_mul, hF' ζ hz, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ F * ‖ζ‖ ^ ((2 - α) / 3) * (C * ‖ζ‖ ^ (α - 2)) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = F * C * (‖ζ‖ ^ ((2 - α) / 3) * ‖ζ‖ ^ (α - 2)) := by ring
      _ = _ := by rw [← Real.rpow_add (norm_pos_iff.2 hz)]; congr 2; ring

theorem hpPsi_mul_K {α σ : ℝ} {k : Fin 3} {ζ : ℂ}
    (h : ζ ∈ sector (sectorLo (meijerAngle (π / 3)) k) (meijerAngle (π / 3) k)) :
    hpPsi α σ ζ * hpK k = (hpC0 α σ)⁻¹ * hpW α σ 1 (log ζ) := by
  rw [hpPsi_eq h, Matrix.mul_assoc, hpW_mul_K]

/-- **The behaviour of the solution at the origin.** -/
theorem hpPsi_localBehavior (α σ : ℝ) : (hpRHP α σ).localBehavior (hpPsi α σ) := by
  intro k i
  have hl := nhdsWithin_sector_le (sectorLo (meijerAngle (π / 3)) k) (meijerAngle (π / 3) k)
  have he : ∀ m, (fun ζ ↦ ((hpC0 α σ)⁻¹ * hpW α σ 1 (log ζ)) i m) =ᶠ[𝓝[sector (sectorLo
      (meijerAngle (π / 3)) k) (meijerAngle (π / 3) k)] 0]
        fun ζ ↦ (hpPsi α σ ζ * hpK k) i m := fun m ↦ by
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [hpPsi_mul_K hζ]
  have hb := fun j ↦ hpK_bounds (α := α) (σ := σ) hl j
  refine ⟨.congr' ?_ (he 0) .rfl, .congr' ?_ (he 1) .rfl, .congr' ?_ (he 2) .rfl, fun _ ↦ ?_⟩
  · simp only [Matrix.mul_apply]
    exact .fun_sum fun j _ ↦ (hb j).1.const_mul_left _
  · simp only [Matrix.mul_apply]
    exact .fun_sum fun j _ ↦ (hb j).2.1.const_mul_left _
  · simp only [Matrix.mul_apply]
    exact .fun_sum fun j _ ↦ (hb j).2.2.1.const_mul_left _
  · have h2 : (fun ζ ↦ ∑ j, (hpC0 α σ)⁻¹ i j * ((1 - exp (2 * π * I * α)) * hpW α σ 1 (log ζ) j 0 -
        hpW α σ 1 (log ζ) j 1 + exp (2 * π * I * α) * hpW α σ 1 (log ζ) j 2))
        =O[𝓝[sector (sectorLo (meijerAngle (π / 3)) k) (meijerAngle (π / 3) k)] 0]
          fun ζ ↦ ‖ζ‖ ^ (2 * (α - 2) / 3) :=
      .fun_sum fun j _ ↦ (hb j).2.2.2.const_mul_left _
    refine h2.congr' ?_ .rfl
    filter_upwards [he 0, he 1, he 2] with ζ e0 e1 e2
    rw [← e0, ← e1, ← e2]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    ring

/-! ### The model problem is admissible -/

/-- A change of the columns after which their exponents add up to zero. -/
theorem exists_hp_columns (α σ : ℝ) : ∃ (M : Matrix (Fin 3) (Fin 3) ℂ) (e : Fin 3 → ℝ),
    M.det = 1 ∧ ∑ m, e m = 0 ∧ ∀ Ψ, (hpRHP α σ).localBehavior Ψ → ∀ k i m : Fin 3,
      IsAlmostO (𝓝[sector (sectorLo (meijerAngle (π / 3)) k) (meijerAngle (π / 3) k)] 0) (e m)
        fun ζ ↦ (Ψ ζ * (hpK k * M)) i m := by
  have hpow : ∀ {l : Filter ℂ} {s : ℝ} {F : ℂ → ℂ}, l ≤ 𝓝[≠] 0 → F =O[l] (fun ζ ↦ ‖ζ‖ ^ s) →
      IsAlmostO l s F := fun hl h ↦ isAlmostO_of_isBigO hl (n := 0) (by simpa using h)
  rcases le_or_gt α 2 with hα | hα
  · refine ⟨1, ![(2 - α) / 3 + (α - 2), (2 - α) / 3, (2 - α) / 3], Matrix.det_one, ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      change (2 - α) / 3 + (α - 2) + (2 - α) / 3 + (2 - α) / 3 = 0
      ring
    · intro Ψ hΨ k i m
      have hl := nhdsWithin_sector_le (sectorLo (meijerAngle (π / 3)) k) (meijerAngle (π / 3) k)
      obtain ⟨h1, h2, h3, -⟩ := hΨ k i
      rw [Matrix.mul_one]
      fin_cases m
      · rw [min_eq_right (by linarith)] at h1
        exact isAlmostO_of_isBigO hl (n := 1) (by simpa using h1)
      · exact hpow hl h2
      · exact hpow hl h3
  · refine ⟨!![1, -(1 - exp (2 * π * I * α)), 0; 0, 1, 0; 0, -exp (2 * π * I * α), 1],
      ![(2 - α) / 3, 2 * (α - 2) / 3, (2 - α) / 3], by simp [Matrix.det_fin_three], ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      change (2 - α) / 3 + 2 * (α - 2) / 3 + (2 - α) / 3 = 0
      ring
    · intro Ψ hΨ k i m
      have hl := nhdsWithin_sector_le (sectorLo (meijerAngle (π / 3)) k) (meijerAngle (π / 3) k)
      obtain ⟨h1, h2, h3, h4⟩ := hΨ k i
      simp only [← Matrix.mul_assoc, Matrix.mul_apply (M := Ψ _ * hpK k), Fin.sum_univ_three]
      fin_cases m
      · rw [min_eq_left (by linarith), add_zero] at h1
        refine (isAlmostO_of_isBigO hl (n := 1) (by simpa using h1)).congr' (.of_forall fun z ↦ ?_)
        simp
      · refine ((hpow hl (h4 hα)).const_mul (-1)).congr' (.of_forall fun z ↦ ?_)
        simp; ring
      · refine (hpow hl h3).congr' (.of_forall fun z ↦ ?_)
        simp

theorem hp_isLittleO_of_sectors {α σ : ℝ} {E : Type*} [NormedAddCommGroup E] {F : ℂ → E}
    {g : ℂ → ℂ} (h : ∀ k, F =o[𝓝[sector (sectorLo (meijerAngle (π / 3)) k)
      (meijerAngle (π / 3) k)] 0] g) : F =o[𝓝[(hpRHP α σ).contourᶜ] 0] g := by
  refine isLittleO_iff.2 fun c hc ↦ ?_
  have h2 : ∀ k, ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ sector (sectorLo (meijerAngle (π / 3)) k)
      (meijerAngle (π / 3) k) → ‖F z‖ ≤ c * ‖g z‖ :=
    fun k ↦ eventually_nhdsWithin_iff.1 (isLittleO_iff.1 (h k) hc)
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [eventually_all.2 h2] with z hz hzc
  obtain ⟨h3, k, h4⟩ := hp_isSectorAngles.exists_sector (fun _ ↦ rfl) hzc
  exact hz k ⟨h3, h4⟩

/-- **The model problem is admissible**, for every real `α`. Hence every solution has determinant
one, and there is at most one solution. -/
theorem hp_admissible (α σ : ℝ) : (hpRHP α σ).Admissible where
  disjoint := hp_isSectorAngles.disjoint
  det_jump k _ _ := det_hpJump α k
  det_factor := by
    filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
    change (1 : Matrix (Fin 3) (Fin 3) ℂ).det * (hpD z * hpL α * hpE σ z).det = 1
    rw [Matrix.det_one, one_mul, det_hpRight α σ hz]
  tendsto_expansion := tendsto_const_nhds
  decay_pos := one_pos
  isLittleO_leftFactor := by
    change (fun _ : ℂ ↦ ‖(1 : Matrix (Fin 3) (Fin 3) ℂ)‖ * ‖(1 : Matrix (Fin 3) (Fin 3) ℂ)⁻¹‖)
      =o[_] fun z : ℂ ↦ ‖z‖ ^ (1 : ℝ)
    simp only [Real.rpow_one]
    refine isLittleO_const_left.2 (Or.inr ?_)
    simp only [Function.comp_def, norm_norm]
    exact tendsto_norm_cobounded_atTop.mono_left inf_le_left
  weak_det Ψ hΨ := by
    rw [hp_basePoints]
    rintro _ rfl
    have := mem_closure_iff_nhdsWithin_neBot.1 (((hpRHP α σ).isPiecewiseLinear
      hp_isSectorAngles.disjoint).dense_compl 0)
    refine .of_isLittleO ?_
    simp only [sub_zero]
    refine hp_isLittleO_of_sectors fun k ↦ ?_
    obtain ⟨M, e, hM, he, h⟩ := exists_hp_columns α σ
    have hl := nhdsWithin_sector_le (sectorLo (meijerAngle (π / 3)) k) (meijerAngle (π / 3) k)
    have h2 := IsAlmostO.det hl (h Ψ hΨ k)
    rw [he] at h2
    refine (h2.isLittleO_inv hl (by norm_num)).congr_left fun z ↦ ?_
    rw [Matrix.det_mul, Matrix.det_mul, det_hpK, hM, mul_one, mul_one]
  weak_mul_adjugate Ψ Ψ' hΨ hΨ' := by
    rw [hp_basePoints]
    rintro _ rfl
    have := mem_closure_iff_nhdsWithin_neBot.1 (((hpRHP α σ).isPiecewiseLinear
      hp_isSectorAngles.disjoint).dense_compl 0)
    refine .of_isLittleO ?_
    simp only [sub_zero]
    refine hp_isLittleO_of_sectors fun k ↦ ?_
    obtain ⟨M, e, hM, he, h⟩ := exists_hp_columns α σ
    have hl := nhdsWithin_sector_le (sectorLo (meijerAngle (π / 3)) k) (meijerAngle (π / 3) k)
    have h3 := IsAlmostO.adjugate hl (h Ψ' hΨ' k)
    rw [he] at h3
    have h4 : (fun z ↦ Ψ z * (Ψ' z).adjugate) =
        fun z ↦ Ψ z * (hpK k * M) * (Ψ' z * (hpK k * M)).adjugate := by
      funext z
      rw [mul_adjugate_eq _ _ _ (by rw [Matrix.det_mul, det_hpK, hM, mul_one])]
    rw [h4]
    refine isLittleO_matrix fun i j ↦ ?_
    simp only [Matrix.mul_apply (M := Ψ _ * _)]
    have h5 : IsAlmostO (𝓝[sector (sectorLo (meijerAngle (π / 3)) k) (meijerAngle (π / 3) k)] 0) 0
        fun z ↦ ∑ m, (Ψ z * (hpK k * M)) i m * (Ψ' z * (hpK k * M)).adjugate m j :=
      IsAlmostO.sum fun m _ ↦ by
        have := (h Ψ hΨ k i m).mul hl (h3 m j)
        rwa [zero_sub, add_neg_cancel] at this
    exact h5.isLittleO_inv hl (by norm_num)

end RiemannHilbert
