module

public import LocalParametrices.SpecialFunctions.Kummer
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Relations for Kummer's function

For Mathlib's regularized function `regularizedHGFun {a} {b}`, that is `₁F₁(a; b; z) / Γ(b)`:

* `kummer_add_one_sub`, `kummer_eq_add`: two contiguous relations [DLMF 13.3].
* `kummer_three_term`: the three-term relation in `a`.
* `kummer_unique`: a solution of Kummer's equation which is entire and vanishes at `0` is zero.
* `kummer_transformation`: `₁F₁(b - a; b; z) = exp z * ₁F₁(a; b; -z)` [DLMF 13.2.39].
* `differentiable_kummer_param`: the function is holomorphic in the parameters.
-/

@[expose] public section

open Filter Topology Set

namespace Complex

/-! ### Contiguous relations -/

theorem kummer_add_one_sub (a b z : ℂ) :
    regularizedHGFun {a + 1} {b} z - regularizedHGFun {a} {b} z =
      z * regularizedHGFun {a + 1} {b + 1} z := by
  have h0 := (hasSum_kummer (a + 1) b z).sub (hasSum_kummer a b z)
  have h1 := (hasSum_kummer (a + 1) (b + 1) z).mul_left z
  rw [← hasSum_nat_add_iff' 1] at h0
  have h2 := h0.unique (h1.congr_fun fun n ↦ ?_)
  · simpa [regularizedHGFunCoeff] using h2
  · have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
      Nat.factorial_succ]
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_left]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one]
    push_cast
    rw [show b + (n + 1) = b + 1 + n by ring]
    by_cases hG : Gamma (b + 1 + n) = 0
    · simp [hG]
    field_simp
    ring

theorem kummer_eq_add (a b z : ℂ) : regularizedHGFun {a} {b} z =
    a * regularizedHGFun {a + 1} {b + 1} z + (b - a) * regularizedHGFun {a} {b + 1} z := by
  refine (hasSum_kummer a b z).unique ((((hasSum_kummer (a + 1) (b + 1) z).mul_left a).add
    ((hasSum_kummer a (b + 1) z).mul_left (b - a))).congr_fun fun n ↦ ?_)
  have h1 := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b + n)
  have h2 : a * (ascPochhammer ℂ n).eval (a + 1) = (ascPochhammer ℂ n).eval a * (a + n) := by
    rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left]
    simp [Polynomial.eval_comp]
  simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton, div_eq_mul_inv,
    mul_inv]
  rw [show b + 1 + (n : ℂ) = b + n + 1 by ring]
  rw [h1]
  linear_combination -((n.factorial : ℂ)⁻¹ * (Gamma (b + n + 1))⁻¹ * z ^ n) * h2

/-- The three-term relation in `a` [DLMF 13.3.1]. -/
theorem kummer_three_term (a b z : ℂ) :
    (a + 1) * regularizedHGFun {a + 1 + 1} {b} z =
      (2 * a + 2 - b + z) * regularizedHGFun {a + 1} {b} z +
        (b - a - 1) * regularizedHGFun {a} {b} z := by
  linear_combination (a + 1) * kummer_add_one_sub (a + 1) b z - z * kummer_eq_add (a + 1) b z +
    (b - a - 1) * kummer_add_one_sub a b z

/-! ### Uniqueness and Kummer's transformation -/

private theorem iteratedDeriv_kummer (n : ℕ) : ∀ (a b : ℂ) (y : ℂ → ℂ), (∀ k : ℕ, b ≠ -k) →
    Differentiable ℂ y → (∀ z, z * deriv (deriv y) z + (b - z) * deriv y z = a * y z) → y 0 = 0 →
    iteratedDeriv n y 0 = 0 := by
  induction n with
  | zero => intro a b y _ _ _ h0; simpa using h0
  | succ n ih =>
    intro a b y hb hy h h0
    rw [iteratedDeriv_succ']
    have hy1 := hy.deriv
    have hy2 := hy1.deriv
    refine ih (a + 1) (b + 1) _ (fun k hk ↦ hb (k + 1) ?_) hy1 (fun z ↦ ?_) ?_
    · push_cast; linear_combination hk
    · have h1 := (((hasDerivAt_id z).mul (hy2 z).hasDerivAt).add
        (((hasDerivAt_id z).const_sub b).mul (hy1 z).hasDerivAt)).unique
        (((hy z).hasDerivAt.const_mul a).congr_of_eventuallyEq (.of_forall h))
      simp only [id] at h1
      linear_combination h1
    · have h1 := h 0
      rw [h0] at h1
      simpa [show b ≠ 0 by simpa using hb 0] using h1

/-- An entire solution of Kummer's equation is determined by its value at the origin. -/
theorem kummer_unique {a b : ℂ} (hb : ∀ k : ℕ, b ≠ -k) {y : ℂ → ℂ} (hy : Differentiable ℂ y)
    (h : ∀ z, z * deriv (deriv y) z + (b - z) * deriv y z = a * y z) (h0 : y 0 = 0) (z : ℂ) :
    y z = 0 := by
  have h3 := taylorSeries_eq_of_entire' (c := 0) (z := z) hy
  simp only [iteratedDeriv_kummer _ a b y hb hy h h0, mul_zero, zero_mul, tsum_zero] at h3
  exact h3.symm

/-- **Kummer's transformation** [DLMF 13.2.39]. -/
theorem kummer_transformation {b : ℂ} (hb : ∀ k : ℕ, b ≠ -k) (a z : ℂ) :
    regularizedHGFun {b - a} {b} z = exp z * regularizedHGFun {a} {b} (-z) := by
  have hn : ∀ z : ℂ, HasDerivAt (fun z : ℂ ↦ -z) (-1) z := fun z ↦ (hasDerivAt_id z).fun_neg
  set m := regularizedHGFun {a} {b}
  set m₁ : ℂ → ℂ := fun z ↦ a * regularizedHGFun {a + 1} {b + 1} z
  set m₂ : ℂ → ℂ := fun z ↦ a * ((a + 1) * regularizedHGFun {a + 2} {b + 2} z)
  set u := regularizedHGFun {b - a} {b}
  set u₁ : ℂ → ℂ := fun z ↦ (b - a) * regularizedHGFun {b - a + 1} {b + 1} z
  set u₂ : ℂ → ℂ := fun z ↦ (b - a) * ((b - a + 1) * regularizedHGFun {b - a + 2} {b + 2} z)
  have hy : ∀ z, HasDerivAt (fun z ↦ u z - exp z * m (-z)) (u₁ z - exp z * (m (-z) - m₁ (-z))) z :=
    fun z ↦ ((hasDerivAt_kummer (b - a) b z).sub ((hasDerivAt_exp z).mul
      ((hasDerivAt_kummer a b (-z)).comp z (hn z)))).congr_deriv
        (by simp only [m, m₁, u₁, Function.comp]; ring)
  have hy1 : ∀ z, HasDerivAt (fun z ↦ u₁ z - exp z * (m (-z) - m₁ (-z)))
      (u₂ z - exp z * (m (-z) - 2 * m₁ (-z) + m₂ (-z))) z :=
    fun z ↦ ((hasDerivAt_kummer_deriv (b - a) b z).sub ((hasDerivAt_exp z).mul
      (((hasDerivAt_kummer a b (-z)).comp z (hn z)).sub
        ((hasDerivAt_kummer_deriv a b (-z)).comp z (hn z))))).congr_deriv
        (by simp only [m, m₁, m₂, u₂, Function.comp, Pi.sub_apply]; ring)
  have e1 := funext fun z ↦ (hy z).deriv
  have e2 := funext fun z ↦ (hy1 z).deriv
  have h := kummer_unique (a := b - a) hb (fun z ↦ (hy z).differentiableAt) (fun z ↦ ?_) ?_ z
  · linear_combination h
  · rw [e1, e2]
    have h1 := kummer_contiguous a b (-z)
    have h2 := kummer_contiguous (b - a) b z
    simp only [m, m₁, m₂, u, u₁, u₂]
    linear_combination -(b - a) * h2 - exp z * a * h1
  · simp only [u, m, neg_zero, exp_zero, kummer_zero]; ring

/-! ### Dependence on the parameters -/

private theorem exists_norm_inv_Gamma_le (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, ‖u‖ ≤ R → ∀ n : ℕ,
    ‖(Gamma (u + n))⁻¹‖ ≤ C * (2 ^ n / n.factorial) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * |R| + 1)
  have hR := le_abs_self R
  have hcont : Continuous fun v : ℂ ↦ (Gamma v)⁻¹ := differentiable_one_div_Gamma.continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (2 * m)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨C * m.factorial, by positivity, fun u hu n ↦ ?_⟩
  have hun : ∀ k : ℕ, ‖u + k‖ ≤ R + k := fun k ↦ by
    have h1 := norm_add_le u k
    rw [norm_natCast] at h1
    linarith
  have hsmall : ∀ k : ℕ, k ≤ m → ‖(Gamma (u + k))⁻¹‖ ≤ C := fun k hk ↦ by
    refine hC _ (mem_closedBall_zero_iff.2 ((hun k).trans ?_))
    have : (k : ℝ) ≤ m := by exact_mod_cast hk
    linarith [abs_nonneg R]
  have hf : ∀ k : ℕ, (0 : ℝ) < k.factorial := fun k ↦ by exact_mod_cast k.factorial_pos
  have h2 : ∀ k : ℕ, (1 : ℝ) ≤ 2 ^ k := fun k ↦ one_le_pow₀ (by norm_num)
  rcases le_total n m with hn | hn
  · refine (hsmall n hn).trans ?_
    have h1 : (n.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hn
    have h3 : 1 ≤ (m.factorial : ℝ) * (2 ^ n / n.factorial) := by
      rw [← mul_div_assoc, le_div_iff₀ (hf n)]
      nlinarith [h2 n, hf m]
    nlinarith
  · induction n, hn using Nat.le_induction with
    | base =>
      refine (hsmall m le_rfl).trans ?_
      have : C * m.factorial * (2 ^ m / m.factorial) = C * 2 ^ m := by field_simp
      rw [this]
      nlinarith [h2 m]
    | succ n hn ih =>
      have h2 : (m : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : (n + 1 : ℝ) / 2 ≤ ‖u + n‖ := by
        have h1 := norm_sub_le (u + n) u
        rw [add_sub_cancel_left, norm_natCast] at h1
        linarith
      have h4 : u + n ≠ 0 := norm_pos_iff.1 (by linarith [abs_nonneg R])
      rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ h4, mul_inv, norm_mul, norm_inv]
      have h5 : ‖u + n‖⁻¹ ≤ 2 / (n + 1) := by
        rw [← inv_div]; exact inv_anti₀ (by positivity) h3
      calc _ ≤ 2 / ((n : ℝ) + 1) * (C * m.factorial * (2 ^ n / n.factorial)) := by gcongr
        _ = _ := by rw [Nat.factorial_succ]; push_cast; field_simp; ring

private theorem exists_norm_ascPochhammer_le (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, ‖u‖ ≤ R →
    ∀ n : ℕ, ‖(ascPochhammer ℂ n).eval u‖ ≤ C ^ n * n.factorial := by
  refine ⟨|R| + 1, by positivity, fun u hu n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, pow_succ]
    have h1 := norm_add_le u n
    rw [norm_natCast] at h1
    have h2 : ‖u + n‖ ≤ (|R| + 1) * (n + 1) := by
      nlinarith [le_abs_self R, abs_nonneg R, mul_nonneg (abs_nonneg R) n.cast_nonneg]
    push_cast
    calc _ ≤ (|R| + 1) ^ n * n.factorial * ((|R| + 1) * (n + 1)) := by gcongr
      _ = _ := by ring

/-- `₁F₁(a; b; z) / Γ(b)` is holomorphic in the parameters. -/
theorem differentiable_kummer_param {α β : ℂ → ℂ} (hα : Differentiable ℂ α)
    (hβ : Differentiable ℂ β) (z : ℂ) :
    Differentiable ℂ fun t ↦ regularizedHGFun {α t} {β t} z := by
  intro c
  obtain ⟨A, hA⟩ := (isCompact_closedBall c 1).exists_bound_of_continuousOn
    hα.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall c 1).exists_bound_of_continuousOn
    hβ.continuous.continuousOn
  obtain ⟨P, hP0, hP⟩ := exists_norm_ascPochhammer_le A
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_le B
  have e : (fun t : ℂ ↦ regularizedHGFun {α t} {β t} z) = fun t ↦ ∑' n : ℕ,
      (ascPochhammer ℂ n).eval (α t) * (Gamma (β t + n))⁻¹ * ((n.factorial : ℂ)⁻¹ * z ^ n) := by
    funext t
    rw [← (hasSum_kummer (α t) (β t) z).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
      div_eq_mul_inv, mul_inv]
    ring
  rw [e]
  refine (differentiableOn_tsum_of_summable_norm
    (u := fun n ↦ C * ((P * 2 * ‖z‖) ^ n / n.factorial))
    ((Real.summable_pow_div_factorial _).mul_left C) (fun n ↦ ?_) Metric.isOpen_ball
    fun n u hu ↦ ?_).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
  · refine (Differentiable.mul (Differentiable.mul ?_ ?_)
      (differentiable_const _)).differentiableOn
    · exact (Polynomial.differentiable (ascPochhammer ℂ n)).comp hα
    · exact differentiable_one_div_Gamma.comp (hβ.add_const _)
  · have h1 := hP _ (hA u (Metric.ball_subset_closedBall hu)) n
    have h2 := hC _ (hB u (Metric.ball_subset_closedBall hu)) n
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv (n.factorial : ℂ), norm_natCast]
    calc _ ≤ P ^ n * n.factorial * (C * (2 ^ n / n.factorial)) *
          ((n.factorial : ℝ)⁻¹ * ‖z‖ ^ n) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]; field_simp

/-- `₁F₁(a; b; z) / Γ(b)` is jointly continuous in the parameters and the variable. -/
theorem continuous_kummer :
    Continuous fun p : ℂ × ℂ × ℂ ↦ regularizedHGFun {p.1} {p.2.1} p.2.2 := by
  refine continuous_iff_continuousAt.2 fun c ↦ ?_
  have hK : IsCompact (Metric.closedBall c 1) := isCompact_closedBall c 1
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℂ × ℂ × ℂ ↦ p.1) (by fun_prop)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℂ × ℂ × ℂ ↦ p.2.1) (by fun_prop)
  obtain ⟨Z, hZ⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℂ × ℂ × ℂ ↦ p.2.2) (by fun_prop)
  obtain ⟨P, hP0, hP⟩ := exists_norm_ascPochhammer_le A
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_le B
  have e : (fun p : ℂ × ℂ × ℂ ↦ regularizedHGFun {p.1} {p.2.1} p.2.2) = fun p ↦ ∑' n : ℕ,
      (ascPochhammer ℂ n).eval p.1 * (Gamma (p.2.1 + n))⁻¹ *
        ((n.factorial : ℂ)⁻¹ * p.2.2 ^ n) := by
    funext p
    rw [← (hasSum_kummer p.1 p.2.1 p.2.2).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
      div_eq_mul_inv, mul_inv]
    ring
  rw [e]
  refine (continuousOn_tsum (u := fun n ↦ C * ((P * 2 * Z) ^ n / n.factorial)) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial _).mul_left C) fun n u hu ↦ ?_).continuousAt
      (Metric.closedBall_mem_nhds c one_pos)
  · have h1 : Continuous fun v : ℂ ↦ (Gamma v)⁻¹ := differentiable_one_div_Gamma.continuous
    exact (((Polynomial.differentiable (ascPochhammer ℂ n)).continuous.comp continuous_fst).mul
      (h1.comp (by fun_prop : Continuous fun p : ℂ × ℂ × ℂ ↦ p.2.1 + n))).mul
        (by fun_prop) |>.continuousOn
  · have h1 := hP _ (hA u hu) n
    have h2 := hC _ (hB u hu) n
    have h3 := hZ u hu
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv (n.factorial : ℂ), norm_natCast]
    calc _ ≤ P ^ n * n.factorial * (C * (2 ^ n / n.factorial)) *
          ((n.factorial : ℝ)⁻¹ * Z ^ n) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]; field_simp

end Complex
