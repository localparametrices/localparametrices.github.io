module

public import LocalParametrices.SpecialFunctions.Tricomi
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Schwarz

/-!
# Tricomi's function for every value of the second parameter

`tricomiLog a b L` is `U(a, b, exp L)` for `b ∉ ℤ`. For `b ∈ ℤ` its defining formula has the form
`0 / 0`, and `U(a, b, z)` is the limit in `b`. This file defines `tricomi a b L` for all `a`, `b`,
`L` by this limit, proves that it is jointly continuous, and extends all relations by continuity.

* `tricomi_eq_tricomiLog`: the two functions agree for `b ∉ ℤ`.
* `differentiable_tricomi_param`, `continuous_tricomi`: `tricomi` is entire in `b` and jointly
  continuous.
* `tricomi_contiguous`, `tricomi_symm`, `hasDerivAt_tricomi`, `hasDerivAt_tricomi_add_one`,
  `kummer_eq_tricomi`, `tricomi_connection`: the relations, now without condition on `b`.
* `tricomiIntegral_eq_tricomi`: the integral representation.
* `exists_tricomi_asymptotics`: the expansion at infinity, uniformly in `|arg z| ≤ π`.
* `exists_norm_tricomi_le`, `exists_norm_tricomi_nat_le`: bounds at the origin.
-/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped Real

namespace Complex

/-- Tricomi's function `U(a, b, z)` as an entire function of `L = log z`, for all `a` and `b`. -/
noncomputable def tricomi (a b L : ℂ) : ℂ := limUnder (𝓝[≠] b) fun b' ↦ tricomiLog a b' L

/-- The principal branch of Tricomi's function `U(a, b, z)`. -/
noncomputable def tricomiU (a b z : ℂ) : ℂ := tricomi a b (log z)

/-- The numerator in the definition of `tricomiLog`. -/
private noncomputable def numer (a b L : ℂ) : ℂ :=
  (Gamma (a - b + 1))⁻¹ * regularizedHGFun {a} {b} (exp L) -
    (Gamma a)⁻¹ * (exp ((1 - b) * L) * regularizedHGFun {a - b + 1} {2 - b} (exp L))

private theorem tricomiLog_eq (a b L : ℂ) : tricomiLog a b L = π / sin (π * b) * numer a b L := rfl

private theorem continuous_inv_Gamma : Continuous fun s : ℂ ↦ (Gamma s)⁻¹ :=
  differentiable_one_div_Gamma.continuous

private theorem continuous_numer : Continuous fun p : ℂ × ℂ × ℂ ↦ numer p.1 p.2.1 p.2.2 := by
  have h1 : Continuous fun p : ℂ × ℂ × ℂ ↦ regularizedHGFun {p.1} {p.2.1} (exp p.2.2) :=
    continuous_kummer.comp (f := fun p : ℂ × ℂ × ℂ ↦ (p.1, p.2.1, exp p.2.2)) (by fun_prop)
  have h2 : Continuous fun p : ℂ × ℂ × ℂ ↦
      regularizedHGFun {p.1 - p.2.1 + 1} {2 - p.2.1} (exp p.2.2) :=
    continuous_kummer.comp (f := fun p : ℂ × ℂ × ℂ ↦ (p.1 - p.2.1 + 1, 2 - p.2.1, exp p.2.2))
      (by fun_prop)
  exact ((continuous_inv_Gamma.comp (by fun_prop : Continuous fun p : ℂ × ℂ × ℂ ↦
    p.1 - p.2.1 + 1)).mul h1).sub ((continuous_inv_Gamma.comp continuous_fst).mul
      ((by fun_prop : Continuous fun p : ℂ × ℂ × ℂ ↦ exp ((1 - p.2.1) * p.2.2)).mul h2))

private theorem differentiable_numer (a L : ℂ) : Differentiable ℂ fun b ↦ numer a b L := by
  have h1 : Differentiable ℂ fun b : ℂ ↦ (Gamma (a - b + 1))⁻¹ :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  have h2 := differentiable_kummer_param (α := fun _ ↦ a) (β := id) (by fun_prop) (by fun_prop)
    (exp L)
  have h3 := differentiable_kummer_param (α := fun b ↦ a - b + 1) (β := fun b ↦ 2 - b)
    (by fun_prop) (by fun_prop) (exp L)
  exact (h1.mul h2).sub (((by fun_prop : Differentiable ℂ fun b : ℂ ↦
    exp ((1 - b) * L)).mul h3).const_mul _)

/-! ### The numerator vanishes at the integers -/

private theorem inv_Gamma_eq_mul (s : ℂ) (k : ℕ) :
    (Gamma s)⁻¹ = (ascPochhammer ℂ k).eval s * (Gamma (s + k))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, ascPochhammer_succ_eval, inv_Gamma_eq (s + k)]
    push_cast
    rw [← add_assoc]
    ring

/-- `₁F₁(a; b; z) / Γ(b)` at `b = 1 - k`, `k = 0, 1, …` [DLMF 13.2.5]. -/
theorem kummer_one_sub_nat (a z : ℂ) (k : ℕ) : regularizedHGFun {a} {1 - (k : ℂ)} z =
    (ascPochhammer ℂ k).eval a * z ^ k * regularizedHGFun {a + k} {1 + (k : ℂ)} z := by
  have h0 := hasSum_kummer a (1 - k) z
  rw [← hasSum_nat_add_iff' k] at h0
  have h1 : ∑ i ∈ Finset.range k, regularizedHGFunCoeff {a} {1 - (k : ℂ)} i * z ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have h2 : Gamma (1 - (k : ℂ) + i) = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
      rw [show 1 - ((i + m + 1 : ℕ) : ℂ) + i = -(m : ℂ) by push_cast; ring]
      exact Gamma_neg_nat_eq_zero m
    simp [regularizedHGFunCoeff, h2]
  rw [h1, sub_zero] at h0
  refine h0.unique (((hasSum_kummer (a + k) (1 + k) z).mul_left
    ((ascPochhammer ℂ k).eval a * z ^ k)).congr_fun fun n ↦ ?_)
  have h2 : (ascPochhammer ℂ (n + k)).eval a =
      (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ n).eval (a + k) := by
    rw [add_comm n k, ← ascPochhammer_mul]
    simp [Polynomial.eval_comp]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h3 : Gamma (1 + (k : ℂ) + n) = ((n + k).factorial : ℂ) := by
    rw [← Gamma_nat_eq_factorial]; congr 1; push_cast; ring
  have h4 : Gamma (1 - (k : ℂ) + ((n + k : ℕ) : ℂ)) = (n.factorial : ℂ) := by
    rw [← Gamma_nat_eq_factorial]; congr 1; push_cast; ring
  simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton]
  rw [h2, h3, h4, pow_add]
  have hnk : ((n + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (n + k).factorial_ne_zero
  field_simp

private theorem numer_symm (a b L : ℂ) :
    numer (a - b + 1) (2 - b) L = -(exp (-((1 - b) * L)) * numer a b L) := by
  have h : exp (-((1 - b) * L)) * exp ((1 - b) * L) = 1 := by rw [← exp_add]; simp
  simp only [numer]
  rw [show a - b + 1 - (2 - b) + 1 = a by ring, show (2 : ℂ) - (2 - b) = b by ring,
    show (1 - (2 - b)) * L = -((1 - b) * L) by ring]
  linear_combination -((Gamma a)⁻¹ * regularizedHGFun {a - b + 1} {2 - b} (exp L)) * h

private theorem numer_nat (a L : ℂ) (k : ℕ) : numer a (1 + k) L = 0 := by
  have h := kummer_one_sub_nat (a - k) (exp L) k
  have h2 := inv_Gamma_eq_mul (a - k) k
  rw [sub_add_cancel] at h h2
  have h3 : exp (-(k : ℂ) * L) * exp L ^ k = 1 := by
    rw [← exp_natCast_mul, ← exp_add]; simp
  simp only [numer]
  rw [show a - (1 + k) + 1 = a - (k : ℂ) by ring, show (2 : ℂ) - (1 + k) = 1 - k by ring,
    show (1 : ℂ) - (1 + k) = -k by ring, h, h2]
  linear_combination -((Gamma a)⁻¹ * (ascPochhammer ℂ k).eval (a - k) *
    regularizedHGFun {a} {1 + (k : ℂ)} (exp L)) * h3

private theorem numer_int (a L : ℂ) (n : ℤ) : numer a n L = 0 := by
  rcases le_or_gt 1 n with h | h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    rw [show (n : ℂ) = 1 + k by exact_mod_cast (by omega : n = 1 + k)]
    exact numer_nat a L k
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h.le)
    have h1 := numer_symm (a - n + 1) (2 - n) L
    rw [show a - n + 1 - (2 - n) + 1 = a by ring, show (2 : ℂ) - (2 - n) = n by ring,
      show (2 : ℂ) - n = 1 + k by exact_mod_cast (by omega : 2 - n = 1 + k), numer_nat, mul_zero,
      neg_zero] at h1
    exact h1

/-! ### The function in the second parameter -/

private theorem eventually_sin_ne (b : ℂ) : ∀ᶠ b' in 𝓝[≠] b, sin (π * b') ≠ 0 := by
  by_cases h : sin (π * b) = 0
  · have h1 : HasDerivAt (fun b' : ℂ ↦ sin (π * b')) (cos (π * b) * π) b := by
      have : HasDerivAt (fun b' : ℂ ↦ (π : ℂ) * b') π b := by
        simpa using (hasDerivAt_id b).const_mul (π : ℂ)
      exact this.csin
    refine h1.eventually_ne (mul_ne_zero (fun h2 ↦ ?_) (ofReal_ne_zero.2 Real.pi_ne_zero))
    have h3 := sin_sq_add_cos_sq (π * b)
    rw [h, h2] at h3
    norm_num at h3
  · exact (((by fun_prop : Continuous fun b' : ℂ ↦ sin (π * b')).continuousAt).eventually_ne
      h).filter_mono nhdsWithin_le_nhds

private theorem dense_sin_ne : Dense {b : ℂ | sin (π * b) ≠ 0} := fun b ↦
  mem_closure_iff_frequently.2
    (((eventually_sin_ne b).frequently).filter_mono nhdsWithin_le_nhds)

/-- Identities which are continuous in `b` need only be checked for `b ∉ ℤ`. -/
theorem ext_of_sin_ne_zero {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ b, sin (π * b) ≠ 0 → f b = g b) (b : ℂ) : f b = g b :=
  congrFun (hf.ext_on dense_sin_ne hg fun b hb ↦ h b hb) b

theorem tricomi_eq_tricomiLog {b : ℂ} (hb : sin (π * b) ≠ 0) (a L : ℂ) :
    tricomi a b L = tricomiLog a b L :=
  ((differentiableAt_tricomiLog_param hb a L).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).limUnder_eq

private theorem differentiableAt_param (a L b : ℂ) :
    DifferentiableAt ℂ (fun b ↦ tricomi a b L) b := by
  obtain ⟨s, hs, hs'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (eventually_sin_ne b)
  have hs2 : ∀ x ∈ s \ {b}, sin (π * x) ≠ 0 := fun x hx ↦ hs' ⟨hx.1, hx.2⟩
  by_cases h : sin (π * b) = 0
  · have h1 : HasDerivAt (fun b' : ℂ ↦ sin (π * b')) (cos (π * b) * π) b := by
      have : HasDerivAt (fun b' : ℂ ↦ (π : ℂ) * b') π b := by
        simpa using (hasDerivAt_id b).const_mul (π : ℂ)
      exact this.csin
    have hc : cos (π * b) * π ≠ 0 := by
      refine mul_ne_zero (fun h2 ↦ ?_) (ofReal_ne_zero.2 Real.pi_ne_zero)
      have h3 := sin_sq_add_cos_sq (π * b)
      rw [h, h2] at h3
      norm_num at h3
    obtain ⟨n, hn⟩ : b ∈ range ((↑) : ℤ → ℂ) := by
      by_contra h2; exact sin_pi_ne_zero_iff.2 h2 h
    have h0 : numer a b L = 0 := by rw [← hn]; exact numer_int a L n
    have h2 := differentiableOn_update_limUnder_of_isLittleO (f := fun b ↦ tricomiLog a b L)
      hs (fun x hx ↦ (differentiableAt_tricomiLog_param (hs2 x hx) a L).differentiableWithinAt) ?_
    · refine (h2.differentiableAt hs).congr_of_eventuallyEq ?_
      filter_upwards [hs] with x hx
      by_cases hxb : x = b
      · subst hxb; simp [tricomi]
      · rw [Function.update_of_ne hxb, tricomi_eq_tricomiLog (hs2 x ⟨hx, hxb⟩)]
    · have h3 : Tendsto (fun x ↦ (sin (π * x) - sin (π * b)) / (x - b)) (𝓝[≠] b)
          (𝓝 (cos (π * b) * π)) := by
        have := hasDerivAt_iff_tendsto_slope.1 h1
        refine this.congr fun x ↦ ?_
        rw [slope_def_field]
      have h4 : Tendsto (fun x ↦ numer a x L) (𝓝[≠] b) (𝓝 0) := by
        rw [← h0]
        exact ((differentiable_numer a L).continuous.tendsto b).mono_left nhdsWithin_le_nhds
      have h5 : Tendsto (fun x ↦ x - b) (𝓝[≠] b) (𝓝 0) := by
        have : Tendsto (fun x : ℂ ↦ x - b) (𝓝 b) (𝓝 (b - b)) := tendsto_id.sub_const b
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h6 := ((h4.const_mul (π : ℂ)).div h3 hc).sub
        (h5.mul_const (tricomiLog a b L))
      rw [mul_zero, zero_div, zero_mul, sub_zero] at h6
      refine (isLittleO_iff_tendsto' ?_).2 (h6.congr' ?_)
      · filter_upwards [self_mem_nhdsWithin] with x hx h7
        exact absurd (inv_eq_zero.1 h7) (sub_ne_zero.2 hx)
      · filter_upwards [self_mem_nhdsWithin, eventually_sin_ne b] with x hx hx2
        have := sub_ne_zero.2 hx
        simp only [Pi.div_apply]
        rw [h, sub_zero, tricomiLog_eq a x L]
        field_simp
  · have hU : ∀ᶠ x in 𝓝 b, sin (π * x) ≠ 0 :=
      ((by fun_prop : Continuous fun b' : ℂ ↦ sin (π * b')).continuousAt).eventually_ne h
    refine (differentiableAt_tricomiLog_param h a L).congr_of_eventuallyEq ?_
    filter_upwards [hU] with x hx using tricomi_eq_tricomiLog hx a L

/-- `U(a, b, z)` is entire in `b`. -/
theorem differentiable_tricomi_param (a L : ℂ) : Differentiable ℂ fun b ↦ tricomi a b L :=
  differentiableAt_param a L

/-- `U(a, b, exp L)` is jointly continuous. -/
theorem continuous_tricomi : Continuous fun p : ℂ × ℂ × ℂ ↦ tricomi p.1 p.2.1 p.2.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨a₀, b₀, L₀⟩ ↦ ?_
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_sin_ne b₀)
  have hr : 0 < ρ / 2 := by positivity
  have hS : ∀ y ∈ Metric.sphere b₀ (ρ / 2), sin (π * y) ≠ 0 := fun y hy ↦ hρ'
    ⟨Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith)) hy,
      fun h ↦ by rw [mem_singleton_iff.1 h, Metric.mem_sphere, dist_self] at hy; linarith⟩
  -- the numerator depends continuously on `(a, L)`, uniformly on the circle
  have h1 : ∀ ε > 0, ∀ᶠ x : ℂ × ℂ in 𝓝 (a₀, L₀), ∀ y ∈ Metric.sphere b₀ (ρ / 2),
      ‖tricomi x.1 y x.2 - tricomi a₀ y L₀‖ ≤ ε := by
    intro ε hε
    refine (isCompact_sphere b₀ (ρ / 2)).eventually_forall_of_forall_eventually fun y hy ↦ ?_
    have hy0 := hS y hy
    have c1 : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦ (π : ℂ) / sin (π * q.2)) ((a₀, L₀), y) :=
      ContinuousAt.div continuousAt_const (by fun_prop) hy0
    have c2 : ContinuousAt (fun q : (ℂ × ℂ) × ℂ ↦ tricomiLog q.1.1 q.2 q.1.2 -
        tricomiLog a₀ q.2 L₀) ((a₀, L₀), y) :=
      (c1.mul (continuous_numer.comp (f := fun q : (ℂ × ℂ) × ℂ ↦ (q.1.1, q.2, q.1.2))
        (by fun_prop)).continuousAt).sub
        (c1.mul (continuous_numer.comp (f := fun q : (ℂ × ℂ) × ℂ ↦ (a₀, q.2, L₀))
          (by fun_prop)).continuousAt)
    have c3 := c2.tendsto.norm
    simp only [sub_self, norm_zero] at c3
    have c4 : ∀ᶠ q : (ℂ × ℂ) × ℂ in 𝓝 ((a₀, L₀), y), sin (π * q.2) ≠ 0 :=
      ((by fun_prop : Continuous fun q : (ℂ × ℂ) × ℂ ↦
        sin (π * q.2)).continuousAt).eventually_ne hy0
    filter_upwards [c3.eventually (Iic_mem_nhds hε), c4] with q hq hq0
    rw [tricomi_eq_tricomiLog hq0, tricomi_eq_tricomiLog hq0]
    exact hq
  have h2 : ∀ ε > 0, ∀ᶠ x : ℂ × ℂ in 𝓝 (a₀, L₀), ∀ y ∈ Metric.closedBall b₀ (ρ / 2),
      ‖tricomi x.1 y x.2 - tricomi a₀ y L₀‖ ≤ ε := by
    intro ε hε
    filter_upwards [h1 ε hε] with x hx y hy
    have hd : Differentiable ℂ fun y ↦ tricomi x.1 y x.2 - tricomi a₀ y L₀ :=
      (differentiable_tricomi_param _ _).sub (differentiable_tricomi_param _ _)
    refine norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := b₀) (r := ρ / 2))
      hd.diffContOnCl (fun z hz ↦ ?_) (z := y) (by rwa [closure_ball _ hr.ne'])
    exact hx z (by rwa [frontier_ball _ hr.ne'] at hz)
  have h3 : Tendsto (fun p : ℂ × ℂ × ℂ ↦ tricomi p.1 p.2.1 p.2.2 - tricomi a₀ p.2.1 L₀)
      (𝓝 (a₀, b₀, L₀)) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have c1 : Tendsto (fun p : ℂ × ℂ × ℂ ↦ (p.1, p.2.2)) (𝓝 (a₀, b₀, L₀)) (𝓝 (a₀, L₀)) :=
      (by fun_prop : Continuous fun p : ℂ × ℂ × ℂ ↦ (p.1, p.2.2)).tendsto _
    have c2 : Tendsto (fun p : ℂ × ℂ × ℂ ↦ p.2.1) (𝓝 (a₀, b₀, L₀)) (𝓝 b₀) :=
      (by fun_prop : Continuous fun p : ℂ × ℂ × ℂ ↦ p.2.1).tendsto _
    filter_upwards [c1.eventually (h2 (ε / 2) (half_pos hε)),
      c2.eventually (Metric.closedBall_mem_nhds b₀ hr)] with p hp hp2
    rw [dist_zero_right]
    exact (hp _ hp2).trans_lt (half_lt_self hε)
  have h4 : Tendsto (fun p : ℂ × ℂ × ℂ ↦ tricomi a₀ p.2.1 L₀) (𝓝 (a₀, b₀, L₀))
      (𝓝 (tricomi a₀ b₀ L₀)) :=
    ((differentiable_tricomi_param a₀ L₀).continuous.comp
      (by fun_prop : Continuous fun p : ℂ × ℂ × ℂ ↦ p.2.1)).tendsto (a₀, b₀, L₀)
  have h5 := h3.add h4
  rw [zero_add] at h5
  exact h5.congr fun p ↦ by ring

/-- Composition with continuous functions. -/
theorem _root_.Continuous.tricomi {X : Type*} [TopologicalSpace X] {a b L : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hL : Continuous L) :
    Continuous fun x ↦ Complex.tricomi (a x) (b x) (L x) :=
  Continuous.comp (g := fun p : ℂ × ℂ × ℂ ↦ Complex.tricomi p.1 p.2.1 p.2.2)
    (f := fun x ↦ (a x, b x, L x)) continuous_tricomi (ha.prodMk (hb.prodMk hL))

/-! ### The relations -/

/-- A contiguous relation [DLMF 13.3.10]. -/
theorem tricomi_contiguous (a b L : ℂ) : tricomi a b L =
    exp L * tricomi (a + 1) (b + 1) L - (b - a - 1) * tricomi (a + 1) b L := by
  refine ext_of_sin_ne_zero (f := fun b ↦ tricomi a b L) (g := fun b ↦ exp L *
    tricomi (a + 1) (b + 1) L - (b - a - 1) * tricomi (a + 1) b L) ?_ ?_ (fun b hb ↦ ?_) b
  · exact continuous_const.tricomi continuous_id continuous_const
  · exact (continuous_const.mul (continuous_const.tricomi (by fun_prop) continuous_const)).sub
      ((by fun_prop : Continuous fun b : ℂ ↦ b - a - 1).mul
        (continuous_const.tricomi continuous_id continuous_const))
  · have hb1 : sin (π * (b + 1)) ≠ 0 := by rw [sin_pi_add_one]; exact neg_ne_zero.2 hb
    simp only [tricomi_eq_tricomiLog hb, tricomi_eq_tricomiLog hb1]
    exact tricomiLog_contiguous a b L

/-- The symmetry `U(a, b, z) = z^(1 - b) U(a - b + 1, 2 - b, z)` [DLMF 13.2.40]. -/
theorem tricomi_symm (a b L : ℂ) : tricomi a b L =
    exp ((1 - b) * L) * tricomi (a - b + 1) (2 - b) L := by
  refine ext_of_sin_ne_zero (f := fun b ↦ tricomi a b L) (g := fun b ↦ exp ((1 - b) * L) *
    tricomi (a - b + 1) (2 - b) L) ?_ ?_ (fun b hb ↦ ?_) b
  · exact continuous_const.tricomi continuous_id continuous_const
  · exact (by fun_prop : Continuous fun b : ℂ ↦ exp ((1 - b) * L)).mul
      (Continuous.tricomi (by fun_prop) (by fun_prop) continuous_const)
  · simp only [tricomi_eq_tricomiLog hb, tricomi_eq_tricomiLog (sin_pi_two_sub_ne_zero hb)]
    exact tricomiLog_symm a b L

private theorem hasDerivAt_of_limit {a b : ℂ} {G : ℂ → ℂ → ℂ}
    (hG : Continuous fun p : ℂ × ℂ ↦ G p.1 p.2)
    (h : ∀ b, sin (π * b) ≠ 0 → ∀ L, HasDerivAt (tricomi a b) (G b L) L) (L : ℂ) :
    HasDerivAt (tricomi a b) (G b L) L := by
  refine hasDerivAt_of_tendstoLocallyUniformlyOn (l := 𝓝[≠] b) isOpen_univ
    (f := fun b ↦ tricomi a b) (f' := G)
    (Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x _ ↦ ?_) ?_ (fun x _ ↦ ?_) (mem_univ L)
  · have h1 : Continuous fun p : ℂ × ℂ ↦ dist (G b p.2) (G p.1 p.2) :=
      (hG.comp (by fun_prop : Continuous fun p : ℂ × ℂ ↦ (b, p.2))).dist hG
    have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (b, x), dist (G b p.2) (G p.1 p.2) < ε :=
      (h1.tendsto (b, x)).eventually_lt_const (by simpa using hε)
    rw [nhds_prod_eq] at h2
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h2
    exact ⟨{y | Q y}, by rw [nhdsWithin_univ]; exact hQ, (hP.filter_mono nhdsWithin_le_nhds).mono
      fun b' hb' y hy ↦ hPQ hb' hy⟩
  · filter_upwards [eventually_sin_ne b] with b' hb' x _ using h b' hb' x
  · exact ((differentiable_tricomi_param a x).continuous.tendsto b).mono_left nhdsWithin_le_nhds

/-- `z U'(a) = a (a - b + 1) U(a + 1) - a U(a)` [DLMF 13.3.25]. -/
theorem hasDerivAt_tricomi (a b L : ℂ) : HasDerivAt (tricomi a b)
    (a * (a - b + 1) * tricomi (a + 1) b L - a * tricomi a b L) L := by
  refine hasDerivAt_of_limit (G := fun b L ↦ a * (a - b + 1) * tricomi (a + 1) b L -
    a * tricomi a b L) ?_ (fun b hb L ↦ ?_) L
  · exact ((by fun_prop : Continuous fun p : ℂ × ℂ ↦ a * (a - p.1 + 1)).mul
      (continuous_const.tricomi continuous_fst continuous_snd)).sub
        (continuous_const.mul (continuous_const.tricomi continuous_fst continuous_snd))
  · have e : ∀ a, tricomi a b = tricomiLog a b := fun a ↦ funext (tricomi_eq_tricomiLog hb a)
    rw [e, e]
    exact hasDerivAt_tricomiLog a b L

/-- `z U'(a + 1) = (a + 1 - b + z) U(a + 1) - U(a)` [DLMF 13.3.24]. -/
theorem hasDerivAt_tricomi_add_one (a b L : ℂ) : HasDerivAt (tricomi (a + 1) b)
    ((a + 1 - b + exp L) * tricomi (a + 1) b L - tricomi a b L) L := by
  refine hasDerivAt_of_limit (G := fun b L ↦ (a + 1 - b + exp L) * tricomi (a + 1) b L -
    tricomi a b L) ?_ (fun b hb L ↦ ?_) L
  · exact ((by fun_prop : Continuous fun p : ℂ × ℂ ↦ a + 1 - p.1 + exp p.2).mul
      (continuous_const.tricomi continuous_fst continuous_snd)).sub
        (continuous_const.tricomi continuous_fst continuous_snd)
  · have e : ∀ a, tricomi a b = tricomiLog a b := fun a ↦ funext (tricomi_eq_tricomiLog hb a)
    rw [e, e]
    exact hasDerivAt_tricomiLog_add_one a b L

theorem differentiable_tricomi (a b : ℂ) : Differentiable ℂ (tricomi a b) :=
  fun L ↦ (hasDerivAt_tricomi a b L).differentiableAt

/-- **The connection formula** [DLMF 13.2.44]. -/
theorem tricomi_connection (a b L : ℂ) :
    exp (π * a * I) * tricomi a b (L + π * I) - exp (-(π * a * I)) * tricomi a b (L - π * I) =
    2 * π * I * (Gamma a)⁻¹ * (Gamma (a - b + 1))⁻¹ * (exp (-exp L) * tricomi (b - a) b L) := by
  refine ext_of_sin_ne_zero (f := fun b ↦ exp (π * a * I) * tricomi a b (L + π * I) -
    exp (-(π * a * I)) * tricomi a b (L - π * I)) (g := fun b ↦ 2 * π * I * (Gamma a)⁻¹ *
      (Gamma (a - b + 1))⁻¹ * (exp (-exp L) * tricomi (b - a) b L)) ?_ ?_ (fun b hb ↦ ?_) b
  · exact (continuous_const.mul (continuous_const.tricomi continuous_id continuous_const)).sub
      (continuous_const.mul (continuous_const.tricomi continuous_id continuous_const))
  · exact (continuous_const.mul (continuous_inv_Gamma.comp
      (by fun_prop : Continuous fun b : ℂ ↦ a - b + 1))).mul (continuous_const.mul
        (Continuous.tricomi (by fun_prop) continuous_id continuous_const))
  · simp only [tricomi_eq_tricomiLog hb]
    exact tricomiLog_connection hb a L

/-- Kummer's function in terms of Tricomi's function [DLMF 13.2.41], lower sign: both sides are
entire functions of `L = log z`. -/
theorem kummer_eq_tricomi (a b L : ℂ) : regularizedHGFun {a} {b} (exp L) =
    exp (π * a * I) * (Gamma (b - a))⁻¹ * tricomi a b L +
      exp (-(π * (b - a) * I)) * (Gamma a)⁻¹ * (exp (exp L) * tricomi (b - a) b (L - π * I)) := by
  refine ext_of_sin_ne_zero (f := fun b ↦ regularizedHGFun {a} {b} (exp L))
    (g := fun b ↦ exp (π * a * I) * (Gamma (b - a))⁻¹ * tricomi a b L + exp (-(π * (b - a) * I)) *
      (Gamma a)⁻¹ * (exp (exp L) * tricomi (b - a) b (L - π * I))) ?_ ?_ (fun b hb ↦ ?_) b
  · exact continuous_kummer.comp (f := fun b : ℂ ↦ (a, b, exp L)) (by fun_prop)
  · exact ((continuous_const.mul (continuous_inv_Gamma.comp (by fun_prop : Continuous fun b : ℂ ↦
      b - a))).mul (continuous_const.tricomi continuous_id continuous_const)).add
        (((by fun_prop : Continuous fun b : ℂ ↦ exp (-(π * (b - a) * I))).mul
          continuous_const).mul (continuous_const.mul
            (Continuous.tricomi (by fun_prop) continuous_id continuous_const)))
  simp only [tricomi_eq_tricomiLog hb]
  have hb' := sin_pi_two_sub_ne_zero hb
  have e2 : exp (L - π * I) = -exp L := by rw [exp_sub, exp_pi_mul_I]; ring
  have k1 := kummer_transformation (ne_neg_nat_of_sin_ne_zero hb) (b - a) (exp L)
  have k2 := kummer_transformation (ne_neg_nat_of_sin_ne_zero hb') (1 - a) (exp L)
  rw [show b - (b - a) = a by ring] at k1
  rw [show (2 : ℂ) - b - (1 - a) = a - b + 1 by ring] at k2
  have g1 := inv_Gamma_mul_inv_Gamma_one_sub a
  have g2 := inv_Gamma_mul_inv_Gamma_one_sub (a - b + 1)
  rw [show 1 - (a - b + 1) = b - a by ring] at g2
  have p2 : exp ((1 - b) * (L - π * I)) = -(exp ((1 - b) * L) * exp (π * b * I)) := by
    rw [show (1 - b) * (L - π * I) = (1 - b) * L + π * b * I - π * I by ring, exp_sub, exp_add,
      exp_pi_mul_I]; ring
  have p3 : exp (-(π * (b - a) * I)) = exp (π * a * I) * exp (-(π * b * I)) := by
    rw [← exp_add]; congr 1; ring
  have p4 : exp (π * b * I) * exp (-(π * b * I)) = 1 := by rw [← exp_add]; simp
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have p5 : exp (π * a * I) * exp (-(π * a * I)) = 1 := by rw [← exp_add]; simp
  have s1 : sin (π * a) = (exp (-(π * a * I)) - exp (π * a * I)) * I / 2 := by
    rw [sin]; ring_nf
  have s2 : sin (π * (a - b + 1)) = -(exp (-(π * a * I)) * exp (π * b * I) -
      exp (π * a * I) * exp (-(π * b * I))) * I / 2 := by
    rw [sin_pi_add_one, sin, ← exp_add, ← exp_add]; ring_nf
  have s3 : sin (π * b) = (exp (-(π * b * I)) - exp (π * b * I)) * I / 2 := by
    rw [sin]; ring_nf
  rw [eq_div_iff hpi, s1] at g1
  rw [eq_div_iff hpi, s2] at g2
  simp only [tricomiLog]
  rw [e2, p2, p3, show b - a - b + 1 = 1 - a by ring, k1, k2]
  have hS : π / sin (π * b) * ((exp (-(π * b * I)) - exp (π * b * I)) * I / 2) = π := by
    rw [← s3]; field_simp
  generalize regularizedHGFun {b - a} {b} (-exp L) = m₁
  generalize regularizedHGFun {1 - a} {2 - b} (-exp L) = m₂
  generalize π / sin (π * b) = S at hS ⊢
  generalize exp ((1 - b) * L) = E
  generalize exp (exp L) = F
  generalize exp (π * a * I) = A at g1 g2 p5 ⊢
  generalize exp (-(π * a * I)) = A' at g1 g2 p5 ⊢
  generalize exp (π * b * I) = B at g2 p4 hS ⊢
  generalize exp (-(π * b * I)) = B' at g2 p4 hS ⊢
  generalize (Gamma a)⁻¹ = c₁ at g1 ⊢
  generalize (Gamma (1 - a))⁻¹ = c₂ at g1 ⊢
  generalize (Gamma (a - b + 1))⁻¹ = c₃ at g2 ⊢
  generalize (Gamma (b - a))⁻¹ = c₄ at g2 ⊢
  refine mul_left_cancel₀ hpi ?_
  linear_combination (-F * m₁) * hS - (A * S * F * m₁) * g2 - (A * B' * S * F * m₁) * g1 +
    F * m₁ * S * I / 2 * (B - B') * p5 - π * F * A * S * c₄ * c₁ * E * m₂ * p4

/-! ### Integral representation and expansion -/

/-- **The integral representation** [DLMF 13.4.4] along a rotated path, for every `b`. -/
theorem tricomiIntegral_eq_tricomi {a c x : ℂ} (hc : 0 < c.re) (ha : 0 < a.re) (b : ℂ)
    (hx : x ∈ besselSector) : tricomiIntegral c a (b - a - 1) x =
      x ^ a * (Gamma a * tricomi a b (log x + log c)) := by
  refine ext_of_sin_ne_zero (f := fun b ↦ tricomiIntegral c a (b - a - 1) x)
    (g := fun b ↦ x ^ a * (Gamma a * tricomi a b (log x + log c))) ?_ ?_ (fun b hb ↦ ?_) b
  · exact (differentiable_tricomiIntegral_exponent hc ha hx).continuous.comp
      (by fun_prop : Continuous fun b : ℂ ↦ b - a - 1)
  · exact continuous_const.mul (continuous_const.mul
      (continuous_const.tricomi continuous_id continuous_const))
  · simp only [tricomi_eq_tricomiLog hb]
    exact tricomiIntegral_eq hc ha hb hx

variable {a : ℂ}

private theorem asymptotics_of_re_pos (ha : 0 < a.re) (b : ℂ) {φ : ℝ}
    (hφ : |φ| ≤ π / 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℂ, |L.im - φ| ≤ 3 * π / 4 → 0 ≤ L.re →
      ‖exp (a * L) * tricomi a b L - (1 + a * (b - a - 1) * exp (-L))‖ ≤
        C * ‖exp (-L)‖ ^ 2 := by
  have hπ := Real.pi_pos
  set c : ℂ := exp (φ * I)
  have hφ' := abs_le.1 hφ
  have hc : 0 < c.re := by
    simp only [c]
    rw [exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hlc : log c = φ * I := by
    simp only [c]; exact log_exp (by simp; linarith) (by simp; linarith)
  have hc0 : c ≠ 0 := exp_ne_zero _
  have hca : c ^ (-a) = exp (-(a * (φ * I))) := by
    rw [cpow_def_of_ne_zero hc0, hlc]; congr 1; ring
  have hca1 : c ^ (-(a + 1)) = exp (-(a * (φ * I))) * exp (-(φ * I)) := by
    rw [cpow_def_of_ne_zero hc0, hlc, ← exp_add]; congr 1; ring
  obtain ⟨C, hC0, hC⟩ := exists_tricomiIntegral_asymptotics hc ha (b - a - 1)
  have hG := Gamma_ne_zero_of_re_pos ha
  refine ⟨‖exp (a * (φ * I)) * (Gamma a)⁻¹‖ * C, by positivity, fun L hL hL0 ↦ ?_⟩
  set x := exp (L - φ * I)
  have him : (L - φ * I).im = L.im - φ := by simp
  have hre : (L - φ * I).re = L.re := by simp
  have hL' := abs_le.1 hL
  have hlx : log x = L - φ * I := log_exp (by rw [him]; linarith) (by rw [him]; linarith)
  have hnx : ‖x‖ = Real.exp L.re := by simp only [x]; rw [norm_exp, hre]
  have hx : x ∈ besselSector := by
    change -(3 / 4) * ‖x‖ < x.re
    have h1 : x.re = Real.exp L.re * Real.cos (L.im - φ) := by
      simp only [x]; rw [exp_re, him, hre]
    have h2 : -(√2 / 2) ≤ Real.cos (L.im - φ) := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_four, ← Real.cos_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by linarith)
    have h3 : √2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [h1, hnx]
    nlinarith [Real.exp_pos L.re]
  have h1 := hC x hx (by rw [hnx]; exact Real.one_le_exp hL0)
  have hxa : x ^ a = exp (a * L) * exp (-(a * (φ * I))) := by
    rw [cpow_def_of_ne_zero (exp_ne_zero _), hlx, ← exp_add]; congr 1; ring
  have hxi : x⁻¹ = exp (-L) * exp (φ * I) := by
    simp only [x]; rw [← exp_neg, ← exp_add]; congr 1; ring
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  rw [tricomiIntegral_eq_tricomi hc ha b hx, hlx, hlc, sub_add_cancel, hca, hca1, hxa, hxi,
    Gamma_add_one _ ha0] at h1
  have k1 : exp (a * (φ * I)) * exp (-(a * (φ * I))) = 1 := by rw [← exp_add]; simp
  have k2 : exp (φ * I) * exp (-(φ * I)) = 1 := by rw [← exp_add]; simp
  have k3 := mul_inv_cancel₀ hG
  have e : exp (a * L) * tricomi a b L - (1 + a * (b - a - 1) * exp (-L)) =
      exp (a * (φ * I)) * (Gamma a)⁻¹ * (exp (a * L) * exp (-(a * (φ * I))) *
        (Gamma a * tricomi a b L) - (exp (-(a * (φ * I))) * Gamma a + (b - a - 1) *
          (exp (-L) * exp (φ * I)) * (exp (-(a * (φ * I))) * exp (-(φ * I)) * (a * Gamma a)))) := by
    generalize exp (a * (φ * I)) = E₁ at k1 ⊢
    generalize exp (-(a * (φ * I))) = E₂ at k1 ⊢
    generalize exp (φ * I) = F₁ at k2 ⊢
    generalize exp (-(φ * I)) = F₂ at k2 ⊢
    generalize (Gamma a)⁻¹ = G' at k3 ⊢
    generalize Gamma a = G at k3 ⊢
    linear_combination -(exp (a * L) * tricomi a b L - 1) * (G * G' * k1 + k3) +
      a * (b - a - 1) * exp (-L) * (G * G' * F₁ * F₂ * k1 + F₁ * F₂ * k3 + k2)
  rw [e, norm_mul]
  have hne : ‖exp (-L)‖ = ‖x‖⁻¹ := by rw [norm_exp, hnx, ← Real.exp_neg, neg_re]
  rw [hne]
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (le_of_eq (by ring))

/-- **The expansion at infinity** [DLMF 13.7.3], uniformly in the closed sector `|arg z| ≤ π`, both
sides of the cut included, for every complex `a`. -/
theorem exists_tricomi_asymptotics (a b : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℂ,
    |L.im| ≤ π → 0 ≤ L.re → ‖exp (a * L) * tricomi a b L -
      (1 + a * (b - a - 1) * exp (-L))‖ ≤ C * ‖exp (-L)‖ ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a.re)
  have hn : 0 < a.re + n := by linarith
  clear * - hn
  induction n generalizing a b with
  | zero =>
    have hπ := Real.pi_pos
    have ha : 0 < a.re := by simpa using hn
    obtain ⟨C₁, h0, h1⟩ := asymptotics_of_re_pos ha b (φ := π / 4) (by rw [abs_of_pos]; positivity)
    obtain ⟨C₂, h2, h3⟩ := asymptotics_of_re_pos ha b (φ := -(π / 4))
      (by rw [abs_neg, abs_of_pos]; positivity)
    refine ⟨C₁ + C₂, by positivity, fun L hL hL0 ↦ ?_⟩
    have hL' := abs_le.1 hL
    have hsq : 0 ≤ ‖exp (-L)‖ ^ 2 := by positivity
    rcases le_total 0 L.im with h | h
    · refine (h1 L (abs_le.2 ⟨by linarith, by linarith⟩) hL0).trans ?_
      gcongr; linarith
    · refine (h3 L (abs_le.2 ⟨by linarith, by linarith⟩) hL0).trans ?_
      gcongr; linarith
  | succ n ih =>
    push_cast at hn
    obtain ⟨C₁, h0, h1⟩ := ih (a := a + 1) (b := b + 1) (by simp; linarith)
    obtain ⟨C₂, h2, h3⟩ := ih (a := a + 1) (b := b) (by simp; linarith)
    refine ⟨C₁ + ‖b - a - 1‖ * (‖(a + 1) * (b - (a + 1) - 1)‖ + C₂), by positivity,
      fun L hL hL0 ↦ ?_⟩
    have h4 := h1 L hL hL0
    have h5 := h3 L hL hL0
    have hne : ‖exp (-L)‖ ≤ 1 := by
      rw [norm_exp, neg_re]; exact Real.exp_le_one_iff.2 (by linarith)
    have e1 : exp ((a + 1) * L) = exp (a * L) * exp L := by rw [← exp_add]; congr 1; ring
    have e2 : exp L * exp (-L) = 1 := by rw [← exp_add]; simp
    have e : exp (a * L) * tricomi a b L - (1 + a * (b - a - 1) * exp (-L)) =
        (exp ((a + 1) * L) * tricomi (a + 1) (b + 1) L -
          (1 + (a + 1) * (b + 1 - (a + 1) - 1) * exp (-L))) -
        (b - a - 1) * exp (-L) * ((exp ((a + 1) * L) * tricomi (a + 1) b L -
          (1 + (a + 1) * (b - (a + 1) - 1) * exp (-L))) +
            (a + 1) * (b - (a + 1) - 1) * exp (-L)) := by
      rw [tricomi_contiguous a b L, e1]
      linear_combination -((b - a - 1) * exp (a * L) * tricomi (a + 1) b L) * -e2
    rw [e]
    set q := ‖exp (-L)‖
    have hq0 : 0 ≤ q := norm_nonneg _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h6 := (norm_add_le (exp ((a + 1) * L) * tricomi (a + 1) b L -
          (1 + (a + 1) * (b - (a + 1) - 1) * exp (-L))) ((a + 1) * (b - (a + 1) - 1) * exp (-L)))
    rw [norm_mul _ (exp (-L))] at h6
    have h7 : C₂ * q ^ 2 ≤ C₂ * q := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hq0 hne) h2
    calc _ ≤ C₁ * q ^ 2 + ‖b - a - 1‖ * q * (C₂ * q + ‖(a + 1) * (b - (a + 1) - 1)‖ * q) := by
          gcongr
          exact h6.trans (add_le_add (h5.trans h7) le_rfl)
      _ = _ := by ring

/-! ### Bounds at the origin -/

private theorem exists_norm_kummer_exp_le (a b : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℂ, L.re ≤ 0 →
    ‖regularizedHGFun {a} {b} (exp L)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := regularizedHGFun {a} {b}) (Differentiable.continuous fun z ↦
      (hasDerivAt_kummer a b z).differentiableAt).continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 (by simp)), fun L hL ↦ hC _ ?_⟩
  rw [mem_closedBall_zero_iff, norm_exp]
  exact Real.exp_le_one_iff.2 hL

/-- The behaviour at the origin for `b ∉ ℤ`. -/
theorem exists_norm_tricomi_le {b : ℂ} (hb : sin (π * b) ≠ 0) (a : ℂ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ L : ℂ, L.re ≤ 0 → ‖tricomi a b L‖ ≤ C * (1 + ‖exp ((1 - b) * L)‖) := by
  obtain ⟨C₁, h1, h2⟩ := exists_norm_kummer_exp_le a b
  obtain ⟨C₂, h3, h4⟩ := exists_norm_kummer_exp_le (a - b + 1) (2 - b)
  refine ⟨‖π / sin (π * b)‖ * (‖(Gamma (a - b + 1))⁻¹‖ * C₁ + ‖(Gamma a)⁻¹‖ * C₂), by positivity,
    fun L hL ↦ ?_⟩
  rw [tricomi_eq_tricomiLog hb, tricomiLog, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul, norm_mul, norm_mul]
  set E := ‖exp ((1 - b) * L)‖
  have hE : 0 ≤ E := norm_nonneg _
  calc _ ≤ ‖(Gamma (a - b + 1))⁻¹‖ * C₁ + ‖(Gamma a)⁻¹‖ * (E * C₂) := by
        gcongr
        exacts [h2 L hL, h4 L hL]
    _ ≤ _ := by
        have h5 : 0 ≤ ‖(Gamma (a - b + 1))⁻¹‖ * C₁ * E := by positivity
        have h6 : 0 ≤ ‖(Gamma a)⁻¹‖ * C₂ := by positivity
        nlinarith

/-- The behaviour at the origin for `b = 1, 2, …`. The logarithm is multiplied by `z ^ n`. -/
theorem exists_norm_tricomi_nat_le (a : ℂ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ L : ℂ, L.re ≤ 0 → ‖exp (n * L) * tricomi a (1 + n) L‖ ≤ C * (1 + ‖L‖ * ‖exp (n * L)‖) := by
  set H₁ : ℂ → ℂ → ℂ := fun t z ↦
    z ^ n * ((Gamma (a - n - t))⁻¹ * regularizedHGFun {a} {1 + n + t} z)
  set H₂ : ℂ → ℂ → ℂ := fun t z ↦ (Gamma a)⁻¹ * regularizedHGFun {a - n - t} {1 - n - t} z
  have c1 : Continuous fun p : ℂ × ℂ ↦ H₁ p.1 p.2 :=
    (continuous_snd.pow n).mul ((continuous_inv_Gamma.comp
      (by fun_prop : Continuous fun p : ℂ × ℂ ↦ a - n - p.1)).mul (continuous_kummer.comp
        (f := fun p : ℂ × ℂ ↦ (a, 1 + n + p.1, p.2)) (by fun_prop)))
  have c2 : Continuous fun p : ℂ × ℂ ↦ H₂ p.1 p.2 :=
    continuous_const.mul (continuous_kummer.comp
      (f := fun p : ℂ × ℂ ↦ (a - n - p.1, 1 - n - p.1, p.2)) (by fun_prop))
  have d1 : ∀ z, Differentiable ℂ fun t ↦ H₁ t z := fun z ↦
    ((differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun t : ℂ ↦
      a - n - t)).mul (differentiable_kummer_param (α := fun _ ↦ a) (β := fun t ↦ 1 + n + t)
        (by fun_prop) (by fun_prop) z)).const_mul _
  have d2 : ∀ z, Differentiable ℂ fun t ↦ H₂ t z := fun z ↦
    (differentiable_kummer_param (α := fun t ↦ a - n - t) (β := fun t ↦ 1 - n - t)
      (by fun_prop) (by fun_prop) z).const_mul _
  -- the numerator
  have hN : ∀ t L, exp (n * L) * numer a (1 + n + t) L =
      H₁ t (exp L) - exp (-(t * L)) * H₂ t (exp L) := by
    intro t L
    have e1 : exp (n * L) = exp L ^ n := by rw [← exp_natCast_mul]
    have e2 : exp (n * L) * exp ((1 - (1 + n + t)) * L) = exp (-(t * L)) := by
      rw [← exp_add]; congr 1; ring
    simp only [numer, H₁, H₂]
    rw [show a - (1 + n + t) + 1 = a - n - t by ring, show 2 - (1 + n + t) = 1 - n - t by ring,
      ← e1]
    linear_combination -(Gamma a)⁻¹ * regularizedHGFun {a - n - t} {1 - n - t} (exp L) * e2
  have h0 : ∀ L, H₁ 0 (exp L) = H₂ 0 (exp L) := fun L ↦ by
    have h := hN 0 L
    rw [add_zero, numer_nat, mul_zero, zero_mul, neg_zero, exp_zero, one_mul] at h
    exact (sub_eq_zero.1 h.symm)
  -- bounds on the unit disk
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn (c1.sub c2).continuousOn
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun z ↦ (Gamma (a - n - 0))⁻¹ * regularizedHGFun {a} {1 + (n : ℂ) + 0} z)
      (Differentiable.continuous fun z ↦
        ((hasDerivAt_kummer a _ z).differentiableAt.const_mul _)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) (by simp))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  refine ⟨M + K, by positivity, fun L hL ↦ ?_⟩
  have hz : exp L ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_exp]; exact Real.exp_le_one_iff.2 hL
  set z := exp L
  have hq : ∀ t : ℂ, ‖t‖ < 1 → ‖H₁ t z - H₂ t z‖ ≤ M * ‖t‖ := by
    intro t ht
    have h := dist_le_div_mul_dist_of_mapsTo_ball (f := fun t ↦ H₁ t z - H₂ t z) (c := 0)
      (R₁ := 1) (R₂ := M) ((d1 z).sub (d2 z)).differentiableOn (fun s hs ↦ ?_)
        (mem_ball_zero_iff.2 ht)
    · simpa [h0 L, z] using h
    · have h := hM (s, z) ⟨Metric.ball_subset_closedBall hs, hz⟩
      simpa [h0 L, z] using h
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  -- the limit
  have hs : ∀ᶠ t in 𝓝[≠] (0 : ℂ), sin (π * (1 + n + t)) ≠ 0 := by
    have h1 : Tendsto (fun t : ℂ ↦ 1 + n + t) (𝓝[≠] 0) (𝓝[≠] (1 + n)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℂ ↦ 1 + n + t) (𝓝 0) (𝓝 (1 + n + 0)) :=
          (by fun_prop : Continuous fun t : ℂ ↦ 1 + n + t).tendsto 0
        rw [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht h
        exact ht (by simpa using h)
    exact h1.eventually (eventually_sin_ne _)
  have hlim : Tendsto (fun t ↦ exp (n * L) * tricomi a (1 + n + t) L) (𝓝[≠] 0)
      (𝓝 (exp (n * L) * tricomi a (1 + n) L)) := by
    have h1 : Continuous fun t ↦ exp (n * L) * tricomi a (1 + n + t) L :=
      continuous_const.mul (continuous_const.tricomi (by fun_prop) continuous_const)
    have h2 := h1.tendsto 0
    rw [add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hsin : Tendsto (fun t : ℂ ↦ ‖sin (π * (1 + n + t)) / t‖) (𝓝[≠] 0) (𝓝 π) := by
    have h1 : HasDerivAt (fun t : ℂ ↦ sin (π * (1 + n + t))) (cos (π * (1 + n + 0)) * π) 0 := by
      have : HasDerivAt (fun t : ℂ ↦ (π : ℂ) * (1 + n + t)) π 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_add (1 + n : ℂ)).const_mul (π : ℂ)
      exact this.csin
    have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).norm
    have h3 : sin (π * (1 + n + 0)) = 0 := by
      rw [add_zero, mul_comm]; exact_mod_cast sin_nat_mul_pi (1 + n)
    have h4 : ‖cos (π * (1 + n + 0)) * π‖ = π := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, add_zero,
        show (π : ℂ) * (1 + n) = ((((1 + n : ℕ) : ℝ) * π : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cos, Real.cos_nat_mul_pi]
      simp
    rw [h4] at h2
    refine h2.congr fun t ↦ ?_
    rw [slope_def_field, h3, sub_zero, sub_zero]
  have hexp : Tendsto (fun t : ℂ ↦ ‖(exp (-(t * L)) - 1) / t‖) (𝓝[≠] 0) (𝓝 ‖L‖) := by
    have h1 : HasDerivAt (fun t : ℂ ↦ exp (-(t * L))) (exp (-(0 * L)) * -L) 0 := by
      have : HasDerivAt (fun t : ℂ ↦ -(t * L)) (-L) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const L).fun_neg
      exact this.cexp
    have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).norm
    simp only [zero_mul, neg_zero, exp_zero, one_mul, norm_neg] at h2
    refine h2.congr fun t ↦ ?_
    rw [slope_def_field]; simp
  have hH : Tendsto (fun t : ℂ ↦ ‖H₂ t z‖) (𝓝[≠] 0) (𝓝 ‖H₂ 0 z‖) :=
    ((d2 z).continuous.tendsto 0).norm.mono_left nhdsWithin_le_nhds
  have h5 := (hlim.norm.mul hsin)
  have h6 : Tendsto (fun t ↦ π * (M + ‖(exp (-(t * L)) - 1) / t‖ * ‖H₂ t z‖)) (𝓝[≠] 0)
      (𝓝 (π * (M + ‖L‖ * ‖H₂ 0 z‖))) := ((hexp.mul hH).const_add M).const_mul π
  have h7 := le_of_tendsto_of_tendsto h5 h6 ?_
  · have h8 : ‖H₂ 0 z‖ ≤ ‖exp (n * L)‖ * K := by
      rw [← h0 L]
      simp only [H₁]
      rw [norm_mul, show exp L ^ n = exp (n * L) by rw [← exp_natCast_mul]]
      gcongr
      exact hK _ hz
    rw [mul_comm π, mul_le_mul_iff_left₀ Real.pi_pos] at h7
    refine h7.trans ?_
    set E := ‖exp (n * L)‖
    have hE : 0 ≤ E := norm_nonneg _
    have hL0 := norm_nonneg L
    calc _ ≤ M + ‖L‖ * (E * K) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hL0 hE) hM0]
  · have hb : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with t ht
      exact mem_ball_zero_iff.1 ht
    filter_upwards [self_mem_nhdsWithin, hb, hs] with t ht0 ht1 hts
    have ht0 : t ≠ 0 := ht0
    have e : exp (n * L) * tricomi a (1 + n + t) L * (sin (π * (1 + n + t)) / t) =
        π * ((H₁ t z - H₂ t z) / t - (exp (-(t * L)) - 1) / t * H₂ t z) := by
      rw [tricomi_eq_tricomiLog hts, tricomiLog_eq]
      have := hN t L
      generalize exp (-(t * L)) = Q at this ⊢
      field_simp
      linear_combination this
    rw [← norm_mul, e, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) Real.pi_pos.le
    rw [norm_mul]
    gcongr
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 ht0)]
    exact hq t ht1

end Complex
