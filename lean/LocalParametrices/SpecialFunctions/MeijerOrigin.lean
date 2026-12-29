module

public import LocalParametrices.SpecialFunctions.MeijerG
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Behaviour of Meijer G-functions at the origin

With `ℓ = log z`, the origin corresponds to `Re ℓ → -∞`. The predicate `IsOriginO β n f` says that
`f = O (exp (β Re ℓ) (1 + |Re ℓ|) ^ n)`, uniformly on horizontal strips; in the variable `z` this
is `O (|z| ^ β (1 + |log |z||) ^ n)`.

* `isOriginO_meijerG`: the size of `G^{m,0}_{0,q}`, with the exact power of the logarithm.
* `exists_sub_isOriginO_meijerG`: if one parameter is smaller than the others by less than one,
  its contribution is a multiple of `exp (b ℓ)`.
* `eq_zero_of_eulerProd_eq`: an equation `∏ (ϑ - b) f = k z f` has no small solutions.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace RiemannHilbert

/-! ### The predicate -/

/-- `f = O (exp (β Re ℓ) (1 + |Re ℓ|) ^ n)` as `Re ℓ → -∞`, uniformly on horizontal strips. -/
def IsOriginO (β : ℝ) (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ A : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℂ, ℓ.re ≤ A → |ℓ.im| ≤ A →
    ‖f ℓ‖ ≤ C * (Real.exp (β * ℓ.re) * (1 + |ℓ.re|) ^ n)

namespace IsOriginO

variable {β β' : ℝ} {n n' : ℕ} {f g : ℂ → ℂ}

/-- It is enough to have the bound in the left half plane. -/
theorem of_nonpos (hf : Continuous f) (h : ∀ A : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℂ, ℓ.re ≤ 0 →
    |ℓ.im| ≤ A → ‖f ℓ‖ ≤ C * (Real.exp (β * ℓ.re) * (1 + |ℓ.re|) ^ n)) : IsOriginO β n f := by
  intro A
  obtain ⟨C, hC, h1⟩ := h A
  have hcont : Continuous fun ℓ : ℂ ↦ ‖f ℓ‖ * Real.exp (-(β * ℓ.re)) :=
    hf.norm.mul (by fun_prop)
  obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm (isCompact_Icc (a := -A) (b := A))
    (s := Icc (0 : ℝ) A)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨C + |M|, by positivity, fun ℓ h2 h3 ↦ ?_⟩
  rcases le_total ℓ.re 0 with h4 | h4
  · refine (h1 ℓ h4 h3).trans ?_
    gcongr
    exact le_add_of_nonneg_right (abs_nonneg M)
  · have h5 := (le_abs_self _).trans ((hM ℓ ⟨⟨h4, h2⟩, abs_le.1 h3⟩).trans (le_abs_self M))
    calc ‖f ℓ‖ = ‖f ℓ‖ * Real.exp (-(β * ℓ.re)) * (Real.exp (β * ℓ.re) * 1) := by
          rw [mul_one, mul_assoc, ← Real.exp_add]; simp
      _ ≤ (C + |M|) * (Real.exp (β * ℓ.re) * (1 + |ℓ.re|) ^ n) := by
          gcongr
          · exact h5.trans (le_add_of_nonneg_left hC)
          · exact one_le_pow₀ (by linarith [abs_nonneg ℓ.re])

theorem add (h : IsOriginO β n f) (h' : IsOriginO β n g) : IsOriginO β n fun ℓ ↦ f ℓ + g ℓ := by
  intro A
  obtain ⟨C, hC, h1⟩ := h A
  obtain ⟨C', hC', h1'⟩ := h' A
  refine ⟨C + C', by positivity, fun ℓ h2 h3 ↦ (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (h1 ℓ h2 h3) (h1' ℓ h2 h3)

theorem const_mul (h : IsOriginO β n f) (k : ℂ) : IsOriginO β n fun ℓ ↦ k * f ℓ := by
  intro A
  obtain ⟨C, hC, h1⟩ := h A
  refine ⟨‖k‖ * C, by positivity, fun ℓ h2 h3 ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 ℓ h2 h3) (norm_nonneg k)

theorem congr (h : IsOriginO β n f) (hfg : ∀ ℓ, f ℓ = g ℓ) : IsOriginO β n g :=
  (funext hfg : f = g) ▸ h

theorem mono_pow (h : IsOriginO β n f) (hn : n ≤ n') : IsOriginO β n' f := by
  intro A
  obtain ⟨C, hC, h1⟩ := h A
  refine ⟨C, hC, fun ℓ h2 h3 ↦ (h1 ℓ h2 h3).trans ?_⟩
  gcongr
  linarith [abs_nonneg ℓ.re]

/-- A power of the logarithm is smaller than every power. -/
theorem exists_pow_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u → (1 + u) ^ n ≤ K * Real.exp (δ * u) := by
  refine ⟨(n.factorial : ℝ) / δ ^ n * Real.exp δ, by positivity, fun u hu ↦ ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (δ * (1 + u)) (by positivity) n
  rw [mul_pow, div_le_iff₀ (by positivity)] at h1
  calc (1 + u) ^ n = δ ^ n * (1 + u) ^ n / δ ^ n := by field_simp
    _ ≤ Real.exp (δ * (1 + u)) * n.factorial / δ ^ n := by gcongr
    _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring

theorem mono_exp (h : IsOriginO β' n f) (hβ : β < β') : IsOriginO β 0 f := by
  intro A
  obtain ⟨C, hC, h1⟩ := h A
  obtain ⟨K, hK, h4⟩ := exists_pow_le (sub_pos.2 hβ) n
  refine ⟨C * K * Real.exp (2 * (β' - β) * |A|), by positivity, fun ℓ h2 h3 ↦
    (h1 ℓ h2 h3).trans ?_⟩
  calc C * (Real.exp (β' * ℓ.re) * (1 + |ℓ.re|) ^ n)
      ≤ C * (Real.exp (β' * ℓ.re) * (K * Real.exp ((β' - β) * |ℓ.re|))) := by
        gcongr; exact h4 _ (abs_nonneg _)
    _ = C * K * Real.exp (β' * ℓ.re + (β' - β) * |ℓ.re|) := by rw [Real.exp_add]; ring
    _ ≤ C * K * (Real.exp (2 * (β' - β) * |A|) * Real.exp (β * ℓ.re)) := by
        rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h5 : ℓ.re + |ℓ.re| ≤ 2 * |A| := by
          rcases le_total ℓ.re 0 with h | h
          · rw [abs_of_nonpos h]; linarith [abs_nonneg A]
          · rw [abs_of_nonneg h]; linarith [le_abs_self A]
        nlinarith [mul_le_mul_of_nonneg_left h5 (sub_pos.2 hβ).le]
    _ = _ := by simp; ring

theorem comp_add (h : IsOriginO β n f) (k : ℂ) : IsOriginO β n fun ℓ ↦ f (ℓ + k) := by
  intro A
  obtain ⟨C, hC, h1⟩ := h (|A| + ‖k‖)
  refine ⟨C * (Real.exp (β * k.re) * (1 + |k.re|) ^ n), by positivity, fun ℓ h2 h3 ↦ ?_⟩
  have h4 := abs_re_le_norm k
  have h5 := abs_im_le_norm k
  refine (h1 (ℓ + k) ?_ ?_).trans ?_
  · rw [add_re]; linarith [le_abs_self A, le_abs_self k.re]
  · rw [add_im]; linarith [abs_add_le ℓ.im k.im, le_abs_self A]
  · have h6 : 1 + |ℓ.re + k.re| ≤ (1 + |k.re|) * (1 + |ℓ.re|) := by
      nlinarith [abs_add_le ℓ.re k.re, mul_nonneg (abs_nonneg ℓ.re) (abs_nonneg k.re)]
    rw [add_re, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    calc _ ≤ Real.exp (β * (ℓ.re + k.re)) * ((1 + |k.re|) * (1 + |ℓ.re|)) ^ n := by gcongr
      _ = _ := by rw [mul_pow, mul_add, Real.exp_add]; ring

/-- Cauchy's estimate: the bound passes to the derivative. -/
theorem deriv (hf : Differentiable ℂ f) (h : IsOriginO β n f) : IsOriginO β n (deriv f) := by
  intro A
  obtain ⟨C, hC, h1⟩ := h (A + 1)
  refine ⟨C * (Real.exp |β| * 2 ^ n), by positivity, fun ℓ h2 h3 ↦ ?_⟩
  have h4 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := f) (c := ℓ) (R := 1)
    (C := C * (Real.exp |β| * 2 ^ n) * (Real.exp (β * ℓ.re) * (1 + |ℓ.re|) ^ n)) one_pos
    hf.diffContOnCl fun w hw ↦ ?_
  · simpa using h4
  have h5 : ‖w - ℓ‖ = 1 := mem_sphere_iff_norm.1 hw
  have h6 := abs_re_le_norm (w - ℓ)
  have h7 := abs_im_le_norm (w - ℓ)
  rw [sub_re, h5] at h6
  rw [sub_im, h5] at h7
  refine (h1 w (by linarith [(abs_le.1 h6).2]) ?_).trans ?_
  · linarith [abs_sub_abs_le_abs_sub w.im ℓ.im]
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h8 : β * w.re ≤ |β| + β * ℓ.re := by
      have : β * (w.re - ℓ.re) ≤ |β| * 1 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; gcongr
      linarith
    have h9 : 1 + |w.re| ≤ 2 * (1 + |ℓ.re|) := by
      linarith [abs_sub_abs_le_abs_sub w.re ℓ.re, abs_nonneg ℓ.re]
    calc _ ≤ Real.exp (|β| + β * ℓ.re) * (2 * (1 + |ℓ.re|)) ^ n := by gcongr
      _ = _ := by rw [mul_pow, Real.exp_add]; ring

theorem eulerOp (hf : Differentiable ℂ f) (h : IsOriginO β n f) (b : ℝ) :
    IsOriginO β n (eulerOp b f) :=
  ((h.deriv hf).add (h.const_mul (-b))).congr fun ℓ ↦ by
    simp only [RiemannHilbert.eulerOp]; ring

end IsOriginO

theorem isOriginO_exp (b : ℝ) : IsOriginO b 0 fun ℓ ↦ exp (b * ℓ) := fun _ ↦
  ⟨1, zero_le_one, fun ℓ _ _ ↦ by simp [norm_exp]⟩

/-! ### Integration of one factor -/

/-- The function `exp (-b ℓ) f ℓ`, whose derivative is `exp (-b ℓ) (ϑ - b) f`. -/
theorem hasDerivAt_exp_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (b : ℝ) (ℓ : ℂ) :
    HasDerivAt (fun ℓ ↦ exp (-(b * ℓ)) * f ℓ) (exp (-(b * ℓ)) * eulerOp b f ℓ) ℓ := by
  have h1 := (((hasDerivAt_id ℓ).const_mul (b : ℂ)).neg.cexp).mul (hf ℓ).hasDerivAt
  refine h1.congr_deriv ?_
  simp only [id, eulerOp, Pi.neg_apply]; ring

/-- The increment along a horizontal line. -/
theorem norm_sub_le_of_deriv_le {h h' : ℂ → ℂ} (hh : ∀ ℓ, HasDerivAt h (h' ℓ) ℓ)
    {x₀ x₁ y : ℝ} (hx : x₀ ≤ x₁) {B B' : ℝ → ℝ} (hB : ∀ x, HasDerivAt B (B' x) x)
    (hb : ∀ x ∈ Icc x₀ x₁, ‖h' (x + y * I)‖ ≤ B' x) :
    ‖h (x₁ + y * I) - h (x₀ + y * I)‖ ≤ B x₁ - B x₀ := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ h (x + y * I) - h (x₀ + y * I)) (h' (x + y * I)) x :=
    fun x ↦ by
      have h2 : HasDerivAt (fun x : ℝ ↦ (x + y * I : ℂ)) 1 x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).add_const (y * I)
      simpa using ((hh (x + y * I)).scomp x h2).sub_const (h (x₀ + y * I))
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ ↦ (h1 x).continuousAt.continuousWithinAt) (fun x _ ↦ (h1 x).hasDerivWithinAt)
    (by simp) (fun x ↦ (hB x).sub_const (B x₀)) (fun x hx ↦ hb x ⟨hx.1, hx.2.le⟩) ⟨hx, le_rfl⟩

theorem hasDerivAt_exp_div {δ : ℝ} (hδ : δ ≠ 0) (K x : ℝ) :
    HasDerivAt (fun x ↦ K * Real.exp (δ * x) / δ) (K * Real.exp (δ * x)) x := by
  have h4 := ((((hasDerivAt_id x).const_mul δ).exp).const_mul K).div_const δ
  refine h4.congr_deriv ?_
  simp only [id]; field_simp

theorem norm_exp_neg_mul (b : ℝ) (ℓ : ℂ) : ‖exp (-(b * ℓ))‖ = Real.exp (-(b * ℓ.re)) := by
  simp [norm_exp]

theorem norm_eq_exp_mul (b : ℝ) (f : ℂ → ℂ) (ℓ : ℂ) :
    ‖f ℓ‖ = Real.exp (b * ℓ.re) * ‖exp (-(b * ℓ)) * f ℓ‖ := by
  rw [norm_mul, norm_exp_neg_mul, ← mul_assoc, ← Real.exp_add]; simp

theorem re_add_im_mul (ℓ : ℂ) : (ℓ.re : ℂ) + ℓ.im * I = ℓ := re_add_im ℓ

/-- The common part of the two integration lemmas. -/
private theorem norm_deriv_exp_mul_le {f : ℂ → ℂ} {b β A C : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (h : ∀ ℓ : ℂ, ℓ.re ≤ A → |ℓ.im| ≤ A →
      ‖f ℓ‖ ≤ C * (Real.exp (β * ℓ.re) * (1 + |ℓ.re|) ^ n))
    {x₀ x y : ℝ} (hy : |y| ≤ A) (h0 : x₀ ≤ x) (h1 : x ≤ 0) :
    ‖exp (-(b * (x + y * I))) * f (x + y * I)‖ ≤
      C * (1 + |x₀|) ^ n * Real.exp ((β - b) * x) := by
  have h2 := h (x + y * I) (by simpa using h1.trans ((abs_nonneg y).trans hy)) (by simpa using hy)
  have e : (x + y * I : ℂ).re = x := by simp
  rw [norm_mul, norm_exp_neg_mul]
  rw [e] at h2 ⊢
  calc _ ≤ Real.exp (-(b * x)) * (C * (Real.exp (β * x) * (1 + |x₀|) ^ n)) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (Real.exp_nonneg _)
        have : |x| ≤ |x₀| := by
          rw [abs_of_nonpos h1, abs_of_nonpos (h0.trans h1)]; linarith
        gcongr
    _ = C * (1 + |x₀|) ^ n * (Real.exp (-(b * x)) * Real.exp (β * x)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- Integration of `(ϑ - b) f = g` if `g` is larger than `exp (b ℓ)`. -/
theorem isOriginO_of_eulerOp_of_lt {f : ℂ → ℂ} (hf : Differentiable ℂ f) {b β : ℝ} {n : ℕ}
    (hβ : β < b) (h : IsOriginO β n (eulerOp b f)) : IsOriginO β n f := by
  refine .of_nonpos hf.continuous fun A ↦ ?_
  obtain ⟨C, hC, h1⟩ := h A
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    (f := fun y : ℝ ↦ f (y * I)) (hf.continuous.comp (by fun_prop)).continuousOn
  refine ⟨|M| + C / (b - β), add_nonneg (abs_nonneg M) (div_nonneg hC (by linarith)),
    fun ℓ h2 h3 ↦ ?_⟩
  set x := ℓ.re
  set y := ℓ.im
  have h4 := norm_sub_le_of_deriv_le (hasDerivAt_exp_mul hf b) (y := y) h2
    (hasDerivAt_exp_div (show β - b ≠ 0 by linarith) (C * (1 + |x|) ^ n))
    fun t ht ↦ norm_deriv_exp_mul_le hC h1 h3 ht.1 ht.2
  have h5 := (hM y (abs_le.1 h3)).trans (le_abs_self M)
  simp only [ofReal_zero, zero_add, mul_zero, Real.exp_zero, mul_one] at h4
  rw [re_add_im_mul] at h4
  set H := exp (-(b * ℓ)) * f ℓ
  have h6 : ‖H‖ ≤ |M| + C * (1 + |x|) ^ n * Real.exp ((β - b) * x) / (b - β) := by
    have h7 : ‖exp (-(b * (y * I))) * f (y * I)‖ ≤ |M| := by
      rw [norm_mul, norm_exp_neg_mul]; simpa using h5
    have h8 := norm_le_norm_add_norm_sub' H (exp (-(b * (y * I))) * f (y * I))
    rw [norm_sub_rev] at h8
    have h9 : C * (1 + |x|) ^ n / (β - b) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h10 : C * (1 + |x|) ^ n * Real.exp ((β - b) * x) / (β - b) =
        -(C * (1 + |x|) ^ n * Real.exp ((β - b) * x) / (b - β)) := by
      rw [← neg_sub b β, div_neg]
    linarith
  rw [norm_eq_exp_mul b f ℓ]
  have h11 : Real.exp (b * x) ≤ Real.exp (β * x) * (1 + |x|) ^ n :=
    (Real.exp_le_exp.2 (by nlinarith)).trans
      (le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_pow₀ (by linarith [abs_nonneg x])))
  calc _ ≤ Real.exp (b * x) * (|M| + C * (1 + |x|) ^ n * Real.exp ((β - b) * x) / (b - β)) := by
        gcongr
    _ = |M| * Real.exp (b * x) + C / (b - β) * (1 + |x|) ^ n *
          (Real.exp (b * x) * Real.exp ((β - b) * x)) := by ring
    _ = |M| * Real.exp (b * x) + C / (b - β) * (Real.exp (β * x) * (1 + |x|) ^ n) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ _ := by rw [add_mul]; gcongr

/-- Integration of `(ϑ - b) f = g` if `g` has the size of `exp (b ℓ)`: one more logarithm. -/
theorem isOriginO_of_eulerOp_self {f : ℂ → ℂ} (hf : Differentiable ℂ f) {b : ℝ} {n : ℕ}
    (h : IsOriginO b n (eulerOp b f)) : IsOriginO b (n + 1) f := by
  refine .of_nonpos hf.continuous fun A ↦ ?_
  obtain ⟨C, hC, h1⟩ := h A
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    (f := fun y : ℝ ↦ f (y * I)) (hf.continuous.comp (by fun_prop)).continuousOn
  refine ⟨|M| + C, by positivity, fun ℓ h2 h3 ↦ ?_⟩
  set x := ℓ.re
  set y := ℓ.im
  have h4 := norm_sub_le_of_deriv_le (hasDerivAt_exp_mul hf b) (y := y) h2
    (B := fun t ↦ C * (1 + |x|) ^ n * t) (B' := fun _ ↦ C * (1 + |x|) ^ n)
    (fun t ↦ by simpa using (hasDerivAt_id t).const_mul (C * (1 + |x|) ^ n))
    fun t ht ↦ (norm_deriv_exp_mul_le hC h1 h3 ht.1 ht.2).trans (by simp)
  have h5 := (hM y (abs_le.1 h3)).trans (le_abs_self M)
  simp only [ofReal_zero, zero_add, mul_zero] at h4
  rw [re_add_im_mul] at h4
  set H := exp (-(b * ℓ)) * f ℓ
  have h6 : ‖H‖ ≤ |M| + C * (1 + |x|) ^ n * |x| := by
    have h7 : ‖exp (-(b * (y * I))) * f (y * I)‖ ≤ |M| := by
      rw [norm_mul, norm_exp_neg_mul]; simpa using h5
    have h8 := norm_le_norm_add_norm_sub' H (exp (-(b * (y * I))) * f (y * I))
    rw [norm_sub_rev] at h8
    rw [abs_of_nonpos h2]
    rw [abs_of_nonpos h2] at h4
    linarith
  have h7 : ‖H‖ ≤ (|M| + C) * (1 + |x|) ^ (n + 1) := by
    refine h6.trans ?_
    have h8 : (1 : ℝ) ≤ (1 + |x|) ^ (n + 1) := one_le_pow₀ (by linarith [abs_nonneg x])
    have h9 : C * (1 + |x|) ^ n * |x| ≤ C * (1 + |x|) ^ (n + 1) := by
      rw [pow_succ, ← mul_assoc]; gcongr; linarith
    nlinarith [abs_nonneg M]
  rw [norm_eq_exp_mul b f ℓ]
  calc _ ≤ Real.exp (b * x) * ((|M| + C) * (1 + |x|) ^ (n + 1)) := by gcongr
    _ = _ := by ring

/-- Integration of `(ϑ - b) f = g` if `g` is smaller than `exp (b ℓ)`: up to a multiple of
`exp (b ℓ)`, the function `f` is as small as `g`. -/
theorem exists_sub_isOriginO_of_eulerOp {f : ℂ → ℂ} (hf : Differentiable ℂ f) {b β : ℝ} {n : ℕ}
    (hβ : b < β) (h : IsOriginO β n (eulerOp b f)) :
    ∃ a : ℂ, IsOriginO β n fun ℓ ↦ f ℓ - a * exp (b * ℓ) := by
  set δ := β - b with hδ
  have hδ0 : 0 < δ := sub_pos.2 hβ
  set h' : ℂ → ℂ := fun ℓ ↦ exp (-(b * ℓ)) * f ℓ with hh'
  obtain ⟨K, hK, hK1⟩ := IsOriginO.exists_pow_le (half_pos hδ0) n
  -- the derivative of `h'`
  have key : ∀ A C : ℝ, 0 ≤ C → (∀ ℓ : ℂ, ℓ.re ≤ A → |ℓ.im| ≤ A →
      ‖eulerOp b f ℓ‖ ≤ C * (Real.exp (β * ℓ.re) * (1 + |ℓ.re|) ^ n)) → ∀ x₁ : ℝ, x₁ ≤ 0 →
      ∀ x ≤ x₁, ∀ y : ℝ, |y| ≤ A → ‖exp (-(b * (x + y * I))) * eulerOp b f (x + y * I)‖ ≤
        C * K * (1 + |x₁|) ^ n * Real.exp (δ / 2 * x₁) * Real.exp (δ / 2 * x) := by
    intro A C hC h1 x₁ hx₁ x hx y hy
    refine (norm_deriv_exp_mul_le hC h1 hy le_rfl (hx.trans hx₁)).trans ?_
    have h2 : 1 + |x| ≤ (1 + |x₁|) * (1 + (x₁ - x)) := by
      rw [abs_of_nonpos hx₁, abs_of_nonpos (hx.trans hx₁)]
      nlinarith [mul_nonneg (neg_nonneg.2 hx₁) (sub_nonneg.2 hx)]
    calc C * (1 + |x|) ^ n * Real.exp ((β - b) * x)
        ≤ C * ((1 + |x₁|) ^ n * (K * Real.exp (δ / 2 * (x₁ - x)))) * Real.exp ((β - b) * x) := by
          gcongr
          refine (pow_le_pow_left₀ (by positivity) h2 n).trans ?_
          rw [mul_pow]
          gcongr
          exact hK1 _ (sub_nonneg.2 hx)
      _ = C * K * (1 + |x₁|) ^ n *
            (Real.exp (δ / 2 * (x₁ - x)) * Real.exp ((β - b) * x)) := by ring
      _ = C * K * (1 + |x₁|) ^ n * (Real.exp (δ / 2 * x₁) * Real.exp (δ / 2 * x)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← hδ]; ring_nf
      _ = _ := by ring
  -- increments along horizontal lines
  have key2 : ∀ A C : ℝ, 0 ≤ C → (∀ ℓ : ℂ, ℓ.re ≤ A → |ℓ.im| ≤ A →
      ‖eulerOp b f ℓ‖ ≤ C * (Real.exp (β * ℓ.re) * (1 + |ℓ.re|) ^ n)) → ∀ x₁ : ℝ, x₁ ≤ 0 →
      ∀ x ≤ x₁, ∀ y : ℝ, |y| ≤ A → ‖h' (x₁ + y * I) - h' (x + y * I)‖ ≤
        C * K * (2 / δ) * ((1 + |x₁|) ^ n * Real.exp (δ * x₁)) := by
    intro A C hC h1 x₁ hx₁ x hx y hy
    have h2 := norm_sub_le_of_deriv_le (hasDerivAt_exp_mul hf b) (y := y) hx
      (hasDerivAt_exp_div (half_pos hδ0).ne' (C * K * (1 + |x₁|) ^ n * Real.exp (δ / 2 * x₁)))
      fun t ht ↦ key A C hC h1 x₁ hx₁ t ht.2 y hy
    refine h2.trans ?_
    have h3 : 0 ≤ C * K * (1 + |x₁|) ^ n * Real.exp (δ / 2 * x₁) * Real.exp (δ / 2 * x) /
      (δ / 2) := by positivity
    refine (sub_le_self _ h3).trans (le_of_eq ?_)
    rw [mul_assoc (C * K * (1 + |x₁|) ^ n), ← Real.exp_add,
      show δ / 2 * x₁ + δ / 2 * x₁ = δ * x₁ by ring]
    field_simp
  -- the limit on the real axis
  have hlim0 : Tendsto (fun x : ℝ ↦ (1 + |x|) ^ n * Real.exp (δ * x)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ K * Real.exp (δ / 2 * x)) atBot (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_pos (half_pos hδ0)).2 tendsto_id)).const_mul K
      simpa using this
    refine squeeze_zero' (.of_forall fun x ↦ by positivity) ?_ h1
    filter_upwards [eventually_le_atBot 0] with x hx
    calc _ ≤ K * Real.exp (δ / 2 * |x|) * Real.exp (δ * x) := by
          gcongr; exact hK1 _ (abs_nonneg x)
      _ = _ := by rw [mul_assoc, ← Real.exp_add, abs_of_nonpos hx]; ring_nf
  obtain ⟨C₀, hC₀, h0⟩ := h 0
  obtain ⟨a, ha⟩ : ∃ a, Tendsto (fun x : ℝ ↦ h' x) atBot (𝓝 a) := by
    refine cauchySeq_tendsto_of_complete (u := fun x : ℝᵒᵈ ↦ h' ((OrderDual.ofDual x : ℝ) : ℂ)) ?_
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    have h1 := (hlim0.const_mul (C₀ * K * (2 / δ))).eventually (gt_mem_nhds (by simpa using hε))
    obtain ⟨x₁, h2, h3⟩ := (h1.and (eventually_le_atBot 0)).exists
    refine ⟨OrderDual.toDual x₁, fun x hx ↦ ?_⟩
    have h4 := key2 0 C₀ hC₀ h0 x₁ h3 (OrderDual.ofDual x) hx 0 (by simp)
    simp only [ofReal_zero, zero_mul, add_zero] at h4
    rw [dist_comm, dist_eq_norm]
    exact h4.trans_lt h2
  refine ⟨a, .of_nonpos (hf.continuous.sub (by fun_prop)) fun A ↦ ?_⟩
  obtain ⟨C, hC, h1⟩ := h |A|
  refine ⟨C * K * (2 / δ) + C * K * |A|, by positivity, fun ℓ h2 h3 ↦ ?_⟩
  set x := ℓ.re
  set y := ℓ.im
  have hy : |y| ≤ |A| := h3.trans (le_abs_self A)
  have h4 : ‖h' x - a‖ ≤ C * K * (2 / δ) * ((1 + |x|) ^ n * Real.exp (δ * x)) := by
    refine le_of_tendsto (ha.const_sub (h' x)).norm ?_
    filter_upwards [eventually_le_atBot x] with t ht
    simpa using key2 |A| C hC h1 x h2 t ht 0 (by simp)
  have h5 : ‖h' ℓ - h' x‖ ≤ C * K * |A| * ((1 + |x|) ^ n * Real.exp (δ * x)) := by
    have h6 := (convex_segment (𝕜 := ℝ) (x : ℂ) ℓ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h') (f' := fun ℓ ↦ exp (-(b * ℓ)) * eulerOp b f ℓ)
      (C := C * K * ((1 + |x|) ^ n * Real.exp (δ * x)))
      (fun w _ ↦ (hasDerivAt_exp_mul hf b w).hasDerivWithinAt) (fun w hw ↦ ?_)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    · refine h6.trans ?_
      have h7 : ‖ℓ - x‖ = |y| := by
        rw [show ℓ - x = y * I by linear_combination -re_add_im_mul ℓ]; simp
      rw [h7]
      calc _ ≤ C * K * ((1 + |x|) ^ n * Real.exp (δ * x)) * |A| := by gcongr
        _ = _ := by ring
    · obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
      have h8 : s • (x : ℂ) + t • ℓ = x + (t * y : ℝ) * I := by
        apply Complex.ext
        · simp only [real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re,
            mul_zero, I_im, mul_one, sub_self, add_zero]
          rw [show ℓ.re = x from rfl, ← add_mul, hst, one_mul]
        · simp [y]
      have h9 : |t * y| ≤ |A| := by
        rw [abs_mul, abs_of_nonneg ht]
        exact (mul_le_of_le_one_left (abs_nonneg y) (by linarith)).trans hy
      rw [h8]
      refine (key |A| C hC h1 x h2 x le_rfl (t * y) h9).trans (le_of_eq ?_)
      rw [mul_assoc (C * K * (1 + |x|) ^ n), ← Real.exp_add,
        show δ / 2 * x + δ / 2 * x = δ * x by ring]; ring
  have h6 : exp (-(b * ℓ)) * (f ℓ - a * exp (b * ℓ)) = h' ℓ - h' x + (h' x - a) := by
    have : exp (-(b * ℓ)) * exp (b * ℓ) = 1 := by rw [← Complex.exp_add]; simp
    simp only [hh']
    linear_combination -a * this
  rw [norm_eq_exp_mul b (fun ℓ ↦ f ℓ - a * exp (b * ℓ)) ℓ, h6]
  calc _ ≤ Real.exp (b * x) * ((C * K * (2 / δ) + C * K * |A|) *
        ((1 + |x|) ^ n * Real.exp (δ * x))) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [add_mul]; linarith
    _ = (C * K * (2 / δ) + C * K * |A|) * ((Real.exp (b * x) * Real.exp (δ * x)) *
        (1 + |x|) ^ n) := by ring
    _ = _ := by rw [← Real.exp_add, hδ]; ring_nf

/-! ### Integration of a product of factors -/

theorem eulerOp_comm (b c : ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    eulerOp b (eulerOp c f) = eulerOp c (eulerOp b f) := by
  have h : ∀ b : ℝ, deriv (eulerOp b f) = fun ℓ ↦ deriv (deriv f) ℓ - b * deriv f ℓ := fun b ↦ by
    funext ℓ
    exact ((hf.deriv ℓ).hasDerivAt.sub ((hf ℓ).hasDerivAt.const_mul (b : ℂ))).deriv
  funext ℓ
  change deriv (eulerOp c f) ℓ - b * eulerOp c f ℓ = deriv (eulerOp b f) ℓ - c * eulerOp b f ℓ
  rw [h, h]
  simp only [eulerOp]; ring

/-- The order of the factors does not matter. -/
theorem eulerProd_perm {L L' : List ℝ} (h : L.Perm L') {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    eulerProd L f = eulerProd L' f := by
  induction h generalizing f with
  | nil => rfl
  | cons b _ ih => exact ih (differentiable_eulerOp b hf)
  | swap b c L => rw [eulerProd_cons, eulerProd_cons, eulerProd_cons, eulerProd_cons,
      eulerOp_comm _ _ hf]
  | trans _ _ ih ih' => rw [ih hf, ih' hf]

theorem isOriginO_of_eulerProd_of_lt {β : ℝ} {n : ℕ} {L : List ℝ} (hL : ∀ b ∈ L, β < b)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : IsOriginO β n (eulerProd L f)) :
    IsOriginO β n f := by
  induction L generalizing f with
  | nil => exact h
  | cons b L ih =>
    exact isOriginO_of_eulerOp_of_lt hf (hL b List.mem_cons_self)
      (ih (fun c hc ↦ hL c (List.mem_cons_of_mem b hc)) (differentiable_eulerOp b hf) h)

theorem isOriginO_of_eulerProd_replicate {β κ : ℝ} (hκ : β < κ) (m : ℕ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h : IsOriginO κ 0 (eulerProd (List.replicate m β) f)) :
    IsOriginO β (m - 1) f := by
  induction m generalizing f with
  | zero => exact h.mono_exp hκ
  | succ m ih =>
    rw [List.replicate_succ, eulerProd_cons] at h
    rcases m.eq_zero_or_pos with rfl | hm
    · obtain ⟨a, ha⟩ := exists_sub_isOriginO_of_eulerOp hf hκ h
      exact ((ha.mono_exp hκ).add ((isOriginO_exp β).const_mul a)).congr fun ℓ ↦ by ring
    · have := isOriginO_of_eulerOp_self hf (ih (differentiable_eulerOp β hf) h)
      rwa [Nat.sub_add_cancel hm] at this

/-- **Integration of a product of factors.** If `∏ (ϑ - b) f` is smaller than `exp (β ℓ)`, and
`β` is at most the smallest of the `b`, then `f` has the size of `exp (β ℓ)`, with one logarithm
for each repetition of `β`. -/
theorem isOriginO_of_eulerProd {β κ : ℝ} (hκ : β < κ) {L : List ℝ} (hL : ∀ b ∈ L, β ≤ b)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : IsOriginO κ 0 (eulerProd L f)) :
    IsOriginO β (L.count β - 1) f := by
  have h1 : L.Perm (L.filter (fun b ↦ ¬ b = β) ++ List.replicate (L.count β) β) := by
    have h2 := List.filter_append_perm (fun b ↦ ¬ b = β) L
    refine h2.symm.trans (List.Perm.append_left _ (List.Perm.of_eq ?_))
    rw [← List.filter_eq]
    refine List.filter_congr fun b _ ↦ ?_
    simp
  rw [eulerProd_perm h1 hf, eulerProd_append] at h
  refine isOriginO_of_eulerProd_of_lt (fun b hb ↦ ?_) hf
    (isOriginO_of_eulerProd_replicate hκ _ (differentiable_eulerProd _ hf) h)
  rw [List.mem_filter] at hb
  exact lt_of_le_of_ne (hL b hb.1) fun h ↦ by simp [h] at hb

/-! ### Uniqueness of small solutions -/

theorem IsOriginO.eulerProd {β : ℝ} {n : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : IsOriginO β n f) (L : List ℝ) : IsOriginO β n (eulerProd L f) := by
  induction L generalizing f with
  | nil => exact h
  | cons b L ih => exact ih (differentiable_eulerOp b hf) (h.eulerOp hf b)

/-- One integration on the real axis, with a precise constant. -/
theorem norm_le_of_norm_eulerOp_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {b κ M x₁ : ℝ}
    (hb : b < κ) (h : IsOriginO κ 0 f)
    (hM : ∀ x : ℝ, x ≤ x₁ → ‖eulerOp b f x‖ ≤ M * Real.exp (κ * x)) {x : ℝ} (hx : x ≤ x₁) :
    ‖f x‖ ≤ M / (κ - b) * Real.exp (κ * x) := by
  have hδ : 0 < κ - b := sub_pos.2 hb
  obtain ⟨C, hC, h1⟩ := h |x₁|
  set h' : ℂ → ℂ := fun ℓ ↦ exp (-(b * ℓ)) * f ℓ
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM x hx)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have h2 : ∀ t ≤ x, ‖h' x - h' t‖ ≤ M / (κ - b) * Real.exp ((κ - b) * x) := by
    intro t ht
    have h3 := norm_sub_le_of_deriv_le (hasDerivAt_exp_mul hf b) (y := 0) ht
      (hasDerivAt_exp_div hδ.ne' M) fun s hs ↦ ?_
    · simp only [ofReal_zero, zero_mul, add_zero] at h3
      refine h3.trans ?_
      have h4 : 0 ≤ M * Real.exp ((κ - b) * t) / (κ - b) := by positivity
      refine (sub_le_self _ h4).trans (le_of_eq (by ring))
    · simp only [ofReal_zero, zero_mul, add_zero]
      rw [norm_mul, norm_exp_neg_mul, ofReal_re]
      calc _ ≤ Real.exp (-(b * s)) * (M * Real.exp (κ * s)) := by
            gcongr; exact hM s (hs.2.trans hx)
        _ = M * (Real.exp (-(b * s)) * Real.exp (κ * s)) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
  have h3 : Tendsto (fun t : ℝ ↦ h' t) atBot (𝓝 0) := by
    have h4 : Tendsto (fun t : ℝ ↦ C * Real.exp ((κ - b) * t)) atBot (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_pos hδ).2 tendsto_id)).const_mul C
      simpa using this
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [eventually_le_atBot (-|x₁|), eventually_le_atBot 0] with t ht ht0
    have h5 := h1 t (by rw [ofReal_re]; linarith [abs_nonneg x₁]) (by simp)
    rw [ofReal_re, pow_zero, mul_one] at h5
    rw [norm_mul, norm_exp_neg_mul, ofReal_re]
    calc _ ≤ Real.exp (-(b * t)) * (C * Real.exp (κ * t)) := by gcongr
      _ = C * (Real.exp (-(b * t)) * Real.exp (κ * t)) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have h4 : ‖h' x‖ ≤ M / (κ - b) * Real.exp ((κ - b) * x) := by
    refine le_of_tendsto (by simpa using (h3.const_sub (h' x)).norm) ?_
    filter_upwards [eventually_le_atBot x] with t ht using h2 t ht
  rw [norm_eq_exp_mul b f x, ofReal_re]
  calc _ ≤ Real.exp (b * x) * (M / (κ - b) * Real.exp ((κ - b) * x)) := by gcongr
    _ = M / (κ - b) * (Real.exp (b * x) * Real.exp ((κ - b) * x)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem exists_norm_le_of_eulerProd {L : List ℝ} {κ : ℝ} (hL : ∀ b ∈ L, b < κ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ f : ℂ → ℂ, Differentiable ℂ f → IsOriginO κ 0 f → ∀ M x₁ : ℝ,
      (∀ x : ℝ, x ≤ x₁ → ‖eulerProd L f x‖ ≤ M * Real.exp (κ * x)) →
      ∀ x : ℝ, x ≤ x₁ → ‖f x‖ ≤ M * θ * Real.exp (κ * x) := by
  induction L with
  | nil => exact ⟨1, one_pos, fun f _ _ M x₁ h x hx ↦ by simpa using h x hx⟩
  | cons b L ih =>
    obtain ⟨θ, hθ, h1⟩ := ih fun c hc ↦ hL c (List.mem_cons_of_mem b hc)
    have hb := sub_pos.2 (hL b List.mem_cons_self)
    refine ⟨θ / (κ - b), by positivity, fun f hf h2 M x₁ h3 x hx ↦ ?_⟩
    have := norm_le_of_norm_eulerOp_le hf (hL b List.mem_cons_self) h2
      (h1 _ (differentiable_eulerOp b hf) (h2.eulerOp hf b) M x₁ h3) hx
    rwa [mul_div_assoc] at this

/-- The equation `∏ (ϑ - b) f = k z f` has no solution, other than zero, which is smaller than all
the powers `z ^ b`. -/
theorem eq_zero_of_eulerProd_eq {L : List ℝ} {κ : ℝ} (hL : ∀ b ∈ L, b < κ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h : IsOriginO κ 0 f) {k : ℂ}
    (he : ∀ ℓ, eulerProd L f ℓ = k * exp ℓ * f ℓ) (ℓ : ℂ) : f ℓ = 0 := by
  obtain ⟨θ, hθ, h1⟩ := exists_norm_le_of_eulerProd hL
  obtain ⟨C, hC, h2⟩ := h 0
  -- a half line on which the equation is a contraction
  obtain ⟨x₁, hx₁, h3⟩ : ∃ x₁ : ℝ, x₁ ≤ 0 ∧ ‖k‖ * Real.exp x₁ * θ ≤ 1 / 2 := by
    have h4 : Tendsto (fun x : ℝ ↦ ‖k‖ * Real.exp x * θ) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.const_mul ‖k‖).mul_const θ
    obtain ⟨x₁, h5, h6⟩ := ((h4.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_le_atBot 0)).exists
    exact ⟨x₁, h6, h5⟩
  have h4 : ∀ n : ℕ, ∀ x : ℝ, x ≤ x₁ → ‖f x‖ ≤ C * (1 / 2) ^ n * Real.exp (κ * x) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simpa using h2 x (by simpa using hx.trans hx₁) (by simp)
    | succ n ih =>
      intro x hx
      have := h1 f hf h (‖k‖ * Real.exp x₁ * (C * (1 / 2) ^ n)) x₁ (fun t ht ↦ ?_) x hx
      · refine this.trans ?_
        have h5 : 0 ≤ C * (1 / 2) ^ n := by positivity
        have h6 := mul_le_mul_of_nonneg_left h3 h5
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        rw [pow_succ]
        linarith
      · rw [he, norm_mul, norm_mul, norm_exp, ofReal_re, mul_assoc]
        rw [mul_assoc (_ * _)]
        have := ih t ht
        rw [mul_assoc ‖k‖]
        gcongr
  have h5 : ∀ x : ℝ, x ≤ x₁ → f x = 0 := by
    intro x hx
    have h6 : Tendsto (fun n : ℕ ↦ C * (1 / 2) ^ n * Real.exp (κ * x)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul C).mul_const (Real.exp (κ * x))
      simpa using this
    exact norm_le_zero_iff.1 (ge_of_tendsto' h6 fun n ↦ h4 n x hx)
  -- the zeros accumulate
  have h6 : ∃ᶠ w in 𝓝[≠] (((x₁ - 1 : ℝ)) : ℂ), f w = 0 := by
    have h7 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (x₁ - 1)) (𝓝[≠] ((x₁ - 1 : ℝ) : ℂ)) :=
      (continuous_ofReal.continuousWithinAt).tendsto_nhdsWithin fun t ht ↦ by
        simpa [← ofReal_sub, ← ofReal_one] using ht
    refine h7.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds (show x₁ - 1 < x₁ by linarith))]
      with t ht using h5 t ht
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (hf.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ _) h6
    (mem_univ ℓ)

/-! ### Meijer functions -/

section Meijer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem coe_paramList (b : ι → ℝ) (S : Finset ι) :
    (paramList b S : Multiset ℝ) = S.val.map b := by
  rw [paramList, ← Multiset.map_coe, Finset.coe_toList]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_paramList {b : ι → ℝ} {S : Finset ι} {β : ℝ} :
    β ∈ paramList b S ↔ ∃ j ∈ S, b j = β := by
  simp [paramList]

omit [Fintype ι] [DecidableEq ι] in
theorem count_paramList (b : ι → ℝ) (S : Finset ι) (β : ℝ) :
    (paramList b S).count β = (S.filter fun j ↦ b j = β).card := by
  rw [← Multiset.coe_count, coe_paramList, Multiset.count_map, Finset.card, Finset.filter_val]
  simp only [eq_comm]

omit [Fintype ι] in
theorem paramList_perm_cons (b : ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    (paramList b S).Perm (b i :: paramList b (S.erase i)) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, coe_paramList, coe_paramList,
    ← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase hi]

theorem isOriginO_eulerProd_meijerG [Nonempty ι] (b : ι → ℝ) (J : Finset ι) {κ : ℝ}
    (hκ : ∀ j ∈ J, κ < b j + 1) : IsOriginO κ 0 (eulerProd (paramList b J) (meijerG b J)) := by
  refine .of_nonpos (differentiable_eulerProd _ (differentiable_meijerG b J)).continuous
    fun A ↦ ?_
  simpa using exists_norm_eulerProd_le b J hκ A

/-- **The size of a Meijer function at the origin**: if `β` is a lower bound of the parameters in
`J`, then `G^{m,0}_{0,q} = O (|z| ^ β (1 + |log |z||) ^ μ)`, where `μ + 1` is the number of
parameters in `J` equal to `β`. -/
theorem isOriginO_meijerG [Nonempty ι] (b : ι → ℝ) (J : Finset ι) {β : ℝ}
    (hβ : ∀ j ∈ J, β ≤ b j) :
    IsOriginO β ((J.filter fun j ↦ b j = β).card - 1) (meijerG b J) := by
  rw [← count_paramList]
  refine isOriginO_of_eulerProd (κ := β + 1 / 2) (by linarith) (fun c hc ↦ ?_)
    (differentiable_meijerG b J) (isOriginO_eulerProd_meijerG b J fun j hj ↦ ?_)
  · obtain ⟨j, hj, rfl⟩ := mem_paramList.1 hc
    exact hβ j hj
  · linarith [hβ j hj]

/-- If the parameter `b i` is smaller than the other parameters in `J`, which are at least
`β < b i + 1`, then the Meijer function is a multiple of `z ^ b i` up to a function of the size of
`z ^ β`. -/
theorem exists_sub_isOriginO_meijerG [Nonempty ι] (b : ι → ℝ) {J : Finset ι} {i : ι} (hi : i ∈ J)
    {β : ℝ} (h1 : b i < β) (h2 : β < b i + 1) (hβ : ∀ j ∈ J.erase i, β ≤ b j) :
    ∃ a : ℂ, IsOriginO β (((J.erase i).filter fun j ↦ b j = β).card - 1)
      fun ℓ ↦ meijerG b J ℓ - a * exp (b i * ℓ) := by
  refine exists_sub_isOriginO_of_eulerOp (differentiable_meijerG b J) h1 ?_
  rw [← count_paramList]
  refine isOriginO_of_eulerProd (κ := (β + (b i + 1)) / 2) (by linarith) (fun c hc ↦ ?_)
    (differentiable_eulerOp _ (differentiable_meijerG b J)) ?_
  · obtain ⟨j, hj, rfl⟩ := mem_paramList.1 hc
    exact hβ j hj
  · rw [← eulerProd_cons, ← eulerProd_perm (paramList_perm_cons b hi) (differentiable_meijerG b J)]
    refine isOriginO_eulerProd_meijerG b J fun j hj ↦ ?_
    by_cases hij : j = i
    · subst hij; linarith
    · linarith [hβ j (Finset.mem_erase.2 ⟨hij, hj⟩)]

/-- The function `G^{1,0}_{0,q}` is a multiple of `z ^ b i`, up to almost one more power of `z`. -/
theorem exists_sub_isOriginO_meijerG_singleton [Nonempty ι] (b : ι → ℝ) (i : ι) {κ : ℝ}
    (h1 : b i < κ) (h2 : κ < b i + 1) :
    ∃ a : ℂ, IsOriginO κ 0 fun ℓ ↦ meijerG b {i} ℓ - a * exp (b i * ℓ) := by
  have := exists_sub_isOriginO_meijerG b (Finset.mem_singleton_self i) h1 h2 (by simp)
  simpa using this

end Meijer

end RiemannHilbert
