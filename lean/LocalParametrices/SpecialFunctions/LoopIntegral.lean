module

public import LocalParametrices.SpecialFunctions.RayIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Loop integrals of Mellin-Barnes type

The integrals `∫ f s * exp (-s ℓ) ds` along the parabola `s = c - y ^ 2 + i y`, for a function `f`
which is holomorphic off a left half line `(-∞, c₀]` and decays faster than every exponential to
the left. They converge for every complex `ℓ`. With `ℓ = log z`, this is the way in which a
Mellin-Barnes integral `∫ f s * z ^ (-s) ds` defines a function on the universal cover of the
punctured plane.

* `IsLoopKernel c₀ f`: the condition on `f`.
* `loopInt f c ℓ`: the integral.
* `loopInt_eq`: the integral does not depend on `c > c₀`.
* `hasDerivAt_loopInt`: differentiation under the integral sign.
* `IsLoopKernel.exists_norm_loopInt_le`: the integral is `O (exp (-c Re ℓ))` as `Re ℓ → -∞`.
* `integral_loopPt_eq_vertical`: replacement of the parabola by the vertical line.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric

namespace RiemannHilbert

/-! ### Two curves with the same ends -/

/-- The plane without the real half line `(-∞, c₀]`. -/
def cutPlane (c₀ : ℝ) : Set ℂ := {s | s.im ≠ 0 ∨ c₀ < s.re}

theorem isOpen_cutPlane (c₀ : ℝ) : IsOpen (cutPlane c₀) :=
  (isOpen_ne.preimage continuous_im).union (isOpen_Ioi.preimage continuous_re)

theorem cutPlane_mono {c₀ c₁ : ℝ} (h : c₀ ≤ c₁) : cutPlane c₁ ⊆ cutPlane c₀ :=
  fun _ hs ↦ hs.imp id h.trans_lt

theorem starConvex_cutPlane (c₀ : ℝ) : StarConvex ℝ ((c₀ + 1 : ℝ) : ℂ) (cutPlane c₀) := by
  intro s hs a b ha hb hab
  by_cases h : s.im = 0
  · right
    have h1 : c₀ < s.re := hs.resolve_left fun h' ↦ h' h
    simp only [real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rcases hb.eq_or_lt with rfl | hb
    · simp only [add_zero] at hab; subst hab; simp
    · have h2 : c₀ = a * c₀ + b * c₀ := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_lt_mul_of_pos_left h1 hb]
  · rcases hb.eq_or_lt with rfl | hb
    · right; simp only [add_zero] at hab; subst hab; simp
    · left
      simp only [real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, mul_zero, add_zero,
        zero_add]
      exact mul_ne_zero hb.ne' h

theorem exists_primitive_cutPlane {c₀ : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (cutPlane c₀)) :
    ∃ G : ℂ → ℂ, ∀ s ∈ cutPlane c₀, HasDerivAt G (g s) s :=
  ⟨starPrimitive _ g, fun _ hs ↦ hasDerivAt_starPrimitive (isOpen_cutPlane c₀)
    (starConvex_cutPlane c₀) hg hs⟩

/-- The integrals of `g` along two curves agree if the values of a primitive agree at the ends. -/
theorem integral_eq_of_ends {U : Set ℂ} {g G : ℂ → ℂ} (hG : ∀ s ∈ U, HasDerivAt G (g s) s)
    {p q p' q' : ℝ → ℂ} (hp : ∀ y, HasDerivAt p (p' y) y) (hq : ∀ y, HasDerivAt q (q' y) y)
    (hpU : ∀ y, p y ∈ U) (hqU : ∀ y, q y ∈ U)
    (hpi : Integrable fun y ↦ g (p y) * p' y) (hqi : Integrable fun y ↦ g (q y) * q' y)
    (h1 : Tendsto (fun y ↦ G (p y) - G (q y)) atTop (𝓝 0))
    (h2 : Tendsto (fun y ↦ G (p (-y)) - G (q (-y))) atTop (𝓝 0)) :
    ∫ y, g (p y) * p' y = ∫ y, g (q y) * q' y := by
  have key : ∀ {p p' : ℝ → ℂ}, (∀ y, HasDerivAt p (p' y) y) → (∀ y, p y ∈ U) →
      Integrable (fun y ↦ g (p y) * p' y) → ∀ Y : ℝ,
      ∫ y in (-Y)..Y, g (p y) * p' y = G (p Y) - G (p (-Y)) := fun {p p'} hp hU hi Y ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ G (p y))
      (fun y _ ↦ ((hG _ (hU y)).scomp y (hp y)).congr_deriv (by rw [smul_eq_mul, mul_comm]))
      hi.intervalIntegrable
  have l1 := intervalIntegral_tendsto_integral hpi tendsto_neg_atTop_atBot tendsto_id
  have l2 := intervalIntegral_tendsto_integral hqi tendsto_neg_atTop_atBot tendsto_id
  refine sub_eq_zero.1 (tendsto_nhds_unique (l1.sub l2) ?_)
  have := h1.sub h2
  rw [sub_zero] at this
  refine this.congr fun Y ↦ ?_
  simp only [id]
  rw [key hp hpU hpi, key hq hqU hqi]; ring

/-- The increment of a primitive along a horizontal segment. -/
theorem norm_sub_le_of_im_eq {c₀ : ℝ} {g G : ℂ → ℂ}
    (hG : ∀ s ∈ cutPlane c₀, HasDerivAt G (g s) s) {s t : ℂ} (him : s.im = t.im) (h0 : s.im ≠ 0)
    {M c : ℝ} (hs : s.re ≤ c) (ht : t.re ≤ c)
    (hM : ∀ w : ℂ, w.im = s.im → w.re ≤ c → min s.re t.re ≤ w.re → ‖g w‖ ≤ M) :
    ‖G s - G t‖ ≤ M * |s.re - t.re| := by
  set K : Set ℂ := {w | w.im = s.im ∧ w.re ≤ c ∧ min s.re t.re ≤ w.re}
  have hK : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    obtain ⟨x1, x2, x3⟩ := hx
    obtain ⟨y1, y2, y3⟩ := hy
    refine ⟨?_, ?_, ?_⟩
    · simp only [real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      rw [x1, y1, ← add_mul, hab, one_mul]
    · simp only [real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      calc a * x.re + b * y.re ≤ a * c + b * c := by gcongr
        _ = c := by rw [← add_mul, hab, one_mul]
    · simp only [real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      calc min s.re t.re = a * min s.re t.re + b * min s.re t.re := by
            rw [← add_mul, hab, one_mul]
        _ ≤ _ := by gcongr
  have h := hK.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G) (f' := g) (C := M)
    (fun w (hw : w ∈ K) ↦ (hG w (Or.inl (by rw [hw.1]; exact h0))).hasDerivWithinAt)
    (fun w (hw : w ∈ K) ↦ hM w hw.1 hw.2.1 hw.2.2)
    (show t ∈ K from ⟨him.symm, ht, min_le_right _ _⟩) (show s ∈ K from ⟨rfl, hs, min_le_left _ _⟩)
  have e : s - t = ((s.re - t.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  rwa [e, norm_real, Real.norm_eq_abs] at h

/-! ### Kernels -/

/-- The integrands: holomorphic off the half line `(-∞, c₀]`, with decay faster than every
exponential to the left, and at most exponential growth in the vertical direction. -/
structure IsLoopKernel (c₀ : ℝ) (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (cutPlane c₀)
  bound : ∃ a : ℝ, 0 ≤ a ∧ ∀ c B η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, η ≤ |s.im| → s.re ≤ c →
    ‖f s‖ ≤ C * Real.exp (B * s.re + a * |s.im|)

namespace IsLoopKernel

variable {c₀ c₁ : ℝ} {f g : ℂ → ℂ}

theorem mono (h : IsLoopKernel c₀ f) (hc : c₀ ≤ c₁) : IsLoopKernel c₁ f :=
  ⟨h.differentiableOn.mono (cutPlane_mono hc), h.bound⟩

theorem congr_kernel (h : IsLoopKernel c₀ f) (hfg : ∀ s, f s = g s) : IsLoopKernel c₀ g :=
  (funext hfg : f = g) ▸ h

theorem const_mul (h : IsLoopKernel c₀ f) (k : ℂ) : IsLoopKernel c₀ fun s ↦ k * f s := by
  refine ⟨h.differentiableOn.const_mul k, ?_⟩
  obtain ⟨a, ha, h2⟩ := h.bound
  refine ⟨a, ha, fun c B η hη ↦ ?_⟩
  obtain ⟨C, hC, h3⟩ := h2 c B η hη
  refine ⟨‖k‖ * C, by positivity, fun s h4 h5 ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h3 s h4 h5) (norm_nonneg k)

theorem add (h : IsLoopKernel c₀ f) (h' : IsLoopKernel c₀ g) :
    IsLoopKernel c₀ fun s ↦ f s + g s := by
  refine ⟨h.differentiableOn.add h'.differentiableOn, ?_⟩
  obtain ⟨a, ha, h2⟩ := h.bound
  obtain ⟨a', ha', h2'⟩ := h'.bound
  refine ⟨a + a', by positivity, fun c B η hη ↦ ?_⟩
  obtain ⟨C, hC, h3⟩ := h2 c B η hη
  obtain ⟨C', hC', h3'⟩ := h2' c B η hη
  refine ⟨C + C', by positivity, fun s h4 h5 ↦ (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  have := abs_nonneg s.im
  refine add_le_add ((h3 s h4 h5).trans ?_) ((h3' s h4 h5).trans ?_) <;> gcongr <;> linarith

theorem mul (h : IsLoopKernel c₀ f) (h' : IsLoopKernel c₀ g) :
    IsLoopKernel c₀ fun s ↦ f s * g s := by
  refine ⟨h.differentiableOn.mul h'.differentiableOn, ?_⟩
  obtain ⟨a, ha, h2⟩ := h.bound
  obtain ⟨a', ha', h2'⟩ := h'.bound
  refine ⟨a + a', by positivity, fun c B η hη ↦ ?_⟩
  obtain ⟨C, hC, h3⟩ := h2 c (B / 2) η hη
  obtain ⟨C', hC', h3'⟩ := h2' c (B / 2) η hη
  refine ⟨C * C', by positivity, fun s h4 h5 ↦ ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (h3 s h4 h5) (h3' s h4 h5) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

theorem mul_exp (h : IsLoopKernel c₀ f) (k : ℂ) : IsLoopKernel c₀ fun s ↦ f s * exp (k * s) := by
  refine ⟨h.differentiableOn.mul (by fun_prop), ?_⟩
  obtain ⟨a, ha, h2⟩ := h.bound
  refine ⟨a + |k.im|, by positivity, fun c B η hη ↦ ?_⟩
  obtain ⟨C, hC, h3⟩ := h2 c (B - k.re) η hη
  refine ⟨C, hC, fun s h4 h5 ↦ ?_⟩
  rw [norm_mul, norm_exp]
  refine (mul_le_mul_of_nonneg_right (h3 s h4 h5) (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  have h6 : -(k.im * s.im) ≤ |k.im| * |s.im| := by
    rw [← abs_mul]; exact neg_le_abs _
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  rw [mul_re]
  linarith

theorem mul_add_const (h : IsLoopKernel c₀ f) (b : ℂ) : IsLoopKernel c₀ fun s ↦ (b + s) * f s := by
  refine ⟨(by fun_prop : DifferentiableOn ℂ (fun s ↦ b + s) _).mul h.differentiableOn, ?_⟩
  obtain ⟨a, ha, h2⟩ := h.bound
  refine ⟨a + 1, by positivity, fun c B η hη ↦ ?_⟩
  obtain ⟨C, hC, h3⟩ := h2 c (B + 1) η hη
  refine ⟨((‖b‖ + |c| + 1) * Real.exp c + 1) * C, by positivity, fun s h4 h5 ↦ ?_⟩
  have h6 : ‖b + s‖ ≤ ((‖b‖ + |c| + 1) * Real.exp c + 1) * Real.exp (-s.re + |s.im|) := by
    have h7 : (1 : ℝ) ≤ Real.exp c * Real.exp (-s.re) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h8 : |s.re| ≤ |c| + Real.exp (-s.re) := by
      rcases le_total 0 s.re with h | h
      · rw [abs_of_nonneg h]
        exact (h5.trans (le_abs_self c)).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
      · rw [abs_of_nonpos h]
        linarith [Real.add_one_le_exp (-s.re), abs_nonneg c]
    have h9 : |s.im| + 1 ≤ Real.exp |s.im| := Real.add_one_le_exp _
    calc ‖b + s‖ ≤ ‖b‖ + (|s.re| + |s.im|) :=
          (norm_add_le _ _).trans (add_le_add_right (norm_le_abs_re_add_abs_im s) _)
      _ ≤ (‖b‖ + |c| + 1 + Real.exp (-s.re)) * (|s.im| + 1) := by
          have := abs_nonneg s.im
          have := norm_nonneg b
          have := abs_nonneg c
          have := Real.exp_nonneg (-s.re)
          nlinarith [mul_nonneg (add_nonneg (norm_nonneg b) (abs_nonneg c)) (abs_nonneg s.im),
            mul_nonneg (Real.exp_nonneg (-s.re)) (abs_nonneg s.im)]
      _ ≤ ((‖b‖ + |c| + 1) * (Real.exp c * Real.exp (-s.re)) + Real.exp (-s.re)) *
            Real.exp |s.im| := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) h7
      _ = _ := by rw [Real.exp_add]; ring
  rw [norm_mul]
  refine (mul_le_mul h6 (h3 s h4 h5) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

theorem comp_add_one (h : IsLoopKernel c₀ f) : IsLoopKernel (c₀ - 1) fun s ↦ f (s + 1) := by
  refine ⟨h.differentiableOn.comp (by fun_prop) fun s hs ↦ ?_, ?_⟩
  · rcases hs with hs | hs
    · left; simpa using hs
    · right; rw [add_re, one_re]; linarith
  obtain ⟨a, ha, h2⟩ := h.bound
  refine ⟨a, ha, fun c B η hη ↦ ?_⟩
  obtain ⟨C, hC, h3⟩ := h2 (c + 1) B η hη
  refine ⟨C * Real.exp B, by positivity, fun s h4 h5 ↦ ?_⟩
  refine (h3 (s + 1) (by simpa using h4) (by simpa using h5)).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  simp only [add_re, one_re, add_im, one_im, add_zero]
  ring_nf

end IsLoopKernel

/-! ### The integral -/

/-- The parabola `c - y ^ 2 + i y`. -/
def loopPt (c y : ℝ) : ℂ := ((c - y ^ 2 : ℝ) : ℂ) + y * I

@[simp] theorem loopPt_re (c y : ℝ) : (loopPt c y).re = c - y ^ 2 := by
  simp [loopPt, -ofReal_sub, -ofReal_pow]

@[simp] theorem loopPt_im (c y : ℝ) : (loopPt c y).im = y := by
  simp [loopPt, -ofReal_sub, -ofReal_pow]

theorem hasDerivAt_loopPt (c y : ℝ) : HasDerivAt (loopPt c) (I - 2 * y) y := by
  have h1 : HasDerivAt (fun y : ℝ ↦ c - y ^ 2) (-(2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_sub c
  have h2 := h1.ofReal_comp.add ((hasDerivAt_id y).ofReal_comp.mul_const I)
  refine h2.congr_deriv ?_
  push_cast; ring

theorem continuous_loopPt (c : ℝ) : Continuous (loopPt c) := by unfold loopPt; fun_prop

theorem loopPt_mem {c₀ c : ℝ} (h : c₀ < c) (y : ℝ) : loopPt c y ∈ cutPlane c₀ := by
  by_cases hy : y = 0
  · right; simpa [hy] using h
  · left; simpa using hy

/-- The integral of `f s * exp (-s ℓ)` along the parabola through `c`, from below to above. -/
noncomputable def loopInt (f : ℂ → ℂ) (c : ℝ) (ℓ : ℂ) : ℂ :=
  ∫ y : ℝ, f (loopPt c y) * exp (-loopPt c y * ℓ) * (I - 2 * y)

namespace IsLoopKernel

variable {c₀ c c' : ℝ} {f g : ℂ → ℂ}

theorem continuous_comp (h : IsLoopKernel c₀ f) (hc : c₀ < c) :
    Continuous fun y ↦ f (loopPt c y) :=
  h.differentiableOn.continuousOn.comp_continuous (continuous_loopPt c) (loopPt_mem hc)

/-- On the parabola, a kernel decays faster than every Gaussian. -/
theorem exists_norm_le (h : IsLoopKernel c₀ f) (hc : c₀ < c) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, ‖f (loopPt c y)‖ ≤ C * Real.exp (-B * y ^ 2) := by
  obtain ⟨a, ha, h2⟩ := h.bound
  obtain ⟨C, hC, h3⟩ := h2 c (B + a) 1 one_pos
  have hcont : Continuous fun y : ℝ ↦ ‖f (loopPt c y)‖ * Real.exp (B * y ^ 2) :=
    (h.continuous_comp hc).norm.mul (by fun_prop)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨|M| + C * Real.exp ((B + a) * c + a), by positivity, fun y ↦ ?_⟩
  rcases le_total |y| 1 with hy | hy
  · have h4 := hM y (abs_le.1 hy)
    rw [Real.norm_of_nonneg (by positivity)] at h4
    calc ‖f (loopPt c y)‖ = ‖f (loopPt c y)‖ * Real.exp (B * y ^ 2) * Real.exp (-B * y ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := by
          gcongr
          exact (h4.trans (le_abs_self M)).trans (le_add_of_nonneg_right (by positivity))
  · refine (h3 _ (by simpa using hy) (by rw [loopPt_re]; linarith [sq_nonneg y])).trans ?_
    rw [loopPt_re, loopPt_im]
    calc C * Real.exp ((B + a) * (c - y ^ 2) + a * |y|)
        ≤ C * (Real.exp ((B + a) * c + a) * Real.exp (-B * y ^ 2)) := by
          rw [← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
          have : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
          nlinarith
      _ ≤ _ := by
          rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_left (abs_nonneg M)

theorem norm_speed_le (y : ℝ) : ‖(I - 2 * y : ℂ)‖ ≤ 2 * Real.exp (y ^ 2) := by
  have h1 : ‖(I - 2 * y : ℂ)‖ ≤ 1 + 2 * |y| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Real.add_one_le_exp (y ^ 2)
  nlinarith [sq_abs y, sq_nonneg (|y| - 1)]

theorem norm_exp_loopPt_le (c y : ℝ) (ℓ : ℂ) :
    ‖exp (-loopPt c y * ℓ)‖ ≤ Real.exp (-c * ℓ.re + ℓ.re * y ^ 2 + |ℓ.im| * (1 + y ^ 2)) := by
  rw [norm_exp]
  gcongr
  simp only [mul_re, neg_re, neg_im, loopPt_re, loopPt_im]
  have h1 : y * ℓ.im ≤ |ℓ.im| * (1 + y ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    gcongr
    nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  nlinarith

/-- The integrand is dominated by a Gaussian, locally uniformly in `ℓ`. -/
theorem exists_norm_integrand_le (h : IsLoopKernel c₀ f) (hc : c₀ < c) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℂ, ‖ℓ‖ ≤ R → ∀ y : ℝ,
      ‖f (loopPt c y) * exp (-loopPt c y * ℓ) * (I - 2 * y)‖ ≤ C * Real.exp (-y ^ 2) := by
  obtain ⟨C, hC, h1⟩ := h.exists_norm_le hc (2 * R + 2)
  refine ⟨C * Real.exp (|c| * R + R) * 2, by positivity, fun ℓ hℓ y ↦ ?_⟩
  rw [norm_mul, norm_mul]
  have h2 : ‖exp (-loopPt c y * ℓ)‖ ≤ Real.exp (|c| * R + R + 2 * R * y ^ 2) := by
    refine (norm_exp_loopPt_le c y ℓ).trans (Real.exp_le_exp.2 ?_)
    have h3 : |ℓ.re| ≤ R := (abs_re_le_norm ℓ).trans hℓ
    have h4 : |ℓ.im| ≤ R := (abs_im_le_norm ℓ).trans hℓ
    have h5 : -c * ℓ.re ≤ |c| * R := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg]; gcongr
    have h6 : ℓ.re ≤ R := (le_abs_self _).trans h3
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg y)
    have h8 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 + y ^ 2 by positivity)
    linarith
  calc _ ≤ C * Real.exp (-(2 * R + 2) * y ^ 2) * Real.exp (|c| * R + R + 2 * R * y ^ 2) *
        (2 * Real.exp (y ^ 2)) :=
        mul_le_mul (mul_le_mul (h1 y) h2 (norm_nonneg _) (by positivity)) (norm_speed_le y)
          (norm_nonneg _) (by positivity)
    _ = C * 2 * (Real.exp (-(2 * R + 2) * y ^ 2) * Real.exp (|c| * R + R + 2 * R * y ^ 2) *
        Real.exp (y ^ 2)) := by ring
    _ = C * 2 * (Real.exp (|c| * R + R) * Real.exp (-y ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ = _ := by ring

theorem continuous_integrand (h : IsLoopKernel c₀ f) (hc : c₀ < c) (ℓ : ℂ) :
    Continuous fun y : ℝ ↦ f (loopPt c y) * exp (-loopPt c y * ℓ) * (I - 2 * y) := by
  have h2 := continuous_loopPt c
  exact ((h.continuous_comp hc).mul (by fun_prop)).mul (by fun_prop)

theorem integrable_gauss : Integrable fun y : ℝ ↦ Real.exp (-y ^ 2) := by
  simpa using integrable_exp_neg_mul_sq one_pos

theorem integrable (h : IsLoopKernel c₀ f) (hc : c₀ < c) (ℓ : ℂ) :
    Integrable fun y : ℝ ↦ f (loopPt c y) * exp (-loopPt c y * ℓ) * (I - 2 * y) := by
  obtain ⟨C, _, h1⟩ := h.exists_norm_integrand_le hc ‖ℓ‖
  exact (integrable_gauss.const_mul C).mono' (h.continuous_integrand hc ℓ).aestronglyMeasurable
    (.of_forall (h1 ℓ le_rfl))

/-- Differentiation under the integral sign. -/
theorem hasDerivAt_loopInt (h : IsLoopKernel c₀ f) (hc : c₀ < c) (ℓ : ℂ) :
    HasDerivAt (loopInt f c) (loopInt (fun s ↦ -s * f s) c ℓ) ℓ := by
  have h' : IsLoopKernel c₀ fun s ↦ -s * f s := by
    refine (((h.mul_add_const 0).const_mul (-1))).congr_kernel ?_
    intro s; ring
  obtain ⟨C, hC, h1⟩ := h'.exists_norm_integrand_le hc (‖ℓ‖ + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball ℓ 1)
    (F := fun ℓ (y : ℝ) ↦ f (loopPt c y) * exp (-loopPt c y * ℓ) * (I - 2 * y))
    (F' := fun ℓ (y : ℝ) ↦ -loopPt c y * f (loopPt c y) * exp (-loopPt c y * ℓ) * (I - 2 * y))
    (bound := fun y ↦ C * Real.exp (-y ^ 2)) (ball_mem_nhds ℓ one_pos)
    (.of_forall fun z ↦ (h.continuous_integrand hc z).aestronglyMeasurable) (h.integrable hc ℓ)
    (h'.continuous_integrand hc ℓ).aestronglyMeasurable (.of_forall fun y z hz ↦ h1 z ?_ y)
    (integrable_gauss.const_mul C) (.of_forall fun y z _ ↦ ?_)).2
  · have := mem_ball_iff_norm.1 hz
    linarith [norm_le_norm_add_norm_sub' z ℓ]
  · have h2 := ((hasDerivAt_id z).const_mul (-loopPt c y)).cexp
    refine ((h2.const_mul (f (loopPt c y))).mul_const _).congr_deriv ?_
    simp only [id]; ring

theorem loopInt_congr (hc : c₀ < c) (hfg : EqOn f g (cutPlane c₀)) (ℓ : ℂ) :
    loopInt f c ℓ = loopInt g c ℓ := by
  unfold loopInt
  congr 1; funext y; rw [hfg (loopPt_mem hc y)]

theorem loopInt_add (h : IsLoopKernel c₀ f) (h' : IsLoopKernel c₀ g) (hc : c₀ < c) (ℓ : ℂ) :
    loopInt (fun s ↦ f s + g s) c ℓ = loopInt f c ℓ + loopInt g c ℓ := by
  unfold loopInt
  rw [← integral_add (h.integrable hc ℓ) (h'.integrable hc ℓ)]
  congr 1; funext y; ring

theorem _root_.RiemannHilbert.loopInt_const_mul (f : ℂ → ℂ) (c : ℝ) (k ℓ : ℂ) :
    loopInt (fun s ↦ k * f s) c ℓ = k * loopInt f c ℓ := by
  unfold loopInt
  rw [← integral_const_mul]
  congr 1; funext y; ring

theorem loopInt_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ S, IsLoopKernel c₀ (f i)) (hc : c₀ < c) (ℓ : ℂ) :
    loopInt (fun s ↦ ∑ i ∈ S, f i s) c ℓ = ∑ i ∈ S, loopInt (f i) c ℓ := by
  unfold loopInt
  rw [← integral_finsetSum _ fun i hi ↦ (h i hi).integrable hc ℓ]
  congr 1; funext y; rw [Finset.sum_mul, Finset.sum_mul]

/-- An exponential factor is a translation of `ℓ`. -/
theorem _root_.RiemannHilbert.loopInt_mul_exp (f : ℂ → ℂ) (c : ℝ) (k ℓ : ℂ) :
    loopInt (fun s ↦ f s * exp (k * s)) c ℓ = loopInt f c (ℓ - k) := by
  unfold loopInt
  congr 1; funext y
  rw [mul_assoc (f _), ← Complex.exp_add]; ring_nf

/-- A translation of the integrand is an exponential factor. -/
theorem _root_.RiemannHilbert.loopInt_comp_add_one (f : ℂ → ℂ) (c : ℝ) (ℓ : ℂ) :
    loopInt (fun s ↦ f (s + 1)) c ℓ = exp ℓ * loopInt f (c + 1) ℓ := by
  unfold loopInt
  rw [← integral_const_mul]
  congr 1; funext y
  have e : loopPt (c + 1) y = loopPt c y + 1 := by unfold loopPt; push_cast; ring
  rw [e, show -(loopPt c y + 1) * ℓ = -loopPt c y * ℓ - ℓ by ring, Complex.exp_sub]
  field_simp

/-- The integral does not depend on the parabola. -/
theorem loopInt_eq (h : IsLoopKernel c₀ f) (hc : c₀ < c) (hc' : c₀ < c') (ℓ : ℂ) :
    loopInt f c ℓ = loopInt f c' ℓ := by
  obtain ⟨G, hG⟩ := exists_primitive_cutPlane (g := fun s ↦ f s * exp (-s * ℓ))
    (h.differentiableOn.mul (by fun_prop))
  obtain ⟨a, ha, h2⟩ := (h.mul_exp (-ℓ)).bound
  set m := max c c'
  obtain ⟨C, hC, h3⟩ := h2 m 1 1 one_pos
  have hend : ∀ y : ℝ, 1 ≤ |y| → ‖G (loopPt c y) - G (loopPt c' y)‖ ≤
      C * Real.exp (m + a * |y| - y ^ 2) * |c - c'| := by
    intro y hy
    have := norm_sub_le_of_im_eq hG (s := loopPt c y) (t := loopPt c' y) (by simp)
      (by rw [loopPt_im]; rintro rfl; simp at hy; linarith) (c := m - y ^ 2)
      (M := C * Real.exp (m + a * |y| - y ^ 2)) (by simp [m]) (by simp [m]) ?_
    · refine this.trans (le_of_eq ?_)
      simp
    · intro w hw1 hw2 _
      rw [loopPt_im] at hw1
      have := h3 w (by rwa [hw1]) (hw2.trans (by linarith [sq_nonneg y]))
      rw [show -w * ℓ = -ℓ * w by ring]
      refine this.trans ?_
      rw [hw1]
      gcongr
      linarith
  have hlim : Tendsto (fun y : ℝ ↦ C * Real.exp (m + a * y - y ^ 2) * |c - c'|) atTop (𝓝 0) := by
    have h4 : Tendsto (fun y : ℝ ↦ m + a * y - y ^ 2) atTop atBot := by
      have h5 : Tendsto (fun y : ℝ ↦ y - a) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_id
      have h6 := (tendsto_id.atTop_mul_atTop₀ h5)
      refine (tendsto_atBot_add_const_left _ m (tendsto_neg_atTop_atBot.comp h6)).congr fun y ↦ ?_
      simp only [Function.comp, id]; ring
    simpa using ((Real.tendsto_exp_atBot.comp h4).const_mul C).mul_const |c - c'|
  refine integral_eq_of_ends hG (hasDerivAt_loopPt c) (hasDerivAt_loopPt c') (loopPt_mem hc)
    (loopPt_mem hc') (h.integrable hc ℓ) (h.integrable hc' ℓ) ?_ ?_ <;>
  · refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with y hy
    have hy' : |y| = y := abs_of_pos (by linarith)
    have h1 := hend y (by rwa [hy'])
    have h2 := hend (-y) (by rwa [abs_neg, hy'])
    rw [abs_neg, neg_sq] at h2
    rw [hy'] at h1 h2
    assumption

/-- The integral is `O (exp (-c Re ℓ))` as `Re ℓ → -∞`, uniformly on horizontal strips. -/
theorem exists_norm_loopInt_le (h : IsLoopKernel c₀ f) (hc : c₀ < c) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℂ, ℓ.re ≤ 0 → |ℓ.im| ≤ A →
      ‖loopInt f c ℓ‖ ≤ C * Real.exp (-c * ℓ.re) := by
  obtain ⟨C, hC, h1⟩ := h.exists_norm_le hc (A + 2)
  refine ⟨C * Real.exp A * 2 * ∫ y : ℝ, Real.exp (-y ^ 2), by positivity, fun ℓ h2 h3 ↦ ?_⟩
  have h4 : ∀ y : ℝ, ‖f (loopPt c y) * exp (-loopPt c y * ℓ) * (I - 2 * y)‖ ≤
      C * Real.exp A * 2 * Real.exp (-c * ℓ.re) * Real.exp (-y ^ 2) := by
    intro y
    rw [norm_mul, norm_mul]
    have h5 : ‖exp (-loopPt c y * ℓ)‖ ≤ Real.exp (-c * ℓ.re + A * (1 + y ^ 2)) := by
      refine (norm_exp_loopPt_le c y ℓ).trans (Real.exp_le_exp.2 ?_)
      have := mul_nonneg (neg_nonneg.2 h2) (sq_nonneg y)
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 + y ^ 2 by positivity)
      linarith
    calc _ ≤ C * Real.exp (-(A + 2) * y ^ 2) * Real.exp (-c * ℓ.re + A * (1 + y ^ 2)) *
          (2 * Real.exp (y ^ 2)) :=
          mul_le_mul (mul_le_mul (h1 y) h5 (norm_nonneg _) (by positivity)) (norm_speed_le y)
            (norm_nonneg _) (by positivity)
      _ = C * 2 * (Real.exp (-(A + 2) * y ^ 2) * Real.exp (-c * ℓ.re + A * (1 + y ^ 2)) *
          Real.exp (y ^ 2)) := by ring
      _ = C * 2 * (Real.exp A * Real.exp (-c * ℓ.re) * Real.exp (-y ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (integrable_gauss.const_mul _) (.of_forall h4)).trans
    (le_of_eq ?_)
  rw [integral_const_mul]; ring

end IsLoopKernel

/-- The parabola can be replaced by the vertical line if the integrand `g` decays in the vertical
direction, uniformly in the left half plane. -/
theorem integral_loopPt_eq_vertical {c₀ c C : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (cutPlane c₀)) (hc : c₀ < c)
    (hb : ∀ s : ℂ, 1 ≤ |s.im| → s.re ≤ c → ‖g s‖ ≤ C / |s.im| ^ 3)
    (hi : Integrable fun y : ℝ ↦ g (loopPt c y) * (I - 2 * y))
    (hi' : Integrable fun y : ℝ ↦ g (c + y * I) * I) :
    ∫ y : ℝ, g (loopPt c y) * (I - 2 * y) = ∫ y : ℝ, g (c + y * I) * I := by
  obtain ⟨G, hG⟩ := exists_primitive_cutPlane hg
  have hv : ∀ y : ℝ, HasDerivAt (fun y : ℝ ↦ (c + y * I : ℂ)) I y := fun y ↦ by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (c : ℂ)
  have hend : ∀ y : ℝ, 1 ≤ |y| → ‖G (loopPt c y) - G (c + y * I)‖ ≤ C / |y| := by
    intro y hy
    have hy0 : 0 < |y| := by linarith
    have := norm_sub_le_of_im_eq hG (s := loopPt c y) (t := c + y * I) (by simp)
      (by rw [loopPt_im]; exact abs_pos.1 hy0) (c := c) (M := C / |y| ^ 3)
      (by rw [loopPt_re]; linarith [sq_nonneg y]) (by simp) ?_
    · refine this.trans (le_of_eq ?_)
      have e : (loopPt c y).re - (c + y * I : ℂ).re = -(|y| ^ 2) := by simp
      rw [e, abs_neg, abs_of_nonneg (a := |y| ^ 2) (by positivity)]
      generalize |y| = v at hy0
      field_simp
    · intro w hw1 hw2 _
      rw [loopPt_im] at hw1
      rw [← hw1]
      exact hb w (by rwa [hw1]) hw2
  have hlim : Tendsto (fun y : ℝ ↦ C / y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine integral_eq_of_ends hG (hasDerivAt_loopPt c) hv (loopPt_mem hc)
    (fun y ↦ ?_) hi hi' ?_ ?_
  · by_cases hy : y = 0
    · right; simpa [hy] using hc
    · left; simpa using hy
  all_goals
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with y hy
    have hy' : |y| = y := abs_of_pos (by linarith)
    have h1 := hend y (by rwa [hy'])
    have h2 := hend (-y) (by rwa [abs_neg, hy'])
    rw [abs_neg] at h2
    rw [hy'] at h1 h2
    assumption

end RiemannHilbert
