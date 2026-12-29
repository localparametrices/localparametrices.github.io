module

public import LocalParametrices.SpecialFunctions.LoopIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Meijer G-functions on the universal cover

For a finite family of real parameters `b j` and a set `J` of indices, `meijerG b J ℓ` is the
Mellin-Barnes integral

`(1 / 2 π i) ∫ ∏ j ∈ J, Γ (b j + s) / ∏ j ∉ J, Γ (1 - b j - s) * z ^ (-s) ds`, with `z = exp ℓ`,

along a loop which surrounds the poles. In the usual notation this is `G^{m,0}_{0,q}` with
`m = #J`. It is an entire function of `ℓ = log z`, that is, a function on the universal cover of
the punctured plane.

* `eulerProd_meijerG`: the differential equation `∏ j, (ϑ - b j) G = (-1) ^ #J * z * G`.
* `meijerG_eq_sum`: the connection formula, which expresses each `G` in terms of the values of
  `G^{q,0}_{0,q}` on several sheets.
* `exists_norm_eulerProd_le`: near `z = 0`, the product over `J` of the factors `ϑ - b j`
  gains almost a full power of `z`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace RiemannHilbert

/-! ### The Gamma function to the left -/

theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem abs_im_le_norm_add (s : ℂ) (n : ℕ) : |s.im| ≤ ‖s + n‖ := by
  simpa using abs_im_le_norm (s + n)

theorem Gamma_eq_div_of_im {s : ℂ} (hs : s.im ≠ 0) : Gamma s = Gamma (s + 1) / s := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [Gamma_add_one s h0]; field_simp

private theorem exists_norm_Gamma_le_exp_aux {c : ℝ} (hc : 1 ≤ c) (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, η ≤ |s.im| → s.re ≤ c → ‖Gamma s‖ ≤ C * Real.exp (B * s.re) := by
  -- the right half plane, up to `c`
  have h0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, η ≤ |s.im| → s.re ≤ c → 0 ≤ s.re →
      ‖Gamma s‖ ≤ C * Real.exp (B * s.re) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.Gamma (x + 1) / η * Real.exp (-(B * x)))
        (Icc 0 c) := by
      refine ContinuousOn.mul (ContinuousOn.div_const (fun x hx ↦ ?_) _) (by fun_prop)
      have h1 := (Real.differentiableAt_Gamma (s := x + 1) fun m ↦ by
        have := hx.1; have := m.cast_nonneg (α := ℝ); linarith).continuousAt
      exact (h1.comp (f := fun x : ℝ ↦ x + 1) (by fun_prop)).continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨|M|, abs_nonneg M, fun s h1 h2 h3 ↦ ?_⟩
    have him : 0 < |s.im| := hη.trans_le h1
    have h4 : ‖Gamma s‖ ≤ Real.Gamma (s.re + 1) / η := by
      rw [Gamma_eq_div_of_im (abs_pos.1 him), norm_div]
      have h5 := norm_Gamma_le_Gamma_re (s := s + 1) (by rw [add_re, one_re]; linarith)
      rw [add_re, one_re] at h5
      exact div_le_div₀ ((norm_nonneg _).trans h5) h5 hη (h1.trans (abs_im_le_norm s))
    have h6 := (le_abs_self _).trans ((hM s.re ⟨h3, h2⟩).trans (le_abs_self M))
    calc ‖Gamma s‖ ≤ Real.Gamma (s.re + 1) / η * Real.exp (-(B * s.re)) *
          Real.exp (B * s.re) := by
          rw [mul_assoc, ← Real.exp_add]; simpa using h4
      _ ≤ _ := by gcongr
  -- finitely many strips
  have h1 : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, η ≤ |s.im| → s.re ≤ c → -m ≤ s.re →
      ‖Gamma s‖ ≤ C * Real.exp (B * s.re) := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      obtain ⟨C₀, hC₀, h2⟩ := h0
      obtain ⟨C, hC, h1⟩ := ih
      refine ⟨C₀ + (C + C₀) * Real.exp B / η, by positivity, fun s h3 h4 h5 ↦ ?_⟩
      rcases le_or_gt 0 s.re with h6 | h6
      · refine (h2 s h3 h4 h6).trans ?_
        gcongr
        exact le_add_of_nonneg_right (by positivity)
      · have him : 0 < |s.im| := hη.trans_le h3
        have h7 : ‖Gamma (s + 1)‖ ≤ (C + C₀) * Real.exp (B * (s.re + 1)) := by
          have := h1 (s + 1) (by simpa using h3) (by rw [add_re, one_re]; linarith)
            (by push_cast at h5; rw [add_re, one_re]; linarith)
          rw [add_re, one_re] at this
          refine this.trans ?_
          gcongr
          linarith
        rw [Gamma_eq_div_of_im (abs_pos.1 him), norm_div]
        calc _ ≤ (C + C₀) * Real.exp (B * (s.re + 1)) / η :=
              div_le_div₀ (by positivity) h7 hη (h3.trans (abs_im_le_norm s))
          _ = (C + C₀) * Real.exp B / η * Real.exp (B * s.re) := by
              rw [mul_add, mul_one, Real.exp_add]; ring
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC₀
  -- far to the left the constant does not grow
  obtain ⟨K, hK⟩ := exists_nat_ge (Real.exp B)
  obtain ⟨C, hC, h2⟩ := h1 K
  have h3 : ∀ j : ℕ, ∀ s : ℂ, η ≤ |s.im| → s.re ≤ c → -(K + j : ℝ) ≤ s.re →
      ‖Gamma s‖ ≤ C * Real.exp (B * s.re) := by
    intro j
    induction j with
    | zero => simpa using h2
    | succ j ih =>
      intro s h3 h4 h5
      rcases le_or_gt (-(K : ℝ)) s.re with h6 | h6
      · exact h2 s h3 h4 h6
      · have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
        have h7 := ih (s + 1) (by simpa using h3) (by rw [add_re, one_re]; linarith)
          (by push_cast at h5; rw [add_re, one_re]; linarith)
        have him : 0 < |s.im| := hη.trans_le h3
        have h8 : Real.exp B ≤ ‖s‖ := by
          refine hK.trans (le_trans ?_ (abs_re_le_norm s))
          rw [abs_of_neg (by linarith)]; linarith
        rw [add_re, one_re] at h7
        rw [Gamma_eq_div_of_im (abs_pos.1 him), norm_div]
        calc _ ≤ C * Real.exp (B * (s.re + 1)) / Real.exp B :=
              div_le_div₀ (by positivity) h7 (Real.exp_pos B) h8
          _ = _ := by rw [mul_add, mul_one, Real.exp_add]; field_simp
  refine ⟨C, hC, fun s h4 h5 ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_ge (-s.re)
  exact h3 j s h4 h5 (by have := K.cast_nonneg (α := ℝ); linarith)

/-- The Gamma function decays faster than every exponential to the left, and faster than every
power in the vertical direction, away from the real axis. -/
theorem exists_norm_Gamma_le_exp (c B : ℝ) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, η ≤ |s.im| → s.re ≤ c →
      ‖Gamma s‖ ≤ C * Real.exp (B * s.re) / |s.im| ^ n := by
  induction n generalizing c with
  | zero =>
    obtain ⟨C, hC, h⟩ := exists_norm_Gamma_le_exp_aux (le_max_right c 1) B hη
    exact ⟨C, hC, fun s h1 h2 ↦ by simpa using h s h1 (h2.trans (le_max_left c 1))⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih (c + 1)
    refine ⟨C * Real.exp B, by positivity, fun s h1 h2 ↦ ?_⟩
    have him : 0 < |s.im| := hη.trans_le h1
    have h3 := h (s + 1) (by simpa using h1) (by simpa using h2)
    simp only [add_re, one_re, add_im, one_im, add_zero] at h3
    rw [Gamma_eq_div_of_im (abs_pos.1 him), norm_div]
    refine (div_le_div₀ (by positivity) h3 him (abs_im_le_norm s)).trans (le_of_eq ?_)
    rw [mul_add, mul_one, Real.exp_add, div_div, pow_succ]; ring

/-! ### The factors of the kernel -/

theorem isLoopKernel_Gamma (b : ℝ) : IsLoopKernel (-b) fun s ↦ Gamma (b + s) := by
  refine ⟨fun s hs ↦ ?_, 0, le_rfl, fun c B η hη ↦ ?_⟩
  · refine (DifferentiableAt.comp (g := Gamma) (f := fun s : ℂ ↦ b + s) s
      (differentiableAt_Gamma _ fun m hm ↦ ?_) (by fun_prop)).differentiableWithinAt
    have h1 := congrArg im hm
    have h2 := congrArg re hm
    simp only [add_im, ofReal_im, zero_add, neg_im, natCast_im, neg_zero, add_re, ofReal_re,
      neg_re, natCast_re] at h1 h2
    have := hs.resolve_left fun h ↦ h h1
    have := m.cast_nonneg (α := ℝ)
    linarith
  · obtain ⟨C, hC, h⟩ := exists_norm_Gamma_le_exp (b + c) B 0 hη
    refine ⟨C * Real.exp (B * b), by positivity, fun s h1 h2 ↦ ?_⟩
    have := h (b + s) (by simpa using h1) (by simpa using h2)
    refine this.trans (le_of_eq ?_)
    simp only [add_re, ofReal_re, pow_zero, div_one, zero_mul, add_zero]
    rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Euler's reflection formula, solved for the reciprocal Gamma function. -/
theorem inv_Gamma_one_sub {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) : (Gamma (1 - s))⁻¹ =
    Gamma s * ((exp (I * π * s) - exp (-(I * π * s))) / (2 * π * I)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : (exp (I * π * s) - exp (-(I * π * s))) / (2 * π * I) = sin (π * s) / π := by
    have h2 := two_sin (π * s)
    rw [show -(π * s) * I = -(I * π * s) by ring, show (π * s : ℂ) * I = I * π * s by ring] at h2
    generalize exp (I * π * s) = x at *
    generalize exp (-(I * π * s)) = y at *
    have h3 : sin (π * s) = (y - x) * I / 2 := by linear_combination h2 / 2
    rw [h3]
    field_simp
    linear_combination (x - y) * I_sq
  rw [h1]
  have h2 := Complex.Gamma_mul_Gamma_one_sub s
  have h3 := Complex.Gamma_ne_zero hs
  by_cases h4 : sin (π * s) = 0
  · rw [h4, div_zero, mul_eq_zero] at h2
    rw [h4, h2.resolve_left h3]; simp
  · have h5 : Gamma (1 - s) ≠ 0 := by
      intro h; rw [h, mul_zero, eq_comm, div_eq_zero_iff] at h2
      exact h2.elim hπ h4
    rw [eq_div_iff h4] at h2
    generalize sin (π * s) = x at *
    field_simp
    linear_combination -h2

theorem isLoopKernel_inv_Gamma (b c₀ : ℝ) :
    IsLoopKernel c₀ fun s ↦ (Gamma (1 - b - s))⁻¹ := by
  refine ⟨((differentiable_one_div_Gamma).comp (by fun_prop :
    Differentiable ℂ fun s : ℂ ↦ 1 - b - s)).differentiableOn, π, Real.pi_nonneg,
    fun c B η hη ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := exists_norm_Gamma_le_exp (b + c) B 0 hη
  refine ⟨C * Real.exp (B * b), by positivity, fun s h1 h2 ↦ ?_⟩
  have him : s.im ≠ 0 := abs_pos.1 (hη.trans_le h1)
  rw [show 1 - b - s = 1 - (b + s) by ring, inv_Gamma_one_sub fun m hm ↦ him (by
    simpa using congrArg im hm), norm_mul]
  have h3 := h (b + s) (by simpa using h1) (by simpa using h2)
  simp only [add_re, ofReal_re, pow_zero, div_one] at h3
  have h4 : ‖(exp (I * π * (b + s)) - exp (-(I * π * (b + s)))) / (2 * π * I)‖ ≤
      Real.exp (π * |s.im|) := by
    have h5 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [norm_div, h5, div_le_iff₀ (by positivity)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp, norm_exp]
    have h6 : ∀ σ : ℝ, |σ| = 1 → Real.exp (σ * (π * s.im)) ≤ Real.exp (π * |s.im|) := by
      intro σ hσ
      refine Real.exp_le_exp.2 ((le_abs_self (σ * (π * s.im))).trans (le_of_eq ?_))
      rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos Real.pi_pos]
    have h7 := h6 1 (by simp)
    have h8 := h6 (-1) (by simp)
    have e1 : (I * π * (b + s)).re = -1 * (π * s.im) := by simp
    have e2 : (-(I * π * (b + s))).re = 1 * (π * s.im) := by simp
    rw [e1, e2]
    have h9 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 2 * π by linarith [Real.two_le_pi])
      (Real.exp_nonneg (π * |s.im|))
    linarith
  refine (mul_le_mul h3 h4 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [mul_assoc, mul_assoc C, ← Real.exp_add, ← Real.exp_add]; ring_nf

theorem IsLoopKernel.prod {ι : Type*} {c₀ : ℝ} {f : ι → ℂ → ℂ} {g : ℂ → ℂ} (hg : IsLoopKernel c₀ g)
    (S : Finset ι) (h : ∀ i ∈ S, IsLoopKernel c₀ (f i)) :
    IsLoopKernel c₀ fun s ↦ (∏ i ∈ S, f i s) * g s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hg
  | insert i S hi ih =>
    refine ((h i (Finset.mem_insert_self i S)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))).congr_kernel fun s ↦ ?_
    rw [Finset.prod_insert hi, mul_assoc]

/-! ### The equation -/

/-- The operator `ϑ - b`, with `ϑ = d / dℓ = z d / dz`. -/
noncomputable def eulerOp (b : ℝ) (f : ℂ → ℂ) (ℓ : ℂ) : ℂ := deriv f ℓ - b * f ℓ

/-- The product of the operators `ϑ - b`, for `b` in a list. The first one acts first. -/
noncomputable def eulerProd : List ℝ → (ℂ → ℂ) → ℂ → ℂ
  | [], f => f
  | b :: L, f => eulerProd L (eulerOp b f)

@[simp] theorem eulerProd_nil (f : ℂ → ℂ) : eulerProd [] f = f := rfl

@[simp] theorem eulerProd_cons (b : ℝ) (L : List ℝ) (f : ℂ → ℂ) :
    eulerProd (b :: L) f = eulerProd L (eulerOp b f) := rfl

theorem eulerProd_append (L L' : List ℝ) (f : ℂ → ℂ) :
    eulerProd (L ++ L') f = eulerProd L' (eulerProd L f) := by
  induction L generalizing f with
  | nil => rfl
  | cons b L ih => exact ih _

theorem differentiable_eulerOp (b : ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (eulerOp b f) :=
  (hf.deriv).sub (hf.const_mul _)

theorem differentiable_eulerProd (L : List ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (eulerProd L f) := by
  induction L generalizing f with
  | nil => exact hf
  | cons b L ih => exact ih (differentiable_eulerOp b hf)

theorem eulerProd_add_smul (L : List ℝ) {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (k : ℂ) :
    eulerProd L (fun ℓ ↦ f ℓ + k * g ℓ) = fun ℓ ↦ eulerProd L f ℓ + k * eulerProd L g ℓ := by
  induction L generalizing f g with
  | nil => rfl
  | cons b L ih =>
    have e : eulerOp b (fun ℓ ↦ f ℓ + k * g ℓ) = fun ℓ ↦ eulerOp b f ℓ + k * eulerOp b g ℓ := by
      funext ℓ
      have := ((hf ℓ).hasDerivAt.add ((hg ℓ).hasDerivAt.const_mul k)).deriv
      unfold eulerOp
      rw [show deriv (fun ℓ ↦ f ℓ + k * g ℓ) ℓ = _ from this]; ring
    rw [eulerProd_cons, e, ih (differentiable_eulerOp b hf) (differentiable_eulerOp b hg)]
    rfl

theorem IsLoopKernel.differentiable_loopInt {c₀ c : ℝ} {f : ℂ → ℂ} (h : IsLoopKernel c₀ f)
    (hc : c₀ < c) : Differentiable ℂ (loopInt f c) :=
  fun ℓ ↦ (h.hasDerivAt_loopInt hc ℓ).differentiableAt

/-- The factor by which the operators act on the integrand. -/
def eulerFactor (L : List ℝ) (s : ℂ) : ℂ := (L.map fun b : ℝ ↦ -(b + s)).prod

theorem IsLoopKernel.eulerFactor_mul {c₀ : ℝ} {f : ℂ → ℂ} (h : IsLoopKernel c₀ f) (L : List ℝ) :
    IsLoopKernel c₀ fun s ↦ eulerFactor L s * f s := by
  induction L generalizing f with
  | nil => simpa [eulerFactor] using h
  | cons b L ih =>
    refine (((ih h).mul_add_const b).const_mul (-1)).congr_kernel fun s ↦ ?_
    simp only [eulerFactor, List.map_cons, List.prod_cons]; ring

theorem IsLoopKernel.eulerProd_loopInt {c₀ c : ℝ} {f : ℂ → ℂ} (h : IsLoopKernel c₀ f)
    (hc : c₀ < c) (L : List ℝ) :
    eulerProd L (loopInt f c) = loopInt (fun s ↦ eulerFactor L s * f s) c := by
  induction L generalizing f with
  | nil => simp [eulerFactor]
  | cons b L ih =>
    have h1 : IsLoopKernel c₀ fun s ↦ -s * f s :=
      ((h.mul_add_const 0).const_mul (-1)).congr_kernel fun s ↦ by ring
    have e : eulerOp b (loopInt f c) = loopInt (fun s ↦ -(b + s) * f s) c := by
      funext ℓ
      have h2 := h1.loopInt_add (h.const_mul (-b)) hc ℓ
      rw [loopInt_const_mul] at h2
      rw [eulerOp, (h.hasDerivAt_loopInt hc ℓ).deriv, sub_eq_add_neg, ← neg_mul, ← h2]
      congr 1; funext s; ring
    rw [eulerProd_cons, e, ih (((h.mul_add_const b).const_mul (-1)).congr_kernel fun s ↦ by ring)]
    congr 1; funext s
    simp only [eulerFactor, List.map_cons, List.prod_cons]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Mellin-Barnes integrand: factors `Γ (b j + s)` for `j ∈ J`, and `1 / Γ (1 - b j - s)`
for `j ∉ J`. -/
noncomputable def meijerKernel (b : ι → ℝ) (J : Finset ι) (s : ℂ) : ℂ :=
  ∏ j, if j ∈ J then Gamma (b j + s) else (Gamma (1 - b j - s))⁻¹

/-- A base point to the right of all poles. -/
def meijerBase (b : ι → ℝ) : ℝ := 1 + ∑ j, |b j|

omit [DecidableEq ι] in
theorem neg_lt_meijerBase (b : ι → ℝ) (j : ι) : -b j < meijerBase b := by
  have h1 := Finset.single_le_sum (f := fun j ↦ |b j|) (fun i _ ↦ abs_nonneg (b i))
    (Finset.mem_univ j)
  have h2 := neg_abs_le (b j)
  unfold meijerBase
  linarith

/-- The Meijer function `G^{m,0}_{0,q}` with `m = #J`, in the variable `ℓ = log z`. -/
noncomputable def meijerG (b : ι → ℝ) (J : Finset ι) (ℓ : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * loopInt (meijerKernel b J) (meijerBase b) ℓ

omit [DecidableEq ι] in
theorem IsLoopKernel.prod_univ [Nonempty ι] {c₀ : ℝ} {f : ι → ℂ → ℂ}
    (h : ∀ i, IsLoopKernel c₀ (f i)) : IsLoopKernel c₀ fun s ↦ ∏ i, f i s := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ((h i₀).prod (Finset.univ.erase i₀) fun i _ ↦ h i).congr_kernel fun s ↦
    Finset.prod_erase_mul _ _ (Finset.mem_univ i₀)

theorem isLoopKernel_meijerKernel [Nonempty ι] {b : ι → ℝ} {J : Finset ι} {c₀ : ℝ}
    (hJ : ∀ j ∈ J, -b j ≤ c₀) : IsLoopKernel c₀ (meijerKernel b J) := by
  refine IsLoopKernel.prod_univ (f := fun j s ↦
    if j ∈ J then Gamma (b j + s) else (Gamma (1 - b j - s))⁻¹) fun j ↦ ?_
  by_cases hj : j ∈ J
  · simpa only [hj, ite_true] using (isLoopKernel_Gamma (b j)).mono (hJ j hj)
  · simpa only [hj, ite_false] using isLoopKernel_inv_Gamma (b j) c₀

/-- The largest pole of the kernel, or less than the base point if there is none. -/
theorem exists_isLoopKernel_meijerKernel [Nonempty ι] (b : ι → ℝ) :
    ∃ c₀, c₀ < meijerBase b ∧ (∀ j, -b j ≤ c₀) ∧ ∀ J, IsLoopKernel c₀ (meijerKernel b J) := by
  have h1 : ∀ j, -b j ≤ meijerBase b - 1 := fun j ↦ by
    have h1 := Finset.single_le_sum (f := fun j ↦ |b j|) (fun i _ ↦ abs_nonneg (b i))
      (Finset.mem_univ j)
    have h2 := neg_abs_le (b j)
    unfold meijerBase
    linarith
  exact ⟨meijerBase b - 1, by linarith, h1, fun J ↦ isLoopKernel_meijerKernel fun j _ ↦ h1 j⟩

theorem differentiable_meijerG [Nonempty ι] (b : ι → ℝ) (J : Finset ι) :
    Differentiable ℂ (meijerG b J) := by
  obtain ⟨c₀, h1, _, h2⟩ := exists_isLoopKernel_meijerKernel b
  exact ((h2 J).differentiable_loopInt h1).const_mul _

/-- The parameters in a set, as a list. -/
noncomputable def paramList (b : ι → ℝ) (S : Finset ι) : List ℝ := S.toList.map b

omit [Fintype ι] [DecidableEq ι] in
theorem eulerFactor_paramList (b : ι → ℝ) (S : Finset ι) (s : ℂ) :
    eulerFactor (paramList b S) s = ∏ j ∈ S, -(b j + s) := by
  rw [eulerFactor, paramList, List.map_map, Finset.prod_map_toList]; rfl

theorem add_ne_neg_of_mem_cutPlane {b c₀ : ℝ} (h : -b ≤ c₀) {s : ℂ} (hs : s ∈ cutPlane c₀)
    (m : ℕ) : b + s ≠ -m := by
  intro hm
  have h1 := congrArg im hm
  have h2 := congrArg re hm
  simp only [add_im, ofReal_im, zero_add, neg_im, natCast_im, neg_zero, add_re, ofReal_re,
    neg_re, natCast_re] at h1 h2
  have := hs.resolve_left fun h ↦ h h1
  have := m.cast_nonneg (α := ℝ)
  linarith

theorem eulerProd_const_mul (L : List ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℂ) :
    eulerProd L (fun ℓ ↦ k * f ℓ) = fun ℓ ↦ k * eulerProd L f ℓ := by
  have h0 : eulerProd L (fun _ ↦ 0) = fun _ ↦ 0 := by
    induction L with
    | nil => rfl
    | cons b L ih =>
      rw [eulerProd_cons, show eulerOp b (fun _ ↦ 0) = fun _ ↦ 0 by funext ℓ; simp [eulerOp], ih]
  have := eulerProd_add_smul L (f := fun _ ↦ 0) (by fun_prop) hf k
  rw [h0] at this
  simpa using this

theorem eulerProd_meijerG_eq [Nonempty ι] (b : ι → ℝ) (J : Finset ι) (L : List ℝ) :
    eulerProd L (meijerG b J) = fun ℓ ↦
      (2 * π * I)⁻¹ * loopInt (fun s ↦ eulerFactor L s * meijerKernel b J s) (meijerBase b) ℓ := by
  obtain ⟨c₀, h1, _, h2⟩ := exists_isLoopKernel_meijerKernel b
  rw [← (h2 J).eulerProd_loopInt h1 L]
  exact eulerProd_const_mul L ((h2 J).differentiable_loopInt h1) _

/-- **The differential equation** `∏ j, (ϑ - b j) G = (-1) ^ m * z * G`. -/
theorem eulerProd_meijerG [Nonempty ι] (b : ι → ℝ) (J : Finset ι) (ℓ : ℂ) :
    eulerProd (paramList b Finset.univ) (meijerG b J) ℓ =
      (-1) ^ J.card * exp ℓ * meijerG b J ℓ := by
  obtain ⟨c₀, h1, h2, h3⟩ := exists_isLoopKernel_meijerKernel b
  have e : EqOn (fun s ↦ eulerFactor (paramList b Finset.univ) s * meijerKernel b J s)
      (fun s ↦ (-1) ^ J.card * meijerKernel b J (s + 1)) (cutPlane c₀) := by
    intro s hs
    have h4 : ((-1 : ℂ)) ^ J.card = ∏ j, if j ∈ J then -1 else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    simp only [eulerFactor_paramList, meijerKernel]
    rw [h4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · have h5 := Gamma_add_one (b j + s) (by
        simpa using add_ne_neg_of_mem_cutPlane (h2 j) hs 0)
      rw [← add_assoc, h5]; ring
    · have h5 := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-(b j + s))
      rw [show 1 - (b j : ℂ) - (s + 1) = -(b j + s) by ring, h5,
        show -((b j : ℂ) + s) + 1 = 1 - b j - s by ring, one_mul]
  rw [eulerProd_meijerG_eq]
  beta_reduce
  rw [IsLoopKernel.loopInt_congr h1 e, loopInt_const_mul,
    loopInt_comp_add_one, (h3 J).loopInt_eq (h1.trans (by linarith)) h1, meijerG]
  ring

/-- **Behaviour at the origin.** The operators which belong to `J` remove the first pole of each
Gamma function, and thus gain almost a full power of `z`. -/
theorem exists_norm_eulerProd_le [Nonempty ι] (b : ι → ℝ) (J : Finset ι) {κ : ℝ}
    (hκ : ∀ j ∈ J, κ < b j + 1) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℂ, ℓ.re ≤ 0 → |ℓ.im| ≤ A →
      ‖eulerProd (paramList b J) (meijerG b J) ℓ‖ ≤ C * Real.exp (κ * ℓ.re) := by
  obtain ⟨c₀, h1, h2, h3⟩ := exists_isLoopKernel_meijerKernel b
  -- a number between the poles and `-κ`
  obtain ⟨c₁, h4, h4', h5⟩ : ∃ c₁ < -κ, c₁ < meijerBase b ∧ ∀ j ∈ J, -(b j + 1) ≤ c₁ := by
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · exact ⟨min (-κ - 1) c₀, (min_le_left _ _).trans_lt (by linarith),
        (min_le_right _ _).trans_lt h1, by simp⟩
    · obtain ⟨j₀, h6, h7⟩ := J.exists_min_image b hJ
      exact ⟨-(b j₀ + 1), by linarith [hκ j₀ h6], by linarith [neg_lt_meijerBase b j₀],
        fun j hj ↦ by linarith [h7 j hj]⟩
  set F : ℂ → ℂ := fun s ↦ (-1) ^ J.card *
    ∏ j, if j ∈ J then Gamma ((b j + 1 : ℝ) + s) else (Gamma (1 - b j - s))⁻¹
  have hF : IsLoopKernel c₁ F := by
    refine IsLoopKernel.const_mul (IsLoopKernel.prod_univ (f := fun j s ↦
      if j ∈ J then Gamma ((b j + 1 : ℝ) + s) else (Gamma (1 - b j - s))⁻¹) fun j ↦ ?_) _
    by_cases hj : j ∈ J
    · simpa only [hj, ite_true] using (isLoopKernel_Gamma (b j + 1)).mono (h5 j hj)
    · simpa only [hj, ite_false] using isLoopKernel_inv_Gamma (b j) c₁
  have e : EqOn (fun s ↦ eulerFactor (paramList b J) s * meijerKernel b J s) F (cutPlane c₀) := by
    intro s hs
    have h6 : ∏ j ∈ J, -(b j + s) = ∏ j, if j ∈ J then -(b j + s) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    have h7 : ((-1 : ℂ)) ^ J.card = ∏ j, if j ∈ J then -1 else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    simp only [eulerFactor_paramList, meijerKernel, F]
    rw [h6, h7, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · have h5 := Gamma_add_one (b j + s) (by
        simpa using add_ne_neg_of_mem_cutPlane (h2 j) hs 0)
      rw [show ((b j + 1 : ℝ) : ℂ) + s = b j + s + 1 by push_cast; ring, h5]; ring
    · rfl
  obtain ⟨C, hC, h6⟩ := hF.exists_norm_loopInt_le h4 A
  have h8 : ∀ ℓ, eulerProd (paramList b J) (meijerG b J) ℓ =
      (2 * π * I)⁻¹ * loopInt F (-κ) ℓ := fun ℓ ↦ by
    rw [eulerProd_meijerG_eq]
    beta_reduce
    rw [IsLoopKernel.loopInt_congr h1 e, hF.loopInt_eq h4' h4]
  refine ⟨‖(2 * π * I : ℂ)⁻¹‖ * C, by positivity, fun ℓ h9 h10 ↦ ?_⟩
  rw [h8, norm_mul]
  have := h6 ℓ h9 h10
  rw [neg_neg] at this
  exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm

/-! ### The connection formula -/

/-- The elementary symmetric functions of the numbers `exp (-2 π i b j)`, for `j ∈ S`. -/
noncomputable def expEsymm (b : ι → ℝ) (S : Finset ι) (k : ℕ) : ℂ :=
  (S.val.map fun j ↦ exp (-(2 * π * I * b j))).esymm k

omit [Fintype ι] [DecidableEq ι] in
theorem prod_reflection (b : ι → ℝ) (S : Finset ι) (s : ℂ) :
    ∏ j ∈ S, (exp (I * π * (b j + s)) - exp (-(I * π * (b j + s)))) =
      exp (I * π * ∑ j ∈ S, (b j : ℂ)) * ∑ k ∈ Finset.range (S.card + 1),
        (-1) ^ k * expEsymm b S k * exp (I * π * (S.card - 2 * k) * s) := by
  have h1 := congrArg (Polynomial.eval (exp (2 * π * I * s)))
    (Multiset.prod_X_sub_X_eq_sum_esymm (S.val.map fun j ↦ exp (-(2 * π * I * b j))))
  rw [Multiset.map_map, Polynomial.eval_finsetSum, Multiset.card_map] at h1
  have h2 : ∀ j, exp (I * π * (b j + s)) - exp (-(I * π * (b j + s))) =
      exp (I * π * b j) * exp (-(I * π * s)) *
        (exp (2 * π * I * s) - exp (-(2 * π * I * b j))) := fun j ↦ by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  have h3 : ∏ j ∈ S, (exp (2 * π * I * s) - exp (-(2 * π * I * b j))) =
      ∑ k ∈ Finset.range (S.card + 1), (-1) ^ k *
        (expEsymm b S k * exp (2 * π * I * s) ^ (S.card - k)) := by
    refine Eq.trans ?_ (h1.trans ?_)
    · rw [← Polynomial.coe_evalRingHom, map_multiset_prod, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun j _ ↦ by simp)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [expEsymm]
  rw [Finset.prod_congr rfl fun j _ ↦ h2 j, Finset.prod_mul_distrib, Finset.prod_mul_distrib, h3,
    ← Complex.exp_sum, ← Finset.mul_sum, Finset.prod_const, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ S.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, mul_left_comm, mul_left_comm (exp _),
    ← Complex.exp_add, ← mul_assoc]
  congr 2
  push_cast [hk']
  ring

/-- **The connection formula.** The function `G^{m,0}_{0,q}` is a combination of the values of
`G^{q,0}_{0,q}` on `q - m + 1` sheets. -/
theorem meijerG_eq_sum [Nonempty ι] (b : ι → ℝ) (J : Finset ι) (ℓ : ℂ) :
    (2 * π * I) ^ Jᶜ.card * meijerG b J ℓ = exp (I * π * ∑ j ∈ Jᶜ, (b j : ℂ)) *
      ∑ k ∈ Finset.range (Jᶜ.card + 1), (-1) ^ k * expEsymm b Jᶜ k *
        meijerG b Finset.univ (ℓ - I * π * (Jᶜ.card - 2 * k)) := by
  obtain ⟨c₀, h1, h2, h3⟩ := exists_isLoopKernel_meijerKernel b
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have e : EqOn (meijerKernel b J) (fun s ↦ ∑ k ∈ Finset.range (Jᶜ.card + 1),
      ((2 * π * I) ^ Jᶜ.card)⁻¹ * exp (I * π * ∑ j ∈ Jᶜ, (b j : ℂ)) *
        ((-1) ^ k * expEsymm b Jᶜ k) *
        (meijerKernel b Finset.univ s * exp (I * π * (Jᶜ.card - 2 * k) * s))) (cutPlane c₀) := by
    intro s hs
    have h4 : meijerKernel b J s = meijerKernel b Finset.univ s *
        ∏ j ∈ Jᶜ, ((exp (I * π * (b j + s)) - exp (-(I * π * (b j + s)))) / (2 * π * I)) := by
      have h5 : ∀ g : ι → ℂ, ∏ j ∈ Jᶜ, g j = ∏ j, if j ∈ J then 1 else g j := fun g ↦ by
        rw [← Finset.prod_subset (Finset.subset_univ Jᶜ) fun j _ hj ↦
          ite_eq_left (by simpa using hj)]
        exact Finset.prod_congr rfl fun j hj ↦ (ite_eq_right (Finset.mem_compl.1 hj)).symm
      rw [h5, meijerKernel, meijerKernel, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Finset.mem_univ, ite_true]
      split_ifs with hj
      · rw [mul_one]
      · rw [show 1 - (b j : ℂ) - s = 1 - (b j + s) by ring,
          inv_Gamma_one_sub (add_ne_neg_of_mem_cutPlane (h2 j) hs)]
    rw [h4, Finset.prod_div_distrib, prod_reflection, Finset.prod_const, Finset.mul_sum,
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp
  have h6 : ∀ k ∈ Finset.range (Jᶜ.card + 1), IsLoopKernel c₀ fun s ↦
      ((2 * π * I) ^ Jᶜ.card)⁻¹ * exp (I * π * ∑ j ∈ Jᶜ, (b j : ℂ)) *
        ((-1) ^ k * expEsymm b Jᶜ k) *
        (meijerKernel b Finset.univ s * exp (I * π * (Jᶜ.card - 2 * k) * s)) :=
    fun k _ ↦ ((h3 _).mul_exp _).const_mul _
  rw [meijerG, IsLoopKernel.loopInt_congr h1 e, IsLoopKernel.loopInt_finset_sum _ h6 h1]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [loopInt_const_mul, loopInt_mul_exp, meijerG]
  field_simp

end RiemannHilbert
