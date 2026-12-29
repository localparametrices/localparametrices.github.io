module

public import LocalParametrices.SpecialFunctions.TailEstimate
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Backward estimates for growing modes on a segment

* `norm_le_of_segment`: a solution of `f' = e f + g` with `0 ≤ re e` is bounded by its value at the
  end of the segment and the integral of the bound of `g`.
* `norm_sub_le_of_segment`: the estimate for a system of such equations with a small coupling. Known
  values at the end of the segment give the values at the beginning.
-/

@[expose] public section

open Set

namespace RiemannHilbert

theorem norm_le_of_segment {f g e E : ℝ → ℂ} {B B' : ℝ → ℝ} {R S : ℝ}
    (hf : ∀ r ∈ Icc 0 R, HasDerivAt f (e r * f r + g r) r)
    (hE : ∀ r ∈ Icc 0 R, HasDerivAt E (e r) r) (he : ∀ r ∈ Icc 0 R, 0 ≤ (e r).re)
    (hB : ∀ r ∈ Icc 0 R, HasDerivAt B (B' r) r) (hg : ∀ r ∈ Icc 0 R, ‖g r‖ ≤ -B' r * S)
    {r₀ : ℝ} (h₀ : r₀ ∈ Icc 0 R) : ‖f r₀‖ ≤ ‖f R‖ + (B r₀ - B R) * S := by
  have hsub : Icc r₀ R ⊆ Icc 0 R := Icc_subset_Icc_left h₀.1
  have hre : ∀ r ∈ Icc 0 R, HasDerivAt (fun r ↦ (E r).re) (e r).re r := fun r hr ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hE r hr)
  have hmono : MonotoneOn (fun r ↦ (E r).re) (Icc 0 R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
      (fun r hr ↦ (hre r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hre r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [(hre r (interior_subset hr)).deriv]; exact he r (interior_subset hr)
  set Y : ℝ → ℂ := fun r ↦ f r * Complex.exp (E r₀ - E r)
  have hY : ∀ r ∈ Icc r₀ R, HasDerivAt Y (g r * Complex.exp (E r₀ - E r)) r := fun r hr ↦ by
    refine ((hf r (hsub hr)).mul ((hE r (hsub hr)).const_sub (E r₀)).cexp).congr_deriv ?_
    ring
  have hn : ∀ r ∈ Icc r₀ R, ‖Complex.exp (E r₀ - E r)‖ ≤ 1 := fun r hr ↦ by
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.sub_re, sub_nonpos]
    exact hmono h₀ (hsub hr) hr.1
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun r ↦ Y r - Y r₀)
    (f' := fun r ↦ g r * Complex.exp (E r₀ - E r)) (B := fun r ↦ (B r₀ - B r) * S)
    (B' := fun r ↦ -B' r * S) (a := r₀) (b := R)
    (fun y hy ↦ ((hY y hy).sub_const _).continuousAt.continuousWithinAt)
    (fun y hy ↦ ((hY y (Ico_subset_Icc_self hy)).sub_const _).hasDerivWithinAt) (by simp)
    (fun y hy ↦ (((hB y (hsub hy)).const_sub _).mul_const S).continuousAt.continuousWithinAt)
    (fun y hy ↦ (((hB y (hsub (Ico_subset_Icc_self hy))).const_sub _).mul_const
      S).hasDerivWithinAt)
    (fun y hy ↦ by
      have hy' := Ico_subset_Icc_self hy
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hn y hy')).trans (hg y (hsub hy')))
    (⟨h₀.2, le_rfl⟩ : R ∈ Icc r₀ R)
  have h2 : Y r₀ = f r₀ := by simp [Y]
  have h3 : ‖Y R‖ ≤ ‖f R‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hn R ⟨h₀.2, le_rfl⟩)
  have h4 := norm_sub_le (Y R) (Y R - Y r₀)
  rw [sub_sub_cancel, h2] at h4
  rw [h2] at h1
  linarith

/-- **The estimate for a system.** -/
theorem norm_sub_le_of_segment {κ : Type*} [Finite κ] {f g e E : κ → ℝ → ℂ} {B B' : ℝ → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ k, ∀ r ∈ Icc 0 R, HasDerivAt (f k) (e k r * f k r + g k r) r)
    (hE : ∀ k, ∀ r ∈ Icc 0 R, HasDerivAt (E k) (e k r) r)
    (he : ∀ k, ∀ r ∈ Icc 0 R, 0 ≤ (e k r).re)
    (hB : ∀ r ∈ Icc 0 R, HasDerivAt B (B' r) r) (hB' : ∀ r ∈ Icc 0 R, B' r ≤ 0)
    (hg : ∀ r ∈ Icc 0 R, ∀ S, (∀ k, ‖f k r‖ ≤ S) → ∀ k, ‖g k r‖ ≤ -B' r * S)
    (hB1 : B 0 - B R ≤ 1 / 2) {v : κ → ℂ} (hv : ∀ k r, e k r * v k = 0) {V δ : ℝ}
    (hV : ∀ k, ‖v k‖ ≤ V) (hδ : ∀ k, ‖f k R - v k‖ ≤ δ) (k : κ) :
    ‖f k 0 - v k‖ ≤ δ + 2 * (V + δ) * (B 0 - B R) := by
  have := Fintype.ofFinite κ
  have h0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR⟩
  have hanti : AntitoneOn B (Icc 0 R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 R)
      (fun r hr ↦ (hB r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hB r (interior_subset hr)).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
    rw [(hB r (interior_subset hr)).deriv]; exact hB' r (interior_subset hr)
  have hc : ContinuousOn (fun r k ↦ f k r) (Icc 0 R) := continuousOn_pi.2 fun k r hr ↦
    (hf k r hr).continuousAt.continuousWithinAt
  obtain ⟨r₁, hr₁, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hc.norm
  set S := ‖fun k ↦ f k r₁‖
  have hS : ∀ r ∈ Icc 0 R, ∀ k, ‖f k r‖ ≤ S := fun r hr k ↦
    (norm_le_pi_norm (fun k ↦ f k r) k).trans (hmax hr)
  have hS0 : 0 ≤ S := norm_nonneg _
  have hend : ∀ k, ‖f k R‖ ≤ V + δ := fun k ↦ by
    have h1 := norm_add_le (f k R - v k) (v k)
    rw [sub_add_cancel] at h1
    linarith [hV k, hδ k]
  have h1 : S ≤ V + δ + 1 / 2 * S := by
    have h2 : 0 ≤ V + δ := (norm_nonneg _).trans (hend k)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_
    refine (norm_le_of_segment (hf k) (hE k) (he k) hB (fun r hr ↦ hg r hr S (hS r hr) k)
      hr₁).trans ?_
    have h3 := hanti h0 hr₁ hr₁.1
    have h4 := mul_le_mul_of_nonneg_right (by linarith : B r₁ - B R ≤ 1 / 2) hS0
    linarith [hend k]
  have h5 := norm_le_of_segment (f := fun r ↦ f k r - v k) (g := g k) (S := S) (e := e k)
    (fun r hr ↦ ((hf k r hr).sub_const _).congr_deriv (by linear_combination hv k r)) (hE k) (he k)
    hB (fun r hr ↦ hg r hr S (hS r hr) k) h0
  have h6 : (B 0 - B R) * S ≤ (B 0 - B R) * (2 * (V + δ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 (hanti h0 ⟨hR, le_rfl⟩ hR))
  linarith [hδ k]

end RiemannHilbert
