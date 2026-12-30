module

public import LocalParametrices.Model.HardEdgePearceyDirect

/-!
# Chapter 8 (direct 6-ray formulation): main theorems

Origin behavior, full `IsSolution` existence, determinant identity for all solutions, exact
3-parameter left-gauge classification, and strict uniqueness theorems for the direct 6-ray
Hard-Edge Pearcey Model RHP 8.1 (`[KMFW2011, RH problem 1.3]`) on the exact outward rays
`0, ±π/4, ±3π/4, π`.

## Main theorems
* `exists_hepP_origin_le_of_pos`, `exists_hepP_origin_le_of_neg`: sharp log-free origin bounds
  for `hepP β σ ℓ` when `β ≠ 0`.
* `kmfwPhi_localBehavior`, `kmfwPhi_localBehavior_pos`: sharp origin behavior of `kmfwPhi α τ`
  for all `α > -1` (and verbatim Model RHP 8.1 condition (d) for all `α > 0`).
* `kmfwPhi_isSolution`, `kmfwPhi_isSolution_pos`, `kmfwPhi_isSolution_strong`: `kmfwPhi α τ`
  solves `kmfwRHP α τ` (`α > -1`), `kmfwRHPPos α τ` (`α > 0`), and `kmfwStrongRHP α τ` (`α > -1`).
* `kmfwRHP_det`, `kmfwRHPPos_det`: every solution satisfies `det Φ(ζ) = ζ^(-α)` off `Σ`.
* `kmfwRHP_leftGauge`, `kmfwRHPPos_leftGauge`, `kmfwRHP_nonunique`, `kmfwRHPPos_nonunique`:
  left-multiplication by `kmfwUpperGauge a b c` preserves solutions of Model RHP 8.1 under the
  right-side `O(ζ^(-1/3))` normalization, giving a 3-parameter solution family.
* `kmfwRHP_classification`, `kmfwRHPPos_classification`: every solution of Model RHP 8.1
  (`α > -1` / `α > 0`, `τ ∈ ℝ`) has the form `kmfwUpperGauge a b c * kmfwPhi α τ ζ`.
* `kmfwStrongRHP_unique`, `kmfwRHP_unique_of_ode`, `kmfwRHPPos_unique_of_ode`: strict uniqueness
  under either the left-normalized `kmfwC0 α τ + O(ζ⁻¹)` condition or the ODE `(8.3.3)`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics MeasureTheory
open scoped Matrix Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### Sharp log-free origin bounds for `hepP` when `β ≠ 0` -/

theorem norm_hepM_origin_le_of_pos {β : ℝ} (hβ : 0 < β) (σ B : ℝ) {ℓ : ℂ}
    (hℓ : ℓ.re ≤ 0) (hB : |ℓ.im| ≤ B) :
    ‖hepM β σ (exp ℓ) ℓ 0‖ ≤ Real.exp (2 + |σ|) * (1 / β + |B|) := by
  have h1 : hepM β σ (exp ℓ) ℓ 0 =
      ∫ x in (0 : ℝ)..1, (-ℓ) * hepF β σ (exp ℓ) (ℓ + x * (0 - ℓ)) := by
    simp only [hepM, starPrimitive, zero_sub, smul_eq_mul]
  rw [h1]
  have hnorm_le : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖(-ℓ) * hepF β σ (exp ℓ) (ℓ + x * (0 - ℓ))‖ ≤
        Real.exp (2 + |σ|) * (-ℓ.re + |B|) * Real.exp (β * (1 - x) * ℓ.re) := by
    intro x hx
    have hre : (ℓ + x * (0 - ℓ)).re = (1 - x) * ℓ.re := by
      rw [add_re, re_ofReal_mul, zero_sub, neg_re]; ring
    have hF := norm_hepF_le_of_re β σ (ℓ := ℓ) (v := ℓ + x * (0 - ℓ))
      (by rw [hre]; nlinarith [hx.1, hx.2]) (by rw [hre]; nlinarith [hx.1, hx.2])
    rw [hre, ← mul_assoc] at hF
    have hℓ_le : ‖-ℓ‖ ≤ -ℓ.re + |B| := by
      rw [norm_neg]
      have := norm_le_abs_re_add_abs_im ℓ
      rw [abs_of_nonpos hℓ] at this
      linarith [hB.trans (le_abs_self B)]
    rw [norm_mul]
    calc ‖-ℓ‖ * ‖hepF β σ (exp ℓ) (ℓ + x * (0 - ℓ))‖
        ≤ (-ℓ.re + |B|) * (Real.exp (2 + |σ|) * Real.exp (β * (1 - x) * ℓ.re)) :=
          mul_le_mul hℓ_le hF (norm_nonneg _) (by linarith [abs_nonneg B])
      _ = Real.exp (2 + |σ|) * (-ℓ.re + |B|) * Real.exp (β * (1 - x) * ℓ.re) := by ring
  have hg_int : IntervalIntegrable
      (fun x : ℝ ↦ Real.exp (2 + |σ|) * (-ℓ.re + |B|) * Real.exp (β * (1 - x) * ℓ.re))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun x hx ↦ hnorm_le x ⟨hx.1.le, hx.2⟩) hg_int
  have hpart1 : ∫ x in (0 : ℝ)..1, (-ℓ.re) * Real.exp (β * (1 - x) * ℓ.re) =
      (1 - Real.exp (β * ℓ.re)) / β := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.exp (β * (1 - t) * ℓ.re) / β)
          ((-ℓ.re) * Real.exp (β * (1 - x) * ℓ.re)) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ β * (1 - t) * ℓ.re) (-(β * ℓ.re)) x := by
        have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul β |>.mul_const ℓ.re
        refine this.congr_deriv ?_; ring
      have hexp := hlin.exp.div_const β
      refine hexp.congr_deriv ?_
      field_simp [hβ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    simp only [sub_self, mul_zero, zero_mul, Real.exp_zero, sub_zero, mul_one, sub_div]
  have hpart2 : ∫ x in (0 : ℝ)..1, |B| * Real.exp (β * (1 - x) * ℓ.re) ≤ |B| := by
    have hle2 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) fun x hx ↦
        mul_le_of_le_one_right (abs_nonneg B)
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg hβ.le (sub_nonneg.2 hx.2)) hℓ))
    simpa using hle2
  have hsplit : ∫ x in (0 : ℝ)..1,
      Real.exp (2 + |σ|) * (-ℓ.re + |B|) * Real.exp (β * (1 - x) * ℓ.re) =
      Real.exp (2 + |σ|) *
        ((∫ x in (0 : ℝ)..1, (-ℓ.re) * Real.exp (β * (1 - x) * ℓ.re)) +
         (∫ x in (0 : ℝ)..1, |B| * Real.exp (β * (1 - x) * ℓ.re))) := by
    rw [← intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  have h1le : (1 - Real.exp (β * ℓ.re)) / β ≤ 1 / β :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (β * ℓ.re)]) hβ.le
  calc ‖∫ x in (0 : ℝ)..1, (-ℓ) * hepF β σ (exp ℓ) (ℓ + x * (0 - ℓ))‖
      ≤ Real.exp (2 + |σ|) *
          ((∫ x in (0 : ℝ)..1, (-ℓ.re) * Real.exp (β * (1 - x) * ℓ.re)) +
           (∫ x in (0 : ℝ)..1, |B| * Real.exp (β * (1 - x) * ℓ.re))) := by
        rwa [← hsplit]
    _ ≤ Real.exp (2 + |σ|) * (1 / β + |B|) := by
        rw [hpart1]; gcongr

theorem norm_hepM_origin_le_of_neg {β : ℝ} (hβ : β < 0) (σ B : ℝ) {ℓ : ℂ}
    (hℓ : ℓ.re ≤ 0) (hB : |ℓ.im| ≤ B) :
    ‖hepM β σ (exp ℓ) ℓ 0‖ ≤ Real.exp (2 + |σ|) * (1 / (-β) + |B|) * Real.exp (β * ℓ.re) := by
  have h1 : hepM β σ (exp ℓ) ℓ 0 =
      ∫ x in (0 : ℝ)..1, (-ℓ) * hepF β σ (exp ℓ) (ℓ + x * (0 - ℓ)) := by
    simp only [hepM, starPrimitive, zero_sub, smul_eq_mul]
  rw [h1]
  have hnorm_le : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖(-ℓ) * hepF β σ (exp ℓ) (ℓ + x * (0 - ℓ))‖ ≤
        Real.exp (2 + |σ|) * (-ℓ.re + |B|) * Real.exp (β * (1 - x) * ℓ.re) := by
    intro x hx
    have hre : (ℓ + x * (0 - ℓ)).re = (1 - x) * ℓ.re := by
      rw [add_re, re_ofReal_mul, zero_sub, neg_re]; ring
    have hF := norm_hepF_le_of_re β σ (ℓ := ℓ) (v := ℓ + x * (0 - ℓ))
      (by rw [hre]; nlinarith [hx.1, hx.2]) (by rw [hre]; nlinarith [hx.1, hx.2])
    rw [hre, ← mul_assoc] at hF
    have hℓ_le : ‖-ℓ‖ ≤ -ℓ.re + |B| := by
      rw [norm_neg]
      have := norm_le_abs_re_add_abs_im ℓ
      rw [abs_of_nonpos hℓ] at this
      linarith [hB.trans (le_abs_self B)]
    rw [norm_mul]
    calc ‖-ℓ‖ * ‖hepF β σ (exp ℓ) (ℓ + x * (0 - ℓ))‖
        ≤ (-ℓ.re + |B|) * (Real.exp (2 + |σ|) * Real.exp (β * (1 - x) * ℓ.re)) :=
          mul_le_mul hℓ_le hF (norm_nonneg _) (by linarith [abs_nonneg B])
      _ = Real.exp (2 + |σ|) * (-ℓ.re + |B|) * Real.exp (β * (1 - x) * ℓ.re) := by ring
  have hg_int : IntervalIntegrable
      (fun x : ℝ ↦ Real.exp (2 + |σ|) * (-ℓ.re + |B|) * Real.exp (β * (1 - x) * ℓ.re))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun x hx ↦ hnorm_le x ⟨hx.1.le, hx.2⟩) hg_int
  have hpart1 : ∫ x in (0 : ℝ)..1, (-ℓ.re) * Real.exp (β * (1 - x) * ℓ.re) =
      (Real.exp (β * ℓ.re) - 1) / (-β) := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.exp (β * (1 - t) * ℓ.re) / β)
          ((-ℓ.re) * Real.exp (β * (1 - x) * ℓ.re)) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ β * (1 - t) * ℓ.re) (-(β * ℓ.re)) x := by
        have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul β |>.mul_const ℓ.re
        refine this.congr_deriv ?_; ring
      have hexp := hlin.exp.div_const β
      refine hexp.congr_deriv ?_
      field_simp [hβ.ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    simp only [sub_self, mul_zero, zero_mul, Real.exp_zero, sub_zero, mul_one]
    have hnb : -β ≠ 0 := by linarith
    field_simp [hβ.ne, hnb]
    ring
  have hpart2 : ∫ x in (0 : ℝ)..1, |B| * Real.exp (β * (1 - x) * ℓ.re) ≤
      |B| * Real.exp (β * ℓ.re) := by
    have hle2 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (f := fun x : ℝ ↦ |B| * Real.exp (β * (1 - x) * ℓ.re))
      (g := fun _ : ℝ ↦ |B| * Real.exp (β * ℓ.re))
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) fun x hx ↦
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (by
            have hnn : 0 ≤ x * (β * ℓ.re) := mul_nonneg hx.1 (mul_nonneg_of_nonpos_of_nonpos hβ.le hℓ)
            have heq : β * (1 - x) * ℓ.re = β * ℓ.re - x * (β * ℓ.re) := by ring
            linarith))
          (abs_nonneg B)
    simpa using hle2
  have hsplit : ∫ x in (0 : ℝ)..1,
      Real.exp (2 + |σ|) * (-ℓ.re + |B|) * Real.exp (β * (1 - x) * ℓ.re) =
      Real.exp (2 + |σ|) *
        ((∫ x in (0 : ℝ)..1, (-ℓ.re) * Real.exp (β * (1 - x) * ℓ.re)) +
         (∫ x in (0 : ℝ)..1, |B| * Real.exp (β * (1 - x) * ℓ.re))) := by
    rw [← intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  have h1le : (Real.exp (β * ℓ.re) - 1) / (-β) ≤ Real.exp (β * ℓ.re) / (-β) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  calc ‖∫ x in (0 : ℝ)..1, (-ℓ) * hepF β σ (exp ℓ) (ℓ + x * (0 - ℓ))‖
      ≤ Real.exp (2 + |σ|) *
          ((∫ x in (0 : ℝ)..1, (-ℓ.re) * Real.exp (β * (1 - x) * ℓ.re)) +
           (∫ x in (0 : ℝ)..1, |B| * Real.exp (β * (1 - x) * ℓ.re))) := by
        rwa [← hsplit]
    _ ≤ Real.exp (2 + |σ|) * (Real.exp (β * ℓ.re) / (-β) + |B| * Real.exp (β * ℓ.re)) := by
        rw [hpart1]; gcongr
    _ = Real.exp (2 + |σ|) * (1 / (-β) + |B|) * Real.exp (β * ℓ.re) := by ring

/-- **Sharp origin bound for `hepP β σ ℓ` when `0 < β`**: `O(1)` without a logarithmic factor. -/
theorem exists_hepP_origin_le_of_pos {β : ℝ} (hβ : 0 < β) (σ B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℂ, ℓ.re ≤ 0 → |ℓ.im| ≤ B → ‖hepP β σ ℓ‖ ≤ C := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_hepL_le β σ
  obtain ⟨C₂, h₂, H₂⟩ := exists_hepR_le β σ
  refine ⟨C₁ + Real.exp (2 + |σ|) * (1 / β + |B|) + C₂, by positivity, fun ℓ hℓ hB ↦ ?_⟩
  have e1 : Real.exp (β * ℓ.re) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hβ.le hℓ)
  have a1 : ‖hepL β σ ℓ‖ ≤ C₁ := (H₁ ℓ hℓ).trans (mul_le_of_le_one_right h₁ e1)
  have a2 : ‖hepR β σ (exp ℓ) 0‖ ≤ C₂ := H₂ _ (by rw [norm_exp, Real.exp_le_one_iff]; exact hℓ)
  have a3 := norm_hepM_origin_le_of_pos hβ σ B hℓ hB
  rw [hepP]
  exact norm_add₃_le.trans (by linarith)

/-- **Sharp origin bound for `hepP β σ ℓ` when `β < 0`**: `O(exp (β * ℓ.re))` without a
logarithmic factor. -/
theorem exists_hepP_origin_le_of_neg {β : ℝ} (hβ : β < 0) (σ B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℂ, ℓ.re ≤ 0 → |ℓ.im| ≤ B →
      ‖hepP β σ ℓ‖ ≤ C * Real.exp (β * ℓ.re) := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_hepL_le β σ
  obtain ⟨C₂, h₂, H₂⟩ := exists_hepR_le β σ
  have hnb : 0 < -β := neg_pos.2 hβ
  refine ⟨C₁ + Real.exp (2 + |σ|) * (1 / (-β) + |B|) + C₂, by positivity, fun ℓ hℓ hB ↦ ?_⟩
  have e1 : 1 ≤ Real.exp (β * ℓ.re) := Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hβ.le hℓ)
  have a1 : ‖hepL β σ ℓ‖ ≤ C₁ * Real.exp (β * ℓ.re) := H₁ ℓ hℓ
  have a2 : ‖hepR β σ (exp ℓ) 0‖ ≤ C₂ * Real.exp (β * ℓ.re) :=
    (H₂ _ (by rw [norm_exp, Real.exp_le_one_iff]; exact hℓ)).trans (le_mul_of_one_le_right h₂ e1)
  have a3 := norm_hepM_origin_le_of_neg hβ σ B hℓ hB
  rw [hepP]
  exact norm_add₃_le.trans (by linarith)

/-! ### Common frame representation of `kmfwM` and `kmfwPhi` near the origin -/

/-- Constant scalar factor `exp (-2πi/3) / (exp (-iπ/6) √(2π) exp (τ²/6))` of `kmfwM`. -/
noncomputable def kmfwConstScalar (τ : ℝ) : ℂ :=
  exp (-(2 * π * I / 3)) / (exp (-(I * π / 6)) * √(2 * π) * Real.exp (τ ^ 2 / 6))

theorem kmfwConstScalar_ne_zero (τ : ℝ) : kmfwConstScalar τ ≠ 0 := by
  refine div_ne_zero (exp_ne_zero _) (mul_ne_zero (mul_ne_zero (exp_ne_zero _) ?_) ?_)
  · exact ofReal_ne_zero.2 (by positivity)
  · exact ofReal_ne_zero.2 (Real.exp_pos _).ne'

theorem kmfwScalar_cancel (α τ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    exp (-(2 * π * I / 3)) * ζ ^ (((α : ℂ) - 3) / 3) * hpFactor (α - 1) (-τ) (log ζ) =
      kmfwConstScalar τ := by
  rw [hpFactor, kmfwConstScalar, cpow_def_of_ne_zero hζ, neg_sq]
  have h1 : exp (log ζ * (((α : ℂ) - 3) / 3)) * exp ((2 - ((α - 1 : ℝ) : ℂ)) / 3 * log ζ) = 1 := by
    rw [← exp_add]
    convert exp_zero using 2
    push_cast; ring
  have hden : exp (-(I * π / 6)) * √(2 * π) * Real.exp (τ ^ 2 / 6) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.2 (by positivity)))
      (ofReal_ne_zero.2 (Real.exp_pos _).ne')
  field_simp [hden]
  rw [← exp_add]
  convert exp_zero using 2
  push_cast; ring

/-- The common sector-independent frame `kmfwLeftMat (α - 1) (-τ) (exp ℓ) * hpPhi (α - 1) (-τ) ℓ`. -/
noncomputable def kmfwFrame (α τ : ℝ) (ℓ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  kmfwLeftMat (α - 1) (-τ) (exp ℓ) * hpPhi (α - 1) (-τ) ℓ

theorem kmfwFrame_apply (α τ : ℝ) (ℓ : ℂ) (i m : Fin 3) :
    kmfwFrame α τ ℓ i m = match i with
      | 0 => hpCol (-τ) 1 m α ℓ
      | 1 => hpCol (-τ) 1 m (α + 1) ℓ + τ * hpCol (-τ) 1 m α ℓ
      | 2 => exp ℓ * hpCol (-τ) 1 m (α - 1) ℓ := by
  rw [kmfwFrame, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [hpPhi, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    pow_two, one_mul, neg_mul, neg_neg, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
  have hr1 := hpCol_recurrence (-τ) 1 m (α - 2) ℓ
  have hr2 := hpCol_recurrence (-τ) 1 m (α - 1) ℓ
  have e1 : α - 1 - 1 = α - 2 := by ring
  have e2 : α - 1 - 2 = α - 3 := by ring
  have e3 : α - 2 + 2 = α := by ring
  have e4 : α - 2 + 1 = α - 1 := by ring
  have e5 : α - 2 - 1 = α - 3 := by ring
  have e6 : α - 1 + 2 = α + 1 := by ring
  have e7 : α - 1 + 1 = α := by ring
  rw [e3, e4, e5] at hr1
  rw [e6, e7, e1] at hr2
  fin_cases i
  · simp only [kmfwLeftMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, e1, e2]
    push_cast at hr1 ⊢
    linear_combination hr1
  · simp only [kmfwLeftMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, e1, mul_zero,
      add_zero]
    push_cast at hr2 ⊢
    linear_combination hr2
  · simp only [kmfwLeftMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, zero_mul, add_zero]

/-- Sectorwise constant transition matrix `R_k = (hpK (kmfwExactHpIdx k))⁻¹ * kmfwT (α - 1) k`. -/
noncomputable def kmfwFrameTrans (α : ℝ) (k : Fin 6) : Matrix (Fin 3) (Fin 3) ℂ :=
  (hpK (kmfwExactHpIdx k))⁻¹ * kmfwT (α - 1) k

theorem det_kmfwFrameTrans (α : ℝ) (k : Fin 6) : (kmfwFrameTrans α k).det = 1 := by
  rw [kmfwFrameTrans, Matrix.det_mul, Matrix.det_nonsing_inv, det_hpK, det_kmfwT,
    Ring.inverse_one, one_mul]

theorem kmfwFrameTrans_inv_transpose (α : ℝ) (k : Fin 6) :
    (kmfwFrameTrans α k)⁻¹ᵀ = (hpK (kmfwExactHpIdx k))ᵀ * (kmfwT (α - 1) k)⁻¹ᵀ := by
  have hK : IsUnit (hpK (kmfwExactHpIdx k)).det := by rw [det_hpK]; exact isUnit_one
  have hT : IsUnit (kmfwT (α - 1) k).det := by rw [det_kmfwT]; exact isUnit_one
  have hmul : kmfwFrameTrans α k * ((hpK (kmfwExactHpIdx k))ᵀ * (kmfwT (α - 1) k)⁻¹ᵀ)ᵀ = 1 := by
    rw [kmfwFrameTrans, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (kmfwT (α - 1) k),
      Matrix.mul_nonsing_inv _ hT, Matrix.one_mul, Matrix.nonsing_inv_mul _ hK]
  rw [Matrix.inv_eq_right_inv hmul, Matrix.transpose_transpose]

theorem kmfwM_eq_frame (α τ : ℝ) (k : Fin 6) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hk : arg ζ ∈ Ioo (sectorLo kmfwExactAngle k) (kmfwExactAngle k)) :
    kmfwM α τ ζ = kmfwConstScalar τ • (kmfwFrame α τ (log ζ) * kmfwFrameTrans α k) := by
  have hK : IsUnit (hpK (kmfwExactHpIdx k)).det := by rw [det_hpK]; exact isUnit_one
  have hW : hpW (α - 1) (-τ) (kmfwExactHpIdx k) (log ζ) =
      hpW (α - 1) (-τ) 1 (log ζ) * (hpK (kmfwExactHpIdx k))⁻¹ := by
    rw [← hpW_mul_K (α - 1) (-τ) (kmfwExactHpIdx k) (log ζ), Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hK, Matrix.mul_one]
  rw [kmfwM, kmfwExactSector_eq k hk, hW, hpW_eq_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, kmfwScalar_cancel α τ hζ, kmfwFrame, kmfwFrameTrans, exp_log hζ]
  simp only [Matrix.mul_assoc]

theorem det_kmfwFrame (α τ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (kmfwFrame α τ (log ζ)).det = (kmfwConstScalar τ)⁻¹ ^ 3 * ζ ^ (α : ℂ) := by
  have h0 : kmfwConstScalar τ * (kmfwConstScalar τ)⁻¹ = 1 :=
    mul_inv_cancel₀ (kmfwConstScalar_ne_zero τ)
  have hc3 : (kmfwConstScalar τ) ^ 3 * (kmfwConstScalar τ)⁻¹ ^ 3 = 1 := by
    rw [← mul_pow, h0, one_pow]
  have hM : (kmfwConstScalar τ • kmfwFrame α τ (log ζ)).det = ζ ^ (α : ℂ) := by
    rw [kmfwFrame, exp_log hζ, ← kmfwScalar_cancel α τ hζ, mul_smul, ← Matrix.mul_smul,
      ← hpW_eq_smul, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, det_kmfwLeftMat,
      det_hpW, mul_one, mul_pow, cpow_def_of_ne_zero hζ, cpow_def_of_ne_zero hζ,
      ← exp_natCast_mul, ← exp_natCast_mul]
    have hζ3 : ζ ^ 3 = exp (3 * log ζ) := by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, exp_natCast_mul, exp_log hζ]
    rw [hζ3, ← exp_add, ← exp_add]
    have harg : ((3 : ℕ) : ℂ) * -(2 * π * I / 3) + ((3 : ℕ) : ℂ) * (log ζ * (((α : ℂ) - 3) / 3)) +
        3 * log ζ = log ζ * (α : ℂ) - 2 * π * I := by push_cast; ring
    rw [harg, exp_sub, exp_two_pi_mul_I, div_one]
  rw [Matrix.det_smul, Fintype.card_fin] at hM
  calc (kmfwFrame α τ (log ζ)).det
      = (kmfwConstScalar τ)⁻¹ ^ 3 * ((kmfwConstScalar τ) ^ 3 * (kmfwFrame α τ (log ζ)).det) := by
          rw [← mul_assoc, mul_comm ((kmfwConstScalar τ)⁻¹ ^ 3), hc3, one_mul]
    _ = (kmfwConstScalar τ)⁻¹ ^ 3 * ζ ^ (α : ℂ) := by rw [hM]

theorem kmfwPhi_eq_adj (α τ : ℝ) (k : Fin 6) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hk : arg ζ ∈ Ioo (sectorLo kmfwExactAngle k) (kmfwExactAngle k)) :
    kmfwPhi α τ ζ =
      ((kmfwConstScalar τ) ^ 2 * ζ ^ (-(α : ℂ))) •
        ((kmfwFrame α τ (log ζ)).adjugateᵀ * (kmfwFrameTrans α k)⁻¹ᵀ) := by
  have hc := kmfwConstScalar_ne_zero τ
  have hFdet_ne : (kmfwFrame α τ (log ζ)).det ≠ 0 := by
    rw [det_kmfwFrame α τ hζ, cpow_def_of_ne_zero hζ]
    exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hc)) (exp_ne_zero _)
  have hRdet : IsUnit (kmfwFrameTrans α k).det := by rw [det_kmfwFrameTrans]; exact isUnit_one
  have hFRdet : IsUnit (kmfwFrame α τ (log ζ) * kmfwFrameTrans α k).det := by
    rw [Matrix.det_mul]; exact hFdet_ne.isUnit.mul hRdet
  rw [kmfwPhi, kmfwM_eq_frame α τ k hζ hk, matrix_inv_smul_of_isUnit hc hFRdet,
    Matrix.mul_inv_rev, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.inv_def,
    Matrix.transpose_smul, Matrix.smul_mul, smul_smul]
  congr 1
  rw [det_kmfwFrame α τ hζ, Ring.inverse_eq_inv', mul_inv, inv_pow, inv_inv,
    cpow_def_of_ne_zero hζ, cpow_def_of_ne_zero hζ, mul_neg, exp_neg]
  field_simp [hc]

/-! ### Cross-product identities and sharp bounds on the frame columns -/

/-- Cross product in `ℂ³`. -/
def kmfwCross (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem adjugate_transpose_col (F : Matrix (Fin 3) (Fin 3) ℂ) (i m : Fin 3) :
    F.adjugateᵀ i m = match m with
      | 0 => kmfwCross (fun r ↦ F r 1) (fun r ↦ F r 2) i
      | 1 => kmfwCross (fun r ↦ F r 2) (fun r ↦ F r 0) i
      | 2 => kmfwCross (fun r ↦ F r 0) (fun r ↦ F r 1) i := by
  rw [Matrix.transpose_apply, Matrix.adjugate_fin_three]
  fin_cases m <;> fin_cases i <;>
    simp only [kmfwCross, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

theorem kmfwCross_id_A (q : ℂ) (u₀ u₁ u₂ : Fin 3 → ℂ) (i : Fin 3) :
    let d := (1 - q) • u₀ - u₁ + q • u₂
    q * kmfwCross u₂ u₀ i + kmfwCross u₀ u₁ i = -kmfwCross u₀ d i := by
  intro d
  fin_cases i <;>
    simp only [d, kmfwCross, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

theorem kmfwCross_id_B (q : ℂ) (u₀ u₁ u₂ : Fin 3 → ℂ) (i : Fin 3) :
    let d := (1 - q) • u₀ - u₁ + q • u₂
    kmfwCross u₁ u₂ i + kmfwCross u₂ u₀ i + kmfwCross u₀ u₁ i =
      -(kmfwCross d u₂ i + kmfwCross u₀ d i) := by
  intro d
  fin_cases i <;>
    simp only [d, kmfwCross, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

theorem kmfwCross_isBigO {l : Filter ℂ} {u v : ℂ → Fin 3 → ℂ} {f g : ℂ → ℝ}
    (hu : ∀ r, (fun ζ ↦ u ζ r) =O[l] f) (hv : ∀ r, (fun ζ ↦ v ζ r) =O[l] g) (i : Fin 3) :
    (fun ζ ↦ kmfwCross (u ζ) (v ζ) i) =O[l] fun ζ ↦ f ζ * g ζ := by
  fin_cases i
  · exact ((hu 1).mul (hv 2)).sub ((hu 2).mul (hv 1))
  · exact ((hu 2).mul (hv 0)).sub ((hu 0).mul (hv 2))
  · exact ((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))

theorem kmfwOriginWeight_nonneg (α : ℝ) (ζ : ℂ) : 0 ≤ kmfwOriginWeight α ζ := by
  rw [kmfwOriginWeight]
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · linarith [abs_nonneg (Real.log ‖ζ‖)]
  · exact zero_le_one

theorem one_le_kmfwOriginWeight {α : ℝ} {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ1 : ‖ζ‖ ≤ 1) :
    1 ≤ kmfwOriginWeight α ζ := by
  rw [kmfwOriginWeight]
  split_ifs with h1 h2
  · rw [Real.rpow_neg (norm_nonneg _)]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 hζ0) _)).2
      (Real.rpow_le_one (norm_nonneg _) hζ1 h1.le)
  · linarith [abs_nonneg (Real.log ‖ζ‖)]
  · exact le_rfl

theorem rpow_neg_le_kmfwOriginWeight {α : ℝ} {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ1 : ‖ζ‖ ≤ 1) :
    ‖ζ‖ ^ (-α) ≤ kmfwOriginWeight α ζ := by
  rw [kmfwOriginWeight]
  split_ifs with h1 h2
  · exact le_rfl
  · rw [h2, neg_zero, Real.rpow_zero]; linarith [abs_nonneg (Real.log ‖ζ‖)]
  · exact Real.rpow_le_one (norm_nonneg _) hζ1 (by linarith [lt_of_le_of_ne (not_lt.1 h1) h2])

theorem rpow_mul_kmfwOriginWeight_eq {α : ℝ} {ζ : ℂ} (hζ : ζ ≠ 0) :
    ‖ζ‖ ^ α * kmfwOriginWeight α ζ =
      if 0 < α then 1 else if α = 0 then 1 + |Real.log ‖ζ‖| else ‖ζ‖ ^ α := by
  have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  rw [kmfwOriginWeight]
  split_ifs with h1 h2
  · rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
  · rw [h2, Real.rpow_zero, one_mul]
  · rw [mul_one]

theorem norm_mul_one_add_abs_log_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * (1 + |Real.log x|) ≤ 2 := by
  have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  have habs : |Real.log x| = -Real.log x := abs_of_nonpos hlog_nonpos
  have hle : -Real.log x ≤ x⁻¹ := by
    have := Real.add_one_le_exp (-Real.log x)
    rw [Real.exp_neg, Real.exp_log hx0] at this
    linarith
  calc x * (1 + |Real.log x|) = x + x * (-Real.log x) := by rw [habs]; ring
    _ ≤ 1 + x * x⁻¹ := by gcongr
    _ = 2 := by rw [mul_inv_cancel₀ hx0.ne']; norm_num

theorem kmfwOriginWeight_isBigO_pow (α : ℝ) {l : Filter ℂ} (hl : l ≤ 𝓝[≠] 0) :
    kmfwOriginWeight α =O[l] fun ζ ↦ ‖ζ‖ ^ (-(Nat.ceil |α| + 1 : ℕ) : ℝ) := by
  have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := hl self_mem_nhdsWithin
  have h1 : ∀ᶠ ζ in l, ‖ζ‖ ≤ 1 := eventually_norm_le_one hl
  refine .of_bound 2 ?_
  filter_upwards [h0, h1] with ζ hz hz1
  have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hz
  have hceil : |α| ≤ (Nat.ceil |α| : ℝ) := Nat.le_ceil _
  rw [Real.norm_of_nonneg (kmfwOriginWeight_nonneg α ζ),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), kmfwOriginWeight]
  split_ifs with hgt heq
  · have hexp : -(Nat.ceil |α| + 1 : ℕ) ≤ -α := by
      push_cast; linarith [le_abs_self α]
    have hpos_r := Real.rpow_pos_of_pos hp (-(Nat.ceil |α| + 1 : ℕ) : ℝ)
    calc ‖ζ‖ ^ (-α) ≤ ‖ζ‖ ^ (-(Nat.ceil |α| + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hp hz1 hexp
      _ ≤ 2 * ‖ζ‖ ^ (-(Nat.ceil |α| + 1 : ℕ) : ℝ) := by linarith
  · have hlog := norm_mul_one_add_abs_log_le hp hz1
    have hinv : 1 + |Real.log ‖ζ‖| ≤ 2 * ‖ζ‖ ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]
      exact (le_div_iff₀' hp).2 hlog
    have hexp : -(Nat.ceil |α| + 1 : ℕ) ≤ (-1 : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil |α|)]
    exact hinv.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp hz1 hexp) zero_le_two)
  · have hge : 1 ≤ ‖ζ‖ ^ (-(Nat.ceil |α| + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_neg hp.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hp _)).2
        (Real.rpow_le_one hp.le hz1 (by positivity))
    linarith

theorem rpow_mul_kmfwOriginWeight_isLittleO_inv {α : ℝ} (hα : -1 < α) {l : Filter ℂ}
    (hl : l ≤ 𝓝[≠] 0) :
    (fun ζ : ℂ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ) =o[l] fun ζ ↦ ζ⁻¹ := by
  have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := hl self_mem_nhdsWithin
  have h1 : ∀ᶠ ζ in l, ‖ζ‖ ≤ 1 := eventually_norm_le_one hl
  rw [← isLittleO_norm_right, isLittleO_iff_tendsto']
  · have hnorm0 : Tendsto (fun ζ : ℂ ↦ ‖ζ‖) l (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left (hl.trans nhdsWithin_le_nhds)
    have hpos_t : ∀ {s : ℝ}, 0 < s → Tendsto (fun ζ : ℂ ↦ ‖ζ‖ ^ s) l (𝓝 0) := fun {s} hs ↦ by
      have h := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
      rw [Real.zero_rpow hs.ne'] at h
      exact h.comp hnorm0
    have hkey : Tendsto (fun ζ : ℂ ↦ ‖ζ‖ * (‖ζ‖ ^ α * kmfwOriginWeight α ζ)) l (𝓝 0) := by
      by_cases hgt : 0 < α
      · refine (hpos_t one_pos).congr' ?_
        filter_upwards [h0] with ζ hζ
        rw [rpow_mul_kmfwOriginWeight_eq hζ, ite_eq_left hgt, Real.rpow_one, mul_one]
      · by_cases heq : α = 0
        · have h5 : Tendsto (fun ζ : ℂ ↦ 5 * ‖ζ‖ ^ (1 / 2 : ℝ)) l (𝓝 0) := by
            simpa using tendsto_const_nhds.mul (hpos_t (by norm_num : (0 : ℝ) < 1 / 2))
          refine squeeze_zero' ?_ ?_ h5
          · filter_upwards [h0] with ζ _
            exact mul_nonneg (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (kmfwOriginWeight_nonneg α ζ))
          · filter_upwards [h0, h1] with ζ hζ hz1
            have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
            have hs0 : 0 < √‖ζ‖ := Real.sqrt_pos.2 hp
            have hs1 : √‖ζ‖ ≤ 1 := Real.sqrt_le_one.2 hz1
            have hsq : √‖ζ‖ ^ 2 = ‖ζ‖ := Real.sq_sqrt hp.le
            have hlog2 : |Real.log ‖ζ‖| = 2 * |Real.log (√‖ζ‖)| := by
              conv_lhs => rw [← hsq, Real.log_pow]
              rw [abs_mul]; norm_num
            have hbd := norm_mul_one_add_abs_log_le hs0 hs1
            have hrt : √‖ζ‖ = ‖ζ‖ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow ‖ζ‖
            rw [rpow_mul_kmfwOriginWeight_eq hζ, ite_eq_right hgt, ite_eq_left heq, hlog2, ← hrt]
            have hle_rt : ‖ζ‖ ≤ √‖ζ‖ := by
              conv_lhs => rw [← hsq, sq]
              exact mul_le_of_le_one_right hs0.le hs1
            have hle_log : ‖ζ‖ * (2 * |Real.log (√‖ζ‖)|) ≤ 4 * √‖ζ‖ := by
              calc ‖ζ‖ * (2 * |Real.log (√‖ζ‖)|)
                  = 2 * √‖ζ‖ * (√‖ζ‖ * |Real.log (√‖ζ‖)|) := by
                    conv_lhs => lhs; rw [← hsq, sq]
                    ring
                _ ≤ 2 * √‖ζ‖ * 2 := by gcongr; linarith
                _ = 4 * √‖ζ‖ := by ring
            linarith
        · have hlt : α < 0 := lt_of_le_of_ne (not_lt.1 hgt) heq
          refine (hpos_t (show 0 < 1 + α by linarith)).congr' ?_
          filter_upwards [h0] with ζ hζ
          rw [rpow_mul_kmfwOriginWeight_eq hζ, ite_eq_right hgt, ite_eq_right heq,
            Real.rpow_add (norm_pos_iff.2 hζ), Real.rpow_one]
    refine hkey.congr' ?_
    filter_upwards [h0] with ζ hζ
    rw [norm_inv, div_inv_eq_mul, mul_comm]
  · filter_upwards [h0] with ζ hζ hinv
    rw [norm_inv, inv_eq_zero, norm_eq_zero] at hinv
    exact absurd hinv hζ

/-- Sharp origin bounds on the three columns `u₀, u₁, u₂` of `kmfwFrame α τ (log ζ)` and the
branch difference `d = (1 - q) u₀ - u₁ + q u₂`, valid for ALL `α > -1` and `τ ∈ ℝ`. -/
theorem kmfwFrame_origin_bounds {α : ℝ} (hα : -1 < α) (τ : ℝ) {l : Filter ℂ}
    (hl : l ≤ 𝓝[≠] 0) (i : Fin 3) :
    ((fun ζ ↦ kmfwFrame α τ (log ζ) i 0) =O[l] fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ) ∧
    ((fun ζ ↦ kmfwFrame α τ (log ζ) i 1) =O[l] fun _ ↦ (1 : ℝ)) ∧
    ((fun ζ ↦ kmfwFrame α τ (log ζ) i 2) =O[l] fun _ ↦ (1 : ℝ)) ∧
    ((fun ζ ↦ (1 - exp (2 * π * I * α)) * kmfwFrame α τ (log ζ) i 0 -
      kmfwFrame α τ (log ζ) i 1 + exp (2 * π * I * α) * kmfwFrame α τ (log ζ) i 2)
      =O[l] fun ζ ↦ ‖ζ‖ ^ α) := by
  have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := hl self_mem_nhdsWithin
  have h1 : ∀ᶠ ζ in l, ‖ζ‖ ≤ 1 := eventually_norm_le_one hl
  have hre : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → (log ζ).re ≤ 0 := fun ζ hz hz1 ↦ by
    rw [log_re]; exact Real.log_nonpos (norm_nonneg _) hz1
  have hpw : ∀ ζ : ℂ, ζ ≠ 0 → ∀ c : ℝ, Real.exp (c * (log ζ).re) = ‖ζ‖ ^ c := fun ζ hz c ↦ by
    rw [Real.rpow_def_of_pos (norm_pos_iff.2 hz), log_re, mul_comm]
  have hV_O : ∀ (β : ℝ) (a : ℂ), a.re = 0 → exp (2 * a) = 1 →
      (fun ζ ↦ hepV β (-τ) a ζ) =O[l] fun _ ↦ (1 : ℝ) := fun β a ha ha2 ↦ by
    have hd := differentiable_hepV β (-τ) ha ha2
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hd.continuous.continuousOn
    refine .of_bound (max C 0) ?_
    filter_upwards [h1] with ζ hz1
    rw [norm_one, mul_one]
    exact (hC ζ (by simpa using hz1)).trans (le_max_left _ _)
  have hζ_O : (fun ζ : ℂ ↦ ζ) =O[l] fun _ ↦ (1 : ℝ) := by
    refine .of_bound 1 ?_
    filter_upwards [h1] with ζ hz1; simpa using hz1
  have hone_le : (fun _ : ℂ ↦ (1 : ℝ)) =O[l] fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
    refine .of_bound 1 ?_
    filter_upwards [h0, h1] with ζ hz hz1
    rw [norm_one, one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (kmfwOriginWeight_nonneg α ζ)), rpow_mul_kmfwOriginWeight_eq hz]
    split_ifs with hgt heq
    · exact le_rfl
    · linarith [abs_nonneg (Real.log ‖ζ‖)]
    · have hlt : α < 0 := lt_of_le_of_ne (not_lt.1 hgt) heq
      rw [show α = -(-α) by ring, Real.rpow_neg (norm_nonneg _)]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _)).2
        (Real.rpow_le_one (norm_nonneg _) hz1 (by linarith))
  have hP_succ : (fun ζ ↦ hepP (α + 1) (-τ) (log ζ)) =O[l] fun _ ↦ (1 : ℝ) := by
    obtain ⟨C, hC, h⟩ := exists_hepP_origin_le_of_pos (show 0 < α + 1 by linarith) (-τ) π
    refine .of_bound C ?_
    filter_upwards [h0, h1] with ζ hz hz1
    rw [norm_one, mul_one]
    exact h (log ζ) (hre ζ hz hz1) (by rw [log_im]; exact abs_arg_le_pi ζ)
  have hP_alpha : (fun ζ ↦ hepP α (-τ) (log ζ)) =O[l] fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
    by_cases hgt : 0 < α
    · obtain ⟨C, hC, h⟩ := exists_hepP_origin_le_of_pos hgt (-τ) π
      refine .of_bound C ?_
      filter_upwards [h0, h1] with ζ hz hz1
      rw [rpow_mul_kmfwOriginWeight_eq hz, ite_eq_left hgt, norm_one, mul_one]
      exact h (log ζ) (hre ζ hz hz1) (by rw [log_im]; exact abs_arg_le_pi ζ)
    · by_cases heq : α = 0
      · obtain ⟨C, hC, h⟩ := exists_hepP_origin_le 0 (-τ) π
        refine .of_bound C ?_
        filter_upwards [h0, h1] with ζ hz hz1
        rw [rpow_mul_kmfwOriginWeight_eq hz, ite_eq_right hgt, ite_eq_left heq,
          Real.norm_of_nonneg (by linarith [abs_nonneg (Real.log ‖ζ‖)])]
        have h2 := h (log ζ) (hre ζ hz hz1) (by rw [log_im]; exact abs_arg_le_pi ζ)
        simpa [heq, log_re] using h2
      · have hlt : α < 0 := lt_of_le_of_ne (not_lt.1 hgt) heq
        obtain ⟨C, hC, h⟩ := exists_hepP_origin_le_of_neg hlt (-τ) π
        refine .of_bound C ?_
        filter_upwards [h0, h1] with ζ hz hz1
        rw [rpow_mul_kmfwOriginWeight_eq hz, ite_eq_right hgt, ite_eq_right heq,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← hpw ζ hz]
        exact h (log ζ) (hre ζ hz hz1) (by rw [log_im]; exact abs_arg_le_pi ζ)
  have hP_pred : (fun ζ ↦ ζ * hepP (α - 1) (-τ) (log ζ)) =O[l]
      fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
    by_cases hgt1 : 1 < α
    · obtain ⟨C, hC, h⟩ := exists_hepP_origin_le_of_pos (show 0 < α - 1 by linarith) (-τ) π
      refine (IsBigO.of_bound C ?_).trans hone_le
      filter_upwards [h0, h1] with ζ hz hz1
      rw [norm_mul, norm_one, mul_one]
      exact (mul_le_mul hz1 (h (log ζ) (hre ζ hz hz1) (by rw [log_im]; exact abs_arg_le_pi ζ))
        (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    · by_cases heq1 : α = 1
      · obtain ⟨C, hC, h⟩ := exists_hepP_origin_le 0 (-τ) π
        refine (IsBigO.of_bound (2 * C) ?_).trans hone_le
        filter_upwards [h0, h1] with ζ hz hz1
        rw [norm_mul, norm_one, mul_one]
        have h2 := h (log ζ) (hre ζ hz hz1) (by rw [log_im]; exact abs_arg_le_pi ζ)
        simp only [min_self, zero_mul, Real.exp_zero, one_mul, log_re] at h2
        have h3 : ‖hepP (α - 1) (-τ) (log ζ)‖ ≤ C * (1 + |Real.log ‖ζ‖|) := by
          simpa [heq1] using h2
        calc ‖ζ‖ * ‖hepP (α - 1) (-τ) (log ζ)‖
            ≤ ‖ζ‖ * (C * (1 + |Real.log ‖ζ‖|)) := by gcongr
          _ = C * (‖ζ‖ * (1 + |Real.log ‖ζ‖|)) := by ring
          _ ≤ C * 2 := by gcongr; exact norm_mul_one_add_abs_log_le (norm_pos_iff.2 hz) hz1
          _ = 2 * C := by ring
      · have hlt1 : α - 1 < 0 := by linarith [lt_of_le_of_ne (not_lt.1 hgt1) heq1]
        obtain ⟨C, hC, h⟩ := exists_hepP_origin_le_of_neg hlt1 (-τ) π
        refine .of_bound C ?_
        filter_upwards [h0, h1] with ζ hz hz1
        have h2 := h (log ζ) (hre ζ hz hz1) (by rw [log_im]; exact abs_arg_le_pi ζ)
        rw [hpw ζ hz] at h2
        have h3 : ‖ζ‖ * ‖ζ‖ ^ (α - 1) = ‖ζ‖ ^ α := by
          conv_lhs => lhs; rw [← Real.rpow_one ‖ζ‖]
          rw [← Real.rpow_add (norm_pos_iff.2 hz)]; congr 1; ring
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (kmfwOriginWeight_nonneg α ζ))]
        calc ‖ζ‖ * ‖hepP (α - 1) (-τ) (log ζ)‖
            ≤ ‖ζ‖ * (C * ‖ζ‖ ^ (α - 1)) := by gcongr
          _ = C * (‖ζ‖ * ‖ζ‖ ^ (α - 1)) := by ring
          _ = C * ‖ζ‖ ^ α := by rw [h3]
          _ ≤ C * (‖ζ‖ ^ α * kmfwOriginWeight α ζ) := by
              gcongr; exact le_mul_of_one_le_right (Real.rpow_nonneg (norm_nonneg _) _)
                (one_le_kmfwOriginWeight hz hz1)
  have hΔ_id : ∀ (β : ℝ) (_ : exp (2 * π * I * (β : ℂ)) = exp (2 * π * I * (α : ℂ))) (ζ : ℂ),
      (1 - exp (2 * π * I * (α : ℂ))) * hepP β (-τ) (log ζ) -
        hepV β (-τ) (π * I) (exp (log ζ)) +
        exp (2 * π * I * (α : ℂ)) * hepV β (-τ) (-(π * I)) (exp (log ζ)) =
      hepP β (-τ) (log ζ) - hepP β (-τ) (log ζ + 2 * π * I) := fun β hβq ζ ↦ by
    have h := hepP_add_two_pi β (-τ) (log ζ)
    rw [hβq] at h
    linear_combination h
  have hq_succ : exp (2 * π * I * ((α + 1 : ℝ) : ℂ)) = exp (2 * π * I * (α : ℂ)) := by
    rw [show 2 * π * I * ((α + 1 : ℝ) : ℂ) = 2 * π * I * α + 2 * π * I by push_cast; ring,
      exp_add, exp_two_pi_mul_I, mul_one]
  have hq_pred : exp (2 * π * I * ((α - 1 : ℝ) : ℂ)) = exp (2 * π * I * (α : ℂ)) := by
    rw [show 2 * π * I * ((α - 1 : ℝ) : ℂ) = 2 * π * I * α - 2 * π * I by push_cast; ring,
      exp_sub, exp_two_pi_mul_I, div_one]
  have hΔ_O : ∀ β : ℝ, α ≤ β →
      (fun ζ ↦ hepP β (-τ) (log ζ) - hepP β (-τ) (log ζ + 2 * π * I)) =O[l] fun ζ ↦ ‖ζ‖ ^ α := by
    intro β hβ
    obtain ⟨C, hC, h⟩ := exists_hepP_sub_origin_le β (-τ)
    refine .of_bound C ?_
    filter_upwards [h0, h1] with ζ hz hz1
    have h2 := h (log ζ) (hre ζ hz hz1)
    rw [hpw ζ hz] at h2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact h2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hz) hz1 hβ) hC)
  have hΔ_pred : (fun ζ ↦ ζ * (hepP (α - 1) (-τ) (log ζ) -
      hepP (α - 1) (-τ) (log ζ + 2 * π * I))) =O[l] fun ζ ↦ ‖ζ‖ ^ α := by
    obtain ⟨C, hC, h⟩ := exists_hepP_sub_origin_le (α - 1) (-τ)
    refine .of_bound C ?_
    filter_upwards [h0, h1] with ζ hz hz1
    have h2 := h (log ζ) (hre ζ hz hz1)
    rw [hpw ζ hz] at h2
    have h3 : ‖ζ‖ * ‖ζ‖ ^ (α - 1) = ‖ζ‖ ^ α := by
      conv_lhs => lhs; rw [← Real.rpow_one ‖ζ‖]
      rw [← Real.rpow_add (norm_pos_iff.2 hz)]; congr 1; ring
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖ζ‖ * ‖hepP (α - 1) (-τ) (log ζ) - hepP (α - 1) (-τ) (log ζ + 2 * π * I)‖
        ≤ ‖ζ‖ * (C * ‖ζ‖ ^ (α - 1)) := by gcongr
      _ = C * ‖ζ‖ ^ α := by rw [← h3]; ring
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := hp_shift_facts
  match i with
  | 0 =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hP_alpha.congr' (h0.mono fun ζ _ ↦ (kmfwFrame_apply α τ (log ζ) 0 0).symm) .rfl
    · exact (hV_O α _ r1 r2).congr' (h0.mono fun ζ hz ↦ by
        dsimp only; rw [kmfwFrame_apply]
        change hepV α (-τ) (π * I) ζ = hepV α (-τ) (π * I) (exp (log ζ))
        rw [exp_log hz]) .rfl
    · exact (hV_O α _ r3 r4).congr' (h0.mono fun ζ hz ↦ by
        dsimp only; rw [kmfwFrame_apply]
        change hepV α (-τ) (-(π * I)) ζ = hepV α (-τ) (-(π * I)) (exp (log ζ))
        rw [exp_log hz]) .rfl
    · exact (hΔ_O α le_rfl).congr' (h0.mono fun ζ _ ↦ by
        dsimp only; simp only [kmfwFrame_apply]; exact (hΔ_id α rfl ζ).symm) .rfl
  | 1 =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((hP_succ.trans hone_le).add (hP_alpha.const_mul_left (τ : ℂ))).congr'
        (h0.mono fun ζ _ ↦ (kmfwFrame_apply α τ (log ζ) 1 0).symm) .rfl
    · exact ((hV_O (α + 1) _ r1 r2).add ((hV_O α _ r1 r2).const_mul_left (τ : ℂ))).congr'
        (h0.mono fun ζ hz ↦ by
          dsimp only; rw [kmfwFrame_apply]
          change hepV (α + 1) (-τ) (π * I) ζ + τ * hepV α (-τ) (π * I) ζ =
            hepV (α + 1) (-τ) (π * I) (exp (log ζ)) + τ * hepV α (-τ) (π * I) (exp (log ζ))
          rw [exp_log hz]) .rfl
    · exact ((hV_O (α + 1) _ r3 r4).add ((hV_O α _ r3 r4).const_mul_left (τ : ℂ))).congr'
        (h0.mono fun ζ hz ↦ by
          dsimp only; rw [kmfwFrame_apply]
          change hepV (α + 1) (-τ) (-(π * I)) ζ + τ * hepV α (-τ) (-(π * I)) ζ =
            hepV (α + 1) (-τ) (-(π * I)) (exp (log ζ)) + τ * hepV α (-τ) (-(π * I)) (exp (log ζ))
          rw [exp_log hz]) .rfl
    · exact ((hΔ_O (α + 1) (by linarith)).add ((hΔ_O α le_rfl).const_mul_left (τ : ℂ))).congr'
        (h0.mono fun ζ _ ↦ by
          dsimp only; simp only [kmfwFrame_apply]
          have h1 := hΔ_id (α + 1) hq_succ ζ
          have h2 := hΔ_id α rfl ζ
          change hepP (α + 1) (-τ) (log ζ) - hepP (α + 1) (-τ) (log ζ + 2 * π * I) +
              (τ : ℂ) * (hepP α (-τ) (log ζ) - hepP α (-τ) (log ζ + 2 * π * I)) = _
          rw [← h1, ← h2]
          change _ = (1 - _) * (hepP (α + 1) (-τ) (log ζ) + (τ : ℂ) * hepP α (-τ) (log ζ)) -
            (hepV (α + 1) (-τ) (π * I) (exp (log ζ)) + (τ : ℂ) * hepV α (-τ) (π * I) (exp (log ζ))) +
            _ * (hepV (α + 1) (-τ) (-(π * I)) (exp (log ζ)) +
              (τ : ℂ) * hepV α (-τ) (-(π * I)) (exp (log ζ)))
          ring) .rfl
  | 2 =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hP_pred.congr' (h0.mono fun ζ hz ↦ by
        dsimp only; rw [kmfwFrame_apply, exp_log hz]; rfl) .rfl
    · exact ((hζ_O.mul (hV_O (α - 1) _ r1 r2)).congr_right fun _ ↦ one_mul _).congr'
        (h0.mono fun ζ hz ↦ by
          dsimp only; rw [kmfwFrame_apply, exp_log hz]
          change ζ * hepV (α - 1) (-τ) (π * I) ζ = ζ * hepV (α - 1) (-τ) (π * I) (exp (log ζ))
          rw [exp_log hz]) .rfl
    · exact ((hζ_O.mul (hV_O (α - 1) _ r3 r4)).congr_right fun _ ↦ one_mul _).congr'
        (h0.mono fun ζ hz ↦ by
          dsimp only; rw [kmfwFrame_apply, exp_log hz]
          change ζ * hepV (α - 1) (-τ) (-(π * I)) ζ =
            ζ * hepV (α - 1) (-τ) (-(π * I)) (exp (log ζ))
          rw [exp_log hz]) .rfl
    · exact hΔ_pred.congr' (h0.mono fun ζ hz ↦ by
        dsimp only; simp only [kmfwFrame_apply, exp_log hz]
        have h1 := hΔ_id (α - 1) hq_pred ζ
        rw [exp_log hz] at h1
        change ζ * (hepP (α - 1) (-τ) (log ζ) - hepP (α - 1) (-τ) (log ζ + 2 * π * I)) =
          (1 - exp (2 * π * I * ↑α)) * (ζ * hepP (α - 1) (-τ) (log ζ)) -
          ζ * hepV (α - 1) (-τ) (π * I) (exp (log ζ)) +
          exp (2 * π * I * ↑α) * (ζ * hepV (α - 1) (-τ) (-(π * I)) (exp (log ζ)))
        rw [exp_log hz]
        linear_combination -ζ * h1) .rfl

/-! ### Global singular-column bound and entire regular columns of `kmfwPhi` -/

theorem kmfwPhi_entry_isBigO_weight {α : ℝ} (hα : -1 < α) (τ : ℝ) (k : Fin 6) (i j : Fin 3) :
    (fun ζ ↦ kmfwPhi α τ ζ i j) =O[𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] 0]
      kmfwOriginWeight α := by
  set l := 𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] (0 : ℂ)
  have hl : l ≤ 𝓝[≠] 0 := nhdsWithin_sector_le _ _
  have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := hl self_mem_nhdsWithin
  have h1 : ∀ᶠ ζ in l, ‖ζ‖ ≤ 1 := eventually_norm_le_one hl
  have hb := fun r ↦ kmfwFrame_origin_bounds hα τ hl r
  have hsc_inv : (fun ζ : ℂ ↦ ζ ^ (-(α : ℂ))) =O[l] fun ζ ↦ ‖ζ‖ ^ (-α) := by
    refine .of_bound 1 ?_
    filter_upwards [h0] with ζ hζ
    rw [show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hadj : ∀ m : Fin 3, (fun ζ ↦ ζ ^ (-(α : ℂ)) * (kmfwFrame α τ (log ζ)).adjugateᵀ i m)
      =O[l] kmfwOriginWeight α := fun m ↦ by
    have hmul : ∀ {f : ℂ → ℝ}, (fun ζ ↦ (kmfwFrame α τ (log ζ)).adjugateᵀ i m) =O[l] f →
        (fun ζ ↦ ‖ζ‖ ^ (-α) * f ζ) =O[l] kmfwOriginWeight α →
        (fun ζ ↦ ζ ^ (-(α : ℂ)) * (kmfwFrame α τ (log ζ)).adjugateᵀ i m) =O[l]
          kmfwOriginWeight α := fun hF hR ↦ (hsc_inv.mul hF).trans hR
    fin_cases m
    · refine hmul ((kmfwCross_isBigO (fun r ↦ (hb r).2.1) (fun r ↦ (hb r).2.2.1) i).congr'
        (.of_forall fun ζ ↦ (adjugate_transpose_col _ i 0).symm) .rfl) (.of_bound 1 ?_)
      filter_upwards [h0, h1] with ζ hz hz1
      rw [mul_one, one_mul, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (kmfwOriginWeight_nonneg α ζ)]
      exact rpow_neg_le_kmfwOriginWeight hz hz1
    · refine hmul ((kmfwCross_isBigO (fun r ↦ (hb r).2.2.1) (fun r ↦ (hb r).1) i).congr'
        (.of_forall fun ζ ↦ (adjugate_transpose_col _ i 1).symm) .rfl) (.of_bound 1 ?_)
      filter_upwards [h0] with ζ hz
      rw [one_mul, one_mul, ← mul_assoc, ← Real.rpow_add (norm_pos_iff.2 hz), neg_add_cancel,
        Real.rpow_zero, one_mul]
    · refine hmul ((kmfwCross_isBigO (fun r ↦ (hb r).1) (fun r ↦ (hb r).2.1) i).congr'
        (.of_forall fun ζ ↦ (adjugate_transpose_col _ i 2).symm) .rfl) (.of_bound 1 ?_)
      filter_upwards [h0] with ζ hz
      rw [mul_one, one_mul, ← mul_assoc, ← Real.rpow_add (norm_pos_iff.2 hz), neg_add_cancel,
        Real.rpow_zero, one_mul]
  have hsum : (fun ζ ↦ ∑ m : Fin 3, ((kmfwConstScalar τ) ^ 2 * (kmfwFrameTrans α k)⁻¹ᵀ m j) *
      (ζ ^ (-(α : ℂ)) * (kmfwFrame α τ (log ζ)).adjugateᵀ i m)) =O[l] kmfwOriginWeight α :=
    .fun_sum fun m _ ↦ (hadj m).const_mul_left _
  refine hsum.congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  rw [kmfwPhi_eq_adj α τ k hζ.1 hζ.2, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Sectorwise constant selectors for the two entire columns of `Φ_α`. -/
def kmfwColVecA : Fin 6 → Fin 3 → ℂ :=
  ![![1, 0, 0], ![1, 0, 0], ![1, -1, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 0]]

noncomputable def kmfwColVecB (α : ℝ) : Fin 6 → Fin 3 → ℂ :=
  ![![0, -exp (-(α * π * I)), 1], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1],
    ![0, exp (α * π * I), 1]]

theorem kmfwColVecA_jump_cast (α : ℝ) (j : Fin 5) :
    kmfwDirectJump α j.castSucc *ᵥ kmfwColVecA j.succ = kmfwColVecA j.castSucc := by
  fin_cases j <;> funext i <;> fin_cases i <;>
    simp [kmfwDirectJump, kmfwColVecA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem kmfwColVecA_jump_last (α : ℝ) :
    kmfwDirectJump α 5 *ᵥ kmfwColVecA 0 = kmfwColVecA 5 := by
  funext i; fin_cases i <;>
    simp [kmfwDirectJump, kmfwColVecA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem kmfwColVecB_jump_cast (α : ℝ) (j : Fin 5) :
    kmfwDirectJump α j.castSucc *ᵥ kmfwColVecB α j.succ = kmfwColVecB α j.castSucc := by
  fin_cases j <;> funext i <;> fin_cases i <;>
    simp [kmfwDirectJump, kmfwColVecB, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem kmfwColVecB_jump_last (α : ℝ) :
    kmfwDirectJump α 5 *ᵥ kmfwColVecB α 0 = kmfwColVecB α 5 := by
  have he : exp (α * π * I) * exp (-(α * π * I)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  funext i; fin_cases i <;>
    simp [kmfwDirectJump, kmfwColVecB, Matrix.mulVec, dotProduct, Fin.sum_univ_three, he]

theorem kmfwFrameTrans_mulVec_A (α : ℝ) (k : Fin 6) :
    (kmfwFrameTrans α k)⁻¹ᵀ *ᵥ kmfwColVecA k =
      ![0, exp (α * π * I), exp (-(α * π * I))] := by
  have h1 := exp_sub_one_pi_I α
  have h2 := exp_neg_sub_one_pi_I α
  rw [kmfwFrameTrans_inv_transpose, kmfwT_inv_transpose]
  fin_cases k <;> funext i <;> fin_cases i <;>
    simp [kmfwExactHpIdx, hpK, hpJ3, kmfwColVecA, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_three, h1, h2]

theorem kmfwFrameTrans_mulVec_B (α : ℝ) (k : Fin 6) :
    (kmfwFrameTrans α k)⁻¹ᵀ *ᵥ kmfwColVecB α k = ![1, 1, 1] := by
  have h1 := exp_sub_one_pi_I α
  have h2 := exp_neg_sub_one_pi_I α
  have he : exp (α * π * I) * exp (-(α * π * I)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have he' : exp (-(α * π * I)) * exp (α * π * I) = 1 := by rw [mul_comm]; exact he
  rw [kmfwFrameTrans_inv_transpose, kmfwT_inv_transpose]
  fin_cases k <;> funext i <;> fin_cases i <;>
    simp [kmfwExactHpIdx, hpK, hpJ3, kmfwColVecB, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_three, h1, h2, he, he']

/-- Gluing helper: if `F = Φ *ᵥ v(sector)` has jump-invariant sectorwise vectors `v`, then `F`
has no jump across any ray of `kmfwDirectJumpData α`. -/
theorem kmfw_mulVec_noJump {α : ℝ} {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hJ : (kmfwDirectJumpData α).HasJump Φ) (v : Fin 6 → Fin 3 → ℂ)
    (hcast : ∀ j : Fin 5, kmfwDirectJump α j.castSucc *ᵥ v j.succ = v j.castSucc)
    (hlast : kmfwDirectJump α 5 *ᵥ v 0 = v 5) :
    ∀ z ∈ (kmfwDirectJumpData α).contour \ (kmfwDirectJumpData α).basePoints,
      ∃ b, Tendsto (fun w ↦ Φ w *ᵥ v (kmfwExactSector w))
        (𝓝[(kmfwDirectJumpData α).contourᶜ] z) (𝓝 b) := by
  intro z hz
  obtain ⟨k, hzk⟩ := (kmfwDirectJumpData α).exists_mem_carrier hz
  obtain ⟨A, hAR, hAL⟩ := hJ k z hzk hz.2
  have hzk' : z ∈ (Ray.ofAngle (kmfwExactAngle k)).carrier := hzk
  have hmulv : ∀ (w : Fin 3 → ℂ), Continuous fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M *ᵥ w := fun w ↦ by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  refine ⟨A *ᵥ v k, (kmfwDirectJumpData α).tendsto_of_left_right hzk ?_ ?_⟩
  · have hev : ∀ᶠ w in 𝓝[(Ray.ofAngle (kmfwExactAngle k)).right] z,
        kmfwExactSector w = k := by
      have hsec : ∀ᶠ w in 𝓝[(Ray.ofAngle (kmfwExactAngle k)).right] z,
          w ≠ 0 ∧ arg w ∈ Ioo (sectorLo kmfwExactAngle k) (kmfwExactAngle k) := by
        induction k using Fin.lastCases with
        | last =>
          have h1 := kmfwExactAngle_isSectorAngles.sectorLo_lt (Fin.last 5)
          rw [kmfwExactAngle_isSectorAngles.last] at h1 hzk' ⊢
          filter_upwards [Ray.eventually_right_pi (sub_pos.2 h1) hzk'] with w hw
          exact ⟨hw.1, by simpa using hw.2⟩
        | cast j =>
          have hθ : kmfwExactAngle j.castSucc ∈ Ioo (-π) π :=
            ⟨(kmfwExactAngle_isSectorAngles.mem _).1, kmfwExactAngle_isSectorAngles.lt_pi j⟩
          filter_upwards [Ray.eventually_right_ofAngle hθ
            (sub_pos.2 (kmfwExactAngle_isSectorAngles.sectorLo_lt j.castSucc)) hzk'] with w hw
          exact ⟨hw.1, by simpa using hw.2⟩
      exact hsec.mono fun w hw ↦ kmfwExactSector_eq k hw.2
    exact (((hmulv (v k)).tendsto A).comp hAR).congr'
      (hev.mono fun w hw ↦ by dsimp only [Function.comp_def]; rw [hw])
  · induction k using Fin.lastCases with
    | last =>
      have hev : ∀ᶠ w in 𝓝[(Ray.ofAngle (kmfwExactAngle (Fin.last 5))).left] z,
          kmfwExactSector w = 0 := by
        rw [kmfwExactAngle_isSectorAngles.last] at hzk' ⊢
        filter_upwards [Ray.eventually_left_pi
          (sub_pos.2 kmfwExactAngle_isSectorAngles.neg_pi_lt) hzk'] with w hw
        exact kmfwExactSector_eq 0 (by simpa using hw.2)
      have hlim := ((hmulv (v 0)).tendsto (A * kmfwDirectJump α 5)).comp hAL
      rw [← Matrix.mulVec_mulVec, hlast] at hlim
      exact hlim.congr' (hev.mono fun w hw ↦ by dsimp only [Function.comp_def]; rw [hw])
    | cast j =>
      have hev : ∀ᶠ w in 𝓝[(Ray.ofAngle (kmfwExactAngle j.castSucc)).left] z,
          kmfwExactSector w = j.succ := by
        have hθ : kmfwExactAngle j.castSucc ∈ Ioo (-π) π :=
          ⟨(kmfwExactAngle_isSectorAngles.mem _).1, kmfwExactAngle_isSectorAngles.lt_pi j⟩
        filter_upwards [Ray.eventually_left_ofAngle hθ
          (sub_pos.2 (kmfwExactAngle_isSectorAngles.strictMono j.castSucc_lt_succ)) hzk'] with w hw
        exact kmfwExactSector_eq j.succ (by simpa using hw.2)
      have hlim := ((hmulv (v j.succ)).tendsto (A * kmfwDirectJump α j.castSucc)).comp hAL
      rw [← Matrix.mulVec_mulVec, hcast j] at hlim
      exact hlim.congr' (hev.mono fun w hw ↦ by dsimp only [Function.comp_def]; rw [hw])

theorem kmfw_isLittleO_of_sectors {α : ℝ} {E : Type*} [NormedAddCommGroup E] {F : ℂ → E}
    {g : ℂ → ℂ} (h : ∀ k : Fin 6, F =o[𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] 0] g) :
    F =o[𝓝[(kmfwDirectJumpData α).contourᶜ] 0] g := by
  refine isLittleO_iff.2 fun c hc ↦ ?_
  have h2 : ∀ k : Fin 6, ∀ᶠ z in 𝓝 (0 : ℂ),
      z ∈ sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k) → ‖F z‖ ≤ c * ‖g z‖ :=
    fun k ↦ eventually_nhdsWithin_iff.1 (isLittleO_iff.1 (h k) hc)
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [eventually_all.2 h2] with z hz hzc
  obtain ⟨h3, k, h4⟩ := kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hzc
  exact hz k ⟨h3, h4⟩

theorem kmfw_isBigO_of_sectors {α : ℝ} {E G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup G] {F : ℂ → E} {g : ℂ → G}
    (h : ∀ k : Fin 6, F =O[𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] 0] g) :
    F =O[𝓝[(kmfwDirectJumpData α).contourᶜ] 0] g := by
  choose c hc using fun k ↦ (h k).bound
  refine .of_bound (∑ k, |c k|) ?_
  have h2 : ∀ k : Fin 6, ∀ᶠ z in 𝓝 (0 : ℂ),
      z ∈ sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k) → ‖F z‖ ≤ c k * ‖g z‖ :=
    fun k ↦ eventually_nhdsWithin_iff.1 (hc k)
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [eventually_all.2 h2] with z hz hzc
  obtain ⟨h3, k, h4⟩ := kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hzc
  refine (hz k ⟨h3, h4⟩).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |c k|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))

/-- Helper: `kmfwPhi α τ ζ *ᵥ kmfwColVecA (kmfwExactSector ζ)` extends to an entire function
for every `α > -1`, `τ ∈ ℝ`. -/
theorem kmfwColA_entire {α : ℝ} (hα : -1 < α) (τ : ℝ) :
    ∃ F : ℂ → Fin 3 → ℂ, Differentiable ℂ F ∧
      ∀ ζ ∈ (kmfwDirectJumpData α).contourᶜ,
        F ζ = kmfwPhi α τ ζ *ᵥ kmfwColVecA (kmfwExactSector ζ) := by
  have hPL := (kmfwDirectJumpData α).isPiecewiseLinear kmfwExactAngle_isSectorAngles.disjoint
  have hneBot : (𝓝[(kmfwDirectJumpData α).contourᶜ] (0 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hPL.dense_compl 0)
  refine exists_entire_of_noJump hPL ?_
    (kmfw_mulVec_noJump (kmfwPhi_hasJump α τ) kmfwColVecA
      (kmfwColVecA_jump_cast α) (kmfwColVecA_jump_last α)) ?_
  · intro ζ hζ
    obtain ⟨hζ0, k, hk⟩ := kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hζ
    have hdiff_phi := (kmfwPhi_differentiableOn α τ).differentiableAt
      (hPL.isClosed.isOpen_compl.mem_nhds hζ)
    have hdiff_v : DifferentiableAt ℂ (fun w ↦ kmfwPhi α τ w *ᵥ kmfwColVecA k) ζ := by
      refine differentiableAt_pi.2 fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun j _ ↦
        (((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiableAt.comp
          ζ hdiff_phi).mul (differentiableAt_const _))
    refine (hdiff_v.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [eventually_arg_mem (kmfwExactAngle_isSectorAngles.mem k).2 hζ0 hk] with w hw
    rw [kmfwExactSector_eq k hw.2]
  · rw [kmfwDirectJumpData_basePoints]
    rintro _ rfl
    refine .of_isLittleO ?_
    simp only [sub_zero]
    refine kmfw_isLittleO_of_sectors fun k ↦ ?_
    set l := 𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] (0 : ℂ)
    have hl : l ≤ 𝓝[≠] 0 := nhdsWithin_sector_le _ _
    have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := hl self_mem_nhdsWithin
    have hb := fun r ↦ kmfwFrame_origin_bounds hα τ hl r
    have hsc_inv : (fun ζ : ℂ ↦ ζ ^ (-(α : ℂ))) =O[l] fun ζ ↦ ‖ζ‖ ^ (-α) := by
      refine .of_bound 1 ?_
      filter_upwards [h0] with ζ hζ
      rw [show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine isLittleO_pi.2 fun i ↦ ?_
    have hcross : (fun ζ ↦ -(kmfwConstScalar τ ^ 2 * exp (-(α * π * I))) *
        (ζ ^ (-(α : ℂ)) * kmfwCross (fun r ↦ kmfwFrame α τ (log ζ) r 0)
          (fun r ↦ (1 - exp (2 * π * I * α)) * kmfwFrame α τ (log ζ) r 0 -
            kmfwFrame α τ (log ζ) r 1 +
            exp (2 * π * I * α) * kmfwFrame α τ (log ζ) r 2) i))
        =O[l] fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
      have hc1 := (hsc_inv.mul (kmfwCross_isBigO (fun r ↦ (hb r).1) (fun r ↦ (hb r).2.2.2) i))
        |>.const_mul_left (-(kmfwConstScalar τ ^ 2 * exp (-(α * π * I))))
      refine hc1.trans (.of_bound 1 ?_)
      filter_upwards [h0] with ζ hζ
      have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
      rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (kmfwOriginWeight_nonneg α ζ))
          (Real.rpow_nonneg hp.le _))),
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (kmfwOriginWeight_nonneg α ζ))]
      have heq : ‖ζ‖ ^ (-α) * (‖ζ‖ ^ α * kmfwOriginWeight α ζ * ‖ζ‖ ^ α) =
          ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
        rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero,
          one_mul, mul_comm]
      rw [heq]
    have hlo : (fun ζ ↦ -(kmfwConstScalar τ ^ 2 * exp (-(α * π * I))) *
        (ζ ^ (-(α : ℂ)) * kmfwCross (fun r ↦ kmfwFrame α τ (log ζ) r 0)
          (fun r ↦ (1 - exp (2 * π * I * α)) * kmfwFrame α τ (log ζ) r 0 -
            kmfwFrame α τ (log ζ) r 1 +
            exp (2 * π * I * α) * kmfwFrame α τ (log ζ) r 2) i))
        =o[l] fun ζ ↦ ζ⁻¹ := hcross.trans_isLittleO (rpow_mul_kmfwOriginWeight_isLittleO_inv hα hl)
    refine hlo.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [kmfwExactSector_eq k hζ.2, kmfwPhi_eq_adj α τ k hζ.1 hζ.2, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, kmfwFrameTrans_mulVec_A]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_add, adjugate_transpose_col]
    have hq : exp (α * π * I) = exp (-(α * π * I)) * exp (2 * π * I * (α : ℂ)) := by
      rw [← exp_add]; congr 1; ring
    have hid := kmfwCross_id_A (exp (2 * π * I * (α : ℂ)))
      (fun r ↦ kmfwFrame α τ (log ζ) r 0) (fun r ↦ kmfwFrame α τ (log ζ) r 1)
      (fun r ↦ kmfwFrame α τ (log ζ) r 2) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hid
    rw [hq]
    linear_combination -kmfwConstScalar τ ^ 2 * exp (-(α * π * I)) * ζ ^ (-(α : ℂ)) * hid

/-- Helper: `kmfwPhi α τ ζ *ᵥ kmfwColVecB α (kmfwExactSector ζ)` extends to an entire function
for every `α > -1`, `τ ∈ ℝ`. -/
theorem kmfwColB_entire {α : ℝ} (hα : -1 < α) (τ : ℝ) :
    ∃ F : ℂ → Fin 3 → ℂ, Differentiable ℂ F ∧
      ∀ ζ ∈ (kmfwDirectJumpData α).contourᶜ,
        F ζ = kmfwPhi α τ ζ *ᵥ kmfwColVecB α (kmfwExactSector ζ) := by
  have hPL := (kmfwDirectJumpData α).isPiecewiseLinear kmfwExactAngle_isSectorAngles.disjoint
  have hneBot : (𝓝[(kmfwDirectJumpData α).contourᶜ] (0 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hPL.dense_compl 0)
  refine exists_entire_of_noJump hPL ?_
    (kmfw_mulVec_noJump (kmfwPhi_hasJump α τ) (kmfwColVecB α)
      (kmfwColVecB_jump_cast α) (kmfwColVecB_jump_last α)) ?_
  · intro ζ hζ
    obtain ⟨hζ0, k, hk⟩ := kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hζ
    have hdiff_phi := (kmfwPhi_differentiableOn α τ).differentiableAt
      (hPL.isClosed.isOpen_compl.mem_nhds hζ)
    have hdiff_v : DifferentiableAt ℂ (fun w ↦ kmfwPhi α τ w *ᵥ kmfwColVecB α k) ζ := by
      refine differentiableAt_pi.2 fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun j _ ↦
        (((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiableAt.comp
          ζ hdiff_phi).mul (differentiableAt_const _))
    refine (hdiff_v.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [eventually_arg_mem (kmfwExactAngle_isSectorAngles.mem k).2 hζ0 hk] with w hw
    rw [kmfwExactSector_eq k hw.2]
  · rw [kmfwDirectJumpData_basePoints]
    rintro _ rfl
    refine .of_isLittleO ?_
    simp only [sub_zero]
    refine kmfw_isLittleO_of_sectors fun k ↦ ?_
    set l := 𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] (0 : ℂ)
    have hl : l ≤ 𝓝[≠] 0 := nhdsWithin_sector_le _ _
    have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := hl self_mem_nhdsWithin
    have h1 : ∀ᶠ ζ in l, ‖ζ‖ ≤ 1 := eventually_norm_le_one hl
    have hb := fun r ↦ kmfwFrame_origin_bounds hα τ hl r
    have hsc_inv : (fun ζ : ℂ ↦ ζ ^ (-(α : ℂ))) =O[l] fun ζ ↦ ‖ζ‖ ^ (-α) := by
      refine .of_bound 1 ?_
      filter_upwards [h0] with ζ hζ
      rw [show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hone_le : (fun _ : ℂ ↦ (1 : ℝ)) =O[l] fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
      refine .of_bound 1 ?_
      filter_upwards [h0, h1] with ζ hz hz1
      rw [norm_one, one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (kmfwOriginWeight_nonneg α ζ)), rpow_mul_kmfwOriginWeight_eq hz]
      split_ifs with hgt heq
      · exact le_rfl
      · linarith [abs_nonneg (Real.log ‖ζ‖)]
      · have hlt : α < 0 := lt_of_le_of_ne (not_lt.1 hgt) heq
        rw [show α = -(-α) by ring, Real.rpow_neg (norm_nonneg _)]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _)).2
          (Real.rpow_le_one (norm_nonneg _) hz1 (by linarith))
    refine isLittleO_pi.2 fun i ↦ ?_
    have hterm1 : (fun ζ ↦ ζ ^ (-(α : ℂ)) *
        kmfwCross (fun r ↦ (1 - exp (2 * π * I * α)) * kmfwFrame α τ (log ζ) r 0 -
          kmfwFrame α τ (log ζ) r 1 +
          exp (2 * π * I * α) * kmfwFrame α τ (log ζ) r 2)
          (fun r ↦ kmfwFrame α τ (log ζ) r 2) i)
        =O[l] fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
      refine ((hsc_inv.mul (kmfwCross_isBigO (fun r ↦ (hb r).2.2.2) (fun r ↦ (hb r).2.2.1) i)).trans
        (.of_bound 1 ?_)).trans hone_le
      filter_upwards [h0] with ζ hζ
      rw [mul_one, ← Real.rpow_add (norm_pos_iff.2 hζ), neg_add_cancel, Real.rpow_zero, one_mul]
    have hterm2 : (fun ζ ↦ ζ ^ (-(α : ℂ)) *
        kmfwCross (fun r ↦ kmfwFrame α τ (log ζ) r 0)
          (fun r ↦ (1 - exp (2 * π * I * α)) * kmfwFrame α τ (log ζ) r 0 -
            kmfwFrame α τ (log ζ) r 1 +
            exp (2 * π * I * α) * kmfwFrame α τ (log ζ) r 2) i)
        =O[l] fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
      refine (hsc_inv.mul (kmfwCross_isBigO (fun r ↦ (hb r).1) (fun r ↦ (hb r).2.2.2) i)).trans
        (.of_bound 1 ?_)
      filter_upwards [h0] with ζ hζ
      have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
      rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (kmfwOriginWeight_nonneg α ζ))
          (Real.rpow_nonneg hp.le _))),
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (kmfwOriginWeight_nonneg α ζ))]
      have heq : ‖ζ‖ ^ (-α) * (‖ζ‖ ^ α * kmfwOriginWeight α ζ * ‖ζ‖ ^ α) =
          ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
        rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero,
          one_mul, mul_comm]
      rw [heq]
    have hlo := ((hterm1.add hterm2).const_mul_left (-(kmfwConstScalar τ ^ 2))).trans_isLittleO
      (rpow_mul_kmfwOriginWeight_isLittleO_inv hα hl)
    refine hlo.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [kmfwExactSector_eq k hζ.2, kmfwPhi_eq_adj α τ k hζ.1 hζ.2, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, kmfwFrameTrans_mulVec_B]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, mul_one, adjugate_transpose_col]
    have hid := kmfwCross_id_B (exp (2 * π * I * (α : ℂ)))
      (fun r ↦ kmfwFrame α τ (log ζ) r 0) (fun r ↦ kmfwFrame α τ (log ζ) r 1)
      (fun r ↦ kmfwFrame α τ (log ζ) r 2) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hid
    linear_combination -kmfwConstScalar τ ^ 2 * ζ ^ (-(α : ℂ)) * hid

/-- **Sharp origin behavior of `kmfwPhi α τ`** for ALL `α > -1` and `τ ∈ ℝ`. -/
theorem kmfwPhi_localBehavior {α : ℝ} (hα : -1 < α) (τ : ℝ) :
    kmfwLocalBehavior α (kmfwPhi α τ) := by
  obtain ⟨FA, hFA_diff, hFA_eq⟩ := kmfwColA_entire hα τ
  obtain ⟨FB, hFB_diff, hFB_eq⟩ := kmfwColB_entire hα τ
  have hFA_O : ∀ i : Fin 3, (fun ζ ↦ FA ζ i) =O[𝓝 0] fun _ ↦ (1 : ℝ) := fun i ↦
    ((continuous_apply i).comp hFA_diff.continuous).continuousAt.tendsto.isBigO_one ℝ
  have hFB_O : ∀ i : Fin 3, (fun ζ ↦ FB ζ i) =O[𝓝 0] fun _ ↦ (1 : ℝ) := fun i ↦
    ((continuous_apply i).comp hFB_diff.continuous).continuousAt.tendsto.isBigO_one ℝ
  have hsec_sub : ∀ k : Fin 6,
      sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k) ⊆ (kmfwDirectJumpData α).contourᶜ := by
    intro k ζ hζ
    refine (kmfwExactAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).2 ⟨hζ.1, fun m ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hζ.2
    rcases lt_or_ge m k with hmk | hkm
    · have hle : kmfwExactAngle m ≤ sectorLo kmfwExactAngle k := by
        cases k using Fin.cases with
        | zero => exact absurd hmk (Fin.not_lt_zero _)
        | succ k' =>
          rw [sectorLo_succ]
          exact kmfwExactAngle_isSectorAngles.strictMono.monotone
            (show m ≤ k'.castSucc from Nat.le_of_lt_succ hmk)
      linarith
    · have hle : kmfwExactAngle k ≤ kmfwExactAngle m :=
        kmfwExactAngle_isSectorAngles.strictMono.monotone hkm
      linarith
  intro k i j
  have hcol0 : ∀ (hk : kmfwColVecA k = ![1, 0, 0]),
      (fun ζ ↦ kmfwPhi α τ ζ i 0) =O[𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] 0]
        fun _ ↦ (1 : ℝ) := fun hk ↦ by
    refine ((hFA_O i).mono nhdsWithin_le_nhds).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [hFA_eq ζ (hsec_sub k hζ), kmfwExactSector_eq k hζ.2, hk]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcol2 : ∀ (hk : kmfwColVecB α k = ![0, 0, 1]),
      (fun ζ ↦ kmfwPhi α τ ζ i 2) =O[𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] 0]
        fun _ ↦ (1 : ℝ) := fun hk ↦ by
    refine ((hFB_O i).mono nhdsWithin_le_nhds).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [hFB_eq ζ (hsec_sub k hζ), kmfwExactSector_eq k hζ.2, hk]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases k <;> fin_cases j
  all_goals first
    | exact hcol0 rfl
    | exact hcol2 rfl
    | exact kmfwPhi_entry_isBigO_weight hα τ _ i _

/-- **Verbatim Model RHP 8.1 origin condition (d)** for `kmfwPhi α τ` (`α > 0`, `τ ∈ ℝ`). -/
theorem kmfwPhi_localBehavior_pos {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    kmfwLocalBehaviorPos α (kmfwPhi α τ) :=
  (kmfwLocalBehaviorPos_iff hα (kmfwPhi α τ)).2 (kmfwPhi_localBehavior (by linarith) τ)

/-! ### Existence theorems for Model RHP 8.1 -/

/-- **Full existence for the direct 6-ray Model RHP 8.1** with sharp unified origin condition,
valid on the exact rays `0, ±π/4, ±3π/4, π` for all `α > -1` and `τ ∈ ℝ`. -/
theorem kmfwPhi_isSolution {α : ℝ} (hα : -1 < α) (τ : ℝ) :
    (kmfwRHP α τ).IsSolution (kmfwPhi α τ) where
  differentiableOn := kmfwPhi_differentiableOn α τ
  hasJump := kmfwPhi_hasJump α τ
  localBehavior := kmfwPhi_localBehavior hα τ
  isBigO := kmfwPhi_isBigO α τ

/-- **Full existence for verbatim Model RHP 8.1** (`[KMFW2011, RH problem 1.3]`) on the exact
rays `0, ±π/4, ±3π/4, π` for all `α > 0` and `τ ∈ ℝ`. -/
theorem kmfwPhi_isSolution_pos {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    (kmfwRHPPos α τ).IsSolution (kmfwPhi α τ) :=
  (kmfwRHPPos_isSolution_iff hα τ (kmfwPhi α τ)).2 (kmfwPhi_isSolution (by linarith) τ)

/-- **Full existence for the left-normalized strong 6-ray RHP `kmfwStrongRHP α τ`**
for all `α > -1` and `τ ∈ ℝ`. -/
theorem kmfwPhi_isSolution_strong {α : ℝ} (hα : -1 < α) (τ : ℝ) :
    (kmfwStrongRHP α τ).IsSolution (kmfwPhi α τ) where
  differentiableOn := kmfwPhi_differentiableOn α τ
  hasJump := kmfwPhi_hasJump α τ
  localBehavior := kmfwPhi_localBehavior hα τ
  isBigO := by
    simpa only [kmfwStrongRHP, inv_one, Matrix.one_mul] using kmfwPhi_isBigO_left α τ

/-! ### Determinant identity for every solution (`det Φ(ζ) = ζ^(-α)`) -/

theorem sector_four_neBot :
    (𝓝[sector (sectorLo kmfwExactAngle 4) (kmfwExactAngle 4)] (0 : ℂ)).NeBot := by
  have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ) * I) (𝓝[>] 0)
      (𝓝[sector (sectorLo kmfwExactAngle 4) (kmfwExactAngle 4)] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun t : ℝ ↦ (t : ℂ) * I := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : (t : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 ht.ne') I_ne_zero
      have harg : arg ((t : ℂ) * I) = π / 2 := by
        rw [mul_comm, Complex.arg_mul_ofReal I ht, arg_I]
      refine ⟨hne, ?_⟩
      change π / 4 < arg ((t : ℂ) * I) ∧ arg ((t : ℂ) * I) < 3 * π / 4
      rw [harg]; constructor <;> linarith [Real.pi_pos]
  exact h1.neBot

theorem sector_sub_kmfwContour_compl (α : ℝ) (k : Fin 6) :
    sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k) ⊆ (kmfwDirectJumpData α).contourᶜ := by
  intro ζ hζ
  refine (kmfwExactAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).2 ⟨hζ.1, fun m ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hζ.2
  rcases lt_or_ge m k with hmk | hkm
  · have hle : kmfwExactAngle m ≤ sectorLo kmfwExactAngle k := by
      cases k using Fin.cases with
      | zero => exact absurd hmk (Fin.not_lt_zero _)
      | succ k' =>
        rw [sectorLo_succ]
        exact kmfwExactAngle_isSectorAngles.strictMono.monotone
          (show m ≤ k'.castSucc from Nat.le_of_lt_succ hmk)
    linarith
  · have hle : kmfwExactAngle k ≤ kmfwExactAngle m :=
      kmfwExactAngle_isSectorAngles.strictMono.monotone hkm
    linarith

theorem mem_slitPlane_of_mem_kmfwContour_compl {α : ℝ} {ζ : ℂ}
    (hζ : ζ ∈ (kmfwDirectJumpData α).contourᶜ) : ζ ∈ slitPlane := by
  obtain ⟨hζ0, k, hk⟩ := kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hζ
  exact mem_slitPlane_of_arg hζ0 (hk.2.trans_le (kmfwExactAngle_isSectorAngles.mem k).2).ne

/-- Helper: `ζ ↦ ζ ^ (α : ℂ)` has left and right boundary values on the negative real axis `arg z = π`. -/
theorem cpow_boundary_neg_real (α : ℝ) {z : ℂ} (hz : z ∈ (Ray.ofAngle π).carrier) :
    HasBoundaryValue (fun ζ : ℂ ↦ ζ ^ (α : ℂ)) (Ray.ofAngle π).right z
      (exp ((α : ℂ) * (log (-z) + π * I))) ∧
    HasBoundaryValue (fun ζ : ℂ ↦ ζ ^ (α : ℂ)) (Ray.ofAngle π).left z
      (exp ((α : ℂ) * (log (-z) - π * I))) := by
  obtain ⟨hz0, harg⟩ := (Ray.mem_carrier_ofAngle ⟨by linarith [Real.pi_pos], le_rfl⟩).1 hz
  have hcont_r : ContinuousAt (fun ζ : ℂ ↦ exp ((α : ℂ) * (log (-ζ) + π * I))) z :=
    (((differentiableAt_meijerLog_two (by linarith [Real.pi_pos])).const_mul (α : ℂ)).cexp).continuousAt
  have hcont_l : ContinuousAt (fun ζ : ℂ ↦ exp ((α : ℂ) * (log (-ζ) - π * I))) z :=
    (((differentiableAt_meijerLog_zero (by linarith [Real.pi_pos])).const_mul (α : ℂ)).cexp).continuousAt
  constructor
  · refine (hcont_r.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ray.eventually_right_pi Real.pi_pos hz] with w hw
    rw [cpow_def_of_ne_zero hw.1, log_neg_of_pos hw.1 (by linarith [hw.2.1]), mul_comm]
  · refine (hcont_l.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ray.eventually_left_pi Real.pi_pos hz] with w hw
    rw [cpow_def_of_ne_zero hw.1, log_neg_of_neg (by linarith [hw.2.2]), mul_comm]

/-- General determinant theorem: any holomorphic matrix off the 6-ray contour with jumps
`kmfwDirectJump α`, origin behavior `kmfwLocalBehavior α` (`-1 < α`), and `ζ^α det Φ(ζ) → 1`
at infinity satisfies `det Φ(ζ) = ζ^(-α)` everywhere off `Σ`. -/
theorem kmfw_det_eq_of_tendsto {α : ℝ} (hα : -1 < α) {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hdiff : DifferentiableOn ℂ Φ (kmfwDirectJumpData α).contourᶜ)
    (hjump : (kmfwDirectJumpData α).HasJump Φ)
    (hloc : kmfwLocalBehavior α Φ)
    (hinf : Tendsto (fun ζ ↦ ζ ^ (α : ℂ) * (Φ ζ).det)
      (cobounded ℂ ⊓ 𝓟 (kmfwDirectJumpData α).contourᶜ) (𝓝 1)) :
    ∀ ζ ∈ (kmfwDirectJumpData α).contourᶜ, (Φ ζ).det = ζ ^ (-(α : ℂ)) := by
  have hPL := (kmfwDirectJumpData α).isPiecewiseLinear kmfwExactAngle_isSectorAngles.disjoint
  have hD : ∀ ζ ∈ (kmfwDirectJumpData α).contourᶜ, ζ ^ (α : ℂ) * (Φ ζ).det = 1 := by
    refine eq_const_of_noJump hPL (Φ := fun ζ ↦ ζ ^ (α : ℂ) * (Φ ζ).det) ?_ ?_ ?_ hinf
    · intro ζ hζ
      have hslit := mem_slitPlane_of_mem_kmfwContour_compl hζ
      have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ (α : ℂ)) ζ :=
        differentiableAt_id.cpow (differentiableAt_const _) (Complex.mem_slitPlane_iff.1 hslit)
      exact (hcpow.differentiableWithinAt).mul
        ((ModelRHP.differentiable_det.differentiableAt.comp ζ
          (hdiff.differentiableAt (hPL.isClosed.isOpen_compl.mem_nhds hζ))).differentiableWithinAt)
    · intro z hz
      obtain ⟨k, hzk⟩ := (kmfwDirectJumpData α).exists_mem_carrier hz
      obtain ⟨A, hAR, hAL⟩ := hjump k z hzk hz.2
      have hdetR := (ModelRHP.differentiable_det.continuous.tendsto A).comp hAR
      have hdetL := (ModelRHP.differentiable_det.continuous.tendsto (A * kmfwDirectJump α k)).comp hAL
      induction k using Fin.lastCases with
      | last =>
        have hzk' : z ∈ (Ray.ofAngle π).carrier := hzk
        obtain ⟨hcpR, hcpL⟩ := cpow_boundary_neg_real α hzk'
        refine ⟨exp ((α : ℂ) * (log (-z) + π * I)) * A.det,
          (kmfwDirectJumpData α).tendsto_of_left_right hzk (hcpR.mul hdetR) ?_⟩
        have hmul := hcpL.mul hdetL
        have hcancel : exp ((α : ℂ) * (log (-z) - π * I)) * (A * kmfwDirectJump α (Fin.last 5)).det =
            exp ((α : ℂ) * (log (-z) + π * I)) * A.det := by
          rw [Matrix.det_mul, show Fin.last 5 = (5 : Fin 6) from rfl, det_kmfwDirectJump_five]
          calc exp ((α : ℂ) * (log (-z) - π * I)) * (A.det * exp (2 * α * π * I))
              = (exp ((α : ℂ) * (log (-z) - π * I)) * exp (2 * α * π * I)) * A.det := by ring
            _ = exp ((α : ℂ) * (log (-z) + π * I)) * A.det := by
                rw [← exp_add]; congr 2; ring
        rwa [hcancel] at hmul
      | cast j =>
        have hzk' : z ∈ (Ray.ofAngle (kmfwExactAngle j.castSucc)).carrier := hzk
        obtain ⟨hz0, harg⟩ := (Ray.mem_carrier_ofAngle (kmfwExactAngle_isSectorAngles.mem _)).1 hzk'
        have hslit : z ∈ slitPlane :=
          mem_slitPlane_of_arg hz0 (by rw [harg]; exact (kmfwExactAngle_isSectorAngles.lt_pi j).ne)
        have hcp : ContinuousAt (fun w : ℂ ↦ w ^ (α : ℂ)) z :=
          (differentiableAt_id.cpow (differentiableAt_const _)
            (Complex.mem_slitPlane_iff.1 hslit)).continuousAt
        refine ⟨z ^ (α : ℂ) * A.det,
          (kmfwDirectJumpData α).tendsto_of_left_right hzk
            ((hcp.tendsto.mono_left nhdsWithin_le_nhds).mul hdetR) ?_⟩
        have hmul := (hcp.tendsto.mono_left nhdsWithin_le_nhds).mul hdetL
        rw [Matrix.det_mul, det_kmfwDirectJump_lt_five α (Fin.castSucc_lt_last j).ne, mul_one] at hmul
        exact hmul
    · rw [kmfwDirectJumpData_basePoints]
      rintro _ rfl
      have hsec4_le : 𝓝[sector (sectorLo kmfwExactAngle 4) (kmfwExactAngle 4)] (0 : ℂ) ≤
          𝓝[(kmfwDirectJumpData α).contourᶜ] 0 :=
        nhdsWithin_mono 0 (sector_sub_kmfwContour_compl α 4)
      have hN : ∃ N : ℕ, (fun ζ ↦ ζ ^ (α : ℂ) * (Φ ζ).det) =O[𝓝[(kmfwDirectJumpData α).contourᶜ] 0]
          fun ζ ↦ ((ζ - 0) ^ N)⁻¹ := by
        set M := Nat.ceil |α| + 1
        refine ⟨3 * M + Nat.ceil |α|, ?_⟩
        refine kmfw_isBigO_of_sectors fun k ↦ ?_
        set l := 𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] (0 : ℂ)
        have hl : l ≤ 𝓝[≠] 0 := nhdsWithin_sector_le _ _
        have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := hl self_mem_nhdsWithin
        have h1 : ∀ᶠ ζ in l, ‖ζ‖ ≤ 1 := eventually_norm_le_one hl
        have hW := kmfwOriginWeight_isBigO_pow α hl
        have hentry : ∀ i j : Fin 3, (fun ζ ↦ Φ ζ i j) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(M : ℕ) : ℝ) := by
          intro i j
          have hcol := hloc k i j
          have hle1 : (fun _ : ℂ ↦ (1 : ℝ)) =O[l] kmfwOriginWeight α := by
            refine .of_bound 1 ?_
            filter_upwards [h0, h1] with ζ hz hz1
            rw [norm_one, one_mul, Real.norm_of_nonneg (kmfwOriginWeight_nonneg α ζ)]
            exact one_le_kmfwOriginWeight hz hz1
          have hcolW : (fun ζ ↦ Φ ζ i j) =O[l] kmfwOriginWeight α := by
            fin_cases k <;> fin_cases j <;>
              first | exact hcol | exact hcol.trans hle1
          exact hcolW.trans hW
        have hdet_O : (fun ζ ↦ (Φ ζ).det) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(3 * M : ℕ) : ℝ) := by
          have hterm : ∀ i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3,
              (fun ζ ↦ Φ ζ i₁ j₁ * Φ ζ i₂ j₂ * Φ ζ i₃ j₃) =O[l]
                fun ζ ↦ ‖ζ‖ ^ (-(3 * M : ℕ) : ℝ) := fun i₁ j₁ i₂ j₂ i₃ j₃ ↦ by
            refine (((hentry i₁ j₁).mul (hentry i₂ j₂)).mul (hentry i₃ j₃)).trans (.of_bound 1 ?_)
            filter_upwards [h0] with ζ hz
            have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hz
            rw [one_mul, ← Real.rpow_add hp, ← Real.rpow_add hp]
            have heq : (-(M : ℕ) : ℝ) + -(M : ℕ) + -(M : ℕ) = -(3 * M : ℕ) := by push_cast; ring
            rw [heq]
          have hsum := (((((hterm 0 0 1 1 2 2).sub (hterm 0 0 1 2 2 1)).sub
            (hterm 0 1 1 0 2 2)).add (hterm 0 1 1 2 2 0)).add
            (hterm 0 2 1 0 2 1)).sub (hterm 0 2 1 1 2 0)
          exact hsum.congr' (.of_forall fun ζ ↦ (Matrix.det_fin_three (Φ ζ)).symm) .rfl
        have hcpow_O : (fun ζ : ℂ ↦ ζ ^ (α : ℂ)) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(Nat.ceil |α| : ℕ) : ℝ) := by
          refine .of_bound 1 ?_
          filter_upwards [h0, h1] with ζ hz hz1
          have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hz
          rw [norm_cpow_real, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
          exact Real.rpow_le_rpow_of_exponent_ge hp hz1
            (by linarith [neg_abs_le α, Nat.le_ceil |α|])
        refine (hcpow_O.mul hdet_O).trans (.of_bound 1 ?_)
        filter_upwards [h0] with ζ hz
        have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hz
        rw [sub_zero, norm_inv, norm_pow, ← Real.rpow_natCast, ← Real.rpow_neg hp.le,
          one_mul, ← Real.rpow_add hp, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
        have heq : (-(Nat.ceil |α| : ℕ) : ℝ) + -(3 * M : ℕ) = -((3 * M + Nat.ceil |α| : ℕ) : ℝ) := by
          push_cast; ring
        rw [heq]
      obtain ⟨N, hNO⟩ := hN
      refine ⟨N, hNO, 𝓝[sector (sectorLo kmfwExactAngle 4) (kmfwExactAngle 4)] 0,
        sector_four_neBot, hsec4_le, ?_⟩
      set l4 := 𝓝[sector (sectorLo kmfwExactAngle 4) (kmfwExactAngle 4)] (0 : ℂ)
      have hl4 : l4 ≤ 𝓝[≠] 0 := nhdsWithin_sector_le _ _
      have h0 : ∀ᶠ ζ in l4, ζ ≠ 0 := hl4 self_mem_nhdsWithin
      have hcol0 : ∀ i : Fin 3, (fun ζ ↦ Φ ζ i 0) =O[l4] fun _ ↦ (1 : ℝ) := fun i ↦ hloc 4 i 0
      have hcol1 : ∀ i : Fin 3, (fun ζ ↦ Φ ζ i 1) =O[l4] kmfwOriginWeight α := fun i ↦ hloc 4 i 1
      have hcol2 : ∀ i : Fin 3, (fun ζ ↦ Φ ζ i 2) =O[l4] fun _ ↦ (1 : ℝ) := fun i ↦ hloc 4 i 2
      have hdet4 : (fun ζ ↦ (Φ ζ).det) =O[l4] kmfwOriginWeight α := by
        have hperm : ∀ i₀ i₁ i₂ : Fin 3,
            (fun ζ ↦ Φ ζ i₀ 0 * Φ ζ i₁ 1 * Φ ζ i₂ 2) =O[l4] kmfwOriginWeight α := fun i₀ i₁ i₂ ↦ by
          have h := ((hcol0 i₀).mul (hcol1 i₁)).mul (hcol2 i₂)
          simpa only [one_mul, mul_one] using h
        have h1 := (((((hperm 0 1 2).sub (hperm 0 2 1)).sub (hperm 1 0 2)).add
          (hperm 1 2 0)).add (hperm 2 0 1)).sub (hperm 2 1 0)
        refine h1.congr' (.of_forall fun ζ ↦ ?_) .rfl
        dsimp only; rw [Matrix.det_fin_three]; ring
      have hcpow4 : (fun ζ : ℂ ↦ ζ ^ (α : ℂ)) =O[l4] fun ζ ↦ ‖ζ‖ ^ α := by
        refine .of_bound 1 ?_
        filter_upwards [h0] with ζ hz
        rw [norm_cpow_real, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hprod4 := (hcpow4.mul hdet4).trans_isLittleO
        (rpow_mul_kmfwOriginWeight_isLittleO_inv hα hl4)
      simpa only [sub_zero] using hprod4
  intro ζ hζ
  have hζ0 : ζ ≠ 0 := (kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hζ).1
  have h1 := hD ζ hζ
  have hinv : ζ ^ (-(α : ℂ)) * ζ ^ (α : ℂ) = 1 := by
    rw [cpow_def_of_ne_zero hζ0, cpow_def_of_ne_zero hζ0, ← exp_add]
    convert exp_zero using 2; ring
  calc (Φ ζ).det = ζ ^ (-(α : ℂ)) * (ζ ^ (α : ℂ) * (Φ ζ).det) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = ζ ^ (-(α : ℂ)) := by rw [h1, mul_one]

/-- **Every solution of `kmfwRHP α τ` (`α > -1`, `τ : ℂ`) has `det Φ(ζ) = ζ^(-α)`.** -/
theorem kmfwRHP_det {α : ℝ} (hα : -1 < α) {τ : ℂ} {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (kmfwRHP α τ).IsSolution Φ) :
    ∀ ζ ∈ (kmfwRHP α τ).contourᶜ, (Φ ζ).det = ζ ^ (-(α : ℂ)) := by
  refine kmfw_det_eq_of_tendsto hα h.differentiableOn h.hasJump h.localBehavior ?_
  have ht1 : Tendsto (fun ζ ↦ ((I / √3) • kmfwL α ζ)⁻¹ * Φ ζ * (kmfwE τ ζ)⁻¹)
      (kmfwRHP α τ).atInfinity (𝓝 1) :=
    h.tendsto_one_of_decay (by change (0 : ℝ) < 1 / 3; norm_num) tendsto_const_nhds
  have hdet := (ModelRHP.differentiable_det.continuous.tendsto 1).comp ht1
  rw [Matrix.det_one] at hdet
  refine hdet.congr' ?_
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with ζ hζ
  dsimp only [Function.comp_def]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
    det_kmfwL α hζ, det_kmfwE, Ring.inverse_one, mul_one, Ring.inverse_eq_inv',
    cpow_def_of_ne_zero hζ, cpow_def_of_ne_zero hζ, mul_neg, exp_neg, inv_inv]

/-- **Every solution of verbatim Model RHP 8.1 (`kmfwRHPPos α τ`, `α > 0`) has
`det Φ(ζ) = ζ^(-α)`.** -/
theorem kmfwRHPPos_det {α : ℝ} (hα : 0 < α) {τ : ℂ} {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (kmfwRHPPos α τ).IsSolution Φ) :
    ∀ ζ ∈ (kmfwRHPPos α τ).contourᶜ, (Φ ζ).det = ζ ^ (-(α : ℂ)) :=
  kmfwRHP_det (by linarith) ((kmfwRHPPos_isSolution_iff hα τ Φ).1 h)

/-! ### Left-gauge non-uniqueness under Model RHP 8.1's `O(ζ^(-1/3))` normalization -/

theorem kmfwL_conj_upperGauge_isBigO (α : ℝ) (a b c : ℂ) :
    (fun ζ ↦ ((I / √3) • kmfwL α ζ)⁻¹ * kmfwUpperGauge a b c * ((I / √3) • kmfwL α ζ) - 1)
      =O[(kmfwRHP α 0).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := by
  suffices h : ∀ k : Fin 6,
      (fun ζ ↦ ((I / √3) • kmfwL α ζ)⁻¹ * kmfwUpperGauge a b c * ((I / √3) • kmfwL α ζ) - 1)
        =O[cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))]
          fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) by
    choose C hC using fun k ↦ (h k).bound
    refine .of_bound (∑ k, |C k|) ?_
    have h2 := eventually_all.2 fun k ↦ eventually_inf_principal.1 (hC k)
    refine eventually_inf_principal.2 ?_
    filter_upwards [h2] with z hz hzc
    obtain ⟨h3, k, h4⟩ := kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hzc
    refine (hz k ⟨h3, h4⟩).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |C k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
  intro k
  set l := cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))
  set C := (I / √3) • if (k : ℕ) < 3 then kmfwLConstNeg α else kmfwLConstPos α
  have hCdet : IsUnit C.det := by
    simp only [C]; split_ifs
    · rw [det_kmfwLConstNeg]; exact isUnit_one
    · rw [det_kmfwLConstPos]; exact isUnit_one
  have h1 : (fun ζ ↦ C⁻¹ * ((hpD ζ)⁻¹ * kmfwUpperGauge a b c * hpD ζ - 1) * C)
      =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) :=
    (((isBigO_const_const C⁻¹ one_ne_zero l).mul
      (hpD_conj_upperGauge_isBigO a b c inf_le_left)).mul
      (isBigO_const_const C one_ne_zero l)).congr_right fun _ ↦ by ring
  refine h1.congr' ?_ .rfl
  filter_upwards [eventually_inf_principal.2 (.of_forall fun _ h ↦ h)] with ζ hζ
  have hsc0 : ζ ^ (-(α : ℂ) / 3) ≠ 0 := by rw [cpow_def_of_ne_zero hζ.1]; exact exp_ne_zero _
  have hDdet : IsUnit (hpD ζ).det := by rw [det_hpD hζ.1]; exact isUnit_one
  have hDCdet : IsUnit (hpD ζ * C).det := by rw [Matrix.det_mul]; exact hDdet.mul hCdet
  have hL_eq : (I / √3) • kmfwL α ζ = ζ ^ (-(α : ℂ) / 3) • (hpD ζ * C) :=
    kmfwL_eq_sector α k hζ.1 hζ.2
  rw [hL_eq, matrix_inv_smul_of_isUnit hsc0 hDCdet, Matrix.mul_inv_rev]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hsc0, one_smul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul _ hCdet]

/-- **3-parameter unit upper-triangular left-gauge freedom of `kmfwRHP α τ`:**
if `Φ` solves `kmfwRHP α τ`, then so does `kmfwUpperGauge a b c * Φ` for all `a, b, c : ℂ`. -/
theorem kmfwRHP_leftGauge (a b c : ℂ) {α : ℝ} {τ : ℂ} {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (kmfwRHP α τ).IsSolution Φ) :
    (kmfwRHP α τ).IsSolution fun ζ ↦ kmfwUpperGauge a b c * Φ ζ := by
  refine ⟨h.differentiableOn.const_mul _, ?_, ?_, ?_⟩
  · have hj := h.hasJump.const_gauge (D' := (kmfwRHP α τ).toJumpData) rfl
      (kmfwUpperGauge a b c) 1 1 (Matrix.mul_one 1) (fun _ _ ↦ by simp)
    simpa only [Matrix.mul_one] using hj
  · intro k i j
    simp only [Matrix.mul_apply]
    exact .fun_sum fun m _ ↦ (h.localBehavior k m j).const_mul_left _
  · have hAt : (kmfwRHP α τ).atInfinity = (kmfwRHP α 0).atInfinity := rfl
    have hG := kmfwL_conj_upperGauge_isBigO α a b c
    rw [← hAt] at hG
    have hΦ_O : (fun ζ ↦ ((I / √3) • kmfwL α ζ)⁻¹ * Φ ζ * (kmfwE τ ζ)⁻¹ - 1)
        =O[(kmfwRHP α τ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := h.isBigO
    have hΦ_bd : (fun ζ ↦ ((I / √3) • kmfwL α ζ)⁻¹ * Φ ζ * (kmfwE τ ζ)⁻¹)
        =O[(kmfwRHP α τ).atInfinity] fun _ ↦ (1 : ℝ) :=
      (h.tendsto_one_of_decay (by change (0 : ℝ) < 1 / 3; norm_num) tendsto_const_nhds).isBigO_one ℝ
    have hsum := ((hG.mul hΦ_bd).congr_right fun _ ↦ mul_one _).add hΦ_O
    refine hsum.congr' ?_ .rfl
    filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with ζ hζ
    have hLdet : IsUnit ((I / √3) • kmfwL α ζ).det := by
      rw [det_kmfwL α hζ, cpow_def_of_ne_zero hζ]; exact (exp_ne_zero _).isUnit
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((I / √3) • kmfwL α ζ), Matrix.mul_nonsing_inv _ hLdet, Matrix.one_mul]
    abel

/-- **3-parameter unit upper-triangular left-gauge freedom of verbatim Model RHP 8.1
(`kmfwRHPPos α τ`).** -/
theorem kmfwRHPPos_leftGauge (a b c : ℂ) {α : ℝ} {τ : ℂ} {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (kmfwRHPPos α τ).IsSolution Φ) :
    (kmfwRHPPos α τ).IsSolution fun ζ ↦ kmfwUpperGauge a b c * Φ ζ := by
  refine ⟨h.differentiableOn.const_mul _, ?_, ?_, ?_⟩
  · have hj := h.hasJump.const_gauge (D' := (kmfwRHPPos α τ).toJumpData) rfl
      (kmfwUpperGauge a b c) 1 1 (Matrix.mul_one 1) (fun _ _ ↦ by simp)
    simpa only [Matrix.mul_one] using hj
  · intro k
    have h1 := isBigO_const_mul_right (L := kmfwUpperGauge a b c) (R := 1) (h.localBehavior k)
    simpa only [Matrix.mul_one, Matrix.mul_assoc] using h1
  · have hAt : (kmfwRHPPos α τ).atInfinity = (kmfwRHP α 0).atInfinity := rfl
    have hG := kmfwL_conj_upperGauge_isBigO α a b c
    rw [← hAt] at hG
    have hΦ_O : (fun ζ ↦ ((I / √3) • kmfwL α ζ)⁻¹ * Φ ζ * (kmfwE τ ζ)⁻¹ - 1)
        =O[(kmfwRHPPos α τ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := h.isBigO
    have hΦ_bd : (fun ζ ↦ ((I / √3) • kmfwL α ζ)⁻¹ * Φ ζ * (kmfwE τ ζ)⁻¹)
        =O[(kmfwRHPPos α τ).atInfinity] fun _ ↦ (1 : ℝ) :=
      (h.tendsto_one_of_decay (by change (0 : ℝ) < 1 / 3; norm_num) tendsto_const_nhds).isBigO_one ℝ
    have hsum := ((hG.mul hΦ_bd).congr_right fun _ ↦ mul_one _).add hΦ_O
    refine hsum.congr' ?_ .rfl
    filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with ζ hζ
    have hLdet : IsUnit ((I / √3) • kmfwL α ζ).det := by
      rw [det_kmfwL α hζ, cpow_def_of_ne_zero hζ]; exact (exp_ne_zero _).isUnit
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((I / √3) • kmfwL α ζ), Matrix.mul_nonsing_inv _ hLdet, Matrix.one_mul]
    abel

theorem I_mem_kmfwContour_compl (α : ℝ) : (I : ℂ) ∈ (kmfwDirectJumpData α).contourᶜ := by
  refine sector_sub_kmfwContour_compl α 4 ⟨I_ne_zero, ?_⟩
  change π / 4 < arg I ∧ arg I < 3 * π / 4
  rw [arg_I]; constructor <;> linarith [Real.pi_pos]

/-- **Non-uniqueness of `kmfwRHP α τ` under right-side `O(ζ^(-1/3))` normalization.** -/
theorem kmfwRHP_nonunique {α : ℝ} (hα : -1 < α) (τ : ℝ) :
    ∃ Φ₁ Φ₂, (kmfwRHP α τ).IsSolution Φ₁ ∧ (kmfwRHP α τ).IsSolution Φ₂ ∧
      ∃ ζ ∈ (kmfwRHP α τ).contourᶜ, Φ₁ ζ ≠ Φ₂ ζ := by
  refine ⟨kmfwPhi α τ, fun ζ ↦ kmfwUpperGauge 1 0 0 * kmfwPhi α τ ζ,
    kmfwPhi_isSolution hα τ, kmfwRHP_leftGauge 1 0 0 (kmfwPhi_isSolution hα τ),
    I, I_mem_kmfwContour_compl α, fun heq ↦ ?_⟩
  have hdet : IsUnit (kmfwPhi α τ I).det := by
    rw [kmfwPhi_det α τ (I_mem_kmfwContour_compl α), cpow_def_of_ne_zero I_ne_zero]
    exact (exp_ne_zero _).isUnit
  have h1 := congrArg (· * (kmfwPhi α τ I)⁻¹) heq
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] at h1
  have h01 := congrFun (congrFun h1 0) 1
  simp [kmfwUpperGauge] at h01

/-- **Non-uniqueness of verbatim Model RHP 8.1 (`kmfwRHPPos α τ`) under right-side
`O(ζ^(-1/3))` normalization.** -/
theorem kmfwRHPPos_nonunique {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    ∃ Φ₁ Φ₂, (kmfwRHPPos α τ).IsSolution Φ₁ ∧ (kmfwRHPPos α τ).IsSolution Φ₂ ∧
      ∃ ζ ∈ (kmfwRHPPos α τ).contourᶜ, Φ₁ ζ ≠ Φ₂ ζ := by
  refine ⟨kmfwPhi α τ, fun ζ ↦ kmfwUpperGauge 1 0 0 * kmfwPhi α τ ζ,
    kmfwPhi_isSolution_pos hα τ, kmfwRHPPos_leftGauge 1 0 0 (kmfwPhi_isSolution_pos hα τ),
    I, I_mem_kmfwContour_compl α, fun heq ↦ ?_⟩
  have hdet : IsUnit (kmfwPhi α τ I).det := by
    rw [kmfwPhi_det α τ (I_mem_kmfwContour_compl α), cpow_def_of_ne_zero I_ne_zero]
    exact (exp_ne_zero _).isUnit
  have h1 := congrArg (· * (kmfwPhi α τ I)⁻¹) heq
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] at h1
  have h01 := congrFun (congrFun h1 0) 1
  simp [kmfwUpperGauge] at h01

/-! ### Exact 3-parameter classification and strict uniqueness theorems -/

theorem kmfwFrameTrans_four_col1 (α : ℝ) :
    ∀ j : Fin 3, kmfwFrameTrans α 4 j 1 =
      -exp (-(I * π * ((α - 1 : ℝ) : ℂ))) *
        ![1 - exp (2 * π * I * (α : ℂ)), -1, exp (2 * π * I * (α : ℂ))] j := by
  have hKinv : (hpK 2)⁻¹ = !![1, -1, 0; 0, 1, 0; 0, 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hpK, Matrix.mul_apply, Fin.sum_univ_three]
  have he1 : exp (-(I * π * ((α - 1 : ℝ) : ℂ))) * exp (2 * π * I * (α : ℂ)) =
      exp (I * π * ((α - 1 : ℝ) : ℂ)) := by
    rw [← exp_add, show -(I * π * ((α - 1 : ℝ) : ℂ)) + 2 * π * I * (α : ℂ) =
        I * π * ((α - 1 : ℝ) : ℂ) + 2 * π * I by push_cast; ring,
      exp_add, exp_two_pi_mul_I, mul_one]
  intro j
  rw [kmfwFrameTrans, show kmfwExactHpIdx 4 = 2 by rfl, hKinv, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j
  · simp only [kmfwT, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.isValue,
      one_mul, neg_mul, mul_sub, mul_one, he1]
    ring
  · simp only [kmfwT, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.mk_one, Fin.isValue,
      zero_mul, zero_add, one_mul, mul_neg]
    ring
  · simp only [kmfwT, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue,
      zero_mul, zero_add, one_mul, neg_mul, he1]

theorem kmfwM_entry_isBigO_pow {α : ℝ} (hα : -1 < α) (τ : ℝ) (k : Fin 6) (i j : Fin 3) :
    (fun ζ ↦ kmfwM α τ ζ i j)
      =O[𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] 0]
        fun ζ ↦ ‖ζ‖ ^ (-((Nat.ceil |α| + 1) + Nat.ceil |α| : ℕ) : ℝ) := by
  set l := 𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] (0 : ℂ)
  have hl : l ≤ 𝓝[≠] 0 := nhdsWithin_sector_le _ _
  have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := hl self_mem_nhdsWithin
  have h1 : ∀ᶠ ζ in l, ‖ζ‖ ≤ 1 := eventually_norm_le_one hl
  set M := Nat.ceil |α| + 1
  have hW := kmfwOriginWeight_isBigO_pow α hl
  have hα_O : (fun ζ : ℂ ↦ ‖ζ‖ ^ α) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(Nat.ceil |α| : ℕ) : ℝ) := by
    refine .of_bound 1 ?_
    filter_upwards [h0, h1] with ζ hz hz1
    have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hz
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge hp hz1 (by linarith [neg_abs_le α, Nat.le_ceil |α|])
  have hprod_O : (fun ζ : ℂ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ) =O[l]
      fun ζ ↦ ‖ζ‖ ^ (-(M + Nat.ceil |α| : ℕ) : ℝ) := by
    refine (hα_O.mul hW).trans (.of_bound 1 ?_)
    filter_upwards [h0] with ζ hz
    have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hz
    rw [one_mul, ← Real.rpow_add hp]
    have heq : (-(Nat.ceil |α| : ℕ) : ℝ) + -(M : ℕ) = -((M + Nat.ceil |α| : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq]
  have hone_O : (fun _ : ℂ ↦ (1 : ℝ)) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(M + Nat.ceil |α| : ℕ) : ℝ) := by
    refine .of_bound 1 ?_
    filter_upwards [h0, h1] with ζ hz hz1
    have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hz
    rw [norm_one, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
      Real.rpow_neg hp.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp _)).2
      (Real.rpow_le_one hp.le hz1 (by positivity))
  have hb := kmfwFrame_origin_bounds hα τ hl i
  have hF : ∀ m : Fin 3, (fun ζ ↦ kmfwFrame α τ (log ζ) i m) =O[l]
      fun ζ ↦ ‖ζ‖ ^ (-(M + Nat.ceil |α| : ℕ) : ℝ) := fun m ↦ by
    fin_cases m
    · exact hb.1.trans hprod_O
    · exact hb.2.1.trans hone_O
    · exact hb.2.2.1.trans hone_O
  have hsum : (fun ζ ↦ kmfwConstScalar τ * ∑ m : Fin 3, kmfwFrameTrans α k m j *
      kmfwFrame α τ (log ζ) i m) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(M + Nat.ceil |α| : ℕ) : ℝ) :=
    (IsBigO.fun_sum fun m _ ↦ (hF m).const_mul_left _).const_mul_left _
  refine hsum.congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  rw [kmfwM_eq_frame α τ k hζ.1 hζ.2, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

theorem kmfwM_four_bounds {α : ℝ} (hα : -1 < α) (τ : ℝ) (j : Fin 3) :
    ((fun ζ ↦ kmfwM α τ ζ j 0) =O[𝓝[sector (sectorLo kmfwExactAngle 4) (kmfwExactAngle 4)] 0]
      fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ) ∧
    ((fun ζ ↦ kmfwM α τ ζ j 1) =O[𝓝[sector (sectorLo kmfwExactAngle 4) (kmfwExactAngle 4)] 0]
      fun ζ ↦ ‖ζ‖ ^ α) ∧
    ((fun ζ ↦ kmfwM α τ ζ j 2) =O[𝓝[sector (sectorLo kmfwExactAngle 4) (kmfwExactAngle 4)] 0]
      fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ) := by
  set l4 := 𝓝[sector (sectorLo kmfwExactAngle 4) (kmfwExactAngle 4)] (0 : ℂ)
  have hl4 : l4 ≤ 𝓝[≠] 0 := nhdsWithin_sector_le _ _
  have h0 : ∀ᶠ ζ in l4, ζ ≠ 0 := hl4 self_mem_nhdsWithin
  have h1 : ∀ᶠ ζ in l4, ‖ζ‖ ≤ 1 := eventually_norm_le_one hl4
  have hone_le : (fun _ : ℂ ↦ (1 : ℝ)) =O[l4] fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
    refine .of_bound 1 ?_
    filter_upwards [h0, h1] with ζ hz hz1
    rw [norm_one, one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (kmfwOriginWeight_nonneg α ζ)), rpow_mul_kmfwOriginWeight_eq hz]
    split_ifs with hgt heq
    · exact le_rfl
    · linarith [abs_nonneg (Real.log ‖ζ‖)]
    · have hlt : α < 0 := lt_of_le_of_ne (not_lt.1 hgt) heq
      rw [show α = -(-α) by ring, Real.rpow_neg (norm_nonneg _)]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _)).2
        (Real.rpow_le_one (norm_nonneg _) hz1 (by linarith))
  have hb := kmfwFrame_origin_bounds hα τ hl4 j
  have hF : ∀ m : Fin 3, (fun ζ ↦ kmfwFrame α τ (log ζ) j m) =O[l4]
      fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := fun m ↦ by
    fin_cases m
    · exact hb.1
    · exact hb.2.1.trans hone_le
    · exact hb.2.2.1.trans hone_le
  have hcol_gen : ∀ col : Fin 3, (fun ζ ↦ kmfwM α τ ζ j col) =O[l4]
      fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := fun col ↦ by
    have hsum : (fun ζ ↦ kmfwConstScalar τ * ∑ m : Fin 3, kmfwFrameTrans α 4 m col *
        kmfwFrame α τ (log ζ) j m) =O[l4] fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ :=
      (IsBigO.fun_sum fun m _ ↦ (hF m).const_mul_left _).const_mul_left _
    refine hsum.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [kmfwM_eq_frame α τ 4 hζ.1 hζ.2, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  refine ⟨hcol_gen 0, ?_, hcol_gen 2⟩
  have hcol1 : (fun ζ ↦ kmfwConstScalar τ * (-exp (-(I * π * ((α - 1 : ℝ) : ℂ)))) *
      ((1 - exp (2 * π * I * (α : ℂ))) * kmfwFrame α τ (log ζ) j 0 -
        kmfwFrame α τ (log ζ) j 1 +
        exp (2 * π * I * (α : ℂ)) * kmfwFrame α τ (log ζ) j 2)) =O[l4] fun ζ ↦ ‖ζ‖ ^ α :=
    hb.2.2.2.const_mul_left _
  refine hcol1.congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  rw [kmfwM_eq_frame α τ 4 hζ.1 hζ.2, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Fin.sum_univ_three, kmfwFrameTrans_four_col1 α 0, kmfwFrameTrans_four_col1 α 1,
    kmfwFrameTrans_four_col1 α 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- **Gluing theorem for the ratio `Φ * (kmfwPhi α τ)⁻¹`:** any matrix holomorphic off `Σ` with
jumps `kmfwDirectJump α` and origin behavior `kmfwLocalBehavior α` (`-1 < α`) has an **entire**
ratio `Φ * (kmfwPhi α τ)⁻¹`. -/
theorem kmfw_ratio_entire {α : ℝ} (hα : -1 < α) (τ : ℝ) {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hdiff : DifferentiableOn ℂ Φ (kmfwDirectJumpData α).contourᶜ)
    (hjump : (kmfwDirectJumpData α).HasJump Φ)
    (hloc : kmfwLocalBehavior α Φ) :
    ∃ F : ℂ → Matrix (Fin 3) (Fin 3) ℂ, Differentiable ℂ F ∧
      ∀ ζ ∈ (kmfwDirectJumpData α).contourᶜ, F ζ = Φ ζ * (kmfwPhi α τ ζ)⁻¹ := by
  have hPL := (kmfwDirectJumpData α).isPiecewiseLinear kmfwExactAngle_isSectorAngles.disjoint
  have hinv_eq : ∀ ζ ∈ (kmfwDirectJumpData α).contourᶜ, (kmfwPhi α τ ζ)⁻¹ = (kmfwM α τ ζ)ᵀ := by
    intro ζ hζ
    obtain ⟨hζ0, k, hk⟩ := kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hζ
    have hMdet : IsUnit (kmfwM α τ ζ).det := by
      rw [kmfwM_isSectorial α τ k ζ hζ0 hk, det_kmfwMPiece α τ k hζ0]
      exact (exp_ne_zero _).isUnit
    rw [kmfwPhi, Matrix.inv_eq_right_inv (by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hMdet, Matrix.transpose_one])]
  refine exists_entire_of_noJump hPL ?_ ?_ ?_
  · intro ζ hζ
    have hΦd := hdiff.differentiableAt (hPL.isClosed.isOpen_compl.mem_nhds hζ)
    have hP0d := (kmfwPhi_differentiableOn α τ).differentiableAt
      (hPL.isClosed.isOpen_compl.mem_nhds hζ)
    have hdet0 : (kmfwPhi α τ ζ).det ≠ 0 := by
      rw [kmfwPhi_det α τ hζ, cpow_def_of_ne_zero
        (kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hζ).1]
      exact exp_ne_zero _
    have hinv_d : DifferentiableAt ℂ (fun w ↦ (kmfwPhi α τ w)⁻¹) ζ := by
      have h1 : DifferentiableAt ℂ (fun w ↦ ((kmfwPhi α τ w).det)⁻¹ • (kmfwPhi α τ w).adjugate) ζ :=
        ((ModelRHP.differentiable_det.differentiableAt.comp ζ hP0d).inv hdet0).smul
          (ModelRHP.differentiable_adjugate.differentiableAt.comp ζ hP0d)
      exact h1.congr_of_eventuallyEq (.of_forall fun w ↦ by simp [Matrix.inv_def])
    exact (hΦd.mul hinv_d).differentiableWithinAt
  · intro z hz
    obtain ⟨k, hzk⟩ := (kmfwDirectJumpData α).exists_mem_carrier hz
    obtain ⟨A, hAR, hAL⟩ := hjump k z hzk hz.2
    have hzk' : z ∈ (Ray.ofAngle (kmfwExactAngle k)).carrier := hzk
    obtain ⟨hz0, harg⟩ := (Ray.mem_carrier_ofAngle (kmfwExactAngle_isSectorAngles.mem k)).1 hzk'
    let trMap : Matrix (Fin 3) (Fin 3) ℂ →L[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.transpose
          map_add' := Matrix.transpose_add
          map_smul' := fun c M ↦ by ext i j; rfl }
    have htr_cont : Continuous fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ Mᵀ := trMap.continuous
    have hinv_cont_r : HasBoundaryValue (fun w ↦ (kmfwPhi α τ w)⁻¹) (Ray.ofAngle (kmfwExactAngle k)).right z
        (kmfwMPiece α τ k z)ᵀ := by
      have hcont : ContinuousAt (fun w ↦ (kmfwMPiece α τ k w)ᵀ) z :=
        htr_cont.continuousAt.comp (differentiableAt_kmfwMPiece α τ k (differentiableAt_kmfwLog_of_arg k hz0
          ⟨(kmfwExactAngle_isSectorAngles.sectorLo_lt k).le.trans harg.ge, harg.le⟩)).continuousAt
      refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      have hsec : ∀ᶠ w in 𝓝[(Ray.ofAngle (kmfwExactAngle k)).right] z,
          w ∈ sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k) := by
        induction k using Fin.lastCases with
        | last =>
          have h1 := kmfwExactAngle_isSectorAngles.sectorLo_lt (Fin.last 5)
          rw [kmfwExactAngle_isSectorAngles.last] at h1 hzk' ⊢
          filter_upwards [Ray.eventually_right_pi (sub_pos.2 h1) hzk'] with w hw
          exact ⟨hw.1, by simpa using hw.2⟩
        | cast j =>
          have hθ : kmfwExactAngle j.castSucc ∈ Ioo (-π) π :=
            ⟨(kmfwExactAngle_isSectorAngles.mem _).1, kmfwExactAngle_isSectorAngles.lt_pi j⟩
          filter_upwards [Ray.eventually_right_ofAngle hθ
            (sub_pos.2 (kmfwExactAngle_isSectorAngles.sectorLo_lt j.castSucc)) hzk'] with w hw
          exact ⟨hw.1, by simpa using hw.2⟩
      filter_upwards [hsec] with w hw
      rw [hinv_eq w (sector_sub_kmfwContour_compl α k hw), kmfwM_isSectorial α τ k w hw.1 hw.2]
    refine ⟨A * (kmfwMPiece α τ k z)ᵀ,
      (kmfwDirectJumpData α).tendsto_of_left_right hzk (hAR.mul hinv_cont_r) ?_⟩
    induction k using Fin.lastCases with
    | last =>
      have hcont : ContinuousAt (fun w ↦ (kmfwMPiece α τ 0 w)ᵀ) z :=
        htr_cont.continuousAt.comp (differentiableAt_kmfwMPiece α τ 0 (differentiableAt_meijerLog_zero
          (by rw [harg]; change π ≠ 0; exact Real.pi_ne_zero))).continuousAt
      have hinv_l : HasBoundaryValue (fun w ↦ (kmfwPhi α τ w)⁻¹)
          (Ray.ofAngle (kmfwExactAngle (Fin.last 5))).left z (kmfwMPiece α τ 0 z)ᵀ := by
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        rw [kmfwExactAngle_isSectorAngles.last] at hzk' ⊢
        filter_upwards [Ray.eventually_left_pi
          (sub_pos.2 kmfwExactAngle_isSectorAngles.neg_pi_lt) hzk'] with w hw
        have hw' : w ∈ sector (sectorLo kmfwExactAngle 0) (kmfwExactAngle 0) :=
          ⟨hw.1, by simpa using hw.2⟩
        rw [hinv_eq w (sector_sub_kmfwContour_compl α 0 hw'), kmfwM_isSectorial α τ 0 w hw'.1 hw'.2]
      have hmul : HasBoundaryValue (fun ζ ↦ Φ ζ * (kmfwPhi α τ ζ)⁻¹)
          ((kmfwDirectJumpData α).ray (Fin.last 5)).left z
          (A * kmfwDirectJump α (Fin.last 5) * (kmfwMPiece α τ 0 z)ᵀ) := hAL.mul hinv_l
      have hcancel : A * kmfwDirectJump α (Fin.last 5) * (kmfwMPiece α τ 0 z)ᵀ =
          A * (kmfwMPiece α τ (Fin.last 5) z)ᵀ := by
        rw [kmfwMPiece_jump_last α τ z, Matrix.transpose_mul, Matrix.mul_assoc,
          show Fin.last 5 = (5 : Fin 6) from rfl,
          ← Matrix.mul_assoc (kmfwDirectJump α 5), kmfwDirectJump_eq_kmfwJumpOutward,
          show kmfwJumpOutward (α - 1) 5 * (kmfwAdjJump (α - 1) 5)ᵀ = 1 by
            have := congrArg Matrix.transpose (kmfwAdjJump_inv_transpose (α - 1) 5)
            simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using this,
          Matrix.one_mul]
      rwa [hcancel] at hmul
    | cast j =>
      have hcont : ContinuousAt (fun w ↦ (kmfwMPiece α τ j.succ w)ᵀ) z :=
        htr_cont.continuousAt.comp (differentiableAt_kmfwMPiece α τ j.succ
          (differentiableAt_kmfwLog_of_arg j.succ hz0
            ⟨harg.ge, harg.le.trans (kmfwExactAngle_isSectorAngles.strictMono j.castSucc_lt_succ).le⟩)).continuousAt
      have hinv_l : HasBoundaryValue (fun w ↦ (kmfwPhi α τ w)⁻¹)
          (Ray.ofAngle (kmfwExactAngle j.castSucc)).left z (kmfwMPiece α τ j.succ z)ᵀ := by
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        have hθ : kmfwExactAngle j.castSucc ∈ Ioo (-π) π :=
          ⟨(kmfwExactAngle_isSectorAngles.mem _).1, kmfwExactAngle_isSectorAngles.lt_pi j⟩
        filter_upwards [Ray.eventually_left_ofAngle hθ
          (sub_pos.2 (kmfwExactAngle_isSectorAngles.strictMono j.castSucc_lt_succ)) hzk'] with w hw
        have hw' : w ∈ sector (sectorLo kmfwExactAngle j.succ) (kmfwExactAngle j.succ) :=
          ⟨hw.1, by simpa using hw.2⟩
        rw [hinv_eq w (sector_sub_kmfwContour_compl α j.succ hw'),
          kmfwM_isSectorial α τ j.succ w hw'.1 hw'.2]
      have hmul : HasBoundaryValue (fun ζ ↦ Φ ζ * (kmfwPhi α τ ζ)⁻¹)
          ((kmfwDirectJumpData α).ray j.castSucc).left z
          (A * kmfwDirectJump α j.castSucc * (kmfwMPiece α τ j.succ z)ᵀ) := hAL.mul hinv_l
      have hcancel : A * kmfwDirectJump α j.castSucc * (kmfwMPiece α τ j.succ z)ᵀ =
          A * (kmfwMPiece α τ j.castSucc z)ᵀ := by
        rw [kmfwMPiece_jump_cast α τ j hz0 harg, Matrix.transpose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (kmfwDirectJump α j.castSucc), kmfwDirectJump_eq_kmfwJumpOutward,
          show kmfwJumpOutward (α - 1) j.castSucc * (kmfwAdjJump (α - 1) j.castSucc)ᵀ = 1 by
            have := congrArg Matrix.transpose (kmfwAdjJump_inv_transpose (α - 1) j.castSucc)
            simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using this,
          Matrix.one_mul]
      rwa [hcancel] at hmul
  · rw [kmfwDirectJumpData_basePoints]
    rintro _ rfl
    have hsec4_le : 𝓝[sector (sectorLo kmfwExactAngle 4) (kmfwExactAngle 4)] (0 : ℂ) ≤
        𝓝[(kmfwDirectJumpData α).contourᶜ] 0 :=
      nhdsWithin_mono 0 (sector_sub_kmfwContour_compl α 4)
    set M := Nat.ceil |α| + 1
    set N := 2 * M + Nat.ceil |α|
    refine ⟨N, ?_, 𝓝[sector (sectorLo kmfwExactAngle 4) (kmfwExactAngle 4)] 0,
      sector_four_neBot, hsec4_le, ?_⟩
    · refine kmfw_isBigO_of_sectors fun k ↦ ?_
      set l := 𝓝[sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k)] (0 : ℂ)
      have hl : l ≤ 𝓝[≠] 0 := nhdsWithin_sector_le _ _
      have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := hl self_mem_nhdsWithin
      have h1 : ∀ᶠ ζ in l, ‖ζ‖ ≤ 1 := eventually_norm_le_one hl
      have hW := kmfwOriginWeight_isBigO_pow α hl
      have hle1 : (fun _ : ℂ ↦ (1 : ℝ)) =O[l] kmfwOriginWeight α := by
        refine .of_bound 1 ?_
        filter_upwards [h0, h1] with ζ hz hz1
        rw [norm_one, one_mul, Real.norm_of_nonneg (kmfwOriginWeight_nonneg α ζ)]
        exact one_le_kmfwOriginWeight hz hz1
      have hΦ_entry : ∀ i m : Fin 3, (fun ζ ↦ Φ ζ i m) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(M : ℕ) : ℝ) := by
        intro i m
        have hcol := hloc k i m
        have hcolW : (fun ζ ↦ Φ ζ i m) =O[l] kmfwOriginWeight α := by
          fin_cases k <;> fin_cases m <;> first | exact hcol | exact hcol.trans hle1
        exact hcolW.trans hW
      have hprod_mat : (fun ζ ↦ Φ ζ * (kmfwM α τ ζ)ᵀ) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(N : ℕ) : ℝ) := by
        refine isBigO_matrix fun i j ↦ ?_
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine .fun_sum fun m _ ↦ ((hΦ_entry i m).mul (kmfwM_entry_isBigO_pow hα τ k j m)).trans
          (.of_bound 1 ?_)
        filter_upwards [h0] with ζ hz
        have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hz
        rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _)
          (Real.rpow_nonneg hp.le _)), Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
          ← Real.rpow_add hp]
        have heq : (-(M : ℕ) : ℝ) + -((M + Nat.ceil |α| : ℕ) : ℝ) = -(N : ℕ) := by
          simp only [N]; push_cast; ring
        rw [heq]
      have hprod : (fun ζ ↦ Φ ζ * (kmfwM α τ ζ)ᵀ) =O[l] fun ζ ↦ ((ζ - 0) ^ N)⁻¹ := by
        refine hprod_mat.trans (.of_bound 1 ?_)
        filter_upwards [h0] with ζ hz
        have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hz
        rw [sub_zero, norm_inv, norm_pow, ← Real.rpow_natCast, ← Real.rpow_neg hp.le,
          one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
      refine hprod.congr' ?_ .rfl
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      rw [hinv_eq ζ (sector_sub_kmfwContour_compl α k hζ)]
    · set l4 := 𝓝[sector (sectorLo kmfwExactAngle 4) (kmfwExactAngle 4)] (0 : ℂ)
      have hl4 : l4 ≤ 𝓝[≠] 0 := nhdsWithin_sector_le _ _
      have hprod4 : (fun ζ ↦ Φ ζ * (kmfwM α τ ζ)ᵀ) =O[l4]
          fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
        refine isBigO_matrix fun i j ↦ ?_
        obtain ⟨hM0, hM1, hM2⟩ := kmfwM_four_bounds hα τ j
        have hΦ0 : (fun ζ ↦ Φ ζ i 0) =O[l4] fun _ ↦ (1 : ℝ) := hloc 4 i 0
        have hΦ1 : (fun ζ ↦ Φ ζ i 1) =O[l4] kmfwOriginWeight α := hloc 4 i 1
        have hΦ2 : (fun ζ ↦ Φ ζ i 2) =O[l4] fun _ ↦ (1 : ℝ) := hloc 4 i 2
        have ht0 : (fun ζ ↦ Φ ζ i 0 * kmfwM α τ ζ j 0) =O[l4]
            fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
          simpa only [one_mul] using hΦ0.mul hM0
        have ht1 : (fun ζ ↦ Φ ζ i 1 * kmfwM α τ ζ j 1) =O[l4]
            fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
          simpa only [mul_comm (kmfwOriginWeight α _)] using hΦ1.mul hM1
        have ht2 : (fun ζ ↦ Φ ζ i 2 * kmfwM α τ ζ j 2) =O[l4]
            fun ζ ↦ ‖ζ‖ ^ α * kmfwOriginWeight α ζ := by
          simpa only [one_mul] using hΦ2.mul hM2
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
        exact (ht0.add ht1).add ht2
      have hlo4 : (fun ζ ↦ Φ ζ * (kmfwPhi α τ ζ)⁻¹) =o[l4] fun ζ ↦ (ζ - 0)⁻¹ := by
        have h1 := hprod4.trans_isLittleO (rpow_mul_kmfwOriginWeight_isLittleO_inv hα hl4)
        refine h1.congr' ?_ (.of_forall fun _ ↦ by dsimp only; rw [sub_zero])
        filter_upwards [self_mem_nhdsWithin] with ζ hζ
        rw [hinv_eq ζ (sector_sub_kmfwContour_compl α 4 hζ)]
      exact hlo4

/-- Liouville helper: an entire function `f : ℂ → ℂ` with `f =O[cobounded ℂ ⊓ 𝓟 Γᶜ] fun z ↦ ‖z‖ ^ r`
for some `r < 1` is constant; and if `r < 0`, it is identically zero. -/
theorem entire_eq_const_of_isBigO_rpow {α : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : r < 1)
    (hO : f =O[cobounded ℂ ⊓ 𝓟 (kmfwDirectJumpData α).contourᶜ] fun z ↦ ‖z‖ ^ r) :
    (∀ z : ℂ, f z = f 0) ∧ (r < 0 → ∀ z : ℂ, f z = 0) := by
  have hdense := ((kmfwDirectJumpData α).isPiecewiseLinear
    kmfwExactAngle_isSectorAngles.disjoint).dense_compl
  obtain ⟨C, hC⟩ := hO.bound
  rw [eventually_inf_principal, (hasBasis_cobounded_norm).eventually_iff] at hC
  obtain ⟨R, -, hR⟩ := hC
  set R0 := max R 1
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hbound : ∀ z : ℂ, R0 < ‖z‖ → ‖f z‖ ≤ max C 0 * ‖z‖ ^ r := by
    intro z hz
    have hz_pos : 0 < ‖z‖ := by linarith [le_max_right R (1 : ℝ)]
    have hcont1 : ContinuousAt (fun w ↦ ‖f w‖) z := hf.continuous.norm.continuousAt
    have hcont2 : ContinuousAt (fun w : ℂ ↦ max C 0 * ‖w‖ ^ r) z := by
      have : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ r) z :=
        (Real.continuousAt_rpow_const ‖z‖ r (Or.inl hz_pos.ne')).comp continuous_norm.continuousAt
      exact continuousAt_const.mul this
    have : (𝓝[(kmfwDirectJumpData α).contourᶜ] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hdense z)
    refine le_of_tendsto_of_tendsto
      (hcont1.tendsto.mono_left (nhdsWithin_le_nhds (s := (kmfwDirectJumpData α).contourᶜ)))
      (hcont2.tendsto.mono_left (nhdsWithin_le_nhds (s := (kmfwDirectJumpData α).contourᶜ))) ?_
    have hopen : ∀ᶠ w in 𝓝 z, R0 < ‖w‖ :=
      continuous_norm.continuousAt.tendsto.eventually (Ioi_mem_nhds hz)
    filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with w hw hwc
    have hwR : R < ‖w‖ := lt_of_le_of_lt (le_max_left R 1) hw
    have h2 := hR (le_of_lt hwR) hwc
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hconst : ∀ z : ℂ, f z = f 0 := by
    set g : ℂ → ℂ := dslope f 0
    have hg_diff : Differentiable ℂ g :=
      differentiableOn_univ.1 ((Complex.differentiableOn_dslope Filter.univ_mem).2 hf.differentiableOn)
    have hg_t0 : Tendsto g (cobounded ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      set r' := max r 0
      have hr' : r' < 1 := max_lt hr one_pos
      have hpow : Tendsto (fun z : ℂ ↦ (max C 0 + ‖f 0‖) * ‖z‖ ^ (r' - 1)) (cobounded ℂ) (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ x ^ (r' - 1)) atTop (𝓝 0) := by
          simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.2 hr')
        simpa using tendsto_const_nhds.mul (h1.comp tendsto_norm_cobounded_atTop)
      refine squeeze_zero_norm' ?_ hpow
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R0] with z hz
      have hz1 : 1 ≤ ‖z‖ := by linarith [le_max_right R (1 : ℝ)]
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have hp : 0 < ‖z‖ := norm_pos_iff.2 hz0
      rw [norm_norm]
      dsimp only [g]
      rw [dslope_of_ne f hz0, slope_def_field, sub_zero, norm_div]
      calc ‖f z - f 0‖ / ‖z‖ ≤ (‖f z‖ + ‖f 0‖) / ‖z‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ (max C 0 * ‖z‖ ^ r' + ‖f 0‖ * ‖z‖ ^ r') / ‖z‖ := by
            gcongr
            · exact (hbound z hz).trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hz1 (le_max_left r 0)) hC0)
            · exact le_mul_of_one_le_right (norm_nonneg _)
                (Real.one_le_rpow hz1 (le_max_right r 0))
        _ = (max C 0 + ‖f 0‖) * ‖z‖ ^ (r' - 1) := by
            rw [← add_mul, mul_div_assoc, ← Real.rpow_sub_one hp.ne']
    have hg0 : ∀ z : ℂ, g z = 0 := fun z ↦ by
      have hb : IsBounded (range g) := by
        have hfar := (tendsto_zero_iff_norm_tendsto_zero.1 hg_t0).eventually (Iio_mem_nhds one_pos)
        rw [(hasBasis_cobounded_norm).eventually_iff] at hfar
        obtain ⟨R', -, hR'⟩ := hfar
        obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
          hg_diff.continuous.continuousOn
        rw [isBounded_iff_forall_norm_le]
        refine ⟨max M' 1, ?_⟩
        rintro _ ⟨w, rfl⟩
        by_cases hw : ‖w‖ ≤ R'
        · exact (hM' w (by simpa using hw)).trans (le_max_left _ _)
        · exact (le_of_lt (hR' (le_of_lt (not_le.1 hw)))).trans (le_max_right _ _)
      have hconst_g := hg_diff.apply_eq_apply_of_bounded hb
      have hlim : Tendsto (fun _ : ℂ ↦ g z) (cobounded ℂ) (𝓝 0) :=
        hg_t0.congr fun w ↦ hconst_g w z
      exact tendsto_nhds_unique tendsto_const_nhds hlim
    intro z
    by_cases hz : z = 0
    · rw [hz]
    · have h1 := hg0 z
      dsimp only [g] at h1
      rw [dslope_of_ne f hz, slope_def_field, sub_zero, div_eq_zero_iff] at h1
      exact sub_eq_zero.1 (h1.resolve_right hz)
  refine ⟨hconst, fun hr0 z ↦ ?_⟩
  rw [hconst z]
  have ht0 : Tendsto (fun w : ℂ ↦ max C 0 * ‖w‖ ^ r) (cobounded ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ r) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (neg_pos.2 hr0)
    simpa using tendsto_const_nhds.mul (h1.comp tendsto_norm_cobounded_atTop)
  have ht_f : Tendsto (fun _ : ℂ ↦ ‖f 0‖) (cobounded ℂ) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ ht0
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R0] with w hw
    simpa only [hconst w] using hbound w hw
  exact norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds ht_f)

/-- **Exact 3-parameter classification of all solutions of `kmfwRHP α τ` (`α > -1`, `τ ∈ ℝ`):**
every solution has the form `Φ(ζ) = kmfwUpperGauge a b c * kmfwPhi α τ ζ` for some `a, b, c : ℂ`. -/
theorem kmfwRHP_classification {α : ℝ} (hα : -1 < α) {τ : ℝ} {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (kmfwRHP α τ).IsSolution Φ) :
    ∃ a b c : ℂ, ∀ ζ ∈ (kmfwRHP α τ).contourᶜ, Φ ζ = kmfwUpperGauge a b c * kmfwPhi α τ ζ := by
  obtain ⟨F, hF_diff, hF_eq⟩ := kmfw_ratio_entire hα τ h.differentiableOn h.hasJump h.localBehavior
  have hPhi0 := kmfwPhi_isSolution hα τ
  -- Show `(hpD ζ)⁻¹ * (F ζ - 1) * hpD ζ = O(‖ζ‖^(-1/3))` at infinity off contour
  have hL_conj : (fun ζ ↦ ((I / √3) • kmfwL α ζ)⁻¹ * F ζ * ((I / √3) • kmfwL α ζ) - 1)
      =O[(kmfwRHP α τ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := by
    set X : ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
      fun ζ ↦ ((I / √3) • kmfwL α ζ)⁻¹ * Φ ζ * (kmfwE τ ζ)⁻¹
    set Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
      fun ζ ↦ ((I / √3) • kmfwL α ζ)⁻¹ * kmfwPhi α τ ζ * (kmfwE τ ζ)⁻¹
    have hX_O : (fun ζ ↦ X ζ - 1) =O[(kmfwRHP α τ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) :=
      h.isBigO
    have hY_O : (fun ζ ↦ Y ζ - 1) =O[(kmfwRHP α τ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) :=
      hPhi0.isBigO
    have hY_t1 : Tendsto Y (kmfwRHP α τ).atInfinity (𝓝 1) :=
      hPhi0.tendsto_one_of_decay (by change (0 : ℝ) < 1 / 3; norm_num) tendsto_const_nhds
    have hYdet_ne : ∀ᶠ ζ in (kmfwRHP α τ).atInfinity, (Y ζ).det ≠ 0 :=
      (ModelRHP.differentiable_det.continuous.tendsto 1 |>.comp hY_t1).eventually_ne
        (by rw [Matrix.det_one]; exact one_ne_zero)
    have hYinv_bd : (fun ζ ↦ (Y ζ)⁻¹) =O[(kmfwRHP α τ).atInfinity] fun _ ↦ (1 : ℝ) := by
      have hinv_cont : ContinuousAt (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M⁻¹) 1 := by
        have h1 : ContinuousAt (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M.det)⁻¹ • M.adjugate) 1 :=
          ((ModelRHP.differentiable_det.continuous.continuousAt).inv₀
            (by rw [Matrix.det_one]; exact one_ne_zero)).smul
            (ModelRHP.differentiable_adjugate.continuous.continuousAt)
        exact h1.congr (.of_forall fun M ↦ by simp [Matrix.inv_def])
      exact (hinv_cont.tendsto.comp hY_t1).isBigO_one ℝ
    have hdiff_O : (fun ζ ↦ (X ζ - Y ζ) * (Y ζ)⁻¹) =O[(kmfwRHP α τ).atInfinity]
        fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := by
      have hXY : (fun ζ ↦ X ζ - Y ζ) =O[(kmfwRHP α τ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := by
        simpa only [sub_sub_sub_cancel_right] using hX_O.sub hY_O
      simpa only [mul_one] using hXY.mul hYinv_bd
    refine hdiff_O.congr' ?_ .rfl
    filter_upwards [hYdet_ne, (eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left,
      eventually_inf_principal.2 (.of_forall fun _ h ↦ h)] with ζ hYdet hζ0 hζc
    have hLdet : IsUnit ((I / √3) • kmfwL α ζ).det := by
      rw [det_kmfwL α hζ0, cpow_def_of_ne_zero hζ0]; exact (exp_ne_zero _).isUnit
    have hEdet : IsUnit (kmfwE τ ζ).det := by rw [det_kmfwE]; exact isUnit_one
    have hPdet : IsUnit (kmfwPhi α τ ζ).det := by
      rw [kmfwPhi_det α τ hζc, cpow_def_of_ne_zero hζ0]; exact (exp_ne_zero _).isUnit
    have hYinv : (Y ζ)⁻¹ = kmfwE τ ζ * (kmfwPhi α τ ζ)⁻¹ * ((I / √3) • kmfwL α ζ) := by
      refine Matrix.inv_eq_right_inv ?_
      simp only [Y, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (kmfwE τ ζ)⁻¹, Matrix.nonsing_inv_mul _ hEdet, Matrix.one_mul,
        ← Matrix.mul_assoc (kmfwPhi α τ ζ), Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mul,
        Matrix.nonsing_inv_mul _ hLdet]
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hYdet.isUnit, hYinv, hF_eq ζ hζc]
    simp only [X, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kmfwE τ ζ)⁻¹, Matrix.nonsing_inv_mul _ hEdet, Matrix.one_mul]
  have hD_conj : (fun ζ ↦ (hpD ζ)⁻¹ * (F ζ - 1) * hpD ζ)
      =O[(kmfwRHP α τ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) := by
    suffices hsec : ∀ k : Fin 6, (fun ζ ↦ (hpD ζ)⁻¹ * (F ζ - 1) * hpD ζ)
        =O[cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))]
          fun ζ ↦ ‖ζ‖ ^ (-(1 / 3 : ℝ)) by
      choose c hc using fun k ↦ (hsec k).bound
      refine .of_bound (∑ k, |c k|) ?_
      have h2 := eventually_all.2 fun k ↦ eventually_inf_principal.1 (hc k)
      refine eventually_inf_principal.2 ?_
      filter_upwards [h2] with z hz hzc
      obtain ⟨h3, k, h4⟩ := kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hzc
      refine (hz k ⟨h3, h4⟩).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |c k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
    intro k
    set l := cobounded ℂ ⊓ 𝓟 (sector (sectorLo kmfwExactAngle k) (kmfwExactAngle k))
    set C := (I / √3) • if (k : ℕ) < 3 then kmfwLConstNeg α else kmfwLConstPos α
    have hCdet : IsUnit C.det := by
      simp only [C]; split_ifs
      · rw [det_kmfwLConstNeg]; exact isUnit_one
      · rw [det_kmfwLConstPos]; exact isUnit_one
    have hl_le : l ≤ (kmfwRHP α τ).atInfinity :=
      inf_le_inf_left _ (principal_mono.2 (sector_sub_kmfwContour_compl α k))
    have h1 := isBigO_const_mul_right (L := C) (R := C⁻¹) (hL_conj.mono hl_le)
    refine h1.congr' ?_ .rfl
    filter_upwards [eventually_inf_principal.2 (.of_forall fun _ h ↦ h)] with ζ hζ
    have hsc0 : ζ ^ (-(α : ℂ) / 3) ≠ 0 := by rw [cpow_def_of_ne_zero hζ.1]; exact exp_ne_zero _
    have hDdet : IsUnit (hpD ζ).det := by rw [det_hpD hζ.1]; exact isUnit_one
    have hDCdet : IsUnit (hpD ζ * C).det := by rw [Matrix.det_mul]; exact hDdet.mul hCdet
    have hL_eq : (I / √3) • kmfwL α ζ = ζ ^ (-(α : ℂ) / 3) • (hpD ζ * C) :=
      kmfwL_eq_sector α k hζ.1 hζ.2
    rw [hL_eq, matrix_inv_smul_of_isUnit hsc0 hDCdet, Matrix.mul_inv_rev]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hsc0, one_smul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hCdet, Matrix.mul_one, Matrix.nonsing_inv_mul _ hDdet,
      ← Matrix.mul_assoc C C⁻¹, Matrix.mul_nonsing_inv _ hCdet, Matrix.one_mul]
  -- Extract entrywise growth bounds for `F - 1`
  have hentry_O : ∀ i j : Fin 3, (fun ζ ↦ (F ζ - 1) i j)
      =O[cobounded ℂ ⊓ 𝓟 (kmfwDirectJumpData α).contourᶜ]
        fun ζ ↦ ‖ζ‖ ^ (((j : ℕ) - (i : ℕ) - 1 : ℝ) / 3) := by
    intro i j
    have hD_ij := isBigO_entry hD_conj i j
    have hDinv : ∀ ζ : ℂ, ζ ≠ 0 → (hpD ζ)⁻¹ = Matrix.diagonal ![ζ ^ (-1 / 3 : ℂ), 1, ζ ^ (1 / 3 : ℂ)] := by
      intro ζ hζ
      rw [hpD_mul_inv hζ]; congr 1; funext m
      fin_cases m
      · change exp _ = ζ ^ (-1 / 3 : ℂ); rw [cpow_def_of_ne_zero hζ]; congr 1; push_cast; ring
      · simp
      · change exp _ = ζ ^ (1 / 3 : ℂ); rw [cpow_def_of_ne_zero hζ]; congr 1; push_cast; ring
    have hscale : (fun ζ : ℂ ↦ ζ ^ (((j : ℕ) - (i : ℕ) : ℝ) / 3 : ℂ))
        =O[cobounded ℂ ⊓ 𝓟 (kmfwDirectJumpData α).contourᶜ]
          fun ζ ↦ ‖ζ‖ ^ (((j : ℕ) - (i : ℕ) : ℝ) / 3) := by
      refine .of_bound 1 ?_
      filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with ζ hζ
      rw [show (((j : ℕ) - (i : ℕ) : ℝ) / 3 : ℂ) = ((((j : ℕ) - (i : ℕ) : ℝ) / 3 : ℝ) : ℂ) by
          push_cast; ring,
        norm_cpow_real, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hprod : (fun ζ ↦ ζ ^ (((j : ℕ) - (i : ℕ) : ℝ) / 3 : ℂ) * ((hpD ζ)⁻¹ * (F ζ - 1) * hpD ζ) i j)
        =O[cobounded ℂ ⊓ 𝓟 (kmfwDirectJumpData α).contourᶜ]
          fun ζ ↦ ‖ζ‖ ^ (((j : ℕ) - (i : ℕ) - 1 : ℝ) / 3) := by
      refine (hscale.mul hD_ij).trans (.of_bound 1 ?_)
      filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with ζ hζ
      have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
      rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _)
        (Real.rpow_nonneg hp.le _)), Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
        ← Real.rpow_add hp]
      have heq : (((j : ℕ) - (i : ℕ) : ℝ) / 3) + -(1 / 3 : ℝ) =
          (((j : ℕ) - (i : ℕ) - 1 : ℝ) / 3) := by ring
      rw [heq]
    refine hprod.congr' ?_ .rfl
    filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with ζ hζ
    rw [hDinv ζ hζ, hpD, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hmul_cpow : ∀ a b : ℂ, ζ ^ a * ζ ^ b = ζ ^ (a + b) := fun a b ↦ by
      rw [cpow_def_of_ne_zero hζ, cpow_def_of_ne_zero hζ, cpow_def_of_ne_zero hζ, ← exp_add]
      congr 1; ring
    have h13 : ζ ^ (-1 / 3 : ℂ) * ζ ^ (1 / 3 : ℂ) = 1 := by
      rw [hmul_cpow, show (-1 / 3 : ℂ) + 1 / 3 = 0 by ring, cpow_zero]
    have h23 : ζ ^ (-1 / 3 : ℂ) * ζ ^ (-1 / 3 : ℂ) * ζ ^ (2 / 3 : ℂ) = 1 := by
      rw [hmul_cpow, hmul_cpow, show (-1 / 3 : ℂ) + -1 / 3 + 2 / 3 = 0 by ring, cpow_zero]
    have h23' : ζ ^ (1 / 3 : ℂ) * ζ ^ (1 / 3 : ℂ) * ζ ^ (-2 / 3 : ℂ) = 1 := by
      rw [hmul_cpow, hmul_cpow, show (1 / 3 : ℂ) + 1 / 3 + -2 / 3 = 0 by ring, cpow_zero]
    match i, j with
    | 0, 0 =>
      simp only [Fin.val_zero, Nat.cast_zero, sub_self, zero_div, ofReal_zero, cpow_zero,
        Matrix.cons_val_zero]
      linear_combination (F ζ - 1) 0 0 * h13
    | 0, 1 =>
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_div, ofReal_one, ofReal_ofNat]
      linear_combination (F ζ - 1) 0 1 * h13
    | 0, 2 =>
      simp only [Fin.val_zero, Fin.val_two, Nat.cast_zero, Nat.cast_ofNat, sub_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
        Matrix.tail_cons, ofReal_div, ofReal_ofNat]
      linear_combination (F ζ - 1) 0 2 * h23
    | 1, 0 =>
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_sub,
        Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_div, ofReal_neg, ofReal_one,
        ofReal_ofNat]
      linear_combination (F ζ - 1) 1 0 * h13
    | 1, 1 =>
      simp only [Fin.val_one, Nat.cast_one, sub_self, zero_div, ofReal_zero, cpow_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul]
    | 1, 2 =>
      simp only [Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat,
        show (2 : ℝ) - 1 = 1 by norm_num, ofReal_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (F ζ - 1) 1 2 * h13
    | 2, 0 =>
      simp only [Fin.val_zero, Fin.val_two, Nat.cast_zero, Nat.cast_ofNat, zero_sub,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ofReal_div, ofReal_neg,
        ofReal_ofNat]
      linear_combination (F ζ - 1) 2 0 * h23'
    | 2, 1 =>
      simp only [Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat,
        show (1 : ℝ) - 2 = -1 by norm_num, ofReal_neg, ofReal_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (F ζ - 1) 2 1 * h13
    | 2, 2 =>
      simp only [Fin.val_two, Nat.cast_ofNat, sub_self, zero_div, ofReal_zero, cpow_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (F ζ - 1) 2 2 * h13
  have hF_ij_diff : ∀ i j : Fin 3, Differentiable ℂ fun ζ ↦ (F ζ - 1) i j := fun i j ↦
    ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiable.comp hF_diff).sub
      (differentiable_const _)
  have hentry_const : ∀ i j : Fin 3, ∀ ζ : ℂ, (F ζ - 1) i j = (F 0 - 1) i j := fun i j ↦
    (entire_eq_const_of_isBigO_rpow (hF_ij_diff i j)
      (by
        have hi : ((i : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
        have hj : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
        linarith)
      (hentry_O i j)).1
  have hentry_zero : ∀ i j : Fin 3, j ≤ i → ∀ ζ : ℂ, (F ζ - 1) i j = 0 := fun i j hji ↦
    (entire_eq_const_of_isBigO_rpow (hF_ij_diff i j)
      (by
        have : ((j : ℕ) : ℝ) ≤ (i : ℕ) := by exact_mod_cast hji
        linarith)
      (hentry_O i j)).2
      (by
        have : ((j : ℕ) : ℝ) ≤ (i : ℕ) := by exact_mod_cast hji
        linarith)
  refine ⟨F 0 0 1, F 0 0 2, F 0 1 2, fun ζ hζ ↦ ?_⟩
  have hF_gauge : F ζ = kmfwUpperGauge (F 0 0 1) (F 0 0 2) (F 0 1 2) := by
    ext i j
    fin_cases i <;> fin_cases j
    · have := hentry_zero 0 0 le_rfl ζ; simpa [kmfwUpperGauge] using sub_eq_zero.1 this
    · have := hentry_const 0 1 ζ; simpa [kmfwUpperGauge] using this
    · have := hentry_const 0 2 ζ; simpa [kmfwUpperGauge] using this
    · have := hentry_zero 1 0 (by decide) ζ; simpa [kmfwUpperGauge] using this
    · have := hentry_zero 1 1 le_rfl ζ; simpa [kmfwUpperGauge] using sub_eq_zero.1 this
    · have := hentry_const 1 2 ζ; simpa [kmfwUpperGauge] using this
    · have := hentry_zero 2 0 (by decide) ζ; simpa [kmfwUpperGauge] using this
    · have := hentry_zero 2 1 (by decide) ζ; simpa [kmfwUpperGauge] using this
    · have := hentry_zero 2 2 le_rfl ζ; simpa [kmfwUpperGauge] using sub_eq_zero.1 this
  have hdet0 : IsUnit (kmfwPhi α τ ζ).det := by
    rw [kmfwPhi_det α τ hζ, cpow_def_of_ne_zero
      (kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hζ).1]
    exact (exp_ne_zero _).isUnit
  calc Φ ζ = Φ ζ * (kmfwPhi α τ ζ)⁻¹ * kmfwPhi α τ ζ := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet0, Matrix.mul_one]
    _ = F ζ * kmfwPhi α τ ζ := by rw [← hF_eq ζ hζ]
    _ = kmfwUpperGauge (F 0 0 1) (F 0 0 2) (F 0 1 2) * kmfwPhi α τ ζ := by rw [hF_gauge]

/-- **Exact 3-parameter classification of all solutions of verbatim Model RHP 8.1
(`kmfwRHPPos α τ`, `α > 0`, `τ ∈ ℝ`).** -/
theorem kmfwRHPPos_classification {α : ℝ} (hα : 0 < α) {τ : ℝ} {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (kmfwRHPPos α τ).IsSolution Φ) :
    ∃ a b c : ℂ, ∀ ζ ∈ (kmfwRHPPos α τ).contourᶜ, Φ ζ = kmfwUpperGauge a b c * kmfwPhi α τ ζ :=
  kmfwRHP_classification (by linarith) ((kmfwRHPPos_isSolution_iff hα τ Φ).1 h)

/-- **Strict uniqueness for `kmfwStrongRHP α τ` (`α > -1`, `τ ∈ ℝ`):**
the left-normalized asymptotics `Φ ((i/√3) L_α E_±)⁻¹ = kmfwC0 α τ + O(ζ⁻¹)` pin down
`kmfwPhi α τ` uniquely. -/
theorem kmfwStrongRHP_unique {α : ℝ} (hα : -1 < α) {τ : ℝ} {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (kmfwStrongRHP α τ).IsSolution Φ) :
    ∀ ζ ∈ (kmfwStrongRHP α τ).contourᶜ, Φ ζ = kmfwPhi α τ ζ := by
  obtain ⟨F, hF_diff, hF_eq⟩ := kmfw_ratio_entire hα τ h.differentiableOn h.hasJump h.localBehavior
  set R : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun ζ ↦ (I / √3) • kmfwL α ζ * kmfwE τ ζ
  have hX_O : (fun ζ ↦ Φ ζ * (R ζ)⁻¹ - kmfwC0 α τ) =O[(kmfwStrongRHP α τ).atInfinity]
      fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
    simpa only [kmfwStrongRHP, inv_one, Matrix.one_mul] using h.isBigO
  have hY_O : (fun ζ ↦ kmfwPhi α τ ζ * (R ζ)⁻¹ - kmfwC0 α τ) =O[(kmfwStrongRHP α τ).atInfinity]
      fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := kmfwPhi_isBigO_left α τ
  have hC0_det : (kmfwC0 α τ).det ≠ 0 := by rw [det_kmfwC0]; exact one_ne_zero
  have hYinv_O : (fun ζ ↦ (kmfwPhi α τ ζ * (R ζ)⁻¹)⁻¹ - (kmfwC0 α τ)⁻¹)
      =O[(kmfwStrongRHP α τ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) :=
    isBigO_inv_of_sub hC0_det hY_O inf_le_left
  have hYinv_bd : (fun ζ ↦ (kmfwPhi α τ ζ * (R ζ)⁻¹)⁻¹)
      =O[(kmfwStrongRHP α τ).atInfinity] fun _ ↦ (1 : ℝ) := by
    have ht0 : Tendsto (fun ζ : ℂ ↦ ‖ζ‖ ^ (-1 : ℝ)) (kmfwStrongRHP α τ).atInfinity (𝓝 0) :=
      ((tendsto_rpow_neg_atTop one_pos).comp tendsto_norm_cobounded_atTop).mono_left inf_le_left
    have h1 := (hYinv_O.trans_tendsto ht0).add_const (kmfwC0 α τ)⁻¹
    simpa using h1.isBigO_one ℝ
  have hF_O : (fun ζ ↦ F ζ - 1) =O[cobounded ℂ ⊓ 𝓟 (kmfwDirectJumpData α).contourᶜ]
      fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
    have hXY : (fun ζ ↦ Φ ζ * (R ζ)⁻¹ - kmfwPhi α τ ζ * (R ζ)⁻¹)
        =O[(kmfwStrongRHP α τ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
      simpa only [sub_sub_sub_cancel_right] using hX_O.sub hY_O
    have hprod : (fun ζ ↦ (Φ ζ * (R ζ)⁻¹ - kmfwPhi α τ ζ * (R ζ)⁻¹) *
        (kmfwPhi α τ ζ * (R ζ)⁻¹)⁻¹) =O[(kmfwStrongRHP α τ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
      simpa only [mul_one] using hXY.mul hYinv_bd
    refine hprod.congr' ?_ .rfl
    filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left,
      eventually_inf_principal.2 (.of_forall fun _ h ↦ h)] with ζ hζ0 hζc
    have hRdet : IsUnit (R ζ).det := by
      rw [Matrix.det_mul, det_kmfwL α hζ0, det_kmfwE, mul_one, cpow_def_of_ne_zero hζ0]
      exact (exp_ne_zero _).isUnit
    have hPdet : IsUnit (kmfwPhi α τ ζ).det := by
      rw [kmfwPhi_det α τ hζc, cpow_def_of_ne_zero hζ0]; exact (exp_ne_zero _).isUnit
    have hYdet : IsUnit (kmfwPhi α τ ζ * (R ζ)⁻¹).det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv]
      exact hPdet.mul (by rw [Ring.inverse_eq_inv']; exact hRdet.inv)
    have hYinv : (kmfwPhi α τ ζ * (R ζ)⁻¹)⁻¹ = R ζ * (kmfwPhi α τ ζ)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R ζ)⁻¹, Matrix.nonsing_inv_mul _ hRdet,
        Matrix.one_mul, Matrix.mul_nonsing_inv _ hPdet]
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hYdet, hYinv, Matrix.mul_assoc,
      ← Matrix.mul_assoc (R ζ)⁻¹, Matrix.nonsing_inv_mul _ hRdet, Matrix.one_mul, ← hF_eq ζ hζc]
  have hF_eq1 : ∀ ζ : ℂ, F ζ = 1 := fun ζ ↦ by
    ext i j
    have hdiff_ij : Differentiable ℂ fun w ↦ (F w - 1) i j :=
      ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiable.comp
        hF_diff).sub (differentiable_const _)
    have h0 := (entire_eq_const_of_isBigO_rpow hdiff_ij (by norm_num : (-1 : ℝ) < 1)
      (isBigO_entry hF_O i j)).2 (by norm_num) ζ
    exact sub_eq_zero.1 h0
  intro ζ hζ
  have hdet0 : IsUnit (kmfwPhi α τ ζ).det := by
    rw [kmfwPhi_det α τ hζ, cpow_def_of_ne_zero
      (kmfwExactAngle_isSectorAngles.exists_sector (fun _ ↦ rfl) hζ).1]
    exact (exp_ne_zero _).isUnit
  calc Φ ζ = Φ ζ * (kmfwPhi α τ ζ)⁻¹ * kmfwPhi α τ ζ := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet0, Matrix.mul_one]
    _ = F ζ * kmfwPhi α τ ζ := by rw [← hF_eq ζ hζ]
    _ = kmfwPhi α τ ζ := by rw [hF_eq1 ζ, Matrix.one_mul]

/-- **Strict uniqueness for Model RHP 8.1 (`kmfwRHP α τ`) combined with the ODE `(8.3.3)`:**
if `Φ` solves `kmfwRHP α τ` (`α > -1`, `τ ∈ ℝ`) and satisfies `ζ Φ'(ζ) = kmfwODE α τ ζ * Φ(ζ)`
off `Σ`, then `Φ = kmfwPhi α τ`. -/
theorem kmfwRHP_unique_of_ode {α : ℝ} (hα : -1 < α) {τ : ℝ} {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (kmfwRHP α τ).IsSolution Φ)
    (hode : ∀ ζ ∈ (kmfwRHP α τ).contourᶜ,
      HasDerivAt Φ (ζ⁻¹ • (kmfwODE α τ ζ * Φ ζ)) ζ) :
    ∀ ζ ∈ (kmfwRHP α τ).contourᶜ, Φ ζ = kmfwPhi α τ ζ := by
  obtain ⟨a, b, c, hG⟩ := kmfwRHP_classification hα h
  have hI : (I : ℂ) ∈ (kmfwRHP α τ).contourᶜ := I_mem_kmfwContour_compl α
  have hPL := (kmfwDirectJumpData α).isPiecewiseLinear kmfwExactAngle_isSectorAngles.disjoint
  have hopen : IsOpen (kmfwRHP α τ).contourᶜ := hPL.isClosed.isOpen_compl
  have hd1 := hode I hI
  have hd2 : HasDerivAt Φ (I⁻¹ • (kmfwUpperGauge a b c * (kmfwODE α τ I * kmfwPhi α τ I))) I := by
    have h1 := ((hasDerivAt_const I (kmfwUpperGauge a b c)).mul (kmfwPhi_hasDerivAt α τ hI)).congr_deriv
      (by rw [Matrix.zero_mul, zero_add, Matrix.mul_smul])
    exact h1.congr_of_eventuallyEq (by filter_upwards [hopen.mem_nhds hI] with w hw using hG w hw)
  have heq := hd1.unique hd2
  rw [hG I hI] at heq
  have hcomm : kmfwODE α τ I * kmfwUpperGauge a b c = kmfwUpperGauge a b c * kmfwODE α τ I := by
    have hdet0 : IsUnit (kmfwPhi α τ I).det := by
      rw [kmfwPhi_det α τ hI, cpow_def_of_ne_zero I_ne_zero]; exact (exp_ne_zero _).isUnit
    have h1 := congrArg (fun M ↦ (I • M) * (kmfwPhi α τ I)⁻¹) heq
    simp only [smul_smul, mul_inv_cancel₀ I_ne_zero, one_smul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet0, Matrix.mul_one] at h1
    exact h1
  have hc : c = 0 := by
    have := congrFun (congrFun hcomm 1) 0
    simp [kmfwODE, kmfwUpperGauge, Matrix.mul_apply, Fin.sum_univ_three] at this
    exact this.symm
  have hb : b = 0 := by
    have := congrFun (congrFun hcomm 0) 0
    simp [kmfwODE, kmfwUpperGauge, Matrix.mul_apply, Fin.sum_univ_three] at this
    exact this.symm
  have ha : a = 0 := by
    have := congrFun (congrFun hcomm 2) 1
    simp [kmfwODE, kmfwUpperGauge, Matrix.mul_apply, Fin.sum_univ_three] at this
    exact this
  have hG1 : kmfwUpperGauge a b c = 1 := by
    rw [ha, hb, hc]
    ext i j; fin_cases i <;> fin_cases j <;> simp [kmfwUpperGauge]
  intro ζ hζ
  rw [hG ζ hζ, hG1, Matrix.one_mul]

/-- **Strict uniqueness for verbatim Model RHP 8.1 (`kmfwRHPPos α τ`, `α > 0`, `τ ∈ ℝ`)
combined with the ODE `(8.3.3)`.** -/
theorem kmfwRHPPos_unique_of_ode {α : ℝ} (hα : 0 < α) {τ : ℝ} {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (kmfwRHPPos α τ).IsSolution Φ)
    (hode : ∀ ζ ∈ (kmfwRHPPos α τ).contourᶜ,
      HasDerivAt Φ (ζ⁻¹ • (kmfwODE α τ ζ * Φ ζ)) ζ) :
    ∀ ζ ∈ (kmfwRHPPos α τ).contourᶜ, Φ ζ = kmfwPhi α τ ζ :=
  kmfwRHP_unique_of_ode (by linarith) ((kmfwRHPPos_isSolution_iff hα τ Φ).1 h) hode

end RiemannHilbert
