module

public import LocalParametrices.Model.TacnodeEquation
public import LocalParametrices.Model.TacnodeSymmetry
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The tacnode problem and the Painlevé II equation

We write the coefficient `Ψ₁` of the tacnode problem with a function `q` of
`σ = K⁻¹ (2 (s₁ / r₁ + s₂ / r₂) - (r₁² + r₂²) τ²)`, `K = (r₁⁻² + r₂⁻²)^(1/3)`. With
`D = √(r₁ / r₂) exp ((r₁⁴ - r₂⁴) / 3 τ³ + 2 (r₂ s₂ - r₁ s₁) τ)` put

`q = r₂ K D d`, `q' = r₁ K D⁻¹ d'`, `p = r₁ r₂ K² D X`, `p' = r₁ r₂ K² D⁻¹ Y`.

* `IsTacFamily.hasDerivAt_tacq`, `hasDerivAt_tacp`: along any curve of parameters
  `q̇ = σ̇ p`, `ṗ = σ̇ (σ q + 2 q² q')`, and the same with the primes exchanged.
* `IsTacFamily.tacq_eq`: `q = q'` and `p = p'` as soon as the curve meets `τ = 0`. There the
  symplectic symmetry gives it, and the linear system for `(q - q', p - p')` carries it along.
* `IsTacFamily.painleveII`: `q̈ = σ q + 2 q³` when `σ` is the coordinate on the curve.
* `IsTacFamily.entries`, `IsTacFamily.entries_off`: the entries of `Ψ₁` in terms of `q` and `p`.

Which solution of Painlevé II this is (the Hastings-McLeod solution) is not proved here.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### A linear system with a zero -/

section Linear

variable {u v a b : ℂ → ℂ} {U : Set ℂ}

/-- A solution of `u' = a v`, `v' = b u` which vanishes at a point vanishes on a disk. -/
theorem eq_zero_of_linear_ball {x : ℂ} {r : ℝ} (hr : 0 < r) (hU : closedBall x r ⊆ U)
    (ha : ContinuousOn a U) (hb : ContinuousOn b U) (hu : ∀ t ∈ U, HasDerivAt u (a t * v t) t)
    (hv : ∀ t ∈ U, HasDerivAt v (b t * u t) t) (h0 : u x = 0 ∧ v x = 0) :
    ∀ t ∈ closedBall x r, u t = 0 ∧ v t = 0 := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (ha.mono hU)
  obtain ⟨B, hB⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hb.mono hU)
  intro t ht
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, x + s * (t - x) ∈ closedBall x r := fun s hs ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    rw [mem_closedBall, dist_eq_norm] at ht
    nlinarith [hs.2, norm_nonneg (t - x)]
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ x + s * (t - x)) (t - x) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const (t - x)).const_add x
  set f : ℝ → ℂ × ℂ := fun s ↦ (u (x + s * (t - x)), v (x + s * (t - x))) with hf
  set f' : ℝ → ℂ × ℂ := fun s ↦ ((t - x) * (a (x + s * (t - x)) * v (x + s * (t - x))),
    (t - x) * (b (x + s * (t - x)) * u (x + s * (t - x)))) with hf'
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s := fun s hs ↦ by
    have h2 := (hu _ (hU (hm s hs))).scomp s (hd s)
    have h3 := (hv _ (hU (hm s hs))).scomp s (hd s)
    exact h2.prodMk h3
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖f' s‖ ≤ ‖t - x‖ * max A B * ‖f s‖ := fun s hs ↦ by
    have hs' := hm s (Ico_subset_Icc_self hs)
    have hM : 0 ≤ max A B := (norm_nonneg _).trans ((hA _ hs').trans (le_max_left _ _))
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · rw [hf', norm_mul, norm_mul, mul_assoc]
      gcongr
      exacts [(hA _ hs').trans (le_max_left _ _), norm_snd_le (f s)]
    · rw [hf', norm_mul, norm_mul, mul_assoc]
      gcongr
      exacts [(hB _ hs').trans (le_max_right _ _), norm_fst_le (f s)]
  have h4 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun s hs ↦ (h1 s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (h1 s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [hf, h0]) hbound 1
    (right_mem_Icc.2 zero_le_one)
  simpa [hf] using h4

/-- A solution of `u' = a v`, `v' = b u` on a connected open set which vanishes at a point is
zero. -/
theorem eq_zero_of_linear (hU : IsOpen U) (hU' : IsPreconnected U) (ha : ContinuousOn a U)
    (hb : ContinuousOn b U) (hu : ∀ t ∈ U, HasDerivAt u (a t * v t) t)
    (hv : ∀ t ∈ U, HasDerivAt v (b t * u t) t) {x : ℂ} (hx : x ∈ U) (h0 : u x = 0 ∧ v x = 0) :
    ∀ t ∈ U, u t = 0 ∧ v t = 0 := by
  set S : Set ℂ := {t | t ∈ U ∧ u t = 0 ∧ v t = 0} with hS
  have hopen : IsOpen S := by
    refine Metric.isOpen_iff.2 fun t ht ↦ ?_
    obtain ⟨r, hr, h1⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ht.1)
    exact ⟨r, hr, fun s hs ↦ ⟨h1 (ball_subset_closedBall hs),
      eq_zero_of_linear_ball hr h1 ha hb hu hv ht.2 s (ball_subset_closedBall hs)⟩⟩
  have hsub : U ⊆ S := by
    refine hU'.subset_of_closure_inter_subset hopen ⟨x, hx, hx, h0⟩ ?_
    rintro t ⟨h1, h2⟩
    have := mem_closure_iff_nhdsWithin_neBot.1 h1
    have h3 : ∀ w : ℂ → ℂ, ContinuousAt w t → (∀ s ∈ S, w s = 0) → w t = 0 := fun w hw h4 ↦
      tendsto_nhds_unique (hw.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ (h4 s hs).symm))
    exact ⟨h2, h3 u (hu t h2).continuousAt fun s hs ↦ hs.2.1,
      h3 v (hv t h2).continuousAt fun s hs ↦ hs.2.2⟩
  exact fun t ht ↦ (hsub ht).2

end Linear

/-! ### The variables -/

/-- `K = (r₁⁻² + r₂⁻²)^(1/3)`. -/
noncomputable def tacScale (r₁ r₂ : ℝ) : ℝ := ((r₁ ^ 2)⁻¹ + (r₂ ^ 2)⁻¹) ^ (1 / 3 : ℝ)

/-- `D = √(r₁ / r₂) exp ((r₁⁴ - r₂⁴) / 3 τ³ + 2 (r₂ s₂ - r₁ s₁) τ)`. -/
noncomputable def tacD (r₁ r₂ : ℝ) (s₁ s₂ τ : ℂ) : ℂ :=
  (√(r₁ / r₂) : ℝ) * exp ((r₁ ^ 4 - r₂ ^ 4) / 3 * τ ^ 3 + 2 * (r₂ * s₂ - r₁ * s₁) * τ)

/-- `σ = K⁻¹ (2 (s₁ / r₁ + s₂ / r₂) - (r₁² + r₂²) τ²)`. -/
noncomputable def tacσ (r₁ r₂ : ℝ) (s₁ s₂ τ : ℂ → ℂ) (t : ℂ) : ℂ :=
  tacS r₁ r₂ (s₁ t) (s₂ t) (τ t) / tacScale r₁ r₂

/-- The derivative of `σ` along the curve. -/
noncomputable def tacσ' (r₁ r₂ : ℝ) (τ g₁ g₂ g₃ : ℂ → ℂ) (t : ℂ) : ℂ :=
  tacS' r₁ r₂ (τ t) (g₁ t) (g₂ t) (g₃ t) / tacScale r₁ r₂

section Functions

variable (r₁ r₂ : ℝ) (s₁ s₂ τ : ℂ → ℂ) (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ)

/-- `q = r₂ K D d`. -/
noncomputable def tacq : ℂ :=
  r₂ * tacScale r₁ r₂ * tacD r₁ r₂ (s₁ t) (s₂ t) (τ t) * tacd C t

/-- `q' = r₁ K D⁻¹ d'`. -/
noncomputable def tacq' : ℂ :=
  r₁ * tacScale r₁ r₂ * (tacD r₁ r₂ (s₁ t) (s₂ t) (τ t))⁻¹ * tacd' C t

/-- `p = r₁ r₂ K² D X`. -/
noncomputable def tacp : ℂ :=
  r₁ * r₂ * tacScale r₁ r₂ ^ 2 * tacD r₁ r₂ (s₁ t) (s₂ t) (τ t) * tacX r₁ τ C t

/-- `p' = r₁ r₂ K² D⁻¹ Y`. -/
noncomputable def tacp' : ℂ :=
  r₁ * r₂ * tacScale r₁ r₂ ^ 2 * (tacD r₁ r₂ (s₁ t) (s₂ t) (τ t))⁻¹ * tacY r₂ τ C t

end Functions

variable {φ₁ φ₂ r₁ r₂ : ℝ} {s₁ s₂ τ g₁ g₂ g₃ : ℂ → ℂ} {t : ℂ} {U : Set ℂ} {N : ℕ}
  {Ψ : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ} {C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ}

theorem tacScale_pos (h₁ : 0 < r₁) : 0 < tacScale r₁ r₂ :=
  Real.rpow_pos_of_pos (by positivity) _

theorem tacScale_pow (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    (r₁ : ℂ) ^ 2 * r₂ ^ 2 * (tacScale r₁ r₂ : ℂ) ^ 3 = r₁ ^ 2 + r₂ ^ 2 := by
  have h : r₁ ^ 2 * r₂ ^ 2 * tacScale r₁ r₂ ^ 3 = r₁ ^ 2 + r₂ ^ 2 := by
    have h0 : tacScale r₁ r₂ ^ 3 = (r₁ ^ 2)⁻¹ + (r₂ ^ 2)⁻¹ := by
      rw [tacScale, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
        show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
    rw [h0]
    field_simp
    ring
  exact_mod_cast h

theorem tacD_ne_zero (h₁ : 0 < r₁) (h₂ : 0 < r₂) (a b c : ℂ) : tacD r₁ r₂ a b c ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (div_pos h₁ h₂)).ne') (exp_ne_zero _)

theorem tacD_zero_sq (h₁ : 0 < r₁) (h₂ : 0 < r₂) (a b : ℂ) : r₂ * tacD r₁ r₂ a b 0 ^ 2 = r₁ := by
  have h : r₂ * √(r₁ / r₂) ^ 2 = r₁ := by
    rw [Real.sq_sqrt (div_pos h₁ h₂).le]; field_simp
  simp only [tacD, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    exp_zero, mul_one]
  exact_mod_cast h

namespace IsTacCurve

/-- `D' = δ D`. -/
theorem hasDerivAt_tacD (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (t : ℂ) :
    HasDerivAt (fun t ↦ tacD r₁ r₂ (s₁ t) (s₂ t) (τ t))
      (tacδ r₁ r₂ (s₁ t) (s₂ t) (τ t) (g₁ t) (g₂ t) (g₃ t) *
        tacD r₁ r₂ (s₁ t) (s₂ t) (τ t)) t := by
  have h1 := (((hD.hasDerivAt₃ t).pow 3).const_mul (((r₁ : ℂ) ^ 4 - r₂ ^ 4) / 3)).add
    (((((hD.hasDerivAt₂ t).const_mul (r₂ : ℂ)).sub
      ((hD.hasDerivAt₁ t).const_mul (r₁ : ℂ))).const_mul 2).mul (hD.hasDerivAt₃ t))
  refine (h1.cexp.const_mul ((√(r₁ / r₂) : ℝ) : ℂ)).congr_deriv ?_
  simp only [tacD, tacδ, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  push_cast
  ring

theorem hasDerivAt_tacσ (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (t : ℂ) :
    HasDerivAt (tacσ r₁ r₂ s₁ s₂ τ) (tacσ' r₁ r₂ τ g₁ g₂ g₃ t) t := by
  have h1 := ((((hD.hasDerivAt₁ t).div_const (r₁ : ℂ)).add
    ((hD.hasDerivAt₂ t).div_const (r₂ : ℂ))).const_mul 2).sub
      (((hD.hasDerivAt₃ t).pow 2).const_mul ((r₁ : ℂ) ^ 2 + r₂ ^ 2))
  refine (h1.div_const (tacScale r₁ r₂ : ℂ)).congr_deriv ?_
  simp only [tacσ', tacS']
  push_cast
  ring

end IsTacCurve

namespace IsTacFamily

/-! ### The equations -/

/-- **`q̇ = σ̇ p`**, and the same for `q'` and `p'`. -/
theorem hasDerivAt_tacq (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    HasDerivAt (tacq r₁ r₂ s₁ s₂ τ C)
      (tacσ' r₁ r₂ τ g₁ g₂ g₃ t * tacp r₁ r₂ s₁ s₂ τ C t) t ∧
    HasDerivAt (tacq' r₁ r₂ s₁ s₂ τ C)
      (tacσ' r₁ r₂ τ g₁ g₂ g₃ t * tacp' r₁ r₂ s₁ s₂ τ C t) t := by
  have hK : (tacScale r₁ r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 (tacScale_pos hD.pos₁).ne'
  have hD0 := tacD_ne_zero hD.pos₁ hD.pos₂ (s₁ t) (s₂ t) (τ t)
  have h1 := hD.hasDerivAt_tacD t
  obtain ⟨h2, h3⟩ := h.hasDerivAt_d hD ht
  constructor
  · refine ((h1.const_mul (r₂ * tacScale r₁ r₂ : ℂ)).mul h2).congr_deriv ?_
    simp only [tacσ', tacp]
    field_simp
    ring
  · refine (((h1.inv hD0).const_mul (r₁ * tacScale r₁ r₂ : ℂ)).mul h3).congr_deriv ?_
    simp only [tacσ', tacp', Pi.inv_apply]
    field_simp
    ring

/-- **`ṗ = σ̇ (σ q + 2 q² q')`**, and the same with the primes exchanged. -/
theorem hasDerivAt_tacp (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    HasDerivAt (tacp r₁ r₂ s₁ s₂ τ C) (tacσ' r₁ r₂ τ g₁ g₂ g₃ t *
      (tacσ r₁ r₂ s₁ s₂ τ t * tacq r₁ r₂ s₁ s₂ τ C t +
        2 * tacq r₁ r₂ s₁ s₂ τ C t ^ 2 * tacq' r₁ r₂ s₁ s₂ τ C t)) t ∧
    HasDerivAt (tacp' r₁ r₂ s₁ s₂ τ C) (tacσ' r₁ r₂ τ g₁ g₂ g₃ t *
      (tacσ r₁ r₂ s₁ s₂ τ t * tacq' r₁ r₂ s₁ s₂ τ C t +
        2 * tacq r₁ r₂ s₁ s₂ τ C t * tacq' r₁ r₂ s₁ s₂ τ C t ^ 2)) t := by
  have hK : (tacScale r₁ r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 (tacScale_pos hD.pos₁).ne'
  have hK3 := tacScale_pow hD.pos₁ hD.pos₂
  have hr1 : (r₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.pos₁.ne'
  have hr2 : (r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.pos₂.ne'
  have hD0 := tacD_ne_zero hD.pos₁ hD.pos₂ (s₁ t) (s₂ t) (τ t)
  have h1 := hD.hasDerivAt_tacD t
  obtain ⟨h2, h3⟩ := h.hasDerivAt_X hD ht
  rw [← hK3] at h2 h3
  constructor
  · refine ((h1.const_mul (r₁ * r₂ * tacScale r₁ r₂ ^ 2 : ℂ)).mul h2).congr_deriv ?_
    simp only [tacσ', tacσ, tacq, tacq']
    field_simp
    ring
  · refine (((h1.inv hD0).const_mul (r₁ * r₂ * tacScale r₁ r₂ ^ 2 : ℂ)).mul h3).congr_deriv ?_
    simp only [tacσ', tacσ, tacq, tacq', Pi.inv_apply]
    field_simp
    ring

/-- At `τ = 0` the matrix `Ψ₁` is symmetric: `d = d'` and `r₁ X = r₂ Y`. -/
theorem symm_zero (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) (h0 : τ t = 0) :
    tacd C t = tacd' C t ∧ r₁ * tacX r₁ τ C t = r₂ * tacY r₂ τ C t := by
  have hr1 : (r₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.pos₁.ne'
  have h1 := h.isSolution t ht
  have h2 := ((h.expansion t ht).hasExpansion.mono (show 2 ≤ N + 3 by omega) inf_le_left)
  have h3 : C 0 t = 1 := h.coeff_zero (N := N + 2) hD.isLaxProblem ht
  simp only [h0, mul_zero] at h1 h2
  have h4 := tac_coeff_symm hD.angles (c := fun k ↦ C k t) (c' := fun k ↦ C k t) h1
    (by rw [neg_zero]; exact h1) h2 (by rw [neg_zero]; exact h2) h3 h3
  have e1 : C 1 t 0 3 = C 1 t 1 2 := by
    have := congr_fun (congr_fun h4 0) 1
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply] at this
    simpa [tacK] using this
  have e2 : C 1 t 2 3 = -C 1 t 1 0 := by
    have := congr_fun (congr_fun h4 2) 1
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply] at this
    simpa [tacK, neg_eq_iff_eq_neg] using this
  have e3 : tacd C t = tacd' C t := by rw [tacd, tacd', e1]
  have e4 : C 1 t 1 0 = -((tacc C t + r₁ * τ t) * tacd' C t - r₂ / r₁ * tacY r₂ τ C t) :=
    congr_fun (congr_fun (h.coeff_one_eq hD ht).1 1) 0
  rw [h0, mul_zero, add_zero] at e4
  refine ⟨e3, ?_⟩
  have e5 : tacX r₁ τ C t = tacc C t * tacd C t - C 1 t 2 3 := by rw [tacX, h0]; ring
  rw [e2, e4, e3] at e5
  rw [e5]
  field_simp
  ring

/-- **`q = q'` and `p = p'`** on a connected set of parameters which meets `τ = 0`. -/
theorem tacq_eq (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (hU : IsPreconnected U)
    (hg : ContinuousOn (tacσ' r₁ r₂ τ g₁ g₂ g₃) U) {t₀ : ℂ} (ht₀ : t₀ ∈ U) (h0 : τ t₀ = 0)
    (ht : t ∈ U) : tacq' r₁ r₂ s₁ s₂ τ C t = tacq r₁ r₂ s₁ s₂ τ C t ∧
      tacp' r₁ r₂ s₁ s₂ τ C t = tacp r₁ r₂ s₁ s₂ τ C t := by
  have hq : ContinuousOn (tacq r₁ r₂ s₁ s₂ τ C) U := fun t ht ↦
    (h.hasDerivAt_tacq hD ht).1.continuousAt.continuousWithinAt
  have hq' : ContinuousOn (tacq' r₁ r₂ s₁ s₂ τ C) U := fun t ht ↦
    (h.hasDerivAt_tacq hD ht).2.continuousAt.continuousWithinAt
  have hσ : ContinuousOn (tacσ r₁ r₂ s₁ s₂ τ) U := fun t _ ↦
    (hD.hasDerivAt_tacσ t).continuousAt.continuousWithinAt
  have key := eq_zero_of_linear (u := fun t ↦ tacq' r₁ r₂ s₁ s₂ τ C t - tacq r₁ r₂ s₁ s₂ τ C t)
    (v := fun t ↦ tacp' r₁ r₂ s₁ s₂ τ C t - tacp r₁ r₂ s₁ s₂ τ C t)
    (a := tacσ' r₁ r₂ τ g₁ g₂ g₃) (b := fun t ↦ tacσ' r₁ r₂ τ g₁ g₂ g₃ t *
      (tacσ r₁ r₂ s₁ s₂ τ t + 2 * tacq r₁ r₂ s₁ s₂ τ C t * tacq' r₁ r₂ s₁ s₂ τ C t))
    hD.isOpen hU hg (hg.mul (hσ.add ((hq.const_mul 2).mul hq')))
    (fun t ht ↦ (((h.hasDerivAt_tacq hD ht).2.sub (h.hasDerivAt_tacq hD ht).1)).congr_deriv
      (by ring))
    (fun t ht ↦ (((h.hasDerivAt_tacp hD ht).2.sub (h.hasDerivAt_tacp hD ht).1)).congr_deriv
      (by ring)) ht₀ ?_ t ht
  · exact ⟨sub_eq_zero.1 key.1, sub_eq_zero.1 key.2⟩
  · obtain ⟨h1, h2⟩ := h.symm_zero hD ht₀ h0
    have h3 := tacD_zero_sq hD.pos₁ hD.pos₂ (s₁ t₀) (s₂ t₀)
    have hD0 := tacD_ne_zero hD.pos₁ hD.pos₂ (s₁ t₀) (s₂ t₀) 0
    simp only [tacq, tacq', tacp, tacp', h0, h1]
    set D := tacD r₁ r₂ (s₁ t₀) (s₂ t₀) 0
    constructor
    · field_simp
      linear_combination (-(tacScale r₁ r₂ : ℂ) * tacd' C t₀) * h3
    · field_simp
      linear_combination (-(r₁ : ℂ) * tacScale r₁ r₂ ^ 2 * tacX r₁ τ C t₀) * h3 -
        r₁ * tacScale r₁ r₂ ^ 2 * h2

/-- **The Painlevé II equation** `q̈ = σ q + 2 q³`, when `σ` is the coordinate on the curve. -/
theorem painleveII (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (hU : IsPreconnected U)
    (hσ : ∀ t ∈ U, tacσ' r₁ r₂ τ g₁ g₂ g₃ t = 1) {t₀ : ℂ} (ht₀ : t₀ ∈ U) (h0 : τ t₀ = 0)
    (ht : t ∈ U) :
    HasDerivAt (tacq r₁ r₂ s₁ s₂ τ C) (tacp r₁ r₂ s₁ s₂ τ C t) t ∧
    HasDerivAt (tacp r₁ r₂ s₁ s₂ τ C) (tacσ r₁ r₂ s₁ s₂ τ t * tacq r₁ r₂ s₁ s₂ τ C t +
      2 * tacq r₁ r₂ s₁ s₂ τ C t ^ 3) t := by
  have h1 := (h.hasDerivAt_tacq hD ht).1
  have h2 := (h.hasDerivAt_tacp hD ht).1
  rw [(h.tacq_eq hD hU (continuousOn_const.congr hσ) ht₀ h0 ht).1] at h2
  rw [hσ t ht, one_mul] at h1 h2
  exact ⟨h1, h2.congr_deriv (by ring)⟩

/-! ### The entries of `Ψ₁` -/

/-- **The entries `c, c', d, d'`**: `d = (r₂ K D)⁻¹ q`, `d' = (r₁ K)⁻¹ D q`,
`c = r₁⁻¹ (s₁² - K⁻¹ u)` and `c' = r₂⁻¹ (s₂² - K⁻¹ u)` with `u = p² - σ q² - q⁴`. -/
theorem entries (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (hU : IsPreconnected U)
    (hg : ContinuousOn (tacσ' r₁ r₂ τ g₁ g₂ g₃) U) {t₀ : ℂ} (ht₀ : t₀ ∈ U) (h0 : τ t₀ = 0)
    (ht : t ∈ U) {K D σ q p : ℂ} (hK : K = tacScale r₁ r₂)
    (hDt : D = tacD r₁ r₂ (s₁ t) (s₂ t) (τ t)) (hσ : σ = tacσ r₁ r₂ s₁ s₂ τ t)
    (hq : q = tacq r₁ r₂ s₁ s₂ τ C t) (hp : p = tacp r₁ r₂ s₁ s₂ τ C t) :
    tacd C t = (r₂ * K * D)⁻¹ * q ∧ tacd' C t = (r₁ * K)⁻¹ * D * q ∧
    tacc C t = (r₁ : ℂ)⁻¹ * (s₁ t ^ 2 - K⁻¹ * (p ^ 2 - σ * q ^ 2 - q ^ 4)) ∧
    tacc' C t = (r₂ : ℂ)⁻¹ * (s₂ t ^ 2 - K⁻¹ * (p ^ 2 - σ * q ^ 2 - q ^ 4)) := by
  have hK0 : K ≠ 0 := hK ▸ ofReal_ne_zero.2 (tacScale_pos hD.pos₁).ne'
  have hr1 : (r₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.pos₁.ne'
  have hr2 : (r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.pos₂.ne'
  have hK3 := tacScale_pow hD.pos₁ hD.pos₂
  have hD0 : D ≠ 0 := hDt ▸ tacD_ne_zero hD.pos₁ hD.pos₂ _ _ _
  obtain ⟨h1, h2⟩ := h.tacq_eq hD hU hg ht₀ h0 ht
  obtain ⟨h3, h4⟩ := h.mul_c hD ht
  rw [← hq] at h1
  rw [← hp] at h2
  simp only [tacq, tacq', tacp, tacp', tacσ, ← hK, ← hDt] at h1 h2 hq hp hσ hK3
  have e1 : tacd C t = (r₂ * K * D)⁻¹ * q := by rw [hq]; field_simp
  have e2 : tacd' C t = (r₁ * K)⁻¹ * D * q := by rw [← h1]; field_simp
  have e3 : tacX r₁ τ C t = (r₁ * r₂ * K ^ 2 * D)⁻¹ * p := by rw [hp]; field_simp
  have e4 : tacY r₂ τ C t = (r₁ * r₂ * K ^ 2)⁻¹ * D * p := by rw [← h2]; field_simp
  have e5 : tacS r₁ r₂ (s₁ t) (s₂ t) (τ t) = K * σ := by rw [hσ]; field_simp
  rw [← hK3, e1, e2, e3, e4, e5] at h4
  have e6 : r₁ * tacc C t = s₁ t ^ 2 - K⁻¹ * (p ^ 2 - σ * q ^ 2 - q ^ 4) := by
    rw [h4]; field_simp
  refine ⟨e1, e2, ?_, ?_⟩
  · rw [← e6]; field_simp
  · have e7 : r₂ * tacc' C t = s₂ t ^ 2 - K⁻¹ * (p ^ 2 - σ * q ^ 2 - q ^ 4) := by
      linear_combination e6 - h3
    rw [← e7]; field_simp

/-- **The entries `b, b'` and `β, β'`**, that is `(Ψ₁)₁₂ = b`, `(Ψ₁)₂₁ = -b'`, `(Ψ₁)₄₃ = -β` and
`(Ψ₁)₃₄ = β'`. -/
theorem entries_off (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (hU : IsPreconnected U)
    (hg : ContinuousOn (tacσ' r₁ r₂ τ g₁ g₂ g₃) U) {t₀ : ℂ} (ht₀ : t₀ ∈ U) (h0 : τ t₀ = 0)
    (ht : t ∈ U) {K D p : ℂ} (hK : K = tacScale r₁ r₂)
    (hDt : D = tacD r₁ r₂ (s₁ t) (s₂ t) (τ t)) (hp : p = tacp r₁ r₂ s₁ s₂ τ C t) :
    C 1 t 0 1 = (tacc' C t + r₂ * τ t) * tacd C t - (r₂ ^ 2 * K ^ 2 * D)⁻¹ * p ∧
    C 1 t 1 0 = -((tacc C t + r₁ * τ t) * tacd' C t - (r₁ ^ 2 * K ^ 2)⁻¹ * D * p) ∧
    C 1 t 3 2 = -((tacc' C t - r₂ * τ t) * tacd' C t - (r₁ * r₂ * K ^ 2)⁻¹ * D * p) ∧
    C 1 t 2 3 = (tacc C t - r₁ * τ t) * tacd C t - (r₁ * r₂ * K ^ 2 * D)⁻¹ * p := by
  have hK0 : K ≠ 0 := hK ▸ ofReal_ne_zero.2 (tacScale_pos hD.pos₁).ne'
  have hr1 : (r₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.pos₁.ne'
  have hr2 : (r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.pos₂.ne'
  have hD0 : D ≠ 0 := hDt ▸ tacD_ne_zero hD.pos₁ hD.pos₂ _ _ _
  obtain ⟨-, h2⟩ := h.tacq_eq hD hU hg ht₀ h0 ht
  rw [← hp] at h2
  simp only [tacp, tacp', ← hK, ← hDt] at h2 hp
  have e3 : tacX r₁ τ C t = (r₁ * r₂ * K ^ 2 * D)⁻¹ * p := by rw [hp]; field_simp
  have e4 : tacY r₂ τ C t = (r₁ * r₂ * K ^ 2)⁻¹ * D * p := by rw [← h2]; field_simp
  have h5 := (h.coeff_one_eq hD ht).1
  have e5 : C 1 t 0 1 = (tacc' C t + r₂ * τ t) * tacd C t - r₁ / r₂ * tacX r₁ τ C t :=
    congr_fun (congr_fun h5 0) 1
  have e6 : C 1 t 1 0 = -((tacc C t + r₁ * τ t) * tacd' C t - r₂ / r₁ * tacY r₂ τ C t) :=
    congr_fun (congr_fun h5 1) 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e5, e3]; field_simp
  · rw [e6, e4]; field_simp
  · rw [← e4, tacY]; ring
  · rw [← e3, tacX]; ring

end IsTacFamily

end RiemannHilbert
