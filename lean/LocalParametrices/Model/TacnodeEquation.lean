module

public import LocalParametrices.Model.TacnodeAlgebra
public import LocalParametrices.Model.TacnodeTrace

/-!
# The tacnode problem and Painlevé II

Let `Ψ₁` be the first coefficient of the solution at infinity, and let `c, c', d, d'` be `-i` times
its entries `(1, 3)`, `(2, 4)`, `(1, 4)`, `(2, 3)`. The parameters move along a curve
`t ↦ (s₁, s₂, τ)`.

* `IsTacFamily.coeff_one_eq`: `Ψ₁` in terms of `c, c', d, d'` and two more functions `X`, `Y`.
* `IsTacFamily.U_eq`: the matrix of the equation in `ζ` is the one of the literature.
* `IsTacFamily.hasDerivAt_d`, `IsTacFamily.hasDerivAt_X`: a closed system for `d, d', X, Y`.
* `IsTacFamily.mul_c`: `r₁ c = s₁² - H` and `r₂ c' = s₂² - H`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The functions in the first coefficient -/

/-- `c = -i (Ψ₁)₁₃`. -/
noncomputable def tacc (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ) : ℂ := -I * C 1 t 0 2

/-- `c' = -i (Ψ₁)₂₄`. -/
noncomputable def tacc' (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ) : ℂ := -I * C 1 t 1 3

/-- `d = -i (Ψ₁)₁₄`. -/
noncomputable def tacd (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ) : ℂ := -I * C 1 t 0 3

/-- `d' = -i (Ψ₁)₂₃`. -/
noncomputable def tacd' (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ) : ℂ := -I * C 1 t 1 2

/-- `X = (c - r₁ τ) d - (Ψ₁)₃₄`. -/
noncomputable def tacX (r₁ : ℝ) (τ : ℂ → ℂ) (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ) : ℂ :=
  (tacc C t - r₁ * τ t) * tacd C t - C 1 t 2 3

/-- `Y = (c' - r₂ τ) d' + (Ψ₁)₄₃`. -/
noncomputable def tacY (r₂ : ℝ) (τ : ℂ → ℂ) (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ) : ℂ :=
  (tacc' C t - r₂ * τ t) * tacd' C t + C 1 t 3 2

variable {φ₁ φ₂ r₁ r₂ : ℝ} {s₁ s₂ τ g₁ g₂ g₃ : ℂ → ℂ} {t : ℂ} {U : Set ℂ} {N : ℕ}
  {Ψ : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ} {C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ}

/-- `ring`, using `I² = -1`. -/
local macro "ring_I" : tactic => `(tactic| first
  | ring1
  | (ring_nf; simp only [I_sq, I_pow_three, I_pow_four]; ring1))

private theorem neg_I_mul (x : ℂ) : x = I * (-I * x) := by
  rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

namespace IsTacFamily

/-- **The first coefficient**, and the relation `r₁ X d' = r₂ Y d`. -/
theorem coeff_one_eq (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    C 1 t = tacMmat r₁ r₂ (s₁ t) (s₂ t) (τ t) (tacc C t) (tacc' C t) (tacd C t) (tacd' C t)
      (tacX r₁ τ C t) (tacY r₂ τ C t) (C 1 t 0 0) (C 1 t 1 1) (C 1 t 2 0) (C 1 t 3 1) ∧
    r₁ * (tacX r₁ τ C t * tacd' C t) = r₂ * (tacY r₂ τ C t * tacd C t) :=
  tac_algebra hD.pos₁.ne' hD.pos₂.ne' (K := C 2 t) rfl rfl (coeff_two h hD ht) (neg_I_mul _)
    (neg_I_mul _) (neg_I_mul _) (neg_I_mul _) (by rw [tacX]; ring) (by rw [tacY]; ring)

/-- **The matrix of the equation in `ζ`**, written with the entries of `Ψ₁`. -/
theorem U_eq (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    tacU₀ r₁ r₂ s₁ s₂ τ C t = tacUmat r₁ r₂ (s₁ t) (s₂ t) (τ t) (tacc C t) (tacc' C t) (tacd C t)
      (tacd' C t) (tacX r₁ τ C t) (tacY r₂ τ C t) := by
  rw [tacU₀, (coeff_one_eq h hD ht).1]
  exact tacUmat_eq hD.pos₁.ne' hD.pos₂.ne' _ _ _ _

/-- The derivative of the matrix in the equation in `ζ`. -/
theorem hasDerivAt_Umat (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    HasDerivAt (fun t ↦ tacUmat r₁ r₂ (s₁ t) (s₂ t) (τ t) (tacc C t) (tacc' C t) (tacd C t)
      (tacd' C t) (tacX r₁ τ C t) (tacY r₂ τ C t)) (tacZ r₁ r₂ (g₁ t) (g₂ t) (g₃ t)
        (tacMmat r₁ r₂ (s₁ t) (s₂ t) (τ t) (tacc C t) (tacc' C t) (tacd C t) (tacd' C t)
          (tacX r₁ τ C t) (tacY r₂ τ C t) (C 1 t 0 0) (C 1 t 1 1) (C 1 t 2 0) (C 1 t 3 1))
        (tacUmat r₁ r₂ (s₁ t) (s₂ t) (τ t) (tacc C t) (tacc' C t) (tacd C t)
          (tacd' C t) (tacX r₁ τ C t) (tacY r₂ τ C t))) t := by
  have h1 := hasDerivAt_U (N := N + 1) h hD ht
  rw [tacV₀, U_eq h hD ht, (coeff_one_eq h hD ht).1] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hD.isOpen.mem_nhds ht] with t ht using (U_eq h hD ht).symm

/-- **The derivatives of `d` and `d'`.** -/
theorem hasDerivAt_d (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    HasDerivAt (tacd C) (-tacδ r₁ r₂ (s₁ t) (s₂ t) (τ t) (g₁ t) (g₂ t) (g₃ t) * tacd C t +
      r₁ * tacS' r₁ r₂ (τ t) (g₁ t) (g₂ t) (g₃ t) * tacX r₁ τ C t) t ∧
    HasDerivAt (tacd' C) (tacδ r₁ r₂ (s₁ t) (s₂ t) (τ t) (g₁ t) (g₂ t) (g₃ t) * tacd' C t +
      r₂ * tacS' r₁ r₂ (τ t) (g₁ t) (g₂ t) (g₃ t) * tacY r₂ τ C t) t := by
  have k₁ : (r₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.pos₁.ne'
  have k₂ : (r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.pos₂.ne'
  have h1 := hasDerivAt_Umat h hD ht
  obtain ⟨z1, z2⟩ := tacZ_entries hD.pos₁.ne' hD.pos₂.ne' (g₁ t) (g₂ t) (g₃ t) rfl
    (s₁ := s₁ t) (s₂ := s₂ t) (τ := τ t) (c := tacc C t) (c' := tacc' C t) (d := tacd C t)
    (d' := tacd' C t) (X := tacX r₁ τ C t) (Y := tacY r₂ τ C t) (a := C 1 t 0 0) (b := C 1 t 1 1)
    (e := C 1 t 2 0) (f := C 1 t 3 1)
  have h2 := hasDerivAt_entry h1 0 1
  have h3 := hasDerivAt_entry h1 1 0
  rw [z1] at h2
  rw [z2] at h3
  constructor
  · refine ((h2.const_mul (r₂ : ℂ)⁻¹).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
    · change _ = (r₂ : ℂ)⁻¹ * (r₂ * tacd C t)
      rw [inv_mul_cancel_left₀ k₂]
    · rw [inv_mul_cancel_left₀ k₂]
  · refine ((h3.const_mul (-(r₁ : ℂ)⁻¹)).congr_of_eventuallyEq
      (.of_forall fun t ↦ ?_)).congr_deriv ?_
    · change _ = -(r₁ : ℂ)⁻¹ * -(r₁ * tacd' C t)
      rw [neg_mul_neg, inv_mul_cancel_left₀ k₁]
    · rw [neg_mul_neg, inv_mul_cancel_left₀ k₁]

/-- **The diagonal entries**: `(r₁ c)' = 2 g₁ s₁ + r₁ r₂ S' d d'`. -/
theorem hasDerivAt_c (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    HasDerivAt (fun t ↦ r₁ * tacc C t) (2 * g₁ t * s₁ t +
      r₁ * r₂ * tacS' r₁ r₂ (τ t) (g₁ t) (g₂ t) (g₃ t) * (tacd C t * tacd' C t)) t ∧
    HasDerivAt (fun t ↦ r₂ * tacc' C t) (2 * g₂ t * s₂ t +
      r₁ * r₂ * tacS' r₁ r₂ (τ t) (g₁ t) (g₂ t) (g₃ t) * (tacd C t * tacd' C t)) t := by
  have h1 := hasDerivAt_Umat h hD ht
  obtain ⟨z1, z2⟩ := tacZ_diag hD.pos₁.ne' hD.pos₂.ne' (g₁ := g₁ t) (g₂ := g₂ t) (g₃ := g₃ t)
    (s₁ := s₁ t) (s₂ := s₂ t) (τ := τ t) (c := tacc C t) (c' := tacc' C t) (d := tacd C t)
    (d' := tacd' C t) (X := tacX r₁ τ C t) (Y := tacY r₂ τ C t) (a := C 1 t 0 0) (b := C 1 t 1 1)
    (e := C 1 t 2 0) (f := C 1 t 3 1) (coeff_one_eq h hD ht).2 rfl
  have h0 := (hD.hasDerivAt₃ t).const_mul (((r₁ : ℂ) ^ 2 + r₂ ^ 2) / 2)
  have h2 := h0.sub (hasDerivAt_entry h1 0 0)
  have h3 := (hasDerivAt_entry h1 1 1).add h0
  rw [z1] at h2
  rw [z2] at h3
  constructor
  · refine (h2.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv (by ring)
    simp [tacUmat]
  · refine (h3.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv (by ring)
    simp [tacUmat]

set_option linter.flexible false in
/-- **The derivatives of `X` and `Y`.** -/
theorem hasDerivAt_X (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    HasDerivAt (tacX r₁ τ C) (-tacδ r₁ r₂ (s₁ t) (s₂ t) (τ t) (g₁ t) (g₂ t) (g₃ t) * tacX r₁ τ C t +
      tacS' r₁ r₂ (τ t) (g₁ t) (g₂ t) (g₃ t) *
        (r₁ * r₂ ^ 2 * tacS r₁ r₂ (s₁ t) (s₂ t) (τ t) / (r₁ ^ 2 + r₂ ^ 2) * tacd C t +
          2 * r₂ * tacd C t ^ 2 * tacd' C t)) t ∧
    HasDerivAt (tacY r₂ τ C) (tacδ r₁ r₂ (s₁ t) (s₂ t) (τ t) (g₁ t) (g₂ t) (g₃ t) * tacY r₂ τ C t +
      tacS' r₁ r₂ (τ t) (g₁ t) (g₂ t) (g₃ t) *
        (r₁ ^ 2 * r₂ * tacS r₁ r₂ (s₁ t) (s₂ t) (τ t) / (r₁ ^ 2 + r₂ ^ 2) * tacd' C t +
          2 * r₁ * tacd C t * tacd' C t ^ 2)) t := by
  have k₁ : (r₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.pos₁.ne'
  have k₂ : (r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.pos₂.ne'
  have k₃ : (r₁ : ℂ) ^ 2 + r₂ ^ 2 ≠ 0 := by
    have : 0 < r₁ ^ 2 + r₂ ^ 2 := by have := hD.pos₁; positivity
    exact_mod_cast this.ne'
  have h1 := hasDerivAt_Umat h hD ht
  obtain ⟨z1, z2⟩ := tacZ_lower hD.pos₁.ne' hD.pos₂.ne' (g₁ := g₁ t) (g₂ := g₂ t) (g₃ := g₃ t)
    (s₁ := s₁ t) (s₂ := s₂ t) (τ := τ t) (c := tacc C t) (c' := tacc' C t) (d := tacd C t)
    (d' := tacd' C t) (X := tacX r₁ τ C t) (Y := tacY r₂ τ C t) (a := C 1 t 0 0) (b := C 1 t 1 1)
    (e := C 1 t 2 0) (f := C 1 t 3 1) rfl
  have h0 := (hD.hasDerivAt₃ t).const_mul (((r₁ : ℂ) ^ 2 + r₂ ^ 2) / 2)
  have u00 := (h0.sub (hasDerivAt_entry h1 0 0)).const_mul ((r₁ : ℂ)⁻¹)
  have u11 := ((hasDerivAt_entry h1 1 1).add h0).const_mul ((r₂ : ℂ)⁻¹)
  have u01 := (hasDerivAt_entry h1 0 1).const_mul ((r₂ : ℂ)⁻¹)
  have u10 := (hasDerivAt_entry h1 1 0).const_mul (-(r₁ : ℂ)⁻¹)
  have u21 := hasDerivAt_entry h1 2 1
  have u30 := hasDerivAt_entry h1 3 0
  have hm := (u11.const_mul (r₁ : ℂ)).add (u00.const_mul (r₂ : ℂ))
  constructor
  · refine ((((hm.mul u01).sub (u21.const_mul I)).const_mul
      ((r₂ : ℂ) / (r₁ ^ 2 + r₂ ^ 2))).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp [tacUmat]
      field_simp
      ring_I
    · refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero k₁ k₂) k₃) ?_
      rw [z1]
      simp [tacUmat]
      field_simp
  · refine ((((hm.mul u10).sub (u30.const_mul I)).const_mul
      ((r₁ : ℂ) / (r₁ ^ 2 + r₂ ^ 2))).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp [tacUmat]
      field_simp
      ring_I
    · refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero k₁ k₂) k₃) ?_
      rw [z2]
      simp [tacUmat]
      field_simp
      ring

/-- **The entries `c` and `c'`**: `r₁ c = s₁² - H` and `r₂ c' = s₂² - H`, with
`H = (r₁² + r₂²) X Y - r₁ r₂ S d d' - (r₁² + r₂²) d² d'²`. -/
theorem mul_c (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    r₁ * tacc C t - r₂ * tacc' C t = s₁ t ^ 2 - s₂ t ^ 2 ∧
    r₁ * tacc C t = s₁ t ^ 2 - ((r₁ ^ 2 + r₂ ^ 2) * tacX r₁ τ C t * tacY r₂ τ C t -
      r₁ * r₂ * tacS r₁ r₂ (s₁ t) (s₂ t) (τ t) * tacd C t * tacd' C t -
      (r₁ ^ 2 + r₂ ^ 2) * tacd C t ^ 2 * tacd' C t ^ 2) := by
  obtain ⟨h1, h2⟩ := coeff_one_eq h hD ht
  exact tac_trace_algebra hD.pos₁.ne' hD.pos₂.ne' h1 rfl (U_eq h hD ht) rfl rfl h2
    (trace_two h hD ht) (trace_four h hD ht rfl rfl rfl rfl)

end IsTacFamily

end RiemannHilbert
