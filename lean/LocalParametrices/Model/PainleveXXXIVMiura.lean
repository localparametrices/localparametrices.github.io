module

public import LocalParametrices.Model.PainleveXXXIVLax

/-!
# Painlevé XXXIV and Painlevé II

The two equations are related by a Miura transformation. This file is about the differential
equations only; no Riemann-Hilbert problem is used.

* `IsP34Solution`, `IsP2Solution`: solutions with their first derivatives.
* `IsP2Solution.miura`: if `y'' = x y + 2 y³ - (1/2 - ε α)`, then
  `u (s) = 2 ^ (-1/3) (y' + y² + x / 2)`, `x = -2 ^ (1/3) s`, solves Painlevé XXXIV.
* `IsP34Solution.miura`: the converse where `u ≠ 0`, and `IsP34Solution.miura_recover`.
* `isP34Solution_linear`: `u = -s/2` for `α² = 1/4`.
* `isP34Solution_airy`: `u = (φ' / φ)² - s` for `α² = 1` and `φ'' = s φ`.
* `p34u_isP34Solution`: the function `u` of the model problem.

The number `2 ^ (1/3)` can be any `k` with `k³ = 2`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex
open scoped Matrix.Norms.Operator

namespace RiemannHilbert

/-- `u`, with derivative `v`, solves `2 u u'' - (u')² = 8 u³ + 4 s u² - α²` on `U`. -/
def IsP34Solution (α : ℂ) (U : Set ℂ) (u v : ℂ → ℂ) : Prop :=
  ∀ s ∈ U, HasDerivAt u (v s) s ∧
    ∃ w, HasDerivAt v w s ∧ 2 * u s * w - v s ^ 2 = 8 * u s ^ 3 + 4 * s * u s ^ 2 - α ^ 2

/-- `y`, with derivative `y'`, solves `y'' = x y + 2 y³ - β` on `V`. -/
def IsP2Solution (β : ℂ) (V : Set ℂ) (y y' : ℂ → ℂ) : Prop :=
  ∀ x ∈ V, HasDerivAt y (y' x) x ∧ HasDerivAt y' (x * y x + 2 * y x ^ 3 - β) x

variable {α ε k : ℂ}

/-- **The Miura transformation** from Painlevé II to Painlevé XXXIV. -/
theorem IsP2Solution.miura {V : Set ℂ} {y y' : ℂ → ℂ} (hk : k ^ 3 = 2) (hε : ε ^ 2 = 1)
    (h : IsP2Solution (1 / 2 - ε * α) V y y') :
    IsP34Solution α {s | -k * s ∈ V}
      (fun s ↦ k⁻¹ * (y' (-k * s) + y (-k * s) ^ 2 + -k * s / 2))
      fun s ↦ -(2 * y (-k * s) * (y' (-k * s) + y (-k * s) ^ 2 + -k * s / 2) + ε * α) := by
  intro s hs
  have hk0 : k ≠ 0 := by rintro rfl; norm_num at hk
  obtain ⟨h1, h2⟩ := h _ hs
  have hx : HasDerivAt (fun s ↦ -k * s) (-k) s := by simpa using (hasDerivAt_id s).const_mul (-k)
  have h3 : HasDerivAt (fun s ↦ y (-k * s)) (y' (-k * s) * -k) s := h1.comp s hx
  have h4 : HasDerivAt (fun s ↦ y' (-k * s))
      ((-k * s * y (-k * s) + 2 * y (-k * s) ^ 3 - (1 / 2 - ε * α)) * -k) s := h2.comp s hx
  have h5 := (h4.add (h3.pow 2)).add (hx.div_const 2)
  have h6 : HasDerivAt (fun s ↦ y' (-k * s) + y (-k * s) ^ 2 + -k * s / 2)
      (-k * (2 * y (-k * s) * (y' (-k * s) + y (-k * s) ^ 2 + -k * s / 2) + ε * α)) s := by
    refine h5.congr_deriv ?_
    push_cast; ring
  refine ⟨(h6.const_mul k⁻¹).congr_deriv (by field_simp), _,
    (((h3.const_mul 2).mul h6).add_const (ε * α)).neg, ?_⟩
  have j1 : k⁻¹ * k = 1 := inv_mul_cancel₀ hk0
  have j2 : k⁻¹ ^ 2 = k / 2 := by field_simp; exact hk.symm
  have j3 : k⁻¹ ^ 3 = 1 / 2 := by rw [inv_pow, hk]; norm_num
  beta_reduce
  generalize y (-k * s) = Y
  generalize y' (-k * s) = Z
  generalize hW : Z + Y ^ 2 + -k * s / 2 = W
  linear_combination (4 * W * (Z * W + Y * (2 * Y * W + ε * α))) * j1 - 8 * W ^ 3 * j3 -
    4 * s * W ^ 2 * j2 - α ^ 2 * hε + 4 * W ^ 2 * hW

/-- The inverse transformation: `y (x) = -k⁻¹ (u' + ε α) / (2 u)` with `s = -k⁻¹ x`. -/
noncomputable def p34ToP2 (α ε k : ℂ) (u v : ℂ → ℂ) (x : ℂ) : ℂ :=
  -k⁻¹ * ((v (-k⁻¹ * x) + ε * α) / (2 * u (-k⁻¹ * x)))

/-- The derivative of `p34ToP2`. -/
noncomputable def p34ToP2' (α ε k : ℂ) (u v : ℂ → ℂ) (x : ℂ) : ℂ :=
  k⁻¹ ^ 2 * (2 * u (-k⁻¹ * x) + -k⁻¹ * x -
    ((v (-k⁻¹ * x) + ε * α) / (2 * u (-k⁻¹ * x))) ^ 2)

/-- **The Miura transformation** from Painlevé XXXIV to Painlevé II, where `u ≠ 0`. -/
theorem IsP34Solution.miura {U : Set ℂ} {u v : ℂ → ℂ} (hk : k ^ 3 = 2) (hε : ε ^ 2 = 1)
    (h : IsP34Solution α U u v) (hu : ∀ s ∈ U, u s ≠ 0) :
    IsP2Solution (1 / 2 - ε * α) {x | -k⁻¹ * x ∈ U} (p34ToP2 α ε k u v) (p34ToP2' α ε k u v) := by
  intro x hx
  have hk0 : k ≠ 0 := by rintro rfl; norm_num at hk
  obtain ⟨h1, w, h2, h3⟩ := h _ hx
  have hu0 := hu _ hx
  have hs : HasDerivAt (fun x ↦ -k⁻¹ * x) (-k⁻¹) x := by
    simpa using (hasDerivAt_id x).const_mul (-k⁻¹)
  have h1' : HasDerivAt (fun x ↦ u (-k⁻¹ * x)) (v (-k⁻¹ * x) * -k⁻¹) x := h1.comp x hs
  have h2' : HasDerivAt (fun x ↦ v (-k⁻¹ * x)) (w * -k⁻¹) x := h2.comp x hs
  have h4 : HasDerivAt (fun x ↦ (v (-k⁻¹ * x) + ε * α) / (2 * u (-k⁻¹ * x)))
      (-k⁻¹ * (2 * u (-k⁻¹ * x) + -k⁻¹ * x -
        ((v (-k⁻¹ * x) + ε * α) / (2 * u (-k⁻¹ * x))) ^ 2)) x := by
    refine ((h2'.add_const (ε * α)).div (h1'.const_mul 2) (by simpa using hu0)).congr_deriv ?_
    generalize hS : -k⁻¹ * x = S at h3 hu0 ⊢
    generalize u S = a at *
    generalize v S = d at *
    field_simp
    linear_combination -h3 - α ^ 2 * hε
  have h5 : HasDerivAt (p34ToP2' α ε k u v) _ x :=
    (((h1'.const_mul 2).add hs).sub (h4.pow 2)).const_mul (k⁻¹ ^ 2)
  refine ⟨(h4.const_mul (-k⁻¹)).congr_deriv (by rw [p34ToP2']; ring), h5.congr_deriv ?_⟩
  have hS : x = -k * (-k⁻¹ * x) := by field_simp
  have hq : v (-k⁻¹ * x) = 2 * u (-k⁻¹ * x) *
      ((v (-k⁻¹ * x) + ε * α) / (2 * u (-k⁻¹ * x))) - ε * α := by
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hu0)]; ring
  rw [p34ToP2]
  generalize (v (-k⁻¹ * x) + ε * α) / (2 * u (-k⁻¹ * x)) = q at hq ⊢
  rw [hq]
  rw [show x * (-k⁻¹ * q) = (-k⁻¹ * x) * q by ring]
  generalize -k⁻¹ * x = S
  have hk' : k⁻¹ ^ 3 = 1 / 2 := by rw [inv_pow, hk]; norm_num
  push_cast
  linear_combination (2 * q * S - 2 * q ^ 3 + 2 * ε * α - 1 + 2 * q ^ 3) * hk'

/-- The transformations are inverse to each other. -/
theorem IsP34Solution.miura_recover {u v : ℂ → ℂ} (hk : k ^ 3 = 2) (s : ℂ) :
    k⁻¹ * (p34ToP2' α ε k u v (-k * s) + p34ToP2 α ε k u v (-k * s) ^ 2 + -k * s / 2) = u s := by
  have hk0 : k ≠ 0 := by rintro rfl; norm_num at hk
  have e : -k⁻¹ * (-k * s) = s := by field_simp
  rw [p34ToP2, p34ToP2', e]
  generalize (v s + ε * α) / (2 * u s) = q
  field_simp
  linear_combination (-(2 * u s) - s) * hk

/-! ### Special solutions -/

/-- `u = -s/2` for `α = ±1/2`. -/
theorem isP34Solution_linear (hα : α ^ 2 = 1 / 4) :
    IsP34Solution α univ (fun s ↦ -s / 2) fun _ ↦ -1 / 2 := fun _ _ ↦
  ⟨(hasDerivAt_id _).neg.div_const 2, 0, hasDerivAt_const _ _, by linear_combination hα⟩

/-- `u = (φ' / φ)² - s` for `α = ±1` and a solution `φ` of Airy's equation. -/
theorem isP34Solution_airy {φ φ' : ℂ → ℂ} (hα : α ^ 2 = 1) (h : ∀ s, HasDerivAt φ (φ' s) s)
    (h' : ∀ s, HasDerivAt φ' (s * φ s) s) :
    IsP34Solution α {s | φ s ≠ 0} (fun s ↦ (φ' s / φ s) ^ 2 - s)
      fun s ↦ -2 * (φ' s / φ s) * ((φ' s / φ s) ^ 2 - s) - 1 := by
  intro s hs
  have hs0 : φ s ≠ 0 := hs
  have h1 : HasDerivAt (fun s ↦ φ' s / φ s) (s - (φ' s / φ s) ^ 2) s :=
    ((h' s).div (h s) hs0).congr_deriv (by field_simp)
  have h2 : HasDerivAt (fun s ↦ (φ' s / φ s) ^ 2 - s)
      (-2 * (φ' s / φ s) * ((φ' s / φ s) ^ 2 - s) - 1) s :=
    ((h1.pow 2).sub (hasDerivAt_id s)).congr_deriv (by push_cast; ring)
  refine ⟨h2, _, ((h1.const_mul (-2)).mul h2).sub_const 1, ?_⟩
  linear_combination hα

/-- The case of the Airy function. -/
theorem isP34Solution_airyAi (hα : α ^ 2 = 1) :
    IsP34Solution α {s | airyAi s ≠ 0} (fun s ↦ (deriv airyAi s / airyAi s) ^ 2 - s)
      fun s ↦ -2 * (deriv airyAi s / airyAi s) * ((deriv airyAi s / airyAi s) ^ 2 - s) - 1 :=
  isP34Solution_airy hα hasDerivAt_airyAi hasDerivAt_deriv_airyAi

/-! ### The model problem -/

/-- The function `u` of the model problem is a solution. -/
theorem p34u_isP34Solution {b κ c : ℂ} {U : Set ℂ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re)
    (h : IsP34Family α b κ c U Ψ C) (hU : IsOpen U) :
    IsP34Solution α U (p34u C) (deriv (p34u C)) := fun _ hs ↦
  ⟨(hasDerivAt_p34u hκ h hU hs).differentiableAt.hasDerivAt, _,
    (hasDerivAt_deriv_p34u hκ h hU hs).differentiableAt.hasDerivAt, p34_equation hκ h hU hs⟩

/-- The model problem gives solutions of Painlevé II with the parameter `1/2 - ε α`. -/
theorem p34_isP2Solution {b κ c : ℂ} {U : Set ℂ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re)
    (h : IsP34Family α b κ c U Ψ C) (hU : IsOpen U) (hk : k ^ 3 = 2) (hε : ε ^ 2 = 1)
    (hu : ∀ s ∈ U, p34u C s ≠ 0) : IsP2Solution (1 / 2 - ε * α) {x | -k⁻¹ * x ∈ U}
      (p34ToP2 α ε k (p34u C) (deriv (p34u C))) (p34ToP2' α ε k (p34u C) (deriv (p34u C))) :=
  (p34u_isP34Solution hκ h hU).miura hk hε hu

end RiemannHilbert
