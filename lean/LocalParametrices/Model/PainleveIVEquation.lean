module

public import LocalParametrices.Model.PainleveIVLax
public import LocalParametrices.SpecialFunctions.ParabolicCylinder

/-!
# The Painlevé IV equation

The first part is about differential equations only.

* `IsP4Solution α β V w w'`: `w'' = w'² / (2w) + 3/2 w³ + 4 x w² + 2 (x² - α) w + β / w`,
  without denominators; `IsP4Solution.eq_div` is the usual form.
* `IsPIVSystem`: the system of five equations and its two integrals, in the variable
  `x = exp (-iπ/4) s`.
* `IsPIVSystem.isP4Solution`: `w = -2u / b` solves Painlevé IV with `α = 2κ - 1`, `β = -8ν²`.
* `IsPIVSystem.hamilton`, `IsPIVSystem.hamiltonian_eq`, `pivHamiltonianJM_eq`: the Hamiltonian
  form, and the shift to the Hamiltonian of Jimbo and Miwa.
* `IsPIVSystem.sigma_form`, `IsPIVSystem.sigma_form_JM`: the two quadratic equations of second
  order.
* `IsP4Solution.dual`: the symmetry `w (x) ↦ i w (-i x)`, `α ↦ -α`.
* `isP4Solution_riccati`, `isP4Solution_riccati'`, and the special solutions in terms of parabolic
  cylinder functions, of the error function, and the rational ones.

The second part applies this to the model problem: `piv_isPIVSystem`, `piv_isP4Solution`,
`piv_sigma_eq`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {α β κ ν : ℂ} {V : Set ℂ} {w w' b c z u v φ φ' : ℂ → ℂ} {x : ℂ}

/-- `w`, with derivative `w'`, solves
`2 w w'' = (w')² + 3 w⁴ + 8 x w³ + 4 (x² - α) w² + 2 β` on `V`. -/
def IsP4Solution (α β : ℂ) (V : Set ℂ) (w w' : ℂ → ℂ) : Prop :=
  ∀ x ∈ V, HasDerivAt w (w' x) x ∧ ∃ w₂, HasDerivAt w' w₂ x ∧
    2 * w x * w₂ = w' x ^ 2 + 3 * w x ^ 4 + 8 * x * w x ^ 3 + 4 * (x ^ 2 - α) * w x ^ 2 + 2 * β

/-- **The Painlevé IV equation** [DLMF 32.2.4], where `w ≠ 0`. -/
theorem IsP4Solution.eq_div (h : IsP4Solution α β V w w') (hx : x ∈ V) (hw : w x ≠ 0) :
    deriv w' x = w' x ^ 2 / (2 * w x) + 3 / 2 * w x ^ 3 + 4 * x * w x ^ 2 +
      2 * (x ^ 2 - α) * w x + β / w x := by
  obtain ⟨-, w₂, h2, h3⟩ := h x hx
  rw [h2.deriv]
  field_simp
  linear_combination h3

/-- **The dual variable**: `i w (-i x)` solves the equation with `-α`. -/
theorem IsP4Solution.dual (h : IsP4Solution α β V w w') :
    IsP4Solution (-α) β {x | -I * x ∈ V} (fun x ↦ I * w (-I * x)) fun x ↦ w' (-I * x) := by
  intro x hx
  obtain ⟨h1, w₂, h2, h3⟩ := h _ hx
  have h0 : HasDerivAt (fun x ↦ -I * x) (-I) x := by simpa using (hasDerivAt_id x).const_mul (-I)
  have h4 : HasDerivAt (fun x ↦ w (-I * x)) (w' (-I * x) * -I) x := h1.comp x h0
  refine ⟨(h4.const_mul I).congr_deriv ?_, _, h2.comp x h0, ?_⟩
  · linear_combination (-w' (-I * x)) * I_sq
  · have e4 : I ^ 4 = 1 := I_pow_four
    linear_combination h3 - (2 * w (-I * x) * w₂ + 8 * x * w (-I * x) ^ 3 * I +
      4 * α * w (-I * x) ^ 2) * I_sq - 3 * w (-I * x) ^ 4 * e4

/-! ### The system -/

/-- The five equations and the two integrals, in the variable `x`. -/
structure IsPIVSystem (κ ν : ℂ) (V : Set ℂ) (b c z u v : ℂ → ℂ) : Prop where
  deriv_b : ∀ x ∈ V, HasDerivAt b (-2 * x * b x + 2 * u x) x
  deriv_c : ∀ x ∈ V, HasDerivAt c (2 * x * c x - 2 * v x) x
  deriv_z : ∀ x ∈ V, HasDerivAt z (b x * v x - c x * u x) x
  deriv_u : ∀ x ∈ V, HasDerivAt u (-2 * b x * z x) x
  deriv_v : ∀ x ∈ V, HasDerivAt v (2 * c x * z x) x
  integral : ∀ x ∈ V, z x ^ 2 + u x * v x = ν ^ 2
  integral' : ∀ x ∈ V, b x * c x = -2 * (z x + κ)

namespace IsPIVSystem

/-- `w' = w² + 2 x w + 4 z` for `w = -2u / b`. -/
theorem hasDerivAt_w (h : IsPIVSystem κ ν V b c z u v) (hx : x ∈ V) (hb : b x ≠ 0) :
    HasDerivAt (fun x ↦ -2 * (u x / b x))
      ((-2 * (u x / b x)) ^ 2 + 2 * x * (-2 * (u x / b x)) + 4 * z x) x := by
  refine (((h.deriv_u x hx).div (h.deriv_b x hx) hb).const_mul (-2)).congr_deriv ?_
  field_simp
  ring

/-- `w z' = 2 (z² - ν²) - (z + κ) w²`. -/
theorem w_mul_deriv_z (h : IsPIVSystem κ ν V b c z u v) (hx : x ∈ V) (hb : b x ≠ 0) :
    -2 * (u x / b x) * (b x * v x - c x * u x) =
      2 * (z x ^ 2 - ν ^ 2) - (z x + κ) * (-2 * (u x / b x)) ^ 2 := by
  have h1 := h.integral x hx
  have h2 := h.integral' x hx
  field_simp
  linear_combination (-b x ^ 2) * h1 + u x ^ 2 * h2

/-- **The Painlevé IV equation** with `α = 2κ - 1` and `β = -8ν²`. -/
theorem isP4Solution (h : IsPIVSystem κ ν V b c z u v) (hb : ∀ x ∈ V, b x ≠ 0) :
    IsP4Solution (2 * κ - 1) (-8 * ν ^ 2) V (fun x ↦ -2 * (u x / b x))
      fun x ↦ (-2 * (u x / b x)) ^ 2 + 2 * x * (-2 * (u x / b x)) + 4 * z x := by
  intro x hx
  have h1 := h.hasDerivAt_w hx (hb x hx)
  have h2 : HasDerivAt (fun x : ℂ ↦ 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  refine ⟨h1, _, ((h1.pow 2).add (h2.mul h1)).add ((h.deriv_z x hx).const_mul 4), ?_⟩
  have h3 := h.w_mul_deriv_z hx (hb x hx)
  beta_reduce
  generalize -2 * (u x / b x) = W at h3 ⊢
  push_cast
  linear_combination 8 * h3

/-- `w = -2x - b' / b`. -/
theorem w_eq (h : IsPIVSystem κ ν V b c z u v) (hx : x ∈ V) (hb : b x ≠ 0) :
    -2 * (u x / b x) = -2 * x - deriv b x / b x := by
  rw [(h.deriv_b x hx).deriv]; field_simp; ring

/-- If `c = 0`, then `v = 0`, `z = -κ` and `κ² = ν²`. -/
theorem of_c_eq_zero (h : IsPIVSystem κ ν V b c z u v) (hV : IsOpen V) (hc : ∀ x ∈ V, c x = 0)
    (hx : x ∈ V) : v x = 0 ∧ z x = -κ ∧ κ ^ 2 = ν ^ 2 := by
  have h1 : c =ᶠ[𝓝 x] fun _ ↦ 0 := by filter_upwards [hV.mem_nhds hx] with t ht using hc t ht
  have h2 := (h.deriv_c x hx).unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq h1)
  have h3 := h.integral' x hx
  have h4 := h.integral x hx
  rw [hc x hx] at h2 h3
  have hv : v x = 0 := by linear_combination -h2 / 2
  have hz : z x = -κ := by linear_combination h3 / 2
  refine ⟨hv, hz, ?_⟩
  rw [hv, hz] at h4
  linear_combination h4

end IsPIVSystem

/-! ### The Hamiltonian -/

/-- `H = 2 w p² + (w² + 2 x w - 4ν) p + (κ - ν) w`. -/
def pivHamiltonian (κ ν w p x : ℂ) : ℂ :=
  2 * w * p ^ 2 + (w ^ 2 + 2 * x * w - 4 * ν) * p + (κ - ν) * w

/-- The Hamiltonian of Jimbo and Miwa with the parameters `θ₀`, `θ∞`. -/
def pivHamiltonianJM (θ₀ θi w P x : ℂ) : ℂ :=
  2 * w * P ^ 2 - (w ^ 2 + 2 * x * w + 2 * θ₀) * P + (θ₀ + θi) * w

/-- The canonical shift `P = p + w/2 + x`, with `θ₀ = 2ν` and `θ∞ = κ - ν - 1`. -/
theorem pivHamiltonianJM_eq (κ ν w p x : ℂ) :
    pivHamiltonianJM (2 * ν) (κ - ν - 1) w (p + w / 2 + x) x =
      pivHamiltonian κ ν w p x - w - 4 * ν * x := by
  rw [pivHamiltonianJM, pivHamiltonian]; ring

/-- The partial derivatives of the Hamiltonian. -/
theorem hasDerivAt_pivHamiltonian (κ ν w p x : ℂ) :
    HasDerivAt (fun p ↦ pivHamiltonian κ ν w p x) (4 * w * p + (w ^ 2 + 2 * x * w - 4 * ν)) p ∧
      HasDerivAt (fun w ↦ pivHamiltonian κ ν w p x)
        (2 * p ^ 2 + (2 * w + 2 * x) * p + (κ - ν)) w := by
  unfold pivHamiltonian
  constructor
  · refine ((((hasDerivAt_pow 2 p).const_mul (2 * w)).add ((hasDerivAt_id p).const_mul
      (w ^ 2 + 2 * x * w - 4 * ν))).add_const ((κ - ν) * w)).congr_deriv ?_
    push_cast; ring
  · refine ((((((hasDerivAt_id w).const_mul 2).mul_const (p ^ 2))).add
      ((((hasDerivAt_pow 2 w).add ((hasDerivAt_id w).const_mul (2 * x))).sub_const
        (4 * ν)).mul_const p)).add ((hasDerivAt_id w).const_mul (κ - ν))).congr_deriv ?_
    push_cast; ring

namespace IsPIVSystem

/-- **Hamilton's equations** `w' = ∂H/∂p`, `p' = -∂H/∂w` for `p = (z + ν) / w`. -/
theorem hamilton (h : IsPIVSystem κ ν V b c z u v) (hx : x ∈ V) (hb : b x ≠ 0)
    (hw : -2 * (u x / b x) ≠ 0) :
    HasDerivAt (fun x ↦ -2 * (u x / b x)) (deriv (fun p ↦ pivHamiltonian κ ν (-2 * (u x / b x)) p x)
        ((z x + ν) / (-2 * (u x / b x)))) x ∧
      HasDerivAt (fun x ↦ (z x + ν) / (-2 * (u x / b x)))
        (-deriv (fun w ↦ pivHamiltonian κ ν w ((z x + ν) / (-2 * (u x / b x))) x)
          (-2 * (u x / b x))) x := by
  rw [(hasDerivAt_pivHamiltonian κ ν _ _ x).1.deriv, (hasDerivAt_pivHamiltonian κ ν _ _ x).2.deriv]
  have h1 := h.hasDerivAt_w hx hb
  have h3 := h.w_mul_deriv_z hx hb
  have h2 := ((h.deriv_z x hx).add_const ν).div h1 hw
  constructor
  · refine h1.congr_deriv ?_
    generalize -2 * (u x / b x) = W at hw ⊢
    field_simp; ring
  · refine h2.congr_deriv ?_
    generalize -2 * (u x / b x) = W at hw h3 ⊢
    field_simp
    linear_combination h3

/-- The value of the Hamiltonian: `b v + c u + 2 x z + 2 ν x`. -/
theorem hamiltonian_eq (h : IsPIVSystem κ ν V b c z u v) (hx : x ∈ V) (hb : b x ≠ 0)
    (hw : -2 * (u x / b x) ≠ 0) :
    pivHamiltonian κ ν (-2 * (u x / b x)) ((z x + ν) / (-2 * (u x / b x))) x =
      b x * v x + c x * u x + 2 * x * z x + 2 * ν * x := by
  have h1 := h.integral' x hx
  have h3 := h.w_mul_deriv_z hx hb
  have h4 : c x * u x = -2 * (u x / b x) * (z x + κ) := by
    field_simp; linear_combination u x * h1
  have h5 : -2 * (u x / b x) * (b x * v x) = 2 * (z x ^ 2 - ν ^ 2) := by
    linear_combination h3 + (-2 * (u x / b x)) * h4
  rw [h4, pivHamiltonian]
  generalize -2 * (u x / b x) = W at hw h5 ⊢
  field_simp
  linear_combination -h5

/-! ### The sigma form -/

/-- The derivative of `σ = b v + c u + 2 x (z + κ)` is `2 (z + κ)`. -/
theorem hasDerivAt_sigma (h : IsPIVSystem κ ν V b c z u v) (hx : x ∈ V) :
    HasDerivAt (fun x ↦ b x * v x + c x * u x + 2 * x * (z x + κ)) (2 * (z x + κ)) x := by
  have h2 : HasDerivAt (fun x : ℂ ↦ 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  refine ((((h.deriv_b x hx).mul (h.deriv_v x hx)).add ((h.deriv_c x hx).mul (h.deriv_u x hx))).add
    (h2.mul ((h.deriv_z x hx).add_const κ))).congr_deriv ?_
  ring

/-- **The sigma form** of Painlevé IV:
`(σ'')² = 4 (x σ' - σ)² - 4 σ' (σ' - 2κ - 2ν) (σ' - 2κ + 2ν)`. It holds without assumptions on
zeros. -/
theorem sigma_form (h : IsPIVSystem κ ν V b c z u v) (hx : x ∈ V) :
    let σ := b x * v x + c x * u x + 2 * x * (z x + κ)
    let σ' := 2 * (z x + κ)
    HasDerivAt (fun x ↦ 2 * (z x + κ)) (2 * (b x * v x - c x * u x)) x ∧
      (2 * (b x * v x - c x * u x)) ^ 2 =
        4 * (x * σ' - σ) ^ 2 - 4 * σ' * (σ' - 2 * κ - 2 * ν) * (σ' - 2 * κ + 2 * ν) := by
  refine ⟨((h.deriv_z x hx).add_const κ).const_mul 2, ?_⟩
  have h1 := h.integral x hx
  have h2 := h.integral' x hx
  linear_combination (-16 * (u x * v x)) * h2 + 32 * (z x + κ) * h1

/-- **The sigma form of Jimbo and Miwa**, for `h = H_JM` with `θ₀ = 2ν`, `θ∞ = κ - ν - 1`:
`(h'')² = 4 (x h' - h)² - 4 h' (h' + 2θ₀) (h' + 2θ₀ + 2θ∞)`. -/
theorem sigma_form_JM (h : IsPIVSystem κ ν V b c z u v) (hV : IsOpen V) (hb : ∀ x ∈ V, b x ≠ 0)
    (hw : ∀ x ∈ V, -2 * (u x / b x) ≠ 0) (hx : x ∈ V) :
    let H := fun x ↦ pivHamiltonianJM (2 * ν) (κ - ν - 1) (-2 * (u x / b x))
      ((z x + ν) / (-2 * (u x / b x)) + -2 * (u x / b x) / 2 + x) x
    let H' := fun x ↦ -2 * (-2 * (u x / b x)) *
      ((z x + ν) / (-2 * (u x / b x)) + -2 * (u x / b x) / 2 + x)
    HasDerivAt H (H' x) x ∧ ∃ H₂, HasDerivAt H' H₂ x ∧ H₂ ^ 2 = 4 * (x * H' x - H x) ^ 2 -
      4 * H' x * (H' x + 2 * (2 * ν)) * (H' x + 2 * (2 * ν) + 2 * (κ - ν - 1)) := by
  intro H H'
  have eH : ∀ t ∈ V, H t = b t * v t + c t * u t + 2 * t * (z t + κ) - -2 * (u t / b t) -
      2 * (κ + ν) * t := fun t ht ↦ by
    simp only [H]
    rw [pivHamiltonianJM_eq, h.hamiltonian_eq ht (hb t ht) (hw t ht)]; ring
  have eH' : ∀ t ∈ V, H' t = -2 * z t - 2 * ν - (-2 * (u t / b t)) ^ 2 -
      2 * t * (-2 * (u t / b t)) := fun t ht ↦ by
    have := hw t ht
    simp only [H']
    generalize -2 * (u t / b t) = W at this ⊢
    field_simp; ring
  have h1 := h.hasDerivAt_w hx (hb x hx)
  have hid : ∀ a : ℂ, HasDerivAt (fun x : ℂ ↦ a * x) a x := fun a ↦ by
    simpa using (hasDerivAt_id x).const_mul a
  have h2 := (((h.hasDerivAt_sigma hx).sub h1).sub (hid (2 * (κ + ν))))
  have h3 := (((h.deriv_z x hx).const_mul (-2)).sub_const (2 * ν)).sub (h1.pow 2) |>.sub
    ((hid 2).mul h1)
  refine ⟨(h2.congr_of_eventuallyEq ?_).congr_deriv ?_, _, h3.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hV.mem_nhds hx] with t ht using eH t ht
  · rw [eH' x hx]; ring
  · filter_upwards [hV.mem_nhds hx] with t ht using eH' t ht
  · rw [eH x hx, eH' x hx]
    have h4 : c x * u x = -2 * (u x / b x) * (z x + κ) := by
      have := hb x hx
      field_simp; linear_combination u x * h.integral' x hx
    have h5 : -2 * (u x / b x) * (b x * v x) = 2 * (z x ^ 2 - ν ^ 2) := by
      linear_combination h.w_mul_deriv_z hx (hb x hx) + (-2 * (u x / b x)) * h4
    rw [h4]
    generalize b x * v x = r at h5 ⊢
    generalize -2 * (u x / b x) = W at h5 ⊢
    push_cast
    linear_combination (8 * W ^ 2 + 16 * W * x + 16 * z x - 16 * κ + 16) * h5

end IsPIVSystem

/-! ### Special solutions -/

/-- **Riccati solutions**, `β = -2 (1 + α)²`: `w = -2x - φ' / φ` with `φ'' + 2x φ' - 2α φ = 0`. -/
theorem isP4Solution_riccati (h : ∀ x ∈ V, HasDerivAt φ (φ' x) x)
    (h' : ∀ x ∈ V, HasDerivAt φ' (-2 * x * φ' x + 2 * α * φ x) x) (h0 : ∀ x ∈ V, φ x ≠ 0) :
    IsP4Solution α (-2 * (1 + α) ^ 2) V (fun x ↦ -2 * x - φ' x / φ x) fun x ↦
      (-2 * x - φ' x / φ x) ^ 2 + 2 * x * (-2 * x - φ' x / φ x) - 2 * (1 + α) := by
  intro x hx
  have hx0 := h0 x hx
  have hid : ∀ a : ℂ, HasDerivAt (fun x : ℂ ↦ a * x) a x := fun a ↦ by
    simpa using (hasDerivAt_id x).const_mul a
  have h1 : HasDerivAt (fun x ↦ -2 * x - φ' x / φ x)
      ((-2 * x - φ' x / φ x) ^ 2 + 2 * x * (-2 * x - φ' x / φ x) - 2 * (1 + α)) x := by
    refine ((hid (-2)).sub ((h' x hx).div (h x hx) hx0)).congr_deriv ?_
    field_simp; ring
  refine ⟨h1, _, ((h1.pow 2).add ((hid 2).mul h1)).sub_const _, ?_⟩
  beta_reduce
  generalize -2 * x - φ' x / φ x = W
  push_cast; ring

/-- **Riccati solutions**, `β = -2 (1 - α)²`: `w = φ' / φ` with `φ'' + 2x φ' - 2 (α - 1) φ = 0`. -/
theorem isP4Solution_riccati' (h : ∀ x ∈ V, HasDerivAt φ (φ' x) x)
    (h' : ∀ x ∈ V, HasDerivAt φ' (-2 * x * φ' x + 2 * (α - 1) * φ x) x)
    (h0 : ∀ x ∈ V, φ x ≠ 0) : IsP4Solution α (-2 * (1 - α) ^ 2) V (fun x ↦ φ' x / φ x) fun x ↦
      -(φ' x / φ x) ^ 2 - 2 * x * (φ' x / φ x) + 2 * (α - 1) := by
  intro x hx
  have hx0 := h0 x hx
  have hid : ∀ a : ℂ, HasDerivAt (fun x : ℂ ↦ a * x) a x := fun a ↦ by
    simpa using (hasDerivAt_id x).const_mul a
  have h1 : HasDerivAt (fun x ↦ φ' x / φ x)
      (-(φ' x / φ x) ^ 2 - 2 * x * (φ' x / φ x) + 2 * (α - 1)) x := by
    refine ((h' x hx).div (h x hx) hx0).congr_deriv ?_
    field_simp; ring
  refine ⟨h1, _, ((h1.pow 2).neg.sub ((hid 2).mul h1)).add_const _, ?_⟩
  beta_reduce
  generalize φ' x / φ x = W
  push_cast; ring

/-- The linear equation of the Riccati solutions, from a solution of `f'' = t f' + (1 + α) f`:
`φ (x) = exp (-x²) f (√2 x)`. -/
theorem riccati_of_isWeber {f f' : ℂ → ℂ} {r : ℂ} (hr : r ^ 2 = 2) (h : IsWeber (1 + α) f f') :
    (∀ x, HasDerivAt (fun x ↦ exp (-x ^ 2) * f (r * x))
      (exp (-x ^ 2) * (r * f' (r * x) - 2 * x * f (r * x))) x) ∧
    ∀ x, HasDerivAt (fun x ↦ exp (-x ^ 2) * (r * f' (r * x) - 2 * x * f (r * x)))
      (-2 * x * (exp (-x ^ 2) * (r * f' (r * x) - 2 * x * f (r * x))) +
        2 * α * (exp (-x ^ 2) * f (r * x))) x := by
  have hid : ∀ a x : ℂ, HasDerivAt (fun x : ℂ ↦ a * x) a x := fun a x ↦ by
    simpa using (hasDerivAt_id x).const_mul a
  have he : ∀ x : ℂ, HasDerivAt (fun x : ℂ ↦ exp (-x ^ 2)) (exp (-x ^ 2) * -(2 * x)) x := fun x ↦ by
    simpa using (hasDerivAt_pow 2 x).neg.cexp
  have h1 : ∀ x, HasDerivAt (fun x ↦ f (r * x)) (f' (r * x) * r) x := fun x ↦
    (h.1 (r * x)).comp x (hid r x)
  have h2 : ∀ x, HasDerivAt (fun x ↦ f' (r * x)) ((r * x * f' (r * x) + (1 + α) * f (r * x)) * r) x
    := fun x ↦ (h.2 (r * x)).comp x (hid r x)
  refine ⟨fun x ↦ ((he x).mul (h1 x)).congr_deriv (by ring), fun x ↦ ?_⟩
  have h3 : HasDerivAt (fun x ↦ r * f' (r * x) - 2 * x * f (r * x))
      (r * ((r * x * f' (r * x) + (1 + α) * f (r * x)) * r) -
        (2 * f (r * x) + 2 * x * (f' (r * x) * r))) x :=
    ((h2 x).const_mul r).sub ((hid 2 x).mul (h1 x))
  refine ((he x).mul h3).congr_deriv ?_
  linear_combination exp (-x ^ 2) * (r * x * f' (r * x) + (1 + α) * f (r * x)) * hr

theorem isWeber_combination {s c₁ c₂ : ℂ} {f f' g g' : ℂ → ℂ} (h : IsWeber s f f')
    (h' : IsWeber s g g') : IsWeber s (fun t ↦ c₁ * f t + c₂ * g t) fun t ↦ c₁ * f' t + c₂ * g' t :=
  ⟨fun t ↦ ((h.1 t).const_mul c₁).add ((h'.1 t).const_mul c₂), fun t ↦
    (((h.2 t).const_mul c₁).add ((h'.2 t).const_mul c₂)).congr_deriv (by ring)⟩

theorem isWeber_neg {s : ℂ} {f f' : ℂ → ℂ} (h : IsWeber s f f') :
    IsWeber s (fun t ↦ f (-t)) fun t ↦ -f' (-t) :=
  ⟨fun t ↦ ((h.1 (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring), fun t ↦
    (((h.2 (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv (by ring)⟩

/-- `exp (-x²/2) U (α + 1/2, √2 x)` in terms of `weberH`. -/
theorem exp_mul_parabolicU (α x : ℂ) : exp (-x ^ 2 / 2) * parabolicU (α + 1 / 2) (√2 * x) =
    exp (-x ^ 2) * weberH (1 + α) (√2 * x) := by
  have h2 : (√2 : ℂ) ^ 2 = 2 := by rw [sq]; exact sqrt_two_mul_self'
  rw [parabolicU, ← mul_assoc, ← exp_add, mul_pow, h2]
  congr 2 <;> ring

/-- **Solutions in terms of parabolic cylinder functions**, `β = -2 (1 + α)²`:
`w = -2x - φ' / φ` with `φ = exp (-x²/2) (c₁ U(α + 1/2, √2 x) + c₂ U(α + 1/2, -√2 x))`. -/
theorem isP4Solution_weber (α c₁ c₂ : ℂ) :
    let φ : ℂ → ℂ := fun x ↦ exp (-x ^ 2 / 2) *
      (c₁ * parabolicU (α + 1 / 2) (√2 * x) + c₂ * parabolicU (α + 1 / 2) (-(√2 * x)))
    IsP4Solution α (-2 * (1 + α) ^ 2) {x | φ x ≠ 0} (fun x ↦ -2 * x - deriv φ x / φ x) fun x ↦
      (-2 * x - deriv φ x / φ x) ^ 2 + 2 * x * (-2 * x - deriv φ x / φ x) - 2 * (1 + α) := by
  intro φ
  have h2 : (√2 : ℂ) ^ 2 = 2 := by rw [sq]; exact sqrt_two_mul_self'
  have h := isWeber_combination (c₁ := c₁) (c₂ := c₂) (isWeber_weberH (1 + α))
    (isWeber_neg (isWeber_weberH (1 + α)))
  obtain ⟨h3, h4⟩ := riccati_of_isWeber h2 h
  have e : φ = fun x ↦ exp (-x ^ 2) *
      (c₁ * weberH (1 + α) (√2 * x) + c₂ * weberH (1 + α) (-(√2 * x))) := by
    funext x
    have h5 := exp_mul_parabolicU α x
    have h6 := exp_mul_parabolicU α (-x)
    rw [neg_sq, mul_neg] at h6
    simp only [φ]
    linear_combination c₁ * h5 + c₂ * h6
  obtain ⟨φ', h5, h6⟩ : ∃ φ' : ℂ → ℂ, (∀ x, HasDerivAt φ (φ' x) x) ∧
      ∀ x, HasDerivAt φ' (-2 * x * φ' x + 2 * α * φ x) x := by
    rw [e]; exact ⟨_, h3, h4⟩
  have e' : deriv φ = φ' := funext fun x ↦ (h5 x).deriv
  rw [e']
  exact isP4Solution_riccati (fun x _ ↦ h5 x) (fun x _ ↦ h6 x) fun x hx ↦ hx

/-- **The error function family**, `α = 0`, `β = -2`: `w = -2x - φ' / φ`, where `φ` is any
function with `φ' = k exp (-x²)`. -/
theorem isP4Solution_erfc {k : ℂ} (h : ∀ x ∈ V, HasDerivAt φ (k * exp (-x ^ 2)) x)
    (h0 : ∀ x ∈ V, φ x ≠ 0) : IsP4Solution 0 (-2) V (fun x ↦ -2 * x - k * exp (-x ^ 2) / φ x)
      fun x ↦ (-2 * x - k * exp (-x ^ 2) / φ x) ^ 2 +
        2 * x * (-2 * x - k * exp (-x ^ 2) / φ x) - 2 := by
  have h1 := isP4Solution_riccati (α := 0) h (fun x _ ↦ ?_) h0
  · simpa using h1
  · have he : HasDerivAt (fun x : ℂ ↦ exp (-x ^ 2)) (exp (-x ^ 2) * -(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).neg.cexp
    exact (he.const_mul k).congr_deriv (by ring)

/-- **The imaginary error function family**, `α = -1`, `β = 0`:
`w = -k exp (x²) / E`, where `E` is any function with `E' = k exp (x²)`. -/
theorem isP4Solution_erfi {k : ℂ} {E : ℂ → ℂ} (h : ∀ x ∈ V, HasDerivAt E (k * exp (x ^ 2)) x)
    (h0 : ∀ x ∈ V, E x ≠ 0) : IsP4Solution (-1) 0 V (fun x ↦ -(k * exp (x ^ 2) / E x))
      fun x ↦ (k * exp (x ^ 2) / E x) ^ 2 - 2 * x * (k * exp (x ^ 2) / E x) := by
  intro x hx
  have hx0 := h0 x hx
  have hid : ∀ a : ℂ, HasDerivAt (fun x : ℂ ↦ a * x) a x := fun a ↦ by
    simpa using (hasDerivAt_id x).const_mul a
  have h2 : HasDerivAt (fun x : ℂ ↦ k * exp (x ^ 2)) (2 * x * (k * exp (x ^ 2))) x := by
    refine ((hasDerivAt_pow 2 x).cexp.const_mul k).congr_deriv ?_
    push_cast; ring
  have h1 : HasDerivAt (fun x ↦ k * exp (x ^ 2) / E x)
      (2 * x * (k * exp (x ^ 2) / E x) - (k * exp (x ^ 2) / E x) ^ 2) x := by
    refine (h2.div (h x hx) hx0).congr_deriv ?_
    field_simp
  refine ⟨h1.neg.congr_deriv (by ring), _, (h1.pow 2).sub ((hid 2).mul h1), ?_⟩
  beta_reduce
  generalize k * exp (x ^ 2) / E x = W
  push_cast; ring

/-- **Rational solutions** [DLMF 32.8(iv)]. -/
theorem isP4Solution_rational :
    IsP4Solution 0 (-2) univ (fun x ↦ -2 * x) (fun _ ↦ -2) ∧
    IsP4Solution 0 (-2 / 9) univ (fun x ↦ -2 / 3 * x) (fun _ ↦ -2 / 3) ∧
    IsP4Solution 2 (-2) {0}ᶜ (fun x ↦ x⁻¹) (fun x ↦ -(x ^ 2)⁻¹) ∧
    IsP4Solution 1 (-8) {0}ᶜ (fun x ↦ -2 * x - x⁻¹) (fun x ↦ -2 + (x ^ 2)⁻¹) := by
  have hid : ∀ a x : ℂ, HasDerivAt (fun x : ℂ ↦ a * x) a x := fun a x ↦ by
    simpa using (hasDerivAt_id x).const_mul a
  have hsq : ∀ x : ℂ, x ≠ 0 → HasDerivAt (fun x : ℂ ↦ (x ^ 2)⁻¹) (-2 * (x ^ 3)⁻¹) x :=
    fun x hx ↦ by
      refine ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)).congr_deriv ?_
      push_cast; field_simp
  refine ⟨fun x _ ↦ ⟨hid _ x, 0, hasDerivAt_const _ _, by ring⟩,
    fun x _ ↦ ⟨hid _ x, 0, hasDerivAt_const _ _, by ring⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 : x ≠ 0 := hx
    refine ⟨hasDerivAt_inv hx0, _, (hsq x hx0).neg, ?_⟩
    field_simp; ring
  · have hx0 : x ≠ 0 := hx
    refine ⟨((hid _ x).sub (hasDerivAt_inv hx0)).congr_deriv (by ring), _,
      (hsq x hx0).const_add (-2), ?_⟩
    field_simp; ring

/-! ### The model problem -/

/-- `exp (iπ/4)`, the constant of the rotation `s = exp (iπ/4) x`. -/
noncomputable def pivRot : ℂ := exp (π / 4 * I)

theorem pivRot_sq : pivRot ^ 2 = I := exp_quarter_sq

theorem pivRot_ne_zero : pivRot ≠ 0 := exp_ne_zero _

variable {q : PIVParam} {U : Set ℂ} {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The model problem gives a solution of the system, in the variable `x = exp (-iπ/4) s`. -/
theorem piv_isPIVSystem (h : IsPIVFamily q U N Ψ C) :
    IsPIVSystem q.κ q.ν {x | pivRot * x ∈ U} (fun x ↦ pivRot * pivb C (pivRot * x))
      (fun x ↦ pivRot * pivc C (pivRot * x)) (fun x ↦ pivz q.κ C (pivRot * x))
      (fun x ↦ pivu C (pivRot * x)) fun x ↦ pivv C (pivRot * x) := by
  have hr := pivRot_sq
  have key : ∀ {f : ℂ → ℂ} {f' x : ℂ}, HasDerivAt f f' (pivRot * x) →
      HasDerivAt (fun x ↦ f (pivRot * x)) (f' * pivRot) x := fun {f f' x} hf ↦ by
    have h1 : HasDerivAt (fun x ↦ pivRot * x) pivRot x := by
      simpa using (hasDerivAt_id x).const_mul pivRot
    exact HasDerivAt.comp x hf h1
  constructor
  · refine fun x hx ↦ ((key (hasDerivAt_pivb h hx)).const_mul pivRot).congr_deriv ?_
    linear_combination (2 * I * (pivRot * x * pivb C (pivRot * x) - pivu C (pivRot * x))) * hr +
      2 * (pivRot * x * pivb C (pivRot * x) - pivu C (pivRot * x)) * I_sq
  · refine fun x hx ↦ ((key (hasDerivAt_pivc h hx)).const_mul pivRot).congr_deriv ?_
    linear_combination (-2 * I * (pivRot * x * pivc C (pivRot * x) - pivv C (pivRot * x))) * hr -
      2 * (pivRot * x * pivc C (pivRot * x) - pivv C (pivRot * x)) * I_sq
  · exact fun x hx ↦ (key (hasDerivAt_pivz h hx)).congr_deriv (by ring)
  · exact fun x hx ↦ (key (hasDerivAt_pivu h hx)).congr_deriv (by ring)
  · exact fun x hx ↦ (key (hasDerivAt_pivv h hx)).congr_deriv (by ring)
  · exact fun x hx ↦ piv_integral h hx
  · intro x _
    linear_combination pivb C (pivRot * x) * pivc C (pivRot * x) * hr +
      I * piv_integral' q.κ C (pivRot * x) + 2 * (pivz q.κ C (pivRot * x) + q.κ) * I_sq

/-- `w (x) = -2 exp (-iπ/4) u (s) / b (s)`, `s = exp (iπ/4) x`. -/
noncomputable def pivw (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (x : ℂ) : ℂ :=
  -2 * pivRot⁻¹ * (pivu C (pivRot * x) / pivb C (pivRot * x))

theorem pivw_eq (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (x : ℂ) :
    pivw C x = -2 * (pivu C (pivRot * x) / (pivRot * pivb C (pivRot * x))) := by
  rw [pivw, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- **The Painlevé IV equation**, where `b ≠ 0`, that is `p₁₂ ≠ 0`. -/
theorem piv_isP4Solution (h : IsPIVFamily q U N Ψ C) (hb : ∀ s ∈ U, C 1 s 0 1 ≠ 0) :
    IsP4Solution (2 * q.κ - 1) (-8 * q.ν ^ 2) {x | pivRot * x ∈ U} (pivw C) fun x ↦
      pivw C x ^ 2 + 2 * x * pivw C x + 4 * pivz q.κ C (pivRot * x) := by
  have h1 := (piv_isPIVSystem h).isP4Solution (fun x hx ↦ mul_ne_zero pivRot_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (hb _ hx)))
  simpa only [← pivw_eq] using h1

/-- `w = -2x - (d/dx p₁₂) / p₁₂`. -/
theorem pivw_eq_logDeriv (h : IsPIVFamily q U N Ψ C) (hx : pivRot * x ∈ U)
    (hb : C 1 (pivRot * x) 0 1 ≠ 0) : pivw C x =
      -2 * x - deriv (fun x ↦ C 1 (pivRot * x) 0 1) x / C 1 (pivRot * x) 0 1 := by
  have h0 : pivRot * (2 * I) ≠ 0 :=
    mul_ne_zero pivRot_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
  have e : (fun x ↦ pivRot * pivb C (pivRot * x)) =
      fun x ↦ pivRot * (2 * I) * C 1 (pivRot * x) 0 1 := by
    funext x; rw [pivb]; ring
  have h1 := (piv_isPIVSystem h).w_eq hx (mul_ne_zero pivRot_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hb))
  rw [pivw_eq, h1, e, deriv_const_mul_field, congrFun e x, mul_div_mul_left _ _ h0]

/-- **The tau function**: `σ = 2i exp (iπ/4) p₁₁` equals `b v + c u + 2x (z + κ)`, if the expansion
has one more term. The integration constant is zero. -/
theorem piv_sigma_eq (h : IsPIVFamily q U (N + 1) Ψ C) (hx : pivRot * x ∈ U) :
    2 * I * pivRot * C 1 (pivRot * x) 0 0 =
      pivRot * pivb C (pivRot * x) * pivv C (pivRot * x) +
        pivRot * pivc C (pivRot * x) * pivu C (pivRot * x) +
        2 * x * (pivz q.κ C (pivRot * x) + q.κ) := by
  have h1 := piv_p_eq h hx
  have hr := pivRot_sq
  rw [pivb, pivc, pivu, pivv, pivz]
  generalize C 1 (pivRot * x) 0 0 = p₁₁ at h1 ⊢
  generalize C 1 (pivRot * x) 0 1 = p₁₂ at h1 ⊢
  generalize C 1 (pivRot * x) 1 0 = p₂₁ at h1 ⊢
  generalize C 2 (pivRot * x) 0 1 = q₁₂ at h1 ⊢
  generalize C 2 (pivRot * x) 1 0 = q₂₁ at h1 ⊢
  linear_combination 2 * I * pivRot * h1 + 4 * x * p₁₂ * p₂₁ * I ^ 2 * hr +
    4 * x * p₁₂ * p₂₁ * I * I_sq

end RiemannHilbert
