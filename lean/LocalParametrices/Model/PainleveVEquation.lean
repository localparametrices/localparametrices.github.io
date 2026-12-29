module

public import LocalParametrices.Model.PainleveVLax

/-!
# The Painlevé V equation

The first part is about differential equations only.

* `IsP5Solution a b c d V y y'`: the fifth Painlevé equation [DLMF 32.2.5] without denominators;
  `IsP5Solution.eq_div` is the usual form.
* `IsPVSystem`: the equations for the entries of `A₋₁ = !![u₀, v₀; w₀, -u₀]` and
  `A₁ = !![u₁, v₁; w₁, -u₁]`, and their integrals. The constant `ε` is `2i` in the variable `s`
  and `1` in the variable `t = 2 i s` of Jimbo and Miwa; `IsPVSystem.comp_mul` changes the
  variable and `IsPVSystem.swap` exchanges the two poles.
* `IsPVSystem.isP5Solution`, `IsPVSystem.isP5Solution_inv`: `y = -v₀ / v₁` and `1 / y` solve
  Painlevé V.
* `IsPVSystem.hamilton`, `IsPVSystem.hamiltonian_eq`: the Hamiltonian form.
* `IsPVSystem.sigma_form`, `IsPVSystem.sigma_form_JMO`: the two quadratic equations of second
  order.

The second part applies this to the model problem: `IsPVFamily.isPVSystem`,
`IsPVFamily.sigma_form`, `IsPVFamily.sigma_form_JMMS`, `IsPVFamily.sigma_form_JMO`,
`IsPVFamily.isP5Solution`, `IsPVFamily.isP5Solution_inv`, `IsPVFamily.hamilton`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {ε β a₁ a₂ : ℂ} {V : Set ℂ} {u₀ v₀ w₀ u₁ v₁ w₁ : ℂ → ℂ} {x : ℂ}

/-- `y`, with derivative `y'`, solves the fifth Painlevé equation with the parameters
`a, b, c, d` on `V`, written without denominators. -/
def IsP5Solution (a b c d : ℂ) (V : Set ℂ) (y y' : ℂ → ℂ) : Prop :=
  ∀ x ∈ V, HasDerivAt y (y' x) x ∧ ∃ y₂, HasDerivAt y' y₂ x ∧
    2 * x ^ 2 * y x * (y x - 1) * y₂ = x ^ 2 * (3 * y x - 1) * y' x ^ 2 -
      2 * x * y x * (y x - 1) * y' x + 2 * (y x - 1) ^ 3 * (a * y x ^ 2 + b) +
      2 * c * x * y x ^ 2 * (y x - 1) + 2 * d * x ^ 2 * y x ^ 2 * (y x + 1)

/-- **The Painlevé V equation** [DLMF 32.2.5], where `x ≠ 0`, `y ≠ 0` and `y ≠ 1`. -/
theorem IsP5Solution.eq_div {a b c d : ℂ} {y y' : ℂ → ℂ} (h : IsP5Solution a b c d V y y')
    (hx : x ∈ V) (h0 : x ≠ 0) (hy : y x ≠ 0) (hy1 : y x ≠ 1) :
    deriv y' x = (1 / (2 * y x) + 1 / (y x - 1)) * y' x ^ 2 - y' x / x +
      (y x - 1) ^ 2 / x ^ 2 * (a * y x + b / y x) + c * y x / x +
      d * y x * (y x + 1) / (y x - 1) := by
  obtain ⟨-, y₂, h2, h3⟩ := h x hx
  have hy2 : y x - 1 ≠ 0 := sub_ne_zero.2 hy1
  rw [h2.deriv]
  field_simp
  linear_combination h3

theorem IsP5Solution.congr_deriv {a b c d : ℂ} {y y' : ℂ → ℂ} (h : IsP5Solution a b c d V y y')
    (hV : IsOpen V) : IsP5Solution a b c d V y (deriv y) := by
  intro x hx
  obtain ⟨h1, y₂, h2, h3⟩ := h x hx
  refine ⟨h1.differentiableAt.hasDerivAt, y₂, h2.congr_of_eventuallyEq ?_, by rwa [h1.deriv]⟩
  filter_upwards [hV.mem_nhds hx] with t ht using (h t ht).1.deriv

/-! ### The system -/

/-- The six equations and the three integrals for the entries of the two residues. -/
structure IsPVSystem (ε β a₁ a₂ : ℂ) (V : Set ℂ) (u₀ v₀ w₀ u₁ v₁ w₁ : ℂ → ℂ) : Prop where
  ne_zero : ∀ x ∈ V, x ≠ 0
  deriv_u₀ : ∀ x ∈ V, HasDerivAt u₀ ((v₁ x * w₀ x - v₀ x * w₁ x) / x) x
  deriv_v₀ : ∀ x ∈ V, HasDerivAt v₀ (-(ε / 2) * v₀ x - 2 * (v₀ x + v₁ x) * u₀ x / x) x
  deriv_w₀ : ∀ x ∈ V, HasDerivAt w₀ (ε / 2 * w₀ x + 2 * (w₀ x + w₁ x) * u₀ x / x) x
  deriv_u₁ : ∀ x ∈ V, HasDerivAt u₁ ((v₀ x * w₁ x - v₁ x * w₀ x) / x) x
  deriv_v₁ : ∀ x ∈ V, HasDerivAt v₁ (ε / 2 * v₁ x - 2 * (v₀ x + v₁ x) * u₁ x / x) x
  deriv_w₁ : ∀ x ∈ V, HasDerivAt w₁ (-(ε / 2) * w₁ x + 2 * (w₀ x + w₁ x) * u₁ x / x) x
  sum : ∀ x ∈ V, u₀ x + u₁ x = β
  integral₀ : ∀ x ∈ V, u₀ x ^ 2 + v₀ x * w₀ x = a₁ ^ 2
  integral₁ : ∀ x ∈ V, u₁ x ^ 2 + v₁ x * w₁ x = a₂ ^ 2

/-- The Hamiltonian of Painlevé V, for the coordinates `log y` and `P`. -/
noncomputable def pvHamiltonian (β a₁ a₂ y P t : ℂ) : ℂ :=
  ((y - 1) ^ 2 / y * P ^ 2 - t * P - β * t * y / (y - 1) - y * a₂ ^ 2 - a₁ ^ 2 / y + a₁ ^ 2 +
    a₂ ^ 2 - β ^ 2) / t

/-- The partial derivatives of the Hamiltonian. -/
theorem hasDerivAt_pvHamiltonian (β a₁ a₂ : ℂ) {y P t : ℂ} (hy : y ≠ 0) (hy1 : y ≠ 1) :
    HasDerivAt (fun P ↦ pvHamiltonian β a₁ a₂ y P t) ((2 * (y - 1) ^ 2 / y * P - t) / t) P ∧
      HasDerivAt (fun y ↦ pvHamiltonian β a₁ a₂ y P t)
        (((1 - 1 / y ^ 2) * P ^ 2 + β * t / (y - 1) ^ 2 - a₂ ^ 2 + a₁ ^ 2 / y ^ 2) / t) y := by
  have hy2 : y - 1 ≠ 0 := sub_ne_zero.2 hy1
  unfold pvHamiltonian
  constructor
  · have h1 := ((hasDerivAt_pow 2 P).const_mul ((y - 1) ^ 2 / y)).fun_sub
      ((hasDerivAt_id' P).const_mul t)
    refine (((((((h1.sub_const (β * t * y / (y - 1))).sub_const (y * a₂ ^ 2)).sub_const
      (a₁ ^ 2 / y)).add_const (a₁ ^ 2)).add_const (a₂ ^ 2)).sub_const
      (β ^ 2)).div_const t).congr_deriv ?_
    push_cast; ring
  · have h1 := (hasDerivAt_id' y).sub_const 1
    have h2 := ((h1.fun_pow 2).fun_div (hasDerivAt_id' y) hy).mul_const (P ^ 2)
    have h3 := ((hasDerivAt_id' y).const_mul (β * t)).fun_div h1 hy2
    have h4 := (hasDerivAt_const y (a₁ ^ 2)).fun_div (hasDerivAt_id' y) hy
    refine ((((((((h2.sub_const (t * P)).fun_sub h3).fun_sub
      ((hasDerivAt_id' y).mul_const (a₂ ^ 2))).fun_sub h4).add_const (a₁ ^ 2)).add_const
      (a₂ ^ 2)).sub_const (β ^ 2)).div_const t).congr_deriv ?_
    push_cast
    congr 1
    field_simp
    ring

namespace IsPVSystem

/-- Exchange of the two poles. -/
theorem swap (h : IsPVSystem ε β a₁ a₂ V u₀ v₀ w₀ u₁ v₁ w₁) :
    IsPVSystem (-ε) β a₂ a₁ V u₁ v₁ w₁ u₀ v₀ w₀ where
  ne_zero := h.ne_zero
  deriv_u₀ := h.deriv_u₁
  deriv_v₀ x hx := (h.deriv_v₁ x hx).congr_deriv (by ring)
  deriv_w₀ x hx := (h.deriv_w₁ x hx).congr_deriv (by ring)
  deriv_u₁ := h.deriv_u₀
  deriv_v₁ x hx := (h.deriv_v₀ x hx).congr_deriv (by ring)
  deriv_w₁ x hx := (h.deriv_w₀ x hx).congr_deriv (by ring)
  sum x hx := by rw [add_comm, h.sum x hx]
  integral₀ := h.integral₁
  integral₁ := h.integral₀

/-- Change of the variable. -/
theorem comp_mul (h : IsPVSystem ε β a₁ a₂ V u₀ v₀ w₀ u₁ v₁ w₁) {c : ℂ} (hc : c ≠ 0) :
    IsPVSystem (c * ε) β a₁ a₂ {t | c * t ∈ V} (fun t ↦ u₀ (c * t)) (fun t ↦ v₀ (c * t))
      (fun t ↦ w₀ (c * t)) (fun t ↦ u₁ (c * t)) (fun t ↦ v₁ (c * t)) fun t ↦ w₁ (c * t) := by
  have h0 : ∀ t, c * t ∈ V → t ≠ 0 := fun t ht e ↦ h.ne_zero _ ht (by rw [e, mul_zero])
  have hd : ∀ {f : ℂ → ℂ} {f' g : ℂ} {t : ℂ}, HasDerivAt f f' (c * t) → f' * c = g →
      HasDerivAt (fun t ↦ f (c * t)) g t := fun {f f' g t} hf e ↦ by
    have h1 : HasDerivAt (fun t ↦ c * t) c t := by simpa using (hasDerivAt_id' t).const_mul c
    exact (hf.comp t h1).congr_deriv e
  constructor
  · exact h0
  · exact fun t ht ↦ hd (h.deriv_u₀ _ ht) (by have := h0 t ht; field_simp)
  · exact fun t ht ↦ hd (h.deriv_v₀ _ ht) (by have := h0 t ht; field_simp)
  · exact fun t ht ↦ hd (h.deriv_w₀ _ ht) (by have := h0 t ht; field_simp)
  · exact fun t ht ↦ hd (h.deriv_u₁ _ ht) (by have := h0 t ht; field_simp)
  · exact fun t ht ↦ hd (h.deriv_v₁ _ ht) (by have := h0 t ht; field_simp)
  · exact fun t ht ↦ hd (h.deriv_w₁ _ ht) (by have := h0 t ht; field_simp)
  · exact fun t ht ↦ h.sum _ ht
  · exact fun t ht ↦ h.integral₀ _ ht
  · exact fun t ht ↦ h.integral₁ _ ht

section

variable (h : IsPVSystem ε β a₁ a₂ V u₀ v₀ w₀ u₁ v₁ w₁)
include h

/-- `y' = -ε y - 2 (y - 1) (u₀ + y u₁) / x` for `y = -v₀ / v₁`. -/
theorem hasDerivAt_y (hx : x ∈ V) (hv : v₁ x ≠ 0) :
    HasDerivAt (fun x ↦ -(v₀ x / v₁ x)) (-ε * -(v₀ x / v₁ x) -
      2 * (-(v₀ x / v₁ x) - 1) * (u₀ x + -(v₀ x / v₁ x) * u₁ x) / x) x := by
  have h0 := h.ne_zero x hx
  refine ((h.deriv_v₀ x hx).div (h.deriv_v₁ x hx) hv).neg.congr_deriv ?_
  field_simp
  ring

/-- `x y u₀' = y² (a₂² - u₁²) - (a₁² - u₀²)`. -/
theorem y_mul_deriv_u₀ (hx : x ∈ V) (hv : v₁ x ≠ 0) :
    -(v₀ x / v₁ x) * (v₁ x * w₀ x - v₀ x * w₁ x) =
      (-(v₀ x / v₁ x)) ^ 2 * (a₂ ^ 2 - u₁ x ^ 2) - (a₁ ^ 2 - u₀ x ^ 2) := by
  rw [← h.integral₀ x hx, ← h.integral₁ x hx]
  field_simp
  ring

/-- **The Painlevé V equation** for `y = -v₀ / v₁`. -/
theorem isP5Solution (hv : ∀ x ∈ V, v₁ x ≠ 0) :
    IsP5Solution (2 * a₂ ^ 2) (-2 * a₁ ^ 2) (-(ε * (1 + 2 * β))) (-(ε ^ 2 / 2)) V
      (fun x ↦ -(v₀ x / v₁ x)) fun x ↦ -ε * -(v₀ x / v₁ x) -
        2 * (-(v₀ x / v₁ x) - 1) * (u₀ x + -(v₀ x / v₁ x) * u₁ x) / x := by
  intro x hx
  have h0 := h.ne_zero x hx
  have h1 := h.hasDerivAt_y hx (hv x hx)
  have h2 := h.y_mul_deriv_u₀ hx (hv x hx)
  have h3 := h.sum x hx
  have h4 := (h.deriv_u₀ x hx).add (h1.mul (h.deriv_u₁ x hx))
  refine ⟨h1, _, (h1.const_mul (-ε)).sub ((((h1.sub_const 1).const_mul 2).mul h4).div
    (hasDerivAt_id' x) h0), ?_⟩
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [show v₀ x * w₁ x - v₁ x * w₀ x = -(v₁ x * w₀ x - v₀ x * w₁ x) by ring]
  generalize v₁ x * w₀ x - v₀ x * w₁ x = R at h2 ⊢
  generalize -(v₀ x / v₁ x) = y at h2 ⊢
  obtain rfl : β = u₀ x + u₁ x := h3.symm
  generalize u₀ x = p at h2 ⊢
  generalize u₁ x = q at h2 ⊢
  field_simp
  linear_combination 4 * (y - 1) ^ 3 * h2

/-- **The Painlevé V equation** for the reciprocal `-v₁ / v₀`. -/
theorem isP5Solution_inv (hv : ∀ x ∈ V, v₀ x ≠ 0) :
    IsP5Solution (2 * a₁ ^ 2) (-2 * a₂ ^ 2) (ε * (1 + 2 * β)) (-(ε ^ 2 / 2)) V
      (fun x ↦ -(v₁ x / v₀ x)) fun x ↦ ε * -(v₁ x / v₀ x) -
        2 * (-(v₁ x / v₀ x) - 1) * (u₁ x + -(v₁ x / v₀ x) * u₀ x) / x := by
  have h1 := h.swap.isP5Solution hv
  simpa only [neg_neg, neg_mul, neg_sq] using h1

/-! ### The function `σ` -/

/-- `σ' = (ε / 2) (u₁ - u₀)` for `σ = (ε / 2) x (u₁ - u₀) + (v₀ + v₁) (w₀ + w₁)`. -/
theorem hasDerivAt_sigma (hx : x ∈ V) :
    HasDerivAt (fun x ↦ ε / 2 * x * (u₁ x - u₀ x) + (v₀ x + v₁ x) * (w₀ x + w₁ x))
      (ε / 2 * (u₁ x - u₀ x)) x := by
  have h0 := h.ne_zero x hx
  refine (((((hasDerivAt_id' x).const_mul (ε / 2)).mul
    ((h.deriv_u₁ x hx).sub (h.deriv_u₀ x hx))).add
    (((h.deriv_v₀ x hx).add (h.deriv_v₁ x hx)).mul
      ((h.deriv_w₀ x hx).add (h.deriv_w₁ x hx))))).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

/-- `x σ'' = -ε (v₁ w₀ - v₀ w₁)`. -/
theorem hasDerivAt_deriv_sigma (hx : x ∈ V) :
    HasDerivAt (fun x ↦ ε / 2 * (u₁ x - u₀ x)) (-ε * (v₁ x * w₀ x - v₀ x * w₁ x) / x) x := by
  refine (((h.deriv_u₁ x hx).sub (h.deriv_u₀ x hx)).const_mul (ε / 2)).congr_deriv ?_
  ring

end

/-- The `σ`-form of Painlevé V, for `ε = 2 i`. -/
theorem sigma_form (h : IsPVSystem (2 * I) β a₁ a₂ V u₀ v₀ w₀ u₁ v₁ w₁) (hx : x ∈ V) {σ σ' σ₂ : ℂ}
    (hσ : σ = 2 * I / 2 * x * (u₁ x - u₀ x) + (v₀ x + v₁ x) * (w₀ x + w₁ x))
    (hσ' : σ' = 2 * I / 2 * (u₁ x - u₀ x))
    (hσ₂ : σ₂ = -(2 * I) * (v₁ x * w₀ x - v₀ x * w₁ x) / x) :
    (x * σ₂) ^ 2 = ((σ' - I * β) ^ 2 + 4 * a₁ ^ 2) * ((σ' + I * β) ^ 2 + 4 * a₂ ^ 2) -
      (2 * (σ - x * σ') - σ' ^ 2 + β ^ 2 - 2 * a₁ ^ 2 - 2 * a₂ ^ 2) ^ 2 := by
  have h0 := h.ne_zero x hx
  have h1 : (x * σ₂) ^ 2 = -4 * (v₁ x * w₀ x - v₀ x * w₁ x) ^ 2 := by
    rw [hσ₂, mul_div_cancel₀ _ h0, mul_pow, neg_sq, mul_pow, I_sq]; ring
  have h2 : (σ' - I * β) ^ 2 + 4 * a₁ ^ 2 = 4 * (v₀ x * w₀ x) := by
    rw [hσ', ← h.sum x hx, ← h.integral₀ x hx]; linear_combination 4 * u₀ x ^ 2 * I_sq
  have h3 : (σ' + I * β) ^ 2 + 4 * a₂ ^ 2 = 4 * (v₁ x * w₁ x) := by
    rw [hσ', ← h.sum x hx, ← h.integral₁ x hx]; linear_combination 4 * u₁ x ^ 2 * I_sq
  have h4 : 2 * (σ - x * σ') - σ' ^ 2 + β ^ 2 - 2 * a₁ ^ 2 - 2 * a₂ ^ 2 =
      2 * (v₀ x * w₁ x + v₁ x * w₀ x) := by
    rw [hσ, hσ', ← h.sum x hx, ← h.integral₀ x hx, ← h.integral₁ x hx]
    linear_combination (-(u₁ x - u₀ x) ^ 2) * I_sq
  rw [h1, h2, h3, h4]
  ring

/-- The `σ`-form of Jimbo, Miwa and Okamoto, for `ε = 1`. Here `σ` is the function above plus
`(a₁ - β / 2) t + (β - a₁)² - a₂²`. -/
theorem sigma_form_JMO (h : IsPVSystem 1 β a₁ a₂ V u₀ v₀ w₀ u₁ v₁ w₁) (hx : x ∈ V) {σ σ' σ₂ : ℂ}
    (hσ : σ = 1 / 2 * x * (u₁ x - u₀ x) + (v₀ x + v₁ x) * (w₀ x + w₁ x) + (a₁ - β / 2) * x +
      (β - a₁) ^ 2 - a₂ ^ 2)
    (hσ' : σ' = 1 / 2 * (u₁ x - u₀ x) + (a₁ - β / 2))
    (hσ₂ : σ₂ = -1 * (v₁ x * w₀ x - v₀ x * w₁ x) / x) :
    (x * σ₂) ^ 2 = (σ - x * σ' + 2 * σ' ^ 2 +
        (0 + -2 * a₁ + (β - a₁ + a₂) + (β - a₁ - a₂)) * σ') ^ 2 -
      4 * ((σ' + 0) * (σ' + -2 * a₁) * (σ' + (β - a₁ + a₂)) * (σ' + (β - a₁ - a₂))) := by
  have h0 := h.ne_zero x hx
  have h1 : x * σ₂ = -(v₁ x * w₀ x - v₀ x * w₁ x) := by
    rw [hσ₂, mul_div_cancel₀ _ h0]; ring
  have h2 : (σ' + 0) * (σ' + -2 * a₁) = -(v₀ x * w₀ x) := by
    rw [hσ', ← h.sum x hx]; linear_combination h.integral₀ x hx
  have h3 : (σ' + (β - a₁ + a₂)) * (σ' + (β - a₁ - a₂)) = -(v₁ x * w₁ x) := by
    rw [hσ', ← h.sum x hx]; linear_combination h.integral₁ x hx
  have h4 : σ - x * σ' + 2 * σ' ^ 2 + (0 + -2 * a₁ + (β - a₁ + a₂) + (β - a₁ - a₂)) * σ' =
      v₀ x * w₁ x + v₁ x * w₀ x := by
    rw [hσ, hσ', ← h.sum x hx]
    linear_combination h.integral₀ x hx + h.integral₁ x hx
  rw [h1, h4, mul_assoc ((σ' + 0) * (σ' + -2 * a₁)), h2, h3]
  ring

/-! ### The Hamiltonian -/

/-- **Hamilton's equations** `(log y)' = ∂H/∂P`, `P' = -y ∂H/∂y`, for `y = -v₀ / v₁` and
`P = u₀ - β y / (y - 1)`. -/
theorem hamilton (h : IsPVSystem 1 β a₁ a₂ V u₀ v₀ w₀ u₁ v₁ w₁) {y P : ℂ → ℂ}
    (hy : y = fun x ↦ -(v₀ x / v₁ x)) (hP : P = fun x ↦ u₀ x - β * y x / (y x - 1)) (hx : x ∈ V)
    (hv₀ : v₀ x ≠ 0) (hv₁ : v₁ x ≠ 0) (hv : v₀ x + v₁ x ≠ 0) :
    HasDerivAt y (y x * deriv (fun P ↦ pvHamiltonian β a₁ a₂ (y x) P x) (P x)) x ∧
      HasDerivAt P (-(y x * deriv (fun y ↦ pvHamiltonian β a₁ a₂ y (P x) x) (y x))) x := by
  have h0 := h.ne_zero x hx
  have hy0 : y x ≠ 0 := by rw [hy]; exact neg_ne_zero.2 (div_ne_zero hv₀ hv₁)
  have hy1 : y x - 1 ≠ 0 := by
    have : y x - 1 = -((v₀ x + v₁ x) / v₁ x) := by rw [hy]; field_simp; ring
    rw [this]; exact neg_ne_zero.2 (div_ne_zero hv hv₁)
  obtain ⟨h1, h2⟩ := hasDerivAt_pvHamiltonian β a₁ a₂ (P := P x) (t := x) hy0 (sub_ne_zero.1 hy1)
  rw [h1.deriv, h2.deriv]
  have h3 : HasDerivAt y (-1 * y x - 2 * (y x - 1) * (u₀ x + y x * u₁ x) / x) x := by
    subst hy; exact h.hasDerivAt_y hx hv₁
  have h4 : y x * (v₁ x * w₀ x - v₀ x * w₁ x) =
      y x ^ 2 * (a₂ ^ 2 - u₁ x ^ 2) - (a₁ ^ 2 - u₀ x ^ 2) := by
    subst hy; exact h.y_mul_deriv_u₀ hx hv₁
  have h5 : P x = u₀ x - β * y x / (y x - 1) := by rw [hP]
  have h6 := h.sum x hx
  have h7 : HasDerivAt P ((v₁ x * w₀ x - v₀ x * w₁ x) / x - (β * (-1 * y x -
      2 * (y x - 1) * (u₀ x + y x * u₁ x) / x) * (y x - 1) - β * y x * (-1 * y x -
      2 * (y x - 1) * (u₀ x + y x * u₁ x) / x)) / (y x - 1) ^ 2) x := by
    rw [hP]; exact (h.deriv_u₀ x hx).sub ((h3.const_mul β).div (h3.sub_const 1) hy1)
  rw [h5]
  generalize v₁ x * w₀ x - v₀ x * w₁ x = R at h4 h7
  subst h6
  constructor
  · refine h3.congr_deriv ?_
    field_simp
    ring
  · refine h7.congr_deriv ?_
    have h8 : R = (y x ^ 2 * (a₂ ^ 2 - u₁ x ^ 2) - (a₁ ^ 2 - u₀ x ^ 2)) / y x := by
      rw [← h4]; field_simp
    rw [h8]
    field_simp
    ring

/-- The value of the Hamiltonian: `σ = t H + β t / 2`. -/
theorem hamiltonian_eq (h : IsPVSystem 1 β a₁ a₂ V u₀ v₀ w₀ u₁ v₁ w₁) {y P : ℂ → ℂ}
    (hy : y = fun x ↦ -(v₀ x / v₁ x)) (hP : P = fun x ↦ u₀ x - β * y x / (y x - 1)) (hx : x ∈ V)
    (hv₀ : v₀ x ≠ 0) (hv₁ : v₁ x ≠ 0) (hv : v₀ x + v₁ x ≠ 0) :
    1 / 2 * x * (u₁ x - u₀ x) + (v₀ x + v₁ x) * (w₀ x + w₁ x) =
      x * pvHamiltonian β a₁ a₂ (y x) (P x) x + β / 2 * x := by
  have h0 := h.ne_zero x hx
  have h1 : y x = -(v₀ x / v₁ x) := by rw [hy]
  have h2 : y x - 1 = -((v₀ x + v₁ x) / v₁ x) := by rw [h1]; field_simp; ring
  have h5 : P x = u₀ x - β * y x / (y x - 1) := by rw [hP]
  rw [pvHamiltonian, h5, h2, h1, ← h.sum x hx, ← h.integral₀ x hx, ← h.integral₁ x hx]
  field_simp
  ring

end IsPVSystem

/-! ### The model problem -/

variable {q : PVParam} {s t : ℂ} {U : Set ℂ} {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The function `σ = -i s (Ψ₁)₁₁`. -/
noncomputable def pvSigma (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ :=
  -(I * s * C 1 s 0 0)

/-- The function `y = -v₀ / v₁`, where `v₀` and `v₁` are the upper right entries of `A₋₁` and
`A₁`. -/
noncomputable def pvY (β : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ :=
  -(pvALeft β C s 0 1 / pvARight β C s 0 1)

theorem pvB₀_apply (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    pvB₀ C s 0 0 = 0 ∧ pvB₀ C s 1 1 = 0 ∧ pvB₀ C s 0 1 = -(I * C 1 s 0 1) ∧
      pvB₀ C s 1 0 = I * C 1 s 1 0 := by
  rw [pvB₀, Matrix.eta_fin_two (C 1 s)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pvLead] <;> ring

/-- `σ = i s (A₁ - A₋₁)₁₁ + (A₋₁ + A₁)₁₂ (A₋₁ + A₁)₂₁`. -/
theorem pvSigma_eq (β : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : pvSigma C s =
    2 * I / 2 * s * (pvARight β C s 0 0 - pvALeft β C s 0 0) +
      (pvALeft β C s 0 1 + pvARight β C s 0 1) *
        (pvALeft β C s 1 0 + pvARight β C s 1 0) := by
  have h1 := pvSum_eq β C s
  have h2 := congrFun (congrFun h1 0) 1
  have h3 := congrFun (congrFun h1 1) 0
  have h4 := congrFun (congrFun (pvDiff_eq β C s) 0) 0
  obtain ⟨e1, e2, e3, e4⟩ := pvB₀_apply C s
  have h5 : pvSum β C s = pvExp β + s • pvB₀ C s := by rw [pvSum, pvB₀]
  simp only [pvDiff, h5, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, pvExp, pvLead, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, e1, e3,
    e4] at h2 h3 h4
  rw [h2, h3, h4, pvSigma]
  ring

namespace IsPVFamily

variable (h : IsPVFamily q U N Ψ C)
include h

/-- The entries of `A₋₁` and `A₁` solve the system, in the variable `s`. -/
theorem isPVSystem : IsPVSystem (2 * I) q.β q.α₁ q.α₂ U
    (fun s ↦ pvALeft q.β C s 0 0) (fun s ↦ pvALeft q.β C s 0 1) (fun s ↦ pvALeft q.β C s 1 0)
    (fun s ↦ pvARight q.β C s 0 0) (fun s ↦ pvARight q.β C s 0 1)
    fun s ↦ pvARight q.β C s 1 0 := by
  have hb : ∀ s ∈ U, pvB₀ C s 0 1 = (pvALeft q.β C s 0 1 + pvARight q.β C s 0 1) / s ∧
      pvB₀ C s 1 0 = (pvALeft q.β C s 1 0 + pvARight q.β C s 1 0) / s := fun s hs ↦ by
    have h0 := h.ne_zero hs
    have h1 := pvSum_eq q.β C s
    have h2 := congrFun (congrFun h1 0) 1
    have h3 := congrFun (congrFun h1 1) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, pvExp, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      zero_add] at h2 h3
    rw [h2, h3]
    constructor <;> field_simp
  have hl : ∀ s ∈ U, ∀ i j, HasDerivAt (fun s ↦ pvALeft q.β C s i j)
      (((pvB₀ C s - pvLead) * pvALeft q.β C s - pvALeft q.β C s * (pvB₀ C s - pvLead)) i j) s :=
    fun s hs i j ↦ hasDerivAt_entry (h.hasDerivAt_ALeft hs) i j
  have hr : ∀ s ∈ U, ∀ i j, HasDerivAt (fun s ↦ pvARight q.β C s i j)
      (((pvB₀ C s + pvLead) * pvARight q.β C s - pvARight q.β C s * (pvB₀ C s + pvLead)) i j) s :=
    fun s hs i j ↦ hasDerivAt_entry (h.hasDerivAt_ARight hs) i j
  constructor
  · exact fun s hs ↦ h.ne_zero hs
  · refine fun s hs ↦ (hl s hs 0 0).congr_deriv ?_
    obtain ⟨e1, -, -, -⟩ := pvB₀_apply C s
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, e1, (hb s hs).1, (hb s hs).2,
      pvLead, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  · refine fun s hs ↦ (hl s hs 0 1).congr_deriv ?_
    obtain ⟨e1, e2, -, -⟩ := pvB₀_apply C s
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, (hb s hs).1,
      h.trace_ALeft hs, pvLead, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · refine fun s hs ↦ (hl s hs 1 0).congr_deriv ?_
    obtain ⟨e1, e2, -, -⟩ := pvB₀_apply C s
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, (hb s hs).2,
      h.trace_ALeft hs, pvLead, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · refine fun s hs ↦ (hr s hs 0 0).congr_deriv ?_
    obtain ⟨e1, -, -, -⟩ := pvB₀_apply C s
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, e1,
      (hb s hs).1, (hb s hs).2, pvLead, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · refine fun s hs ↦ (hr s hs 0 1).congr_deriv ?_
    obtain ⟨e1, e2, -, -⟩ := pvB₀_apply C s
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, e1, e2,
      (hb s hs).1, h.trace_ARight hs, pvLead, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · refine fun s hs ↦ (hr s hs 1 0).congr_deriv ?_
    obtain ⟨e1, e2, -, -⟩ := pvB₀_apply C s
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, e1, e2,
      (hb s hs).2, h.trace_ARight hs, pvLead, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · intro s hs
    have h1 := congrFun (congrFun (pvSum_eq q.β C s) 0) 0
    simpa [pvExp, (pvB₀_apply C s).1] using h1
  · intro s hs
    have h1 := h.det_ALeft hs
    rw [Matrix.det_fin_two, h.trace_ALeft hs] at h1
    linear_combination -h1
  · intro s hs
    have h1 := h.det_ARight hs
    rw [Matrix.det_fin_two, h.trace_ARight hs] at h1
    linear_combination -h1

private theorem sigma_eventuallyEq (hs : s ∈ U) : pvSigma C =ᶠ[𝓝 s] fun s ↦
    2 * I / 2 * s * (pvARight q.β C s 0 0 - pvALeft q.β C s 0 0) +
      (pvALeft q.β C s 0 1 + pvARight q.β C s 0 1) *
        (pvALeft q.β C s 1 0 + pvARight q.β C s 1 0) := by
  filter_upwards [h.isOpen.mem_nhds hs] with t ht using pvSigma_eq q.β C t

/-- `σ' = i (A₁ - A₋₁)₁₁`. -/
theorem hasDerivAt_sigma (hs : s ∈ U) : HasDerivAt (pvSigma C)
    (I * (pvARight q.β C s 0 0 - pvALeft q.β C s 0 0)) s :=
  ((h.isPVSystem.hasDerivAt_sigma hs).congr_of_eventuallyEq (h.sigma_eventuallyEq hs)).congr_deriv
    (by ring)

theorem hasDerivAt_deriv_sigma (hs : s ∈ U) : HasDerivAt (deriv (pvSigma C))
    (-(2 * I) * (pvARight q.β C s 0 1 * pvALeft q.β C s 1 0 -
      pvALeft q.β C s 0 1 * pvARight q.β C s 1 0) / s) s := by
  refine (h.isPVSystem.hasDerivAt_deriv_sigma hs).congr_of_eventuallyEq ?_
  filter_upwards [h.isOpen.mem_nhds hs] with t ht
  rw [(h.hasDerivAt_sigma ht).deriv]; ring

/-- `σ = s σ' + tr (A₋₁ A₁) + α₁² + α₂² - β²`. -/
theorem sigma_eq_trace (hs : s ∈ U) : pvSigma C s = s * deriv (pvSigma C) s +
    (pvALeft q.β C s * pvARight q.β C s).trace + q.α₁ ^ 2 + q.α₂ ^ 2 - q.β ^ 2 := by
  have h1 := h.isPVSystem.sum s hs
  have h2 := h.isPVSystem.integral₀ s hs
  have h3 := h.isPVSystem.integral₁ s hs
  rw [pvSigma_eq q.β, (h.hasDerivAt_sigma hs).deriv, Matrix.trace_fin_two, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h.trace_ALeft hs, h.trace_ARight hs]
  linear_combination h2 + h3 -
    (pvALeft q.β C s 0 0 + pvARight q.β C s 0 0 + q.β) * h1

/-- Since `A = (i s / 2) σ₃ + (A₋₁ + A₁) / ζ + (A₁ - A₋₁) / ζ² + O(ζ⁻³)`, the left side is the
coefficient of `ζ⁻²` in `tr A² / 2`. It is `σ + β²`. -/
theorem trace_coeff (hs : s ∈ U) :
    ((pvALeft q.β C s + pvARight q.β C s) * (pvALeft q.β C s + pvARight q.β C s)).trace / 2 +
      (s • pvLead * (pvARight q.β C s - pvALeft q.β C s)).trace = pvSigma C s + q.β ^ 2 := by
  have h1 := h.isPVSystem.sum s hs
  rw [pvSigma_eq q.β]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, pvLead, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
    h.trace_ALeft hs, h.trace_ARight hs]
  linear_combination (pvALeft q.β C s 0 0 + pvARight q.β C s 0 0 + q.β) * h1

/-- **The `σ`-form of Painlevé V.** -/
theorem sigma_form (hs : s ∈ U) : (s * deriv (deriv (pvSigma C)) s) ^ 2 =
    ((deriv (pvSigma C) s - I * q.β) ^ 2 + 4 * q.α₁ ^ 2) *
        ((deriv (pvSigma C) s + I * q.β) ^ 2 + 4 * q.α₂ ^ 2) -
      (2 * (pvSigma C s - s * deriv (pvSigma C) s) - deriv (pvSigma C) s ^ 2 + q.β ^ 2 -
        2 * q.α₁ ^ 2 - 2 * q.α₂ ^ 2) ^ 2 :=
  h.isPVSystem.sigma_form hs (pvSigma_eq q.β C s)
    (by rw [(h.hasDerivAt_sigma hs).deriv]; ring) (h.hasDerivAt_deriv_sigma hs).deriv

/-- **The equation of Jimbo, Miwa, Môri and Sato** for the sine kernel: the case
`α₁ = α₂ = β = 0`. -/
theorem sigma_form_JMMS (h1 : q.α₁ = 0) (h2 : q.α₂ = 0) (h3 : q.β = 0) (hs : s ∈ U) :
    (s * deriv (deriv (pvSigma C)) s) ^ 2 + 4 * (s * deriv (pvSigma C) s - pvSigma C s) *
      (s * deriv (pvSigma C) s - pvSigma C s + deriv (pvSigma C) s ^ 2) = 0 := by
  rw [h.sigma_form hs, h1, h2, h3]; ring

/-! ### The variable `t = 2 i s` -/

omit h in
private theorem scale_ne : -(I / 2) ≠ 0 := by simp

/-- The system in the variable `t = 2 i s`. -/
theorem isPVSystem_JM : IsPVSystem 1 q.β q.α₁ q.α₂ {t | -(I / 2) * t ∈ U}
    (fun t ↦ pvALeft q.β C (-(I / 2) * t) 0 0) (fun t ↦ pvALeft q.β C (-(I / 2) * t) 0 1)
    (fun t ↦ pvALeft q.β C (-(I / 2) * t) 1 0) (fun t ↦ pvARight q.β C (-(I / 2) * t) 0 0)
    (fun t ↦ pvARight q.β C (-(I / 2) * t) 0 1) fun t ↦ pvARight q.β C (-(I / 2) * t) 1 0 := by
  have h1 := h.isPVSystem.comp_mul (c := -(I / 2)) scale_ne
  rwa [show -(I / 2) * (2 * I) = 1 by linear_combination -I_sq] at h1

/-- **The Painlevé V equation** for `y (t) = -v₀ / v₁` at `s = -i t / 2`, with parameters
`2 α₂²`, `-2 α₁²`, `-(1 + 2 β)`, `-1/2`. -/
theorem isP5Solution (hv : ∀ s ∈ U, pvARight q.β C s 0 1 ≠ 0) :
    IsP5Solution (2 * q.α₂ ^ 2) (-2 * q.α₁ ^ 2) (-(1 + 2 * q.β)) (-(1 / 2))
      {t | -(I / 2) * t ∈ U} (fun t ↦ pvY q.β C (-(I / 2) * t))
      (deriv fun t ↦ pvY q.β C (-(I / 2) * t)) := by
  have hU : IsOpen {t | -(I / 2) * t ∈ U} := h.isOpen.preimage (by fun_prop)
  have h1 := h.isPVSystem_JM.isP5Solution fun t ht ↦ hv _ ht
  simp only [one_mul, one_pow] at h1
  exact h1.congr_deriv hU

/-- **The Painlevé V equation** for `1 / y`, with parameters `2 α₁²`, `-2 α₂²`, `1 + 2 β`,
`-1/2`. -/
theorem isP5Solution_inv (hv : ∀ s ∈ U, pvALeft q.β C s 0 1 ≠ 0) :
    IsP5Solution (2 * q.α₁ ^ 2) (-2 * q.α₂ ^ 2) (1 + 2 * q.β) (-(1 / 2))
      {t | -(I / 2) * t ∈ U} (fun t ↦ (pvY q.β C (-(I / 2) * t))⁻¹)
      (deriv fun t ↦ (pvY q.β C (-(I / 2) * t))⁻¹) := by
  have hU : IsOpen {t | -(I / 2) * t ∈ U} := h.isOpen.preimage (by fun_prop)
  have h1 := h.isPVSystem_JM.isP5Solution_inv fun t ht ↦ hv _ ht
  simp only [one_mul, one_pow] at h1
  have h2 : (fun t ↦ (pvY q.β C (-(I / 2) * t))⁻¹) = fun t ↦
      -(pvARight q.β C (-(I / 2) * t) 0 1 / pvALeft q.β C (-(I / 2) * t) 0 1) := by
    funext t; rw [pvY, inv_neg, inv_div]
  rw [h2]
  exact h1.congr_deriv hU

/-- **Hamilton's equations** for `log y` and `P = u₀ - β y / (y - 1)`, in the variable `t`. -/
theorem hamilton {y P : ℂ → ℂ} (hy : y = fun t ↦ pvY q.β C (-(I / 2) * t))
    (hP : P = fun t ↦ pvALeft q.β C (-(I / 2) * t) 0 0 - q.β * y t / (y t - 1))
    (ht : -(I / 2) * t ∈ U) (hv₀ : pvALeft q.β C (-(I / 2) * t) 0 1 ≠ 0)
    (hv₁ : pvARight q.β C (-(I / 2) * t) 0 1 ≠ 0)
    (hv : pvALeft q.β C (-(I / 2) * t) 0 1 + pvARight q.β C (-(I / 2) * t) 0 1 ≠ 0) :
    HasDerivAt y (y t * deriv (fun P ↦ pvHamiltonian q.β q.α₁ q.α₂ (y t) P t) (P t)) t ∧
      HasDerivAt P (-(y t * deriv (fun y ↦ pvHamiltonian q.β q.α₁ q.α₂ y (P t) t) (y t))) t :=
  h.isPVSystem_JM.hamilton hy hP ht hv₀ hv₁ hv

omit h in
private theorem sigma_eq_JM (q : PVParam) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    pvSigma C (-(I / 2) * t) =
    1 / 2 * t * (pvARight q.β C (-(I / 2) * t) 0 0 - pvALeft q.β C (-(I / 2) * t) 0 0) +
      (pvALeft q.β C (-(I / 2) * t) 0 1 + pvARight q.β C (-(I / 2) * t) 0 1) *
        (pvALeft q.β C (-(I / 2) * t) 1 0 + pvARight q.β C (-(I / 2) * t) 1 0) := by
  rw [pvSigma_eq q.β]
  linear_combination (-(1 / 2) * t * (pvARight q.β C (-(I / 2) * t) 0 0 -
    pvALeft q.β C (-(I / 2) * t) 0 0)) * I_sq

/-- `σ = t H + β t / 2`. -/
theorem hamiltonian_eq {y P : ℂ → ℂ} (hy : y = fun t ↦ pvY q.β C (-(I / 2) * t))
    (hP : P = fun t ↦ pvALeft q.β C (-(I / 2) * t) 0 0 - q.β * y t / (y t - 1))
    (ht : -(I / 2) * t ∈ U) (hv₀ : pvALeft q.β C (-(I / 2) * t) 0 1 ≠ 0)
    (hv₁ : pvARight q.β C (-(I / 2) * t) 0 1 ≠ 0)
    (hv : pvALeft q.β C (-(I / 2) * t) 0 1 + pvARight q.β C (-(I / 2) * t) 0 1 ≠ 0) :
    pvSigma C (-(I / 2) * t) =
      t * pvHamiltonian q.β q.α₁ q.α₂ (y t) (P t) t + q.β / 2 * t := by
  rw [sigma_eq_JM q C t]
  exact h.isPVSystem_JM.hamiltonian_eq hy hP ht hv₀ hv₁ hv

/-- **The `σ`-form of Jimbo, Miwa and Okamoto**, for
`σ (-i t / 2) + (α₁ - β / 2) t + (β - α₁)² - α₂²`. -/
theorem sigma_form_JMO {S : ℂ → ℂ} (hS : S = fun t ↦ pvSigma C (-(I / 2) * t) +
      (q.α₁ - q.β / 2) * t + (q.β - q.α₁) ^ 2 - q.α₂ ^ 2) (ht : -(I / 2) * t ∈ U) :
    (t * deriv (deriv S) t) ^ 2 = (S t - t * deriv S t + 2 * deriv S t ^ 2 +
        (0 + -2 * q.α₁ + (q.β - q.α₁ + q.α₂) + (q.β - q.α₁ - q.α₂)) * deriv S t) ^ 2 -
      4 * ((deriv S t + 0) * (deriv S t + -2 * q.α₁) * (deriv S t + (q.β - q.α₁ + q.α₂)) *
        (deriv S t + (q.β - q.α₁ - q.α₂))) := by
  have hU : IsOpen {t | -(I / 2) * t ∈ U} := h.isOpen.preimage (by fun_prop)
  have h1 : ∀ u : ℂ, -(I / 2) * u ∈ U → HasDerivAt S
      (1 / 2 * (pvARight q.β C (-(I / 2) * u) 0 0 - pvALeft q.β C (-(I / 2) * u) 0 0) +
        (q.α₁ - q.β / 2)) u := fun u hu ↦ by
    have h2 := (h.isPVSystem_JM.hasDerivAt_sigma hu).congr_of_eventuallyEq
      (f₁ := fun t ↦ pvSigma C (-(I / 2) * t)) (by
        filter_upwards [hU.mem_nhds hu] with r hr using sigma_eq_JM q C r)
    have h3 := (hasDerivAt_id' u).const_mul (q.α₁ - q.β / 2)
    rw [mul_one] at h3
    rw [hS]
    exact ((h2.add h3).add_const _).sub_const _
  have h2 : HasDerivAt (deriv S) _ t :=
    ((h.isPVSystem_JM.hasDerivAt_deriv_sigma ht).add_const (q.α₁ - q.β / 2)).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds ht] with r hr using (h1 r hr).deriv)
  exact h.isPVSystem_JM.sigma_form_JMO ht (by rw [hS, ← sigma_eq_JM q C t]) (h1 t ht).deriv h2.deriv

end IsPVFamily

end RiemannHilbert
