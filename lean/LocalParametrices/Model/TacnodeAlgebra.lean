module

public import LocalParametrices.Model.TacnodeLax

/-!
# Matrix identities for the tacnode problem

The algebra which leads from the coefficients of the Lax pair of the tacnode problem to Painlevé II.
Here `c, c', d, d'` are `-i` times the entries `(1, 3)`, `(2, 4)`, `(1, 4)`, `(2, 3)` of the first
coefficient `Ψ₁` at infinity.

* `tacUmat`: the matrix of the equation in `ζ`. `tacMmat`: the matrix `Ψ₁`.
* `tac_algebra`: the relation of the order `ζ⁻¹` determines `Ψ₁` up to `c, c', d, d', X, Y` and
  four entries which play no role.
* `tacZ_entries`, `tacZ_diag`, `tacZ_lower`: the entries of the compatibility condition.
* `tac_trace_algebra`: the trace identities determine `c` and `c'`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The explicit matrices -/

section Explicit

variable (r₁ r₂ : ℝ) (s₁ s₂ τ c c' d d' X Y : ℂ)

/-- The matrix `U₀` in terms of `c, c', d, d', X, Y`. -/
noncomputable def tacUmat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(r₁ ^ 2 + r₂ ^ 2) / 2 * τ - r₁ * c, r₂ * d, I * r₁, 0;
    -(r₁ * d'), r₂ * c' - (r₁ ^ 2 + r₂ ^ 2) / 2 * τ, 0, I * r₂;
    I * (r₁ * c ^ 2 - r₂ * d * d' - 2 * s₁),
      -(I * ((r₁ * c' + r₂ * c) * d - (r₁ ^ 2 + r₂ ^ 2) / r₂ * X)),
      (r₁ ^ 2 + r₂ ^ 2) / 2 * τ + r₁ * c, r₁ * d;
    -(I * ((r₁ * c' + r₂ * c) * d' - (r₁ ^ 2 + r₂ ^ 2) / r₁ * Y)),
      I * (r₂ * c' ^ 2 - r₁ * d * d' - 2 * s₂), -(r₂ * d'),
      -(r₂ * c') - (r₁ ^ 2 + r₂ ^ 2) / 2 * τ]

/-- The `(3, 2)` entry of `Ψ₁`. -/
noncomputable def tacE₃₂ : ℂ :=
  -(I / r₂ * (-(X * (r₁ * c + r₂ * c')) + X * τ * (r₁ ^ 2 - r₂ ^ 2) +
    r₂ * (c * c' * d + r₂ * τ * c * d - r₁ * τ * c' * d + d ^ 2 * d' - 2 * r₁ * r₂ * τ ^ 2 * d) +
    2 * d * r₂ * (r₁ * s₂ + r₂ * s₁) / (r₁ ^ 2 + r₂ ^ 2)))

/-- The `(4, 1)` entry of `Ψ₁`. -/
noncomputable def tacE₄₁ : ℂ :=
  I / r₁ * (Y * (r₁ * c + r₂ * c') + Y * τ * (r₁ ^ 2 - r₂ ^ 2) -
    r₁ * (c * c' * d' - r₂ * τ * c * d' + r₁ * τ * c' * d' + d * d' ^ 2 -
      2 * r₁ * r₂ * τ ^ 2 * d') -
    2 * d' * r₁ * (r₁ * s₂ + r₂ * s₁) / (r₁ ^ 2 + r₂ ^ 2))

/-- The matrix `Ψ₁` in terms of `c, c', d, d', X, Y` and the entries `a, b, e, f` which do not
matter for the Lax pair. -/
noncomputable def tacMmat (a b e f : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a, (c' + r₂ * τ) * d - r₁ / r₂ * X, I * c, I * d;
    -((c + r₁ * τ) * d' - r₂ / r₁ * Y), b, I * d', I * c';
    e, tacE₃₂ r₁ r₂ s₁ s₂ τ c c' d d' X, a + c ^ 2 - r₂ / r₁ * d * d' - s₁ / r₁,
      (c - r₁ * τ) * d - X;
    tacE₄₁ r₁ r₂ s₁ s₂ τ c c' d d' Y, f, -((c' - r₂ * τ) * d' - Y),
      b - c' ^ 2 + r₁ / r₂ * d * d' + s₂ / r₂]

end Explicit

section Algebra

variable {r₁ r₂ : ℝ} {s₁ s₂ τ c c' d d' X Y : ℂ}

/-- `ring`, using `I² = -1`. -/
local macro "ring_I" : tactic => `(tactic| first
  | ring1
  | (ring_nf; simp only [I_sq, I_pow_three, I_pow_four]; ring1))

set_option linter.flexible false in
/-- The algebra behind `IsTacFamily.coeff_one_eq`. -/
theorem tac_algebra (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) {M K L A : Matrix (Fin 4) (Fin 4) ℂ}
    (hL : L = tacL r₁ r₂) (hA : A = tacQ₀ r₁ r₂ s₁ s₂ ((r₁ ^ 2 + r₂ ^ 2) / 2 * τ))
    (h : tacQ₁ s₁ s₂ + M * A + (K * L - L * K) - (A + (M * L - L * M)) * M = 0)
    (hc : M 0 2 = I * c) (hc' : M 1 3 = I * c') (hd : M 0 3 = I * d) (hd' : M 1 2 = I * d')
    (hX : M 2 3 = (c - r₁ * τ) * d - X) (hY : M 3 2 = -((c' - r₂ * τ) * d' - Y)) :
    M = tacMmat r₁ r₂ s₁ s₂ τ c c' d d' X Y (M 0 0) (M 1 1) (M 2 0) (M 3 1) ∧
      r₁ * (X * d') = r₂ * (Y * d) := by
  have k₁ : (r₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₁
  have k₂ : (r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₂
  have k₃ : (r₁ : ℂ) ^ 2 + r₂ ^ 2 ≠ 0 := by
    have : 0 < r₁ ^ 2 + r₂ ^ 2 := by positivity
    exact_mod_cast this.ne'
  have H : ∀ i j, (tacQ₁ s₁ s₂ + M * A + (K * L - L * K) - (A + (M * L - L * M)) * M) i j = 0 :=
    fun i j ↦ by rw [h]; rfl
  subst hL hA
  have e02 : 
      I * (c ^ 2 * r₁ - d * d' * r₂ + M 0 0 * r₁ - M 2 2 * r₁ - s₁) = 0 := by
    refine Eq.trans ?_ (H 0 2)
    simp [tacQ₁, tacQ₀, tacL, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_mul, Matrix.sub_mul,
      Matrix.vecMul, dotProduct, hc, hc', hd, hd', hX, hY]
    ring_I
  have e13 : 
      I * (-(c' ^ 2 * r₂) + d * d' * r₁ + M 1 1 * r₂ - M 3 3 * r₂ + s₂) = 0 := by
    refine Eq.trans ?_ (H 1 3)
    simp [tacQ₁, tacQ₀, tacL, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_mul, Matrix.sub_mul,
      Matrix.vecMul, dotProduct, hc, hc', hd, hd', hX, hY]
    ring_I
  have e03 : 
      I * (c * d * r₁ - c' * d * r₂ - d * (r₁ ^ 2 + r₂ ^ 2) * τ + M 0 1 * r₂ -
        ((c - r₁ * τ) * d - X) * r₁) = 0 := by
    refine Eq.trans ?_ (H 0 3)
    simp [tacQ₁, tacQ₀, tacL, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_mul, Matrix.sub_mul,
      Matrix.vecMul, dotProduct, hc, hc', hd, hd', hX, hY]
    ring_I
  have e12 : 
      I * (c * d' * r₁ - c' * d' * r₂ + d' * (r₁ ^ 2 + r₂ ^ 2) * τ + M 1 0 * r₁ +
        ((c' - r₂ * τ) * d' - Y) * r₂) = 0 := by
    refine Eq.trans ?_ (H 1 2)
    simp [tacQ₁, tacQ₀, tacL, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_mul, Matrix.sub_mul,
      Matrix.vecMul, dotProduct, hc, hc', hd, hd', hX, hY]
    ring_I
  have e01 : 
      c * M 0 1 * r₁ - d * M 1 1 * r₂ + d * s₂ - M 0 1 * (r₁ ^ 2 + r₂ ^ 2) * τ - I * M 2 1 * r₁ -
        I * K 0 3 * r₂ = 0 := by
    refine Eq.trans ?_ (H 0 1)
    simp [tacQ₁, tacQ₀, tacL, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_mul, Matrix.sub_mul,
      Matrix.vecMul, dotProduct, hc, hc', hd, hd', hX, hY]
    ring_I
  have e23 : 
      -(c' * M 0 1 * r₁) - d * M 0 0 * r₁ + d * M 2 2 * r₁ - d * M 3 3 * r₁ - d * s₁ +
        I * M 2 1 * r₂ - ((c - r₁ * τ) * d - X) *
          (c * r₁ + c' * r₂ + (r₁ ^ 2 + r₂ ^ 2) * τ) - I * K 0 3 * r₁ = 0 := by
    refine Eq.trans ?_ (H 2 3)
    simp [tacQ₁, tacQ₀, tacL, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_mul, Matrix.sub_mul,
      Matrix.vecMul, dotProduct, hc, hc', hd, hd', hX, hY]
    ring_I
  have e10 : 
      -(c' * M 1 0 * r₂) + d' * M 0 0 * r₁ + d' * s₁ + M 1 0 * (r₁ ^ 2 + r₂ ^ 2) * τ -
        I * M 3 0 * r₂ + I * K 1 2 * r₁ = 0 := by
    refine Eq.trans ?_ (H 1 0)
    simp [tacQ₁, tacQ₀, tacL, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_mul, Matrix.sub_mul,
      Matrix.vecMul, dotProduct, hc, hc', hd, hd', hX, hY]
    ring_I
  have e32 : 
      c * M 1 0 * r₂ + d' * M 1 1 * r₂ + d' * M 2 2 * r₂ - d' * M 3 3 * r₂ - d' * s₂ +
        I * M 3 0 * r₁ - ((c' - r₂ * τ) * d' - Y) *
          (c * r₁ + c' * r₂ + (r₁ ^ 2 + r₂ ^ 2) * τ) + I * K 1 2 * r₂ = 0 := by
    refine Eq.trans ?_ (H 3 2)
    simp [tacQ₁, tacQ₀, tacL, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_mul, Matrix.sub_mul,
      Matrix.vecMul, dotProduct, hc, hc', hd, hd', hX, hY]
    ring_I
  have e00 : 
      c * M 0 0 * r₁ + c * s₁ - d * M 1 0 * r₂ - I * M 2 0 * r₁ + I * K 0 2 * r₁ - 1 / 4 = 0 := by
    refine Eq.trans ?_ (H 0 0)
    simp [tacQ₁, tacQ₀, tacL, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_mul, Matrix.sub_mul,
      Matrix.vecMul, dotProduct, hc, hc', hd, hd', hX, hY]
    ring_I
  have e22 : 
      X * d' * r₂ - Y * d * r₁ - c * d * d' * r₂ - c * M 0 0 * r₁ - c * s₁ + c' * d * d' * r₁ -
        d' * M 0 1 * r₁ + I * M 2 0 * r₁ - I * K 0 2 * r₁ + 1 / 4 = 0 := by
    refine Eq.trans ?_ (H 2 2)
    simp [tacQ₁, tacQ₀, tacL, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_mul, Matrix.sub_mul,
      Matrix.vecMul, dotProduct, hc, hc', hd, hd', hX, hY]
    ring_I
  have m01 : M 0 1 = (c' + r₂ * τ) * d - r₁ / r₂ * X := by
    field_simp
    linear_combination (norm := skip) -I * e03
    ring_I
  have m10 : M 1 0 = -((c + r₁ * τ) * d' - r₂ / r₁ * Y) := by
    field_simp
    linear_combination (norm := skip) -I * e12
    ring_I
  have m22 : M 2 2 = M 0 0 + c ^ 2 - r₂ / r₁ * d * d' - s₁ / r₁ := by
    field_simp
    linear_combination (norm := skip) I * e02
    ring_I
  have m33 : M 3 3 = M 1 1 - c' ^ 2 + r₁ / r₂ * d * d' + s₂ / r₂ := by
    field_simp
    linear_combination (norm := skip) I * e13
    ring_I
  have p21 : (r₁ ^ 2 + r₂ ^ 2) * r₂ * M 2 1 = -I * ((r₁ ^ 2 + r₂ ^ 2) *
      (-(X * (r₁ * c + r₂ * c')) + X * τ * (r₁ ^ 2 - r₂ ^ 2) + r₂ * (c * c' * d + r₂ * τ * c * d -
        r₁ * τ * c' * d + d ^ 2 * d' - 2 * r₁ * r₂ * τ ^ 2 * d)) +
      2 * d * r₂ * (r₁ * s₂ + r₂ * s₁)) := by
    linear_combination (norm := skip) r₂ * (I * r₁ * e01 - I * r₂ * e23) +
      (-(c * r₁ ^ 2) - c' * r₁ * r₂ + r₁ * (r₁ ^ 2 + r₂ ^ 2) * τ) * e03 - d * r₂ ^ 2 * e02 +
      d * r₁ * r₂ * e13
    ring_I
  have p30 : (r₁ ^ 2 + r₂ ^ 2) * r₁ * M 3 0 = I * ((r₁ ^ 2 + r₂ ^ 2) *
      (Y * (r₁ * c + r₂ * c') + Y * τ * (r₁ ^ 2 - r₂ ^ 2) - r₁ * (c * c' * d' - r₂ * τ * c * d' +
        r₁ * τ * c' * d' + d * d' ^ 2 - 2 * r₁ * r₂ * τ ^ 2 * d')) -
      2 * d' * r₁ * (r₁ * s₂ + r₂ * s₁)) := by
    linear_combination (norm := skip) r₁ * (I * r₂ * e10 - I * r₁ * e32) +
      (c * r₁ * r₂ + c' * r₂ ^ 2 - r₂ * (r₁ ^ 2 + r₂ ^ 2) * τ) * e12 - d' * r₁ * r₂ * e02 +
      d' * r₁ ^ 2 * e13
    ring_I
  have m21 : M 2 1 = tacE₃₂ r₁ r₂ s₁ s₂ τ c c' d d' X := by
    refine mul_left_cancel₀ (mul_ne_zero k₃ k₂) (p21.trans ?_)
    rw [tacE₃₂]
    field_simp
  have m30 : M 3 0 = tacE₄₁ r₁ r₂ s₁ s₂ τ c c' d d' Y := by
    refine mul_left_cancel₀ (mul_ne_zero k₃ k₁) (p30.trans ?_)
    rw [tacE₄₁]
    field_simp
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | assumption
  · refine mul_left_cancel₀ k₃ ?_
    linear_combination (norm := skip) r₁ * r₂ * (e00 + e22) - I * d' * r₁ ^ 2 * e03 -
      I * d * r₂ ^ 2 * e12
    ring_I

/-- The matrix `U₀ = Q₀ + [Ψ₁, L]`. -/
theorem tacUmat_eq (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (a b e f : ℂ) :
    tacQ₀ r₁ r₂ s₁ s₂ ((r₁ ^ 2 + r₂ ^ 2) / 2 * τ) +
      (tacMmat r₁ r₂ s₁ s₂ τ c c' d d' X Y a b e f * tacL r₁ r₂ -
        tacL r₁ r₂ * tacMmat r₁ r₂ s₁ s₂ τ c c' d d' X Y a b e f) =
      tacUmat r₁ r₂ s₁ s₂ τ c c' d d' X Y := by
  have k₁ : (r₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₁
  have k₂ : (r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tacQ₀, tacL, tacMmat, tacUmat] <;> field_simp <;> ring_I

/-- The derivative of `S = 2 (s₁ / r₁ + s₂ / r₂) - (r₁² + r₂²) τ²`. -/
noncomputable def tacS' (r₁ r₂ : ℝ) (τ g₁ g₂ g₃ : ℂ) : ℂ :=
  2 * (g₁ / r₁ + g₂ / r₂) - 2 * (r₁ ^ 2 + r₂ ^ 2) * τ * g₃

/-- `S = 2 (s₁ / r₁ + s₂ / r₂) - (r₁² + r₂²) τ²`. -/
noncomputable def tacS (r₁ r₂ : ℝ) (s₁ s₂ τ : ℂ) : ℂ :=
  2 * (s₁ / r₁ + s₂ / r₂) - (r₁ ^ 2 + r₂ ^ 2) * τ ^ 2

/-- The logarithmic derivative of the factor
`exp ((r₁⁴ - r₂⁴) / 3 τ³ + 2 (r₂ s₂ - r₁ s₁) τ)`. -/
noncomputable def tacδ (r₁ r₂ : ℝ) (s₁ s₂ τ g₁ g₂ g₃ : ℂ) : ℂ :=
  2 * (r₂ * g₂ - r₁ * g₁) * τ + g₃ * ((r₁ ^ 4 - r₂ ^ 4) * τ ^ 2 + 2 * (r₂ * s₂ - r₁ * s₁))

/-- The right-hand side `P + [V₀, U₀]` of the compatibility condition. -/
noncomputable def tacZ (r₁ r₂ : ℝ) (g₁ g₂ g₃ : ℂ) (M W : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let P := tacPL g₁ g₂ ((r₁ ^ 2 + r₂ ^ 2) / 2 * g₃)
  let V := tacP₀ g₁ g₂ + (M * P - P * M)
  P + (V * W - W * V)

set_option linter.flexible false in
/-- The entries of `P + [V₀, U₀]` which are needed. -/
theorem tacZ_entries (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (a b e f g₁ g₂ g₃ : ℂ)
    {Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : Z = tacZ r₁ r₂ g₁ g₂ g₃ (tacMmat r₁ r₂ s₁ s₂ τ c c' d d' X Y a b e f)
      (tacUmat r₁ r₂ s₁ s₂ τ c c' d d' X Y)) :
    Z 0 1 = r₂ * (-tacδ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ * d + r₁ * tacS' r₁ r₂ τ g₁ g₂ g₃ * X) ∧
    Z 1 0 = -(r₁ * (tacδ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ * d' + r₂ * tacS' r₁ r₂ τ g₁ g₂ g₃ * Y)) := by
  have k₁ : (r₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₁
  have k₂ : (r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₂
  have k₃ : (r₁ : ℂ) ^ 2 + r₂ ^ 2 ≠ 0 := by
    have : 0 < r₁ ^ 2 + r₂ ^ 2 := by positivity
    exact_mod_cast this.ne'
  subst hZ
  constructor
  · simp [tacZ, tacPL, tacP₀, tacMmat, tacUmat, tacE₃₂, tacE₄₁, tacδ, tacS']
    field_simp
    ring_I
  · simp [tacZ, tacPL, tacP₀, tacMmat, tacUmat, tacE₃₂, tacE₄₁, tacδ, tacS']
    field_simp
    ring_I

set_option linter.flexible false in
/-- The diagonal entries of `P + [V₀, U₀]` which are needed. -/
theorem tacZ_diag (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (a b e f g₁ g₂ g₃ : ℂ)
    (hT : r₁ * (X * d') = r₂ * (Y * d)) {Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : Z = tacZ r₁ r₂ g₁ g₂ g₃ (tacMmat r₁ r₂ s₁ s₂ τ c c' d d' X Y a b e f)
      (tacUmat r₁ r₂ s₁ s₂ τ c c' d d' X Y)) :
    Z 0 0 = (r₁ ^ 2 + r₂ ^ 2) / 2 * g₃ -
      (2 * g₁ * s₁ + r₁ * r₂ * tacS' r₁ r₂ τ g₁ g₂ g₃ * (d * d')) ∧
    Z 1 1 = 2 * g₂ * s₂ + r₁ * r₂ * tacS' r₁ r₂ τ g₁ g₂ g₃ * (d * d') -
      (r₁ ^ 2 + r₂ ^ 2) / 2 * g₃ := by
  have k₁ : (r₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₁
  have k₂ : (r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₂
  have k₃ : (r₁ : ℂ) ^ 2 + r₂ ^ 2 ≠ 0 := by
    have : 0 < r₁ ^ 2 + r₂ ^ 2 := by positivity
    exact_mod_cast this.ne'
  subst hZ
  constructor
  · simp [tacZ, tacPL, tacP₀, tacMmat, tacUmat, tacE₃₂, tacE₄₁, tacS']
    field_simp
    linear_combination (norm := skip) (-4 * r₁ ^ 2 * g₃ * (r₁ ^ 2 + r₂ ^ 2)) * hT
    ring_I
  · simp [tacZ, tacPL, tacP₀, tacMmat, tacUmat, tacE₃₂, tacE₄₁, tacS']
    field_simp
    linear_combination (norm := skip) (-4 * r₂ ^ 2 * g₃ * (r₁ ^ 2 + r₂ ^ 2)) * hT
    ring_I

set_option linter.flexible false in
/-- The entries of `P + [V₀, U₀]` which determine the derivatives of `X` and `Y`. -/
theorem tacZ_lower (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (a b e f g₁ g₂ g₃ : ℂ)
    {Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : Z = tacZ r₁ r₂ g₁ g₂ g₃ (tacMmat r₁ r₂ s₁ s₂ τ c c' d d' X Y a b e f)
      (tacUmat r₁ r₂ s₁ s₂ τ c c' d d' X Y)) :
    r₁ * r₂ * (r₁ ^ 2 + r₂ ^ 2) * (-tacδ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ * X + tacS' r₁ r₂ τ g₁ g₂ g₃ *
        (r₁ * r₂ ^ 2 * tacS r₁ r₂ s₁ s₂ τ / (r₁ ^ 2 + r₂ ^ 2) * d + 2 * r₂ * d ^ 2 * d')) =
      r₂ * ((r₁ ^ 2 * (Z 1 1 + (r₁ ^ 2 + r₂ ^ 2) / 2 * g₃) + r₂ ^ 2 *
        ((r₁ ^ 2 + r₂ ^ 2) / 2 * g₃ - Z 0 0)) * d) +
        r₁ * r₂ * (r₁ * c' + r₂ * c) * Z 0 1 - I * r₁ * r₂ ^ 2 * Z 2 1 ∧
    r₁ * r₂ * (r₁ ^ 2 + r₂ ^ 2) * (tacδ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ * Y + tacS' r₁ r₂ τ g₁ g₂ g₃ *
        (r₁ ^ 2 * r₂ * tacS r₁ r₂ s₁ s₂ τ / (r₁ ^ 2 + r₂ ^ 2) * d' + 2 * r₁ * d * d' ^ 2)) =
      r₁ * ((r₁ ^ 2 * (Z 1 1 + (r₁ ^ 2 + r₂ ^ 2) / 2 * g₃) + r₂ ^ 2 *
        ((r₁ ^ 2 + r₂ ^ 2) / 2 * g₃ - Z 0 0)) * d') -
        r₁ * r₂ * (r₁ * c' + r₂ * c) * Z 1 0 - I * r₁ ^ 2 * r₂ * Z 3 0 := by
  have k₁ : (r₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₁
  have k₂ : (r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₂
  have k₃ : (r₁ : ℂ) ^ 2 + r₂ ^ 2 ≠ 0 := by
    have : 0 < r₁ ^ 2 + r₂ ^ 2 := by positivity
    exact_mod_cast this.ne'
  subst hZ
  constructor
  · simp [tacZ, tacPL, tacP₀, tacMmat, tacUmat, tacE₃₂, tacE₄₁, tacδ, tacS', tacS]
    field_simp
    ring_I
  · simp [tacZ, tacPL, tacP₀, tacMmat, tacUmat, tacE₃₂, tacE₄₁, tacδ, tacS', tacS]
    field_simp
    ring_I

set_option linter.flexible false in
/-- The two trace identities determine `c` and `c'`. -/
theorem tac_trace_algebra (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) {M L W A B : Matrix (Fin 4) (Fin 4) ℂ}
    {a b e f : ℂ} (hM : M = tacMmat r₁ r₂ s₁ s₂ τ c c' d d' X Y a b e f) (hL : L = tacL r₁ r₂)
    (hW : W = tacUmat r₁ r₂ s₁ s₂ τ c c' d d' X Y)
    (hA : A = tacQ₀ r₁ r₂ s₁ s₂ ((r₁ ^ 2 + r₂ ^ 2) / 2 * τ)) (hB : B = tacQ₁ s₁ s₂)
    (hT : r₁ * (X * d') = r₂ * (Y * d)) (h2 : (A * B).trace = (M * L).trace)
    (h4 : (W * W * (W * W)).trace =
      ((A * A + (L * B + B * L)) * (A * A + (L * B + B * L))).trace +
      2 * ((L * A + A * L) * (A * B + B * A)).trace -
        4 * (M * (L * (L * A + A * L))).trace) :
    r₁ * c - r₂ * c' = s₁ ^ 2 - s₂ ^ 2 ∧
    r₁ * c = s₁ ^ 2 - ((r₁ ^ 2 + r₂ ^ 2) * X * Y - r₁ * r₂ * tacS r₁ r₂ s₁ s₂ τ * d * d' -
      (r₁ ^ 2 + r₂ ^ 2) * d ^ 2 * d' ^ 2) := by
  have k₁ : (r₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₁
  have k₂ : (r₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₂
  have k₃ : (r₁ : ℂ) ^ 2 + r₂ ^ 2 ≠ 0 := by
    have : 0 < r₁ ^ 2 + r₂ ^ 2 := by positivity
    exact_mod_cast this.ne'
  subst hM hL hW hA hB
  have e2 : r₁ * c - r₂ * c' = s₁ ^ 2 - s₂ ^ 2 := by
    simp [Matrix.trace, Fin.sum_univ_four, tacQ₀, tacQ₁, tacMmat, tacL] at h2
    linear_combination (norm := skip) h2
    ring_I
  refine ⟨e2, ?_⟩
  simp [Matrix.trace, Fin.sum_univ_four, tacQ₀, tacQ₁, tacMmat, tacL, tacUmat] at h4
  refine mul_left_cancel₀ k₃ ?_
  rw [tacS]
  linear_combination (norm := skip) (1 / 4) * h4 + r₂ ^ 2 * e2 -
    τ * (r₁ ^ 2 - r₂ ^ 2) * (r₁ ^ 2 + r₂ ^ 2) ^ 2 / (2 * r₁ * r₂) * hT
  field_simp
  ring_I

end Algebra

end RiemannHilbert
