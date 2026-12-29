module

public import LocalParametrices.Model.HardEdgeLax

/-!
# The hard-edge tacnode problem: the algebra of the first coefficient

In the symmetric case `r₁ = r₂ = 1`, `s₁ = s₂ = s` the coefficient `Ψ₁` has the form
`[[a, b, i c, i d], [-b, -a, i d, i c], [i e, i f, -g, h], [i f, i e, -h, g]]`, and `g`, `h`, `f`
are determined by the other entries.

* `htacMmat`, `htacUmat`, `htacVmat`, `htacWmat`: the coefficient `Ψ₁` and the constant terms of the
  matrices of the Lax pair, as in the literature.
* `htac_algebra`: the relations for `g`, `h` and `f`.
* `htac_trace_algebra`: the relation for `c`.
* `htac_compat_algebra`: the entries of the compatibility condition.
-/

@[expose] public section

open Complex
open scoped Real

namespace RiemannHilbert

section Explicit

variable (ν s τ a b c d e f g h : ℂ)

/-- The first coefficient, with the symmetry `-Ψ₁ = S_J Ψ₁ S_J`. -/
noncomputable def htacMmat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a, b, I * c, I * d; -b, -a, I * d, I * c; I * e, I * f, -g, h; I * f, I * e, -h, g]

/-- The constant term of the matrix of the equation in `ζ`. -/
noncomputable def htacUmat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-c + τ, d, I, 0; -d, c - τ, 0, I;
    I * (c ^ 2 - d ^ 2 - 2 * s), -(I * (b + (b - 2 * τ * d))), c + τ, d;
    -(I * (b + (b - 2 * τ * d))), -(I * (-c ^ 2 + d ^ 2 + 2 * s)), -d, -c - τ]

/-- The constant term of the matrix of the equation in `s`. -/
noncomputable def htacVmat : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 : ℂ) • !![c, d, -I, 0; d, c, 0, I; I * (-c ^ 2 + d ^ 2 + s), 2 * I * τ * d, -c, -d;
    -(2 * I * τ * d), -(I * (-c ^ 2 + d ^ 2 + s)), -d, -c]

/-- The constant term of the matrix of the equation in `τ`. -/
noncomputable def htacWmat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -(2 * b), 0, -(2 * I * d); -(2 * b), 0, 2 * I * d, 0; 0, -(2 * I * f), 0, -(2 * h);
    2 * I * f, 0, -(2 * h), 0]

end Explicit

variable {ν s τ a b c d e f g h : ℂ}

/-- `ring`, using `I² = -1`. -/
local macro "ring_I" : tactic => `(tactic| first
  | ring1
  | (ring_nf; simp only [I_sq, I_pow_three, I_pow_four]; ring1))

set_option linter.flexible false in
theorem htacU_eq (hg : g = -a - c ^ 2 + d ^ 2 + s) (hh : h = b - 2 * τ * d) :
    tacQ₀ 1 1 s s ((1 ^ 2 + 1 ^ 2) / 2 * τ) + (htacMmat a b c d e f g h * tacL 1 1 -
      tacL 1 1 * htacMmat a b c d e f g h) = htacUmat s τ b c d := by
  subst hg hh
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tacQ₀, tacL, htacMmat, htacUmat] <;> ring_I

set_option linter.flexible false in
theorem htacV_eq (hg : g = -a - c ^ 2 + d ^ 2 + s) (hh : h = b - 2 * τ * d) (g₁ g₃ : ℂ) :
    tacP₀ g₁ g₁ + (htacMmat a b c d e f g h * tacPL g₁ g₁ ((1 ^ 2 + 1 ^ 2) / 2 * g₃) -
      tacPL g₁ g₁ ((1 ^ 2 + 1 ^ 2) / 2 * g₃) * htacMmat a b c d e f g h) =
      g₁ • htacVmat s τ c d + g₃ • htacWmat b d f h := by
  subst hg hh
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tacP₀, tacPL, htacMmat, htacVmat, htacWmat] <;> ring_I

set_option linter.flexible false in
/-- **The relations between the entries of `Ψ₁`.** -/
theorem htac_algebra {K : Matrix (Fin 4) (Fin 4) ℂ}
    (hK : tacQ₁ s s + htacMmat a b c d e f g h * tacQ₀ 1 1 s s ((1 ^ 2 + 1 ^ 2) / 2 * τ) +
      (K * tacL 1 1 - tacL 1 1 * K) - (tacQ₀ 1 1 s s ((1 ^ 2 + 1 ^ 2) / 2 * τ) +
        (htacMmat a b c d e f g h * tacL 1 1 - tacL 1 1 * htacMmat a b c d e f g h)) *
        htacMmat a b c d e f g h = ν • tacSJ) :
    g = -a - c ^ 2 + d ^ 2 + s ∧ h = b - 2 * τ * d ∧
      f = -2 * b * c + c ^ 2 * d + 2 * τ * c * d + 2 * τ ^ 2 * d - d ^ 3 - 2 * s * d + ν := by
  have H : ∀ i j, _ = (ν • tacSJ) i j := fun i j ↦ congr_fun (congr_fun hK i) j
  have e1 := H 0 2
  have e2 := H 0 3
  have e3 := H 0 1
  have e4 := H 2 3
  simp [tacQ₁, tacQ₀, tacL, tacSJ, htacMmat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul,
    dotProduct] at e1 e2 e3 e4
  have h1 : g = -a - c ^ 2 + d ^ 2 + s := by
    linear_combination (norm := skip) (-I) * e1
    ring_I
  have h2 : h = b - 2 * τ * d := by
    linear_combination (norm := skip) I * e2
    ring_I
  refine ⟨h1, h2, ?_⟩
  subst h1 h2
  linear_combination (norm := skip) (1 / 2) * e3 - (1 / 2) * e4
  ring_I

set_option linter.flexible false in
/-- **The relation for `c`**, from the trace of the fourth power. -/
theorem htac_trace_algebra {M L W X A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : M = htacMmat a b c d e f g h) (hL : L = tacL 1 1) (hW : W = htacUmat s τ b c d)
    (hX : X = ν • tacSJ) (hA : A = tacQ₀ 1 1 s s ((1 ^ 2 + 1 ^ 2) / 2 * τ)) (hB : B = tacQ₁ s s)
    (h4 : ((W * W + (L * X + X * L)) * (W * W + (L * X + X * L))).trace +
      2 * ((L * W + W * L) * (W * X + X * W)).trace =
      ((A * A + (L * B + B * L)) * (A * A + (L * B + B * L))).trace +
        2 * ((L * A + A * L) * (A * B + B * A)).trace -
        4 * (M * (L * (L * A + A * L))).trace) :
    c = s ^ 2 - (2 * ((c + τ) * d - b) ^ 2 - (4 * s - 2 * τ ^ 2) * d ^ 2 - 2 * d ^ 4 +
      2 * ν * d) := by
  subst hM hL hW hX hA hB
  simp [Matrix.trace, Fin.sum_univ_four, tacQ₀, tacQ₁, htacMmat, tacL, htacUmat, tacSJ] at h4
  linear_combination (norm := skip) (1 / 8) * h4
  ring_I

set_option linter.flexible false in
/-- **The entries of the compatibility condition.** -/
theorem htac_compat_algebra {Z P V W : Matrix (Fin 4) (Fin 4) ℂ} {g₁ g₃ : ℂ}
    (hf : f = -2 * b * c + c ^ 2 * d + 2 * τ * c * d + 2 * τ ^ 2 * d - d ^ 3 - 2 * s * d + ν)
    (hP : P = tacPL g₁ g₁ ((1 ^ 2 + 1 ^ 2) / 2 * g₃))
    (hV : V = g₁ • htacVmat s τ c d + g₃ • htacWmat b d f (b - 2 * τ * d))
    (hW : W = htacUmat s τ b c d)
    (hZ : Z = P + (P * (ν • tacSJ) - (ν • tacSJ) * P) + (V * W - W * V)) :
    Z 0 1 = 4 * (g₁ - τ * g₃) * ((c + τ) * d - b) ∧
    Z 0 0 = g₃ - (4 * (g₁ - τ * g₃) * d ^ 2 + 2 * g₁ * s) ∧
    Z 2 1 = -(2 * I * ((4 * (g₁ - τ * g₃) * d ^ 2 + 2 * g₁ * s) * d +
      c * (4 * (g₁ - τ * g₃) * ((c + τ) * d - b)) -
      4 * (g₁ - τ * g₃) * ((2 * s - τ ^ 2) * d + 2 * d ^ 3 - ν / 2))) := by
  subst hZ hP hV hW hf
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [tacPL, tacSJ, htacVmat, htacWmat, htacUmat] <;> ring_I

end RiemannHilbert
