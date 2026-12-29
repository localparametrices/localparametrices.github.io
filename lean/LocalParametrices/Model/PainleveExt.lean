module

public import LocalParametrices.Model.HardEdgePainleveIII
public import LocalParametrices.Model.PainleveIIHomogeneous
public import LocalParametrices.Model.PainleveILax
public import LocalParametrices.Model.PainleveIV
public import LocalParametrices.RiemannHilbert.Gauge
public import LocalParametrices.SpecialFunctions.Airy

/-!
# Extensions for 2×2 Painlevé Parametrices (Chs. 8, 11, 13, 14, 15)

1. **Ch. 8 (Hard-Edge Painlevé III ($D_7$))**: Full equivalence between the zero-curvature
   compatibility `∂_s A - ∂_ζ B + [A, B] = 0` of `(8.3.1)` and the Painlevé III ($D_7$)
   equation `(8.3.2)` (`piii_zero_curvature_iff`, `piii_equation_of_zero_curvature`).
2. **Ch. 11 (Inhomogeneous Painlevé II)**: Bäcklund shift `(11.3.3)` (`piiBacklund_solves`) and
   rational & Airy special solutions (`pii_zero_sol`, `pii_rational_one`, `pii_rational_neg_one`,
   `pii_rational_two`, `pii_airy_of_ode`, `pii_airy_sol`).
3. **Ch. 13 (Painlevé I)**: Flaschka–Newell square-root spectral variable `λ = ζ^(1/2)`
   (`piALambda_eq_gauge`, `piBLambda_eq_gauge`, `pi_lax_lambda`, `pi_zero_curvature_lambda`).
4. **Ch. 14 (Painlevé II)**: Remark 14.3 `σ₂`-gauge equivalence (`piiSigma2_isSolution_iff`,
   `piiSigma2_cubic_iff`, `piiSigma2_parity`, `piiSigma2_expansion`).
5. **Ch. 15 (Painlevé IV)**: Resonant shear freedom of Remark 15.2 (`piv_shear_isData`,
   `piv_upper_shear_isSolution_iff`, `piv_lower_shear_distinct`) and rotated Jimbo–Miwa problem
   `Ψ^{JM}` of Remark 15.3 via `Gauge.comp_affine` (`pivJMRight_eq_lt`, `pivJMRight_eq_gt`,
   `pivJM_isSolution_iff`).
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

/-! ### 1. Ch. 8: Hard-Edge Painlevé III ($D_7$) zero-curvature equivalence -/

/-- The traceless residue matrix `A_{-1} = [[a₁, -i], [c₁, -a₁]]`. -/
def piiiLaxA₁ (a₁ c₁ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a₁, -I; c₁, -a₁]

/-- The traceless `ζ⁻²` coefficient `A_{-2} = [[a₂, b₂], [c₂, -a₂]]`. -/
def piiiLaxA₂ (a₂ b₂ c₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a₂, b₂; c₂, -a₂]

/-- The Lax matrix `A(ζ; s) = [[0, 0], [i, 0]] + A_{-1}/ζ + A_{-2}/ζ²` of `(8.3.1)`. -/
noncomputable def piiiLaxA (a₁ c₁ a₂ b₂ c₂ ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  piiiLead + ζ⁻¹ • piiiLaxA₁ a₁ c₁ + (ζ ^ 2)⁻¹ • piiiLaxA₂ a₂ b₂ c₂

/-- The Lax matrix `B(ζ; s) = -A_{-2}/(s ζ)` of `(8.3.1)`. -/
noncomputable def piiiLaxB (a₂ b₂ c₂ s ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(s * ζ)⁻¹ • piiiLaxA₂ a₂ b₂ c₂

/-- Right-hand side of the Painlevé III ($D_7$) equation `(8.3.2)`. -/
noncomputable def piiiODE (α s y y' : ℂ) : ℂ :=
  y' ^ 2 / y - y' / s + 2 * y ^ 2 / s + α / s ^ 2 - 1 / (s ^ 2 * y)

/-- Agreement of `piiiA` with `piiiLaxA` when `A₂` is traceless. -/
theorem piiiA_eq_piiiLaxA {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {s ζ : ℂ}
    (htr : (piiiA₂ C s).trace = 0) :
    piiiA C s ζ = piiiLaxA (piiiA₁ C s 0 0) (piiiA₁ C s 1 0) (piiiA₂ C s 0 0)
      (piiiA₂ C s 0 1) (piiiA₂ C s 1 0) ζ := by
  have h11 : piiiA₂ C s 1 1 = -piiiA₂ C s 0 0 := by
    rw [Matrix.trace_fin_two] at htr; linear_combination htr
  have hA₁ : piiiA₁ C s = piiiLaxA₁ (piiiA₁ C s 0 0) (piiiA₁ C s 1 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [piiiA₁, piiiLaxA₁]; ring
  have hA₂ : piiiA₂ C s =
      piiiLaxA₂ (piiiA₂ C s 0 0) (piiiA₂ C s 0 1) (piiiA₂ C s 1 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [piiiLaxA₂, h11]
  conv_lhs => rw [piiiA, hA₁, hA₂]
  rfl

/-- Agreement of `piiiB` with `piiiLaxB` when `A₂` is traceless. -/
theorem piiiB_eq_piiiLaxB {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {s ζ : ℂ}
    (htr : (piiiA₂ C s).trace = 0) :
    piiiB C s ζ = piiiLaxB (piiiA₂ C s 0 0) (piiiA₂ C s 0 1) (piiiA₂ C s 1 0) s ζ := by
  have h11 : piiiA₂ C s 1 1 = -piiiA₂ C s 0 0 := by
    rw [Matrix.trace_fin_two] at htr; linear_combination htr
  have hA₂ : piiiA₂ C s =
      piiiLaxA₂ (piiiA₂ C s 0 0) (piiiA₂ C s 0 1) (piiiA₂ C s 1 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [piiiLaxA₂, h11]
  conv_lhs => rw [piiiB, hA₂]
  rfl

/-- Algebraic decomposition of the zero-curvature expression `∂_s A - ∂_ζ B + [A, B]` into its
`ζ⁻¹` and `ζ⁻²` pole coefficients. -/
theorem piii_zero_curvature_decomp {s ζ : ℂ} (hs : s ≠ 0) (hζ : ζ ≠ 0)
    (A₁ A₂ A₁' A₂' : Matrix (Fin 2) (Fin 2) ℂ) :
    let A := piiiLead + ζ⁻¹ • A₁ + (ζ ^ 2)⁻¹ • A₂
    let B := -(s * ζ)⁻¹ • A₂
    (ζ⁻¹ • A₁' + (ζ ^ 2)⁻¹ • A₂') - (s * ζ ^ 2)⁻¹ • A₂ + (A * B - B * A) =
      ζ⁻¹ • (A₁' - s⁻¹ • (piiiLead * A₂ - A₂ * piiiLead)) +
      (ζ ^ 2)⁻¹ • (A₂' - s⁻¹ • A₂ - s⁻¹ • (A₁ * A₂ - A₂ * A₁)) := by
  intro A B
  ext i j
  simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, smul_eq_mul]
  field_simp [hs, hζ]
  ring

/-- Vanishing of `ζ⁻¹ • P + (ζ ^ 2)⁻¹ • Q` for all `ζ ≠ 0` is equivalent to
`P = 0 ∧ Q = 0`. -/
private theorem pole_sum_eq_zero_iff (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ ζ : ℂ, ζ ≠ 0 → ζ⁻¹ • P + (ζ ^ 2)⁻¹ • Q = 0) ↔ P = 0 ∧ Q = 0 := by
  constructor
  · intro h
    have h1 := h 1 one_ne_zero
    have h2 := h (-1) (by norm_num)
    simp only [inv_one, one_smul, one_pow, inv_neg, neg_smul, neg_one_sq] at h1 h2
    have hQ : (2 : ℂ) • Q = 0 := by
      have := congrArg₂ (· + ·) h1 h2
      rw [add_zero] at this
      rw [← this]; module
    have hQ0 : Q = 0 := (smul_eq_zero.1 hQ).resolve_left (by norm_num)
    rw [hQ0, add_zero] at h1
    exact ⟨h1, hQ0⟩
  · rintro ⟨rfl, rfl⟩ ζ _
    simp

/-- Derivative of `A(ζ; t)` in `t` and `B(ζ; s)` in `ζ`. -/
private theorem piii_hasDerivAt_A_B {a₁ c₁ a₂ b₂ c₂ : ℂ → ℂ} {s ζ : ℂ}
    {a₁' c₁' a₂' b₂' c₂' : ℂ} (hs : s ≠ 0) (hζ : ζ ≠ 0)
    (ha₁ : HasDerivAt a₁ a₁' s) (hc₁ : HasDerivAt c₁ c₁' s)
    (ha₂ : HasDerivAt a₂ a₂' s) (hb₂ : HasDerivAt b₂ b₂' s)
    (hc₂ : HasDerivAt c₂ c₂' s) :
    HasDerivAt (fun t ↦ piiiLaxA (a₁ t) (c₁ t) (a₂ t) (b₂ t) (c₂ t) ζ)
      (ζ⁻¹ • !![a₁', 0; c₁', -a₁'] +
        (ζ ^ 2)⁻¹ • !![a₂', b₂'; c₂', -a₂']) s ∧
    HasDerivAt (fun w ↦ piiiLaxB (a₂ s) (b₂ s) (c₂ s) s w)
      ((s * ζ ^ 2)⁻¹ • piiiLaxA₂ (a₂ s) (b₂ s) (c₂ s)) ζ := by
  constructor
  · refine hasDerivAt_matrix fun i j ↦ ?_
    match i, j with
    | 0, 0 =>
      refine (((ha₁.const_mul ζ⁻¹).const_add 0).add
        (ha₂.const_mul (ζ ^ 2)⁻¹)).congr_deriv ?_
      simp
    | 0, 1 =>
      refine (((hasDerivAt_const s (0 + ζ⁻¹ * -I)).add
        (hb₂.const_mul (ζ ^ 2)⁻¹))).congr_deriv ?_
      simp
    | 1, 0 =>
      refine (((hc₁.const_mul ζ⁻¹).const_add I).add
        (hc₂.const_mul (ζ ^ 2)⁻¹)).congr_deriv ?_
      simp
    | 1, 1 =>
      refine (((ha₁.neg.const_mul ζ⁻¹).const_add 0).add
        (ha₂.neg.const_mul (ζ ^ 2)⁻¹)).congr_deriv ?_
      simp
  · refine hasDerivAt_matrix fun i j ↦ ?_
    have hinv : HasDerivAt (fun w : ℂ ↦ -(s * w)⁻¹) (s * ζ ^ 2)⁻¹ ζ := by
      have h1 : HasDerivAt (fun w : ℂ ↦ s * w) s ζ := by
        simpa using (hasDerivAt_id ζ).const_mul s
      refine (h1.inv (mul_ne_zero hs hζ)).neg.congr_deriv ?_
      field_simp
    simpa [piiiLaxB] using hinv.mul_const (piiiLaxA₂ (a₂ s) (b₂ s) (c₂ s) i j)

/-- **Forward direction (zero-curvature → Painlevé III ($D_7$))**:
If any smooth Lax pair `(A, B)` of the form `(8.3.1)` with `b₂(t) = i t y(t)` obeys the two
invariants `det A_{-2} = -t²/4`, `tr(A_{-1} A_{-2}) = -α t / 2`, and zero-curvature
`∂_s A - ∂_ζ B + [A, B] = 0` on a neighborhood of `s ≠ 0` with `y s ≠ 0`, then `y` solves
the Painlevé III ($D_7$) equation `(8.3.2)` at `s`. -/
theorem piii_equation_of_zero_curvature {α s : ℂ} {a₁ c₁ a₂ c₂ y : ℂ → ℂ}
    (hs : s ≠ 0) (hy0 : y s ≠ 0)
    (ha₁ : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ a₁ t)
    (hc₁ : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ c₁ t)
    (ha₂ : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ a₂ t)
    (hc₂ : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ c₂ t)
    (hy : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ y t)
    (hdet : ∀ᶠ t in 𝓝 s, (piiiLaxA₂ (a₂ t) (I * t * y t) (c₂ t)).det = -t ^ 2 / 4)
    (htr : ∀ᶠ t in 𝓝 s,
      (piiiLaxA₁ (a₁ t) (c₁ t) * piiiLaxA₂ (a₂ t) (I * t * y t) (c₂ t)).trace =
        -(α * t / 2))
    (hzc : ∀ᶠ t in 𝓝 s, ∀ ζ ≠ 0,
      deriv (fun u ↦ piiiLaxA (a₁ u) (c₁ u) (a₂ u) (I * u * y u) (c₂ u) ζ) t -
        deriv (fun w ↦ piiiLaxB (a₂ t) (I * t * y t) (c₂ t) t w) ζ +
        (piiiLaxA (a₁ t) (c₁ t) (a₂ t) (I * t * y t) (c₂ t) ζ *
          piiiLaxB (a₂ t) (I * t * y t) (c₂ t) t ζ -
         piiiLaxB (a₂ t) (I * t * y t) (c₂ t) t ζ *
          piiiLaxA (a₁ t) (c₁ t) (a₂ t) (I * t * y t) (c₂ t) ζ) = 0) :
    HasDerivAt (deriv y) (piiiODE α s (y s) (deriv y s)) s := by
  have hb₂ : ∀ᶠ t in 𝓝 s, HasDerivAt (fun u ↦ I * u * y u)
      (I * y t + I * t * deriv y t) t := by
    filter_upwards [hy] with t hyt
    refine (((hasDerivAt_id t).const_mul I).mul hyt.hasDerivAt).congr_deriv ?_
    simp only [id_eq]; ring
  have hrel : ∀ᶠ t in 𝓝 s,
      deriv a₁ t = y t ∧
      t * deriv a₂ t - a₂ t = -I * c₂ t - I * t * y t * c₁ t ∧
      t ^ 2 * deriv y t = 2 * t * a₁ t * y t + 2 * a₂ t := by
    filter_upwards [ha₁, hc₁, ha₂, hc₂, hb₂, hzc, isOpen_ne.mem_nhds hs] with
      t ha₁t hc₁t ha₂t hc₂t hb₂t hzct ht0
    have hdAB : ∀ ζ : ℂ, ζ ≠ 0 → _ := fun ζ hζ ↦
      piii_hasDerivAt_A_B ht0 hζ ha₁t.hasDerivAt hc₁t.hasDerivAt ha₂t.hasDerivAt hb₂t
        hc₂t.hasDerivAt
    have hcoeff : ∀ ζ : ℂ, ζ ≠ 0 →
        ζ⁻¹ • (!![deriv a₁ t, 0; deriv c₁ t, -deriv a₁ t] -
          t⁻¹ • (piiiLead * piiiLaxA₂ (a₂ t) (I * t * y t) (c₂ t) -
            piiiLaxA₂ (a₂ t) (I * t * y t) (c₂ t) * piiiLead)) +
        (ζ ^ 2)⁻¹ •
          (!![deriv a₂ t, I * y t + I * t * deriv y t; deriv c₂ t, -deriv a₂ t] -
          t⁻¹ • piiiLaxA₂ (a₂ t) (I * t * y t) (c₂ t) -
          t⁻¹ • (piiiLaxA₁ (a₁ t) (c₁ t) * piiiLaxA₂ (a₂ t) (I * t * y t) (c₂ t) -
            piiiLaxA₂ (a₂ t) (I * t * y t) (c₂ t) * piiiLaxA₁ (a₁ t) (c₁ t))) = 0 := by
      intro ζ hζ
      obtain ⟨hdA, hdB⟩ := hdAB ζ hζ
      have hz := hzct ζ hζ
      rw [hdA.deriv, hdB.deriv] at hz
      rwa [piiiLaxA, piiiLaxB, piii_zero_curvature_decomp ht0 hζ] at hz
    obtain ⟨hP, hQ⟩ := (pole_sum_eq_zero_iff _ _).1 hcoeff
    have e00 := congrFun (congrFun hP 0) 0
    have q00 := congrFun (congrFun hQ 0) 0
    have q01 := congrFun (congrFun hQ 0) 1
    simp [piiiLead, piiiLaxA₁, piiiLaxA₂] at e00 q00 q01
    refine ⟨?_, ?_, ?_⟩
    · field_simp [ht0] at e00
      linear_combination e00 - y t * I_sq
    · field_simp [ht0] at q00
      linear_combination q00
    · field_simp [ht0] at q01
      apply mul_left_cancel₀ I_ne_zero
      linear_combination q01
  have h1s := hrel.self_of_nhds
  have hdets := hdet.self_of_nhds
  have htrs := htr.self_of_nhds
  simp [piiiLaxA₂, Matrix.det_fin_two_of] at hdets
  simp [piiiLaxA₁, piiiLaxA₂, Matrix.trace_fin_two] at htrs
  have hdy : deriv y =ᶠ[𝓝 s] fun t ↦ (2 * t * a₁ t * y t + 2 * a₂ t) / t ^ 2 := by
    filter_upwards [hrel, isOpen_ne.mem_nhds hs] with t ht ht0
    have h := ht.2.2
    field_simp [ht0]; linear_combination h
  have hnum : HasDerivAt (fun t ↦ 2 * t * a₁ t * y t + 2 * a₂ t)
      (2 * a₁ s * y s + 2 * s * deriv a₁ s * y s +
        2 * s * a₁ s * deriv y s + 2 * deriv a₂ s) s := by
    have h1 := ((((hasDerivAt_id s).const_mul 2).mul ha₁.self_of_nhds.hasDerivAt).mul
      hy.self_of_nhds.hasDerivAt).add (ha₂.self_of_nhds.hasDerivAt.const_mul 2)
    refine h1.congr_deriv ?_
    simp only [id_eq, Pi.mul_apply]; ring
  have hquot := hnum.div (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs)
  refine (hquot.congr_of_eventuallyEq hdy).congr_deriv ?_
  rw [piiiODE]
  have ha1' : deriv a₁ s = y s := h1s.1
  have ha2' : s * deriv a₂ s - a₂ s = -I * c₂ s - I * s * y s * c₁ s := h1s.2.1
  have hdy_s : s ^ 2 * deriv y s = 2 * s * a₁ s * y s + 2 * a₂ s := h1s.2.2
  rw [ha1']
  push_cast
  simp only [pow_one]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 hs) hy0)
  have hL : s ^ 4 * y s *
      (((2 * a₁ s * y s + 2 * s * y s * y s + 2 * s * a₁ s * deriv y s +
        2 * deriv a₂ s) * s ^ 2 -
        (2 * s * a₁ s * y s + 2 * a₂ s) * (2 * s)) / (s ^ 2) ^ 2) =
      y s * ((2 * a₁ s * y s + 2 * s * y s * y s + 2 * s * a₁ s * deriv y s +
        2 * deriv a₂ s) * s ^ 2 -
        (2 * s * a₁ s * y s + 2 * a₂ s) * (2 * s)) := by
    field_simp [hs]
  have hR : s ^ 4 * y s *
      (deriv y s ^ 2 / y s - deriv y s / s + 2 * y s ^ 2 / s + α / s ^ 2 - 1 / (s ^ 2 * y s)) =
      s ^ 4 * deriv y s ^ 2 - s ^ 3 * y s * deriv y s + 2 * s ^ 3 * y s ^ 3 + α * s ^ 2 * y s -
        s ^ 2 := by
    field_simp [hs, hy0]
  rw [hL, hR]
  linear_combination (2 * s * y s) * ha2' - (2 * s * y s) * htrs + 4 * hdets +
    (-s ^ 2 * deriv y s + s * y s - 2 * a₂ s) * hdy_s

/-- Canonical `a₂` entry built from `(y, a₁)`: `a₂(t) = t² y'(t) / 2 - t a₁(t) y(t)`. -/
noncomputable def piiiCanonA₂ (y a₁ : ℂ → ℂ) (t : ℂ) : ℂ :=
  t ^ 2 * deriv y t / 2 - t * a₁ t * y t

/-- Canonical `c₂` entry fixed by `det A_{-2} = -t² / 4`. -/
noncomputable def piiiCanonC₂ (y a₁ : ℂ → ℂ) (t : ℂ) : ℂ :=
  (t ^ 2 / 4 - piiiCanonA₂ y a₁ t ^ 2) / (I * t * y t)

/-- Canonical `c₁` entry fixed by `tr(A_{-1} A_{-2}) = -α t / 2`. -/
noncomputable def piiiCanonC₁ (α : ℂ) (y a₁ : ℂ → ℂ) (t : ℂ) : ℂ :=
  (-(α * t / 2) - 2 * a₁ t * piiiCanonA₂ y a₁ t + I * piiiCanonC₂ y a₁ t) / (I * t * y t)

/-- The canonical Lax matrices built from `(α, y, a₁)` satisfy both invariants identically
whenever `t ≠ 0` and `y t ≠ 0`. -/
theorem piiiCanon_invariants {α t : ℂ} {y a₁ : ℂ → ℂ} (ht : t ≠ 0) (hy : y t ≠ 0) :
    (piiiLaxA₂ (piiiCanonA₂ y a₁ t) (I * t * y t) (piiiCanonC₂ y a₁ t)).det =
      -t ^ 2 / 4 ∧
    (piiiLaxA₁ (a₁ t) (piiiCanonC₁ α y a₁ t) *
      piiiLaxA₂ (piiiCanonA₂ y a₁ t) (I * t * y t) (piiiCanonC₂ y a₁ t)).trace =
        -(α * t / 2) := by
  have hb : I * t * y t ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero ht) hy
  constructor
  · simp [piiiLaxA₂, piiiCanonC₂, Matrix.det_fin_two_of]
    field_simp [hb]; ring
  · simp [piiiLaxA₁, piiiLaxA₂, piiiCanonC₁, Matrix.trace_fin_two]
    field_simp [hb]; ring

/-- **Full zero-curvature equivalence for Painlevé III ($D_7$) `(8.3.2)`**:
Given smooth `y` with `y s ≠ 0` and `a₁` with `a₁' = y` near `s ≠ 0`, the canonical Lax pair
`(A, B)` of `(8.3.1)` (which automatically obeys `det A_{-2} = -t²/4` and
`tr(A_{-1} A_{-2}) = -α t / 2`) satisfies zero-curvature compatibility
`∂_s A - ∂_ζ B + [A, B] = 0` for all `ζ ≠ 0` **if and only if** `y` satisfies the Painlevé
III ($D_7$) equation `y'' = y'²/y - y'/s + 2y²/s + α/s² - 1/(s² y)` at `s`. -/
theorem piii_zero_curvature_iff {α s : ℂ} {y a₁ : ℂ → ℂ}
    (hs : s ≠ 0) (hy0 : y s ≠ 0)
    (hy : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ y t)
    (hdy : DifferentiableAt ℂ (deriv y) s)
    (ha₁ : ∀ᶠ t in 𝓝 s, HasDerivAt a₁ (y t) t) :
    (∀ ζ ≠ 0,
      deriv (fun t ↦ piiiLaxA (a₁ t) (piiiCanonC₁ α y a₁ t) (piiiCanonA₂ y a₁ t)
        (I * t * y t) (piiiCanonC₂ y a₁ t) ζ) s -
      deriv (fun w ↦ piiiLaxB (piiiCanonA₂ y a₁ s) (I * s * y s)
        (piiiCanonC₂ y a₁ s) s w) ζ +
      (piiiLaxA (a₁ s) (piiiCanonC₁ α y a₁ s) (piiiCanonA₂ y a₁ s)
        (I * s * y s) (piiiCanonC₂ y a₁ s) ζ *
       piiiLaxB (piiiCanonA₂ y a₁ s) (I * s * y s) (piiiCanonC₂ y a₁ s) s ζ -
       piiiLaxB (piiiCanonA₂ y a₁ s) (I * s * y s) (piiiCanonC₂ y a₁ s) s ζ *
       piiiLaxA (a₁ s) (piiiCanonC₁ α y a₁ s) (piiiCanonA₂ y a₁ s)
        (I * s * y s) (piiiCanonC₂ y a₁ s) ζ) = 0) ↔
    deriv (deriv y) s = piiiODE α s (y s) (deriv y s) := by
  set a₂ := piiiCanonA₂ y a₁
  set b₂ := fun t ↦ I * t * y t
  set c₂ := piiiCanonC₂ y a₁
  set c₁ := piiiCanonC₁ α y a₁
  have hb0 : b₂ s ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero hs) hy0
  have ha₁_s : HasDerivAt a₁ (y s) s := ha₁.self_of_nhds
  have hy_s : HasDerivAt y (deriv y s) s := hy.self_of_nhds.hasDerivAt
  have hb₂_s : HasDerivAt b₂ (I * y s + I * s * deriv y s) s := by
    refine (((hasDerivAt_id s).const_mul I).mul hy_s).congr_deriv ?_
    simp only [id_eq]; ring
  have ha₂_s : HasDerivAt a₂
      (s * deriv y s + s ^ 2 * deriv (deriv y) s / 2 - a₁ s * y s -
        s * y s ^ 2 - s * a₁ s * deriv y s) s := by
    have h1 := (((hasDerivAt_pow 2 s).mul hdy.hasDerivAt).div_const 2).sub
      (((hasDerivAt_id s).mul ha₁_s).mul hy_s)
    refine h1.congr_deriv ?_
    simp only [id_eq, Pi.mul_apply]; push_cast; ring
  have hc₂_diff : DifferentiableAt ℂ c₂ s := by
    have hnum : DifferentiableAt ℂ (fun t ↦ t ^ 2 / 4 - a₂ t ^ 2) s :=
      ((differentiableAt_id.pow 2).div_const 4).sub (ha₂_s.differentiableAt.pow 2)
    exact hnum.div hb₂_s.differentiableAt hb0
  have hc₁_diff : DifferentiableAt ℂ c₁ s := by
    have hnum : DifferentiableAt ℂ
        (fun t ↦ -(α * t / 2) - 2 * a₁ t * a₂ t + I * c₂ t) s :=
      ((((differentiableAt_id.const_mul α).div_const 2).neg).sub
        ((ha₁_s.differentiableAt.const_mul 2).mul ha₂_s.differentiableAt)).add
        (hc₂_diff.const_mul I)
    exact hnum.div hb₂_s.differentiableAt hb0
  have hdet_ev : (fun t : ℂ ↦ t ^ 2 / 4) =ᶠ[𝓝 s]
      fun t ↦ a₂ t ^ 2 + b₂ t * c₂ t := by
    have hne : ∀ᶠ t in 𝓝 s, y t ≠ 0 := hy_s.continuousAt.eventually_ne hy0
    filter_upwards [isOpen_ne.mem_nhds hs, hne] with t ht0 hyt0
    have h1 := (piiiCanon_invariants (α := α) (a₁ := a₁) ht0 hyt0).1
    simp [piiiLaxA₂, Matrix.det_fin_two_of] at h1
    linear_combination h1
  have htr_ev : (fun t : ℂ ↦ -(α * t / 2)) =ᶠ[𝓝 s]
      fun t ↦ 2 * a₁ t * a₂ t - I * c₂ t + b₂ t * c₁ t := by
    have hne : ∀ᶠ t in 𝓝 s, y t ≠ 0 := hy_s.continuousAt.eventually_ne hy0
    filter_upwards [isOpen_ne.mem_nhds hs, hne] with t ht0 hyt0
    have h2 := (piiiCanon_invariants (α := α) (a₁ := a₁) ht0 hyt0).2
    simp [piiiLaxA₁, piiiLaxA₂, Matrix.trace_fin_two] at h2
    linear_combination -h2
  have hdet_s : a₂ s ^ 2 + b₂ s * c₂ s = s ^ 2 / 4 := hdet_ev.self_of_nhds.symm
  have htr_s : 2 * a₁ s * a₂ s - I * c₂ s + b₂ s * c₁ s = -(α * s / 2) :=
    htr_ev.self_of_nhds.symm
  have hdet_d : 2 * a₂ s * deriv a₂ s + (I * y s + I * s * deriv y s) * c₂ s +
      b₂ s * deriv c₂ s = s / 2 := by
    have hL := ((ha₂_s.pow 2).add
      (hb₂_s.mul hc₂_diff.hasDerivAt)).congr_of_eventuallyEq hdet_ev
    have hR : HasDerivAt (fun t : ℂ ↦ t ^ 2 / 4) (s / 2) s := by
      refine ((hasDerivAt_pow 2 s).div_const 4).congr_deriv ?_; push_cast; ring
    have heq := hL.unique hR
    rw [ha₂_s.deriv]
    push_cast at heq
    linear_combination heq
  have htr_d : 2 * y s * a₂ s + 2 * a₁ s * deriv a₂ s - I * deriv c₂ s +
      (I * y s + I * s * deriv y s) * c₁ s + b₂ s * deriv c₁ s = -(α / 2) := by
    have hL := ((((ha₁_s.const_mul 2).mul ha₂_s).sub (hc₂_diff.hasDerivAt.const_mul I)).add
      (hb₂_s.mul hc₁_diff.hasDerivAt)).congr_of_eventuallyEq htr_ev
    have hR : HasDerivAt (fun t : ℂ ↦ -(α * t / 2)) (-(α / 2)) s := by
      refine (((hasDerivAt_id s).const_mul α).div_const 2).neg.congr_deriv ?_; ring
    have heq := hL.unique hR
    rw [ha₂_s.deriv]
    linear_combination heq
  have hzc_iff : (∀ ζ ≠ 0,
      deriv (fun t ↦ piiiLaxA (a₁ t) (c₁ t) (a₂ t) (b₂ t) (c₂ t) ζ) s -
      deriv (fun w ↦ piiiLaxB (a₂ s) (b₂ s) (c₂ s) s w) ζ +
      (piiiLaxA (a₁ s) (c₁ s) (a₂ s) (b₂ s) (c₂ s) ζ *
       piiiLaxB (a₂ s) (b₂ s) (c₂ s) s ζ -
       piiiLaxB (a₂ s) (b₂ s) (c₂ s) s ζ *
       piiiLaxA (a₁ s) (c₁ s) (a₂ s) (b₂ s) (c₂ s) ζ) = 0) ↔
      (!![y s, 0; deriv c₁ s, -y s] -
        s⁻¹ • (piiiLead * piiiLaxA₂ (a₂ s) (b₂ s) (c₂ s) -
          piiiLaxA₂ (a₂ s) (b₂ s) (c₂ s) * piiiLead) = 0 ∧
       !![deriv a₂ s, I * y s + I * s * deriv y s; deriv c₂ s, -deriv a₂ s] -
        s⁻¹ • piiiLaxA₂ (a₂ s) (b₂ s) (c₂ s) -
        s⁻¹ • (piiiLaxA₁ (a₁ s) (c₁ s) * piiiLaxA₂ (a₂ s) (b₂ s) (c₂ s) -
          piiiLaxA₂ (a₂ s) (b₂ s) (c₂ s) * piiiLaxA₁ (a₁ s) (c₁ s)) = 0) := by
    rw [← pole_sum_eq_zero_iff]
    refine forall_congr' fun ζ ↦ imp_congr_right fun hζ ↦ ?_
    obtain ⟨hdA, hdB⟩ :=
      piii_hasDerivAt_A_B hs hζ ha₁_s hc₁_diff.hasDerivAt ha₂_s hb₂_s hc₂_diff.hasDerivAt
    rw [hdA.deriv, hdB.deriv, ← ha₂_s.deriv, piiiLaxA, piiiLaxB,
      piii_zero_curvature_decomp hs hζ]
  rw [hzc_iff]
  have ha₂_eq : a₂ s = s ^ 2 * deriv y s / 2 - s * a₁ s * y s := rfl
  have ha₂_deriv_eq : deriv a₂ s = s * deriv y s + s ^ 2 * deriv (deriv y) s / 2 -
      a₁ s * y s - s * y s ^ 2 - s * a₁ s * deriv y s := ha₂_s.deriv
  have hkey : s * deriv a₂ s - a₂ s - (-I * c₂ s - b₂ s * c₁ s) =
      s ^ 3 / 2 * (deriv (deriv y) s - piiiODE α s (y s) (deriv y s)) := by
    rw [ha₂_deriv_eq, piiiODE]
    have hIc : I * c₂ s = (s ^ 2 / 4 - a₂ s ^ 2) / (s * y s) :=
      (eq_div_iff (mul_ne_zero hs hy0)).2 (by linear_combination hdet_s)
    have hbc : b₂ s * c₁ s = -(α * s / 2) - 2 * a₁ s * a₂ s + I * c₂ s := by
      linear_combination htr_s
    rw [show -I * c₂ s = -(I * c₂ s) by ring, hbc, hIc, ha₂_eq]
    field_simp [hs, hy0]; ring
  constructor
  · rintro ⟨-, hQ⟩
    have q00 := congrFun (congrFun hQ 0) 0
    simp [piiiLaxA₁, piiiLaxA₂] at q00
    have h00 : s * deriv a₂ s - a₂ s - (-I * c₂ s - b₂ s * c₁ s) = 0 := by
      field_simp [hs] at q00; linear_combination q00
    rw [hkey] at h00
    have hs3 : s ^ 3 / 2 ≠ 0 := div_ne_zero (pow_ne_zero 3 hs) (by norm_num)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h00).resolve_left hs3)
  · intro hode
    have h00 : s * deriv a₂ s - a₂ s = -I * c₂ s - b₂ s * c₁ s := by
      have h := hkey; rw [hode, sub_self, mul_zero] at h; linear_combination h
    have h01 : s * (I * y s + I * s * deriv y s) - b₂ s =
        2 * a₁ s * b₂ s + 2 * I * a₂ s := by
      simp only [b₂, ha₂_eq]; ring
    have h10 : s * deriv c₂ s - c₂ s = 2 * c₁ s * a₂ s - 2 * a₁ s * c₂ s := by
      apply mul_left_cancel₀ hb0
      linear_combination s * hdet_d - 2 * hdet_s - 2 * a₂ s * h00 - c₂ s * h01
    have hc1 : s * deriv c₁ s = 2 * I * a₂ s := by
      apply mul_left_cancel₀ hb0
      have hb_def : b₂ s = I * s * y s := rfl
      linear_combination s * htr_d - htr_s - 2 * a₁ s * h00 + I * h10 - c₁ s * h01 -
        (2 * a₂ s * y s * s) * I_sq - (2 * I * a₂ s) * hb_def
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [piiiLead, piiiLaxA₂, b₂]
      · field_simp [hs]; linear_combination (y s) * I_sq
      · field_simp [hs]; linear_combination hc1
      · field_simp [hs]; linear_combination (-y s) * I_sq
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [piiiLaxA₁, piiiLaxA₂]
      · field_simp [hs]; linear_combination h00
      · field_simp [hs]; linear_combination h01
      · field_simp [hs]; linear_combination h10
      · field_simp [hs]; linear_combination -h00

/-! ### 2. Ch. 11: Inhomogeneous Painlevé II Bäcklund shift & special solutions -/

/-- The Bäcklund–Schlesinger shift `α ↦ α + 1` of `(11.3.3)`. -/
noncomputable def piiBacklund (α : ℂ) (u : ℂ → ℂ) (s : ℂ) : ℂ :=
  -u s + (2 * α + 1) / (2 * u s ^ 2 + s - 2 * deriv u s)

/-- **Bäcklund shift `(11.3.3)`**: If `u` solves `u'' = s u + 2 u³ - α` near `s` and
`2 u(s)² + s - 2 u'(s) ≠ 0`, then `u_next := piiBacklund α u` solves
`u_next'' = s u_next + 2 u_next³ - (α + 1)` at `s`. -/
theorem piiBacklund_solves {α s : ℂ} {u : ℂ → ℂ}
    (hu : ∀ᶠ t in 𝓝 s, HasDerivAt u (deriv u t) t)
    (hu' : ∀ᶠ t in 𝓝 s, HasDerivAt (deriv u) (t * u t + 2 * u t ^ 3 - α) t)
    (hD : 2 * u s ^ 2 + s - 2 * deriv u s ≠ 0) :
    HasDerivAt (deriv (piiBacklund α u))
      (s * piiBacklund α u s + 2 * piiBacklund α u s ^ 3 - (α + 1)) s ∧
    iteratedDeriv 2 (piiBacklund α u) s =
      s * piiBacklund α u s + 2 * piiBacklund α u s ^ 3 - (α + 1) := by
  set D : ℂ → ℂ := fun t ↦ 2 * u t ^ 2 + t - 2 * deriv u t
  set v : ℂ → ℂ := piiBacklund α u
  have hD_deriv : ∀ᶠ t in 𝓝 s, HasDerivAt D (2 * α + 1 - 2 * u t * D t) t := by
    filter_upwards [hu, hu'] with t hut hu't
    have h1 := ((((hut.pow 2).const_mul 2).add (hasDerivAt_id t)).sub (hu't.const_mul 2))
    refine h1.congr_deriv ?_
    simp only [D]; push_cast; ring
  have hD_ne : ∀ᶠ t in 𝓝 s, D t ≠ 0 :=
    hD_deriv.self_of_nhds.continuousAt.eventually_ne hD
  have hv_deriv : ∀ᶠ t in 𝓝 s, HasDerivAt v ((D t - t) / 2 - v t ^ 2) t := by
    filter_upwards [hu, hD_deriv, hD_ne] with t hut hDt hDt0
    have h1 := hut.neg.add ((hasDerivAt_const t (2 * α + 1)).div hDt hDt0)
    refine h1.congr_deriv ?_
    have hv_def : v t = -u t + (2 * α + 1) / D t := rfl
    have hD_def : D t - t = 2 * u t ^ 2 - 2 * deriv u t := by simp only [D]; ring
    rw [hv_def, hD_def]
    field_simp [hDt0]; ring
  have hv'_eq : deriv v =ᶠ[𝓝 s] fun t ↦ (D t - t) / 2 - v t ^ 2 := by
    filter_upwards [hv_deriv] with t hvt using hvt.deriv
  have hv'' : HasDerivAt (deriv v) (s * v s + 2 * v s ^ 3 - (α + 1)) s := by
    have h1 := ((hD_deriv.self_of_nhds.sub (hasDerivAt_id s)).div_const 2).sub
      (hv_deriv.self_of_nhds.pow 2)
    refine (h1.congr_of_eventuallyEq hv'_eq).congr_deriv ?_
    have hsum : (u s + v s) * D s = 2 * α + 1 := by
      have hv_def : v s = -u s + (2 * α + 1) / D s := rfl
      have hDs : D s ≠ 0 := hD
      rw [hv_def]
      field_simp [hDs]; ring
    push_cast
    linear_combination -hsum
  refine ⟨hv'', ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hv''.deriv]

/-- **Trivial rational solution (`α = 0`)**: `u(s) = 0` solves `u'' = s u + 2 u³ - 0`. -/
theorem pii_zero_sol (s : ℂ) :
    HasDerivAt (deriv fun _ : ℂ ↦ (0 : ℂ)) (s * 0 + 2 * (0 : ℂ) ^ 3 - 0) s ∧
    iteratedDeriv 2 (fun _ : ℂ ↦ (0 : ℂ)) s = s * 0 + 2 * (0 : ℂ) ^ 3 - 0 := by
  have hd : (deriv fun _ : ℂ ↦ (0 : ℂ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  have h1 : HasDerivAt (deriv fun _ : ℂ ↦ (0 : ℂ)) (s * 0 + 2 * (0 : ℂ) ^ 3 - 0) s := by
    rw [hd]; simpa using hasDerivAt_const s (0 : ℂ)
  exact ⟨h1, by rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv]⟩

/-- **Rational solution (`α = 1`)**: `u(s) = 1 / s` solves `u'' = s u + 2 u³ - 1`
for `s ≠ 0`. -/
theorem pii_rational_one {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (deriv fun t : ℂ ↦ t⁻¹) (s * s⁻¹ + 2 * (s⁻¹) ^ 3 - 1) s ∧
    iteratedDeriv 2 (fun t : ℂ ↦ t⁻¹) s = s * s⁻¹ + 2 * (s⁻¹) ^ 3 - 1 := by
  have hd : deriv (fun t : ℂ ↦ t⁻¹) =ᶠ[𝓝 s] fun t ↦ -(t ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    rw [(hasDerivAt_inv ht).deriv]
  have h1 : HasDerivAt (deriv fun t : ℂ ↦ t⁻¹) (s * s⁻¹ + 2 * (s⁻¹) ^ 3 - 1) s := by
    have h2 := ((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs)).neg
    refine (h2.congr_of_eventuallyEq hd).congr_deriv ?_
    push_cast; field_simp [hs]; ring
  exact ⟨h1, by rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv]⟩

/-- **Rational solution (`α = -1`)**: `u(s) = -1 / s` solves `u'' = s u + 2 u³ - (-1)`
for `s ≠ 0`. -/
theorem pii_rational_neg_one {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (deriv fun t : ℂ ↦ -t⁻¹) (s * (-s⁻¹) + 2 * (-s⁻¹) ^ 3 - (-1)) s ∧
    iteratedDeriv 2 (fun t : ℂ ↦ -t⁻¹) s = s * (-s⁻¹) + 2 * (-s⁻¹) ^ 3 - (-1) := by
  have hd : deriv (fun t : ℂ ↦ -t⁻¹) =ᶠ[𝓝 s] fun t ↦ (t ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    have hneg : HasDerivAt (fun w : ℂ ↦ -w⁻¹) (t ^ 2)⁻¹ t :=
      (hasDerivAt_inv ht).neg.congr_deriv (neg_neg _)
    exact hneg.deriv
  have h1 : HasDerivAt (deriv fun t : ℂ ↦ -t⁻¹)
      (s * (-s⁻¹) + 2 * (-s⁻¹) ^ 3 - (-1)) s := by
    have h2 := (hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs)
    refine (h2.congr_of_eventuallyEq hd).congr_deriv ?_
    push_cast; field_simp [hs]; ring
  exact ⟨h1, by rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv]⟩

/-- **Rational solution (`α = 2`)**: `u(s) = -1/s + 3 s² / (s³ + 4)` solves
`u'' = s u + 2 u³ - 2` for `s ≠ 0` and `s³ + 4 ≠ 0` (obtained by applying the Bäcklund
shift to `u(s; 1) = 1/s`). -/
theorem pii_rational_two {s : ℂ} (hs : s ≠ 0) (hs3 : s ^ 3 + 4 ≠ 0) :
    let u2 : ℂ → ℂ := fun t ↦ -t⁻¹ + 3 * t ^ 2 / (t ^ 3 + 4)
    HasDerivAt (deriv u2) (s * u2 s + 2 * u2 s ^ 3 - 2) s ∧
    iteratedDeriv 2 u2 s = s * u2 s + 2 * u2 s ^ 3 - 2 := by
  intro u2
  have hu : ∀ᶠ t in 𝓝 s,
      HasDerivAt (fun w : ℂ ↦ w⁻¹) (deriv (fun w : ℂ ↦ w⁻¹) t) t := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    exact (hasDerivAt_inv ht).differentiableAt.hasDerivAt
  have hu' : ∀ᶠ t in 𝓝 s,
      HasDerivAt (deriv fun w : ℂ ↦ w⁻¹) (t * t⁻¹ + 2 * (t⁻¹) ^ 3 - 1) t := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    exact (pii_rational_one ht).1
  have hD : 2 * (s⁻¹) ^ 2 + s - 2 * deriv (fun w : ℂ ↦ w⁻¹) s ≠ 0 := by
    rw [(hasDerivAt_inv hs).deriv]
    have heq : 2 * (s⁻¹) ^ 2 + s - 2 * (-(s ^ 2)⁻¹) = (s ^ 3 + 4) / s ^ 2 := by
      field_simp [hs]; ring
    rw [heq]
    exact div_ne_zero hs3 (pow_ne_zero 2 hs)
  have hback := piiBacklund_solves hu hu' hD
  have heq : piiBacklund 1 (fun w : ℂ ↦ w⁻¹) =ᶠ[𝓝 s] u2 := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    simp only [piiBacklund, u2, (hasDerivAt_inv ht).deriv]
    field_simp [ht]; ring
  have hdeq : deriv (piiBacklund 1 fun w : ℂ ↦ w⁻¹) =ᶠ[𝓝 s] deriv u2 :=
    heq.deriv
  have hval : piiBacklund 1 (fun w : ℂ ↦ w⁻¹) s = u2 s := heq.self_of_nhds
  rw [show (1 : ℂ) + 1 = 2 by norm_num, hval] at hback
  have h1 : HasDerivAt (deriv u2) (s * u2 s + 2 * u2 s ^ 3 - 2) s :=
    hback.1.congr_of_eventuallyEq hdeq.symm
  exact ⟨h1, by rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv]⟩

/-- **Airy solutions (`α = ±1/2`) from the rescaled Airy ODE `φ'' = -(s/2) φ`**:
If `φ'' = -(s/2) φ` near `s` and `φ s ≠ 0`, then `u = φ'/φ` solves `P_II(1/2)` and `-φ'/φ`
solves `P_II(-1/2)`. -/
theorem pii_airy_of_ode {s : ℂ} {φ : ℂ → ℂ}
    (hφ : ∀ᶠ t in 𝓝 s, HasDerivAt φ (deriv φ t) t)
    (hφ' : ∀ᶠ t in 𝓝 s, HasDerivAt (deriv φ) (-(t / 2) * φ t) t)
    (h0 : φ s ≠ 0) :
    let u := fun t ↦ deriv φ t / φ t
    (HasDerivAt (deriv u) (s * u s + 2 * u s ^ 3 - 1 / 2) s ∧
      iteratedDeriv 2 u s = s * u s + 2 * u s ^ 3 - 1 / 2) ∧
    (HasDerivAt (deriv fun t ↦ -u t) (s * (-u s) + 2 * (-u s) ^ 3 - (-1 / 2)) s ∧
      iteratedDeriv 2 (fun t ↦ -u t) s = s * (-u s) + 2 * (-u s) ^ 3 - (-1 / 2)) := by
  intro u
  have hne : ∀ᶠ t in 𝓝 s, φ t ≠ 0 := hφ.self_of_nhds.continuousAt.eventually_ne h0
  have hu : ∀ᶠ t in 𝓝 s, HasDerivAt u (-(t / 2) - u t ^ 2) t := by
    filter_upwards [hφ, hφ', hne] with t hφt hφ't ht0
    refine (hφ't.div hφt ht0).congr_deriv ?_
    simp only [u]; field_simp [ht0]
  have hdu : deriv u =ᶠ[𝓝 s] fun t ↦ -(t / 2) - u t ^ 2 := by
    filter_upwards [hu] with t hut using hut.deriv
  have h1 : HasDerivAt (deriv u) (s * u s + 2 * u s ^ 3 - 1 / 2) s := by
    have h2 := ((hasDerivAt_id s).div_const 2).neg.sub (hu.self_of_nhds.pow 2)
    refine (h2.congr_of_eventuallyEq hdu).congr_deriv ?_
    push_cast; ring
  have hdu_neg : deriv (fun t ↦ -u t) =ᶠ[𝓝 s] fun t ↦ -deriv u t := by
    filter_upwards [hu] with t hut
    have hneg : HasDerivAt (fun w ↦ -u w) (-( -(t / 2) - u t ^ 2)) t := hut.neg
    rw [hneg.deriv, hut.deriv]
  have h2 : HasDerivAt (deriv fun t ↦ -u t) (s * (-u s) + 2 * (-u s) ^ 3 - (-1 / 2)) s := by
    refine (h1.neg.congr_of_eventuallyEq hdu_neg).congr_deriv ?_; ring
  exact ⟨⟨h1, by rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv]⟩,
    ⟨h2, by rw [iteratedDeriv_succ, iteratedDeriv_one, h2.deriv]⟩⟩

/-- The explicit Airy solution `u(s; 1/2) = -2^(-1/3) Ai'(-2^(-1/3) s) / Ai(-2^(-1/3) s)`. -/
noncomputable def piiAiryU (s : ℂ) : ℂ :=
  -(2 : ℂ) ^ (-1 / 3 : ℂ) * deriv Complex.airyAi (-(2 : ℂ) ^ (-1 / 3 : ℂ) * s) /
    Complex.airyAi (-(2 : ℂ) ^ (-1 / 3 : ℂ) * s)

/-- **Explicit Airy solution (`α = 1/2`)** of Ch. 11: `piiAiryU` solves `u'' = s u + 2 u³ - 1/2`
wherever `Ai(-2^(-1/3) s) ≠ 0`. -/
theorem pii_airy_sol {s : ℂ} (hAi : Complex.airyAi (-(2 : ℂ) ^ (-1 / 3 : ℂ) * s) ≠ 0) :
    HasDerivAt (deriv piiAiryU) (s * piiAiryU s + 2 * piiAiryU s ^ 3 - 1 / 2) s ∧
    iteratedDeriv 2 piiAiryU s = s * piiAiryU s + 2 * piiAiryU s ^ 3 - 1 / 2 := by
  set c : ℂ := (2 : ℂ) ^ (-1 / 3 : ℂ)
  set φ : ℂ → ℂ := fun t ↦ Complex.airyAi (-c * t)
  have hc3 : c ^ 3 = 1 / 2 := by
    simp only [c]
    rw [← cpow_nat_mul]
    norm_num [cpow_neg_one]
  have hlin : ∀ t : ℂ, HasDerivAt (fun w : ℂ ↦ -c * w) (-c) t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have hφ1 : ∀ t : ℂ, HasDerivAt φ (-c * deriv Complex.airyAi (-c * t)) t := fun t ↦ by
    refine ((Complex.hasDerivAt_airyAi (-c * t)).comp t (hlin t)).congr_deriv ?_; ring
  have hφ' : ∀ t : ℂ, HasDerivAt (deriv φ) (-(t / 2) * φ t) t := fun t ↦ by
    have hdeq : deriv φ = fun w ↦ -c * deriv Complex.airyAi (-c * w) :=
      funext fun w ↦ (hφ1 w).deriv
    rw [hdeq]
    have h2 := ((Complex.hasDerivAt_deriv_airyAi (-c * t)).comp t (hlin t)).const_mul (-c)
    refine h2.congr_deriv ?_
    simp only [φ]
    linear_combination -(t * Complex.airyAi (-c * t)) * hc3
  have hu_eq : piiAiryU = fun t ↦ deriv φ t / φ t := by
    funext t
    simp only [piiAiryU, φ, (hφ1 t).deriv, c]
  rw [hu_eq]
  exact (pii_airy_of_ode (.of_forall fun t ↦ (hφ1 t).differentiableAt.hasDerivAt)
    (.of_forall hφ') hAi).1

/-! ### 3. Ch. 13: Painlevé I Flaschka–Newell variable `λ = ζ^(1/2)` -/

/-- The gauge matrix `λ^(σ₃/2) = diag(λ^(1/2), λ^(-1/2))`. -/
noncomputable def piLambdaGauge (l : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![l ^ (1 / 2 : ℂ), 0; 0, l ^ (-1 / 2 : ℂ)]

/-- The meromorphic `λ`-plane Lax matrix `A_λ(λ; s)` of §13.2 (including `(2λ)⁻¹ σ₃`). -/
noncomputable def piALambda (y v s l : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2 * l * v + (2 * l)⁻¹, 4 * I * l ^ 2 * (l ^ 2 - y);
    -4 * I * (l ^ 4 + y * l ^ 2 + y ^ 2 + s / 2), -(2 * l * v + (2 * l)⁻¹)]

/-- The `λ`-plane deformation matrix `B_λ(λ; s)`. -/
noncomputable def piBLambda (y l : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, I * l; -I * l - 2 * I * y / l, 0]

theorem det_piLambdaGauge {l : ℂ} (hl : l ≠ 0) : (piLambdaGauge l).det = 1 := by
  rw [piLambdaGauge, Matrix.det_fin_two_of, ← cpow_add _ _ hl]; norm_num

theorem piLambdaGauge_inv {l : ℂ} (hl : l ≠ 0) :
    (piLambdaGauge l)⁻¹ = !![l ^ (-1 / 2 : ℂ), 0; 0, l ^ (1 / 2 : ℂ)] := by
  rw [inv_eq_of_det_one (det_piLambdaGauge hl), piLambdaGauge]; simp

/-- Exact matrix transformation from `piACan` in the `ζ`-plane to `piALambda` in the `λ`-plane
(`ζ = λ²`, `W(λ; s) = λ^(σ₃/2) Ψ̃(λ²; s)`). -/
theorem piALambda_eq_gauge (y v s : ℂ) {l : ℂ} (hl : l ≠ 0) :
    piALambda y v s l = (2 * l)⁻¹ • pauli₃ +
      (2 * l) • (piLambdaGauge l * piACan y v s (l ^ 2) * (piLambdaGauge l)⁻¹) := by
  have hp1 : l ^ (1 / 2 : ℂ) * l ^ (1 / 2 : ℂ) = l := by
    rw [← cpow_add _ _ hl]; norm_num
  have hp2 : l ^ (-1 / 2 : ℂ) * l ^ (-1 / 2 : ℂ) = l⁻¹ := by
    rw [← cpow_add _ _ hl]; norm_num [cpow_neg_one]
  have hp0 : l ^ (1 / 2 : ℂ) * l ^ (-1 / 2 : ℂ) = 1 := by
    rw [← cpow_add _ _ hl]; norm_num
  rw [piLambdaGauge_inv hl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [piALambda, piLambdaGauge, piACan, pauli₃, Fin.zero_eta, Fin.mk_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
  · linear_combination -(2 * l * v) * hp0
  · linear_combination -(4 * I * l * (l ^ 2 - y)) * hp1
  · have h2 : l ^ (-1 / 2 : ℂ) * (-2 * I * ((l ^ 2) ^ 2 + y * l ^ 2 + y ^ 2 + s / 2)) *
        l ^ (-1 / 2 : ℂ) = (-2 * I * (l ^ 4 + y * l ^ 2 + y ^ 2 + s / 2)) * l⁻¹ := by
      linear_combination (-2 * I * (l ^ 4 + y * l ^ 2 + y ^ 2 + s / 2)) * hp2
    simp only [mul_zero, zero_mul, zero_add, add_zero]
    rw [h2]; field_simp [hl]; ring
  · linear_combination (2 * l * v) * hp0

/-- Exact matrix transformation from `piBCan` in the `ζ`-plane to `piBLambda` in the `λ`-plane. -/
theorem piBLambda_eq_gauge (y : ℂ) {l : ℂ} (hl : l ≠ 0) :
    piBLambda y l = piLambdaGauge l * piBCan y (l ^ 2) * (piLambdaGauge l)⁻¹ := by
  have hp1 : l ^ (1 / 2 : ℂ) * l ^ (1 / 2 : ℂ) = l := by
    rw [← cpow_add _ _ hl]; norm_num
  have hp2 : l ^ (-1 / 2 : ℂ) * l ^ (-1 / 2 : ℂ) = l⁻¹ := by
    rw [← cpow_add _ _ hl]; norm_num [cpow_neg_one]
  rw [piLambdaGauge_inv hl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [piBLambda, piLambdaGauge, piBCan, Fin.zero_eta, Fin.mk_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · ring
  · linear_combination -I * hp1
  · have h2 : l ^ (-1 / 2 : ℂ) * (-I * (l ^ 2 + 2 * y)) * l ^ (-1 / 2 : ℂ) =
        (-I * (l ^ 2 + 2 * y)) * l⁻¹ := by
      linear_combination (-I * (l ^ 2 + 2 * y)) * hp2
    simp only [mul_zero, zero_mul, zero_add, add_zero]
    rw [h2]; field_simp [hl]; ring
  · ring

/-- **Flaschka–Newell `λ`-plane Lax pair** for `W(λ; s) = λ^(σ₃/2) G(s) Ψ(λ²; s)`. -/
theorem pi_lax_lambda {q : PIStokes} {s l : ℂ} {U : Set ℂ}
    {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hq : q.IsCyclic) (h : IsPIFamily q U Ψ C) (hU : IsOpen U) (hs : s ∈ U)
    (hl : l ∈ slitPlane) (hl2 : l ^ 2 ∈ (piRHP q s).contourᶜ) :
    let W := fun t w ↦ piLambdaGauge w * (piG C t * Ψ t (w ^ 2))
    HasDerivAt (W s) (piALambda (piY C s) (deriv (piY C) s) s l * W s l) l ∧
    HasDerivAt (fun t ↦ W t l) (piBLambda (piY C s) l * W s l) s := by
  intro W
  have hl0 : l ≠ 0 := slitPlane_ne_zero hl
  obtain ⟨hζ, hs_lax⟩ := pi_lax_canonical hq h hU hs hl2
  have hu : IsUnit (piLambdaGauge l).det := by rw [det_piLambdaGauge hl0]; exact isUnit_one
  have hD : HasDerivAt piLambdaGauge ((2 * l)⁻¹ • pauli₃ * piLambdaGauge l) l := by
    have hcp : ∀ a : ℂ, HasDerivAt (fun w : ℂ ↦ w ^ a) (a * l⁻¹ * l ^ a) l :=
      fun a ↦ by
      have h1 := ((hasDerivAt_log hl).mul_const a).cexp
      refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [isOpen_ne.mem_nhds hl0] with w hw using cpow_def_of_ne_zero hw a
      · rw [← cpow_def_of_ne_zero hl0]; ring
    refine hasDerivAt_matrix fun i j ↦ ?_
    match i, j with
    | 0, 0 =>
      refine (hcp (1 / 2)).congr_deriv ?_
      simp only [piLambdaGauge, pauli₃, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      field_simp [hl0]; ring
    | 0, 1 =>
      refine (hasDerivAt_const l (0 : ℂ)).congr_deriv ?_
      simp [piLambdaGauge, pauli₃]
    | 1, 0 =>
      refine (hasDerivAt_const l (0 : ℂ)).congr_deriv ?_
      simp [piLambdaGauge, pauli₃]
    | 1, 1 =>
      refine (hcp (-1 / 2)).congr_deriv ?_
      simp only [piLambdaGauge, pauli₃, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      field_simp [hl0]; ring
  constructor
  · have hcomp : HasDerivAt (fun w ↦ piG C s * Ψ s (w ^ 2))
        ((2 * l) • (piACan (piY C s) (deriv (piY C) s) s (l ^ 2) *
          (piG C s * Ψ s (l ^ 2)))) l := by
      have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * l) l := by
        simpa using hasDerivAt_pow 2 l
      exact hζ.scomp (h := fun w : ℂ ↦ w ^ 2) l hsq
    have hprod := hD.mul hcomp
    refine hprod.congr_deriv ?_
    simp only [W]
    rw [piALambda_eq_gauge _ _ _ hl0, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm]
    congr 1
    · rw [Matrix.mul_assoc, smul_mul_assoc]
    · rw [smul_mul_assoc]
      congr 1
      have h1 : (piLambdaGauge l)⁻¹ * piLambdaGauge l = 1 := Matrix.nonsing_inv_mul _ hu
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (piLambdaGauge l)⁻¹ (piLambdaGauge l), h1, Matrix.one_mul]
  · refine (hs_lax.const_mul (piLambdaGauge l)).congr_deriv ?_
    simp only [W, piBLambda_eq_gauge _ hl0, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (piLambdaGauge l)⁻¹ (piLambdaGauge l), Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mul]

/-- **Exact zero-curvature residual in the `λ`-plane**:
`∂_s A_λ - ∂_λ B_λ + [A_λ, B_λ] = 2 λ (y'' - 6 y² - s) σ₃`. -/
theorem pi_zero_curvature_lambda (y v w s : ℂ) {l : ℂ} (hl : l ≠ 0) :
    !![2 * l * w, -4 * I * l ^ 2 * v; -4 * I * (v * l ^ 2 + 2 * y * v + 1 / 2), -2 * l * w] -
      !![0, I; -I + 2 * I * y / l ^ 2, 0] +
      (piALambda y v s l * piBLambda y l - piBLambda y l * piALambda y v s l) =
      (2 * l * (w - 6 * y ^ 2 - s)) • pauli₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [piALambda, piBLambda, pauli₃]
  · field_simp [hl]; ring_nf; simp only [I_sq]; ring
  · field_simp [hl]; ring
  · field_simp [hl]; ring
  · field_simp [hl]; ring_nf; simp only [I_sq]; ring

/-- **Exact zero-curvature residual for the canonical `ζ`-plane Lax pair**:
`∂_s Ã - ∂_ζ B̃ + [Ã, B̃] = (y'' - 6 y² - s) σ₃`. -/
theorem pi_zero_curvature_can (y v w s ζ : ℂ) :
    !![w, -2 * I * v; -2 * I * (v * ζ + 2 * y * v + 1 / 2), -w] - !![0, 0; -I, 0] +
      (piACan y v s ζ * piBCan y ζ - piBCan y ζ * piACan y v s ζ) =
      (w - 6 * y ^ 2 - s) • pauli₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [piACan, piBCan, pauli₃]
  · ring_nf; simp only [I_sq]; ring
  · ring
  · ring
  · ring_nf; simp only [I_sq]; ring

/-! ### 4. Ch. 14: Painlevé II `σ₂`-gauge equivalence (Remark 14.3) -/

/-- The `σ₂`-gauge transformation matrix `e^(-iπ/4 σ₃)` of Remark 14.3. -/
noncomputable def piiSigma2Gauge : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-(π / 4 * I)), 0; 0, exp (π / 4 * I)]

/-- The inverse `σ₂`-gauge matrix `e^(+iπ/4 σ₃)`. -/
noncomputable def piiSigma2GaugeInv : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (π / 4 * I), 0; 0, exp (-(π / 4 * I))]

/-- The Stokes matrices in the `σ₂`-gauge, in the order
`Σ₄, Σ₅, Σ₆, Σ₁, Σ₂, Σ₃`. -/
def piiSigma2Stokes (t₁ t₂ t₃ : ℂ) : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, -t₁; 0, 1], !![1, 0; -t₂, 1], !![1, -t₃; 0, 1],
    !![1, 0; t₁, 1], !![1, t₂; 0, 1], !![1, 0; t₃, 1]]

/-- The homogeneous Painlevé II model RHP in the `σ₂`-gauge (Remark 14.3). -/
noncomputable def piiSigma2RHP (t₁ t₂ t₃ s : ℂ) : ModelRHP (Fin 2) (Fin 6) where
  ray k := Ray.ofAngle (piiAngle k)
  jump k _ := piiSigma2Stokes t₁ t₂ t₃ k
  localBehavior Ψ := Ψ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor := piiGauge s
  expansion _ := 1
  decay := 1

theorem piiSigma2Gauge_mul_inv : piiSigma2Gauge * piiSigma2GaugeInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [piiSigma2Gauge, piiSigma2GaugeInv]
  · rw [← exp_add]; simp
  · rw [← exp_add]; simp

theorem piiSigma2GaugeInv_mul : piiSigma2GaugeInv * piiSigma2Gauge = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [piiSigma2Gauge, piiSigma2GaugeInv]
  · rw [← exp_add]; simp
  · rw [← exp_add]; simp

private theorem exp_neg_quarter_sq : exp (-(π / 4 * I)) * exp (-(π / 4 * I)) = -I := by
  rw [← exp_add, show -(π / 4 * I) + -(π / 4 * I) = -(π / 2 * I) by ring, exp_neg,
    exp_pi_div_two_mul_I, inv_I]

private theorem exp_quarter_mul_self : exp (π / 4 * I) * exp (π / 4 * I) = I := by
  rw [← exp_add, show π / 4 * I + π / 4 * I = π / 2 * I by ring, exp_pi_div_two_mul_I]

theorem piiSigma2Gauge_conj (a b c d : ℂ) :
    piiSigma2Gauge * !![a, b; c, d] * piiSigma2GaugeInv = !![a, -I * b; I * c, d] := by
  have e0 : exp (-(π / 4 * I)) * exp (π / 4 * I) = 1 := by rw [← exp_add]; simp
  have e1 := exp_neg_quarter_sq
  have e2 := exp_quarter_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;> simp [piiSigma2Gauge, piiSigma2GaugeInv]
  · linear_combination a * e0
  · linear_combination b * e1
  · linear_combination c * e2
  · linear_combination d * e0

theorem piiSigma2Gauge_conj_pauli₁ :
    piiSigma2Gauge * pauli₁ * piiSigma2GaugeInv = pauli₂ := by
  rw [pauli₁, piiSigma2Gauge_conj, pauli₂]; simp

/-- **Cubic monodromy constraint in the `σ₂`-gauge** (Remark 14.3):
`t₁ - t₂ + t₃ + t₁ t₂ t₃ = 0 ↔ s₁ + s₂ + s₃ + s₁ s₂ s₃ = 0` for
`(t₁, t₂, t₃) = (i s₁, -i s₂, i s₃)`. -/
theorem piiSigma2_cubic_iff (s₁ s₂ s₃ : ℂ) :
    (I * s₁) - (-I * s₂) + (I * s₃) + (I * s₁) * (-I * s₂) * (I * s₃) = 0 ↔
      s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = 0 := by
  have h : (I * s₁) - (-I * s₂) + (I * s₃) + (I * s₁) * (-I * s₂) * (I * s₃) =
      I * (s₁ + s₂ + s₃ + s₁ * s₂ * s₃) := by
    linear_combination (-I * s₁ * s₂ * s₃) * I_sq
  rw [h, mul_eq_zero, or_iff_right I_ne_zero]

private theorem piiSigma2Stokes_eq (s₁ s₂ s₃ : ℂ) (k : Fin 6) :
    piiSigma2Stokes (I * s₁) (-I * s₂) (I * s₃) k =
      piiSigma2Gauge * piiStokes s₁ s₂ s₃ k * piiSigma2GaugeInv := by
  fin_cases k
  · simp only [piiSigma2Stokes, piiStokes, Fin.zero_eta, Matrix.cons_val_zero, piiSigma2Gauge_conj]
    simp
  · simp only [piiSigma2Stokes, piiStokes, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      piiSigma2Gauge_conj]
    simp
  · simp only [piiSigma2Stokes, piiStokes, Fin.reduceFinMk, Matrix.cons_val, piiSigma2Gauge_conj]
    simp
  · simp only [piiSigma2Stokes, piiStokes, Fin.reduceFinMk, Matrix.cons_val, piiSigma2Gauge_conj]
    simp
  · simp only [piiSigma2Stokes, piiStokes, Fin.reduceFinMk, Matrix.cons_val, piiSigma2Gauge_conj]
    simp
  · simp only [piiSigma2Stokes, piiStokes, Fin.reduceFinMk, Matrix.cons_val, piiSigma2Gauge_conj]
    simp

theorem piiSigma2RHP_ray {t₁ t₂ t₃ s : ℂ} :
    (piiSigma2RHP t₁ t₂ t₃ s).ray = fun k ↦ Ray.ofAngle (piiAngle k) := rfl

theorem piiSigma2RHP_decay {t₁ t₂ t₃ s : ℂ} :
    (piiSigma2RHP t₁ t₂ t₃ s).decay = 1 := rfl

/-- **Remark 14.3 `σ₂`-gauge equivalence**: `Ψ` solves `piiHomRHP s₁ s₂ s₃ s` if and only
if `Ψ̃ = e^(-iπ/4 σ₃) Ψ e^(+iπ/4 σ₃)` solves
`piiSigma2RHP (i s₁) (-i s₂) (i s₃) s`. -/
theorem piiSigma2_isSolution_iff {s₁ s₂ s₃ s : ℂ}
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} :
    (piiHomRHP s₁ s₂ s₃ s).IsSolution Ψ ↔
      (piiSigma2RHP (I * s₁) (-I * s₂) (I * s₃) s).IsSolution
        (fun ζ ↦ piiSigma2Gauge * Ψ ζ * piiSigma2GaugeInv) := by
  have hstokes := piiSigma2Stokes_eq s₁ s₂ s₃
  have hgauge : ∀ z, piiSigma2Gauge * piiGauge s z * piiSigma2GaugeInv = piiGauge s z :=
    fun z ↦ by rw [piiGauge, piiSigma2Gauge_conj]; simp
  have hray : (piiSigma2RHP (I * s₁) (-I * s₂) (I * s₃) s).ray =
      (piiHomRHP s₁ s₂ s₃ s).ray :=
    piiSigma2RHP_ray.trans piiHomRHP_ray.symm
  have hdec : (piiSigma2RHP (I * s₁) (-I * s₂) (I * s₃) s).decay =
      (piiHomRHP s₁ s₂ s₃ s).decay :=
    piiSigma2RHP_decay.trans piiHomRHP_decay.symm
  have h1c : (1 : Matrix (Fin 2) (Fin 2) ℂ) = piiSigma2Gauge * 1 * piiSigma2GaugeInv := by
    rw [Matrix.mul_one, piiSigma2Gauge_mul_inv]
  have h1c' : (1 : Matrix (Fin 2) (Fin 2) ℂ) = piiSigma2GaugeInv * 1 * piiSigma2Gauge := by
    rw [Matrix.mul_one, piiSigma2GaugeInv_mul]
  constructor
  · intro hΨ
    have hloc : Ψ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ) := hΨ.localBehavior
    refine hΨ.const_conj (M' := piiSigma2RHP (I * s₁) (-I * s₂) (I * s₃) s) hray
      piiSigma2Gauge piiSigma2GaugeInv piiSigma2Gauge_mul_inv piiSigma2GaugeInv_mul
      (fun k _ ↦ hstokes k) (fun _ ↦ h1c) (fun z ↦ (hgauge z).symm) (fun _ ↦ h1c) hdec
      (isBigO_const_mul_right (L := piiSigma2Gauge) (R := piiSigma2GaugeInv) hloc)
  · intro hΨ'
    have hloc' : (fun ζ ↦ piiSigma2Gauge * Ψ ζ * piiSigma2GaugeInv)
        =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ) := hΨ'.localBehavior
    have hback := hΨ'.const_conj (M' := piiHomRHP s₁ s₂ s₃ s) hray.symm
      piiSigma2GaugeInv piiSigma2Gauge piiSigma2GaugeInv_mul piiSigma2Gauge_mul_inv
      (fun k _ ↦ by
        change piiStokes s₁ s₂ s₃ k =
          piiSigma2GaugeInv * piiSigma2Stokes (I * s₁) (-I * s₂) (I * s₃) k * piiSigma2Gauge
        rw [hstokes k, ← Matrix.mul_assoc, ← Matrix.mul_assoc, piiSigma2GaugeInv_mul,
          Matrix.one_mul, Matrix.mul_assoc, piiSigma2GaugeInv_mul, Matrix.mul_one])
      (fun _ ↦ h1c')
      (fun z ↦ by
        change piiGauge s z = piiSigma2GaugeInv * piiGauge s z * piiSigma2Gauge
        conv_rhs => rw [← hgauge z]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, piiSigma2GaugeInv_mul,
          Matrix.one_mul, Matrix.mul_assoc, piiSigma2GaugeInv_mul, Matrix.mul_one])
      (fun _ ↦ h1c') hdec.symm
      (isBigO_const_mul_right (L := piiSigma2GaugeInv) (R := piiSigma2Gauge) hloc')
    have heq : (fun z ↦ piiSigma2GaugeInv * (piiSigma2Gauge * Ψ z * piiSigma2GaugeInv) *
        piiSigma2Gauge) = Ψ := by
      funext z
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, piiSigma2GaugeInv_mul, Matrix.one_mul,
        Matrix.mul_assoc, piiSigma2GaugeInv_mul, Matrix.mul_one]
    rwa [heq] at hback

/-- **Parity in the `σ₂`-gauge** (Remark 14.3): `Ψ̃(-ζ) = σ₂ Ψ̃(ζ) σ₂`. -/
theorem piiSigma2_parity {s₁ s₂ s₃ s ζ : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hcyc : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = 0)
    (hΨ : (piiHomRHP s₁ s₂ s₃ s).IsSolution Ψ) (hζ : ζ ∈ offRays piiAngle 0) :
    piiSigma2Gauge * Ψ (-ζ) * piiSigma2GaugeInv =
      pauli₂ * (piiSigma2Gauge * Ψ ζ * piiSigma2GaugeInv) * pauli₂ := by
  have hp := pii_parity (ζ := ζ) (.inl rfl) ((piiHom_isSolution_iff hcyc).1 hΨ)
    (by rw [piiRHP_contour]; exact hζ)
  rw [hp, ← piiSigma2Gauge_conj_pauli₁]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc piiSigma2GaugeInv piiSigma2Gauge, piiSigma2GaugeInv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc piiSigma2GaugeInv piiSigma2Gauge, piiSigma2GaugeInv_mul, Matrix.one_mul]

/-- **Asymptotic expansion & recovery in the `σ₂`-gauge** (Remark 14.3):
`Ψ̃` has expansion coefficients `e^(-iπ/4 σ₃) Ψ_k e^(+iπ/4 σ₃)` and
`u = -2 (Ψ̃₁)₁₂ = -2 (Ψ̃₁)₂₁`. -/
theorem piiSigma2_expansion {s : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {N : ℕ}
    {c : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (hc : HasExpansion piiInf N c (piiM s Ψ)) :
    HasExpansion piiInf N (fun k ↦ piiSigma2Gauge * c k * piiSigma2GaugeInv)
      (piiM s fun ζ ↦ piiSigma2Gauge * Ψ ζ * piiSigma2GaugeInv) ∧
    -2 * (piiSigma2Gauge * c 1 * piiSigma2GaugeInv) 0 1 = 2 * I * c 1 0 1 ∧
    (c 1 1 0 = -c 1 0 1 →
      -2 * (piiSigma2Gauge * c 1 * piiSigma2GaugeInv) 1 0 = 2 * I * c 1 0 1) := by
  refine ⟨?_, ?_, fun h10 ↦ ?_⟩
  · refine ((hc.const_mul piiSigma2Gauge).mul_const piiSigma2GaugeInv).congr
      (.of_forall fun ζ ↦ ?_) fun _ _ ↦ rfl
    have e : piiSigma2GaugeInv * (piiGauge s ζ)⁻¹ =
        (piiGauge s ζ)⁻¹ * piiSigma2GaugeInv := by
      rw [piiGauge_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [piiSigma2GaugeInv] <;> ring
    simp only [piiM, Matrix.mul_assoc]
    rw [e]
  · rw [Matrix.eta_fin_two (c 1), piiSigma2Gauge_conj]; simp; ring
  · rw [Matrix.eta_fin_two (c 1), piiSigma2Gauge_conj, h10]; simp; ring

/-! ### 5. Ch. 15: Painlevé IV resonant shear freedom & rotated Jimbo–Miwa problem -/

/-- **Resonant monodromy invariance** (Remark 15.2): when `2ν = m ∈ ℕ`, `c₀ = 0`, and
`M = (-1)^m I`, left-multiplying `C₀` by any `S ∈ SL₂(ℂ)` (in particular any upper- or
lower-triangular shear) preserves `PIVParam.IsData`. -/
theorem piv_shear_isData {q : PIVParam} {m : ℕ} (hq : q.IsData)
    (hν : 2 * q.ν = (m : ℂ)) (hc₀ : q.c₀ = 0)
    (hM : q.cyclic = ((-1 : ℂ) ^ m) • 1)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.det = 1) :
    ({ q with C₀ := S * q.C₀ } : PIVParam).IsData := by
  refine ⟨by simp [Matrix.det_mul, hS, hq.det], .inl hc₀, ?_⟩
  have hexp : exp (2 * π * I * q.ν) = (-1 : ℂ) ^ m := by
    have e : 2 * π * I * q.ν = (m : ℂ) * (π * I) := by
      linear_combination (π * I) * hν
    rw [e, exp_natCast_mul, exp_pi_mul_I]
  have hexp' : exp (-(2 * π * I * q.ν)) = (-1 : ℂ) ^ m := by
    rw [exp_neg, hexp, ← inv_pow, inv_neg, inv_one]
  have hL : logMonodromy q.ν q.c₀ = ((-1 : ℂ) ^ m) • 1 := by
    rw [hc₀, logMonodromy_zero, hexp, hexp']
    ext i j; fin_cases i <;> fin_cases j <;> simp
  change logMonodromy q.ν q.c₀ * (S * q.C₀) = S * q.C₀ * q.cyclic
  rw [hL, hM, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

/-- Conjugating an upper-triangular matrix across `logPow ν 0 (log ξ)` when `2ν = m ∈ ℕ`
gives an entire polynomial matrix `[[a, b ξ^m], [0, a⁻¹]]`. -/
private theorem logPow_mul_upper {ν a b ξ : ℂ} {m : ℕ}
    (hν : 2 * ν = (m : ℂ)) (h0 : ξ ≠ 0) :
    logPow ν 0 (Complex.log ξ) * !![a, b; 0, a⁻¹] =
      !![a, b * ξ ^ m; 0, a⁻¹] * logPow ν 0 (Complex.log ξ) := by
  have hξm : ξ ^ m = exp ((m : ℂ) * Complex.log ξ) := by
    rw [exp_natCast_mul, exp_log h0]
  have he : exp (ν * Complex.log ξ) = ξ ^ m * exp (-(ν * Complex.log ξ)) := by
    rw [hξm, ← exp_add]
    congr 1; linear_combination Complex.log ξ * hν
  ext i j
  fin_cases i <;> fin_cases j <;> simp [logPow]
  · ring
  · rw [he]; ring
  · ring

private theorem isSolution_congr_local {n ι : Type*} [Fintype n] [DecidableEq n]
    {M M' : ModelRHP n ι} {Ψ : ℂ → Matrix n n ℂ}
    (hD : M'.toJumpData = M.toJumpData)
    (hL : M'.leftFactor = M.leftFactor)
    (hR : M'.rightFactor = M.rightFactor)
    (hE : M'.expansion = M.expansion)
    (hdec : M'.decay = M.decay)
    (hΨ : M.IsSolution Ψ) (hloc : M'.localBehavior Ψ) : M'.IsSolution Ψ := by
  have hc : M'.contour = M.contour := by simp only [JumpData.contour, hD]
  have hi : M'.atInfinity = M.atInfinity := by simp only [ModelRHP.atInfinity, hc]
  refine ⟨by rw [hc]; exact hΨ.differentiableOn, by rw [hD]; exact hΨ.hasJump, hloc, ?_⟩
  rw [hi, hL, hR, hE, hdec]
  exact hΨ.isBigO

/-- **Upper-triangular shear invariance** (Remark 15.2): when `2ν = m ∈ ℕ` and `c₀ = 0`,
left-multiplying `C₀` by any upper-triangular `[[a, b], [0, a⁻¹]]` (`a ≠ 0`, in particular
`[[1, γ], [0, 1]]`) leaves the set of solutions of `pivRHP q s` unchanged. -/
theorem piv_upper_shear_isSolution_iff {q : PIVParam} {s a b : ℂ} {m : ℕ}
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hν : 2 * q.ν = (m : ℂ)) (hc₀ : q.c₀ = 0) (ha : a ≠ 0) :
    (pivRHP { q with C₀ := !![a, b; 0, a⁻¹] * q.C₀ } s).IsSolution Ψ ↔
      (pivRHP q s).IsSolution Ψ := by
  set U : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; 0, a⁻¹]
  set q' : PIVParam := { q with C₀ := U * q.C₀ }
  have hD : (pivRHP q' s).toJumpData = (pivRHP q s).toJumpData := by
    simp only [pivRHP, pivJumpData, PIVParam.jump, PIVParam.J₃]; rfl
  have hconn : ∀ k, q'.conn k = U * q.conn k := fun k ↦ by
    fin_cases k <;> simp [q', PIVParam.conn, Matrix.mul_assoc]
  have hloc_eq : ∀ ξ ∈ (pivJumpData q).contourᶜ,
      pivLocal q' ξ = !![a, b * ξ ^ m; 0, a⁻¹] * pivLocal q ξ := fun ξ hξ ↦ by
    obtain ⟨h0, k, hk⟩ := millerAngle_isSectorAngles.exists_sector (pivRay q) hξ
    rw [pivLocal, pivLocal, sectorForm_isSectorial millerAngle_isSectorAngles _ _ k ξ h0 hk,
      sectorForm_isSectorial millerAngle_isSectorAngles _ _ k ξ h0 hk]
    dsimp only
    rw [hconn k, ← Matrix.mul_assoc, show q'.ν = q.ν from rfl, show q'.c₀ = 0 from hc₀,
      logPow_mul_upper hν h0, Matrix.mul_assoc]
  have hinv_mat : ∀ ξ : ℂ,
      !![a⁻¹, -b * ξ ^ m; 0, a] * !![a, b * ξ ^ m; 0, a⁻¹] = 1 := fun ξ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha]; ring
  have hdiff1 : Differentiable ℂ fun ξ : ℂ ↦ !![a, b * ξ ^ m; 0, a⁻¹] := by
    intro ξ; rw [← differentiableWithinAt_univ]
    refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
      DifferentiableAt.differentiableWithinAt ?_
    match i, j with
    | 0, 0 => exact differentiableAt_const _
    | 0, 1 => exact (differentiableAt_id.pow m).const_mul b
    | 1, 0 => exact differentiableAt_const _
    | 1, 1 => exact differentiableAt_const _
  have hdiff2 : Differentiable ℂ fun ξ : ℂ ↦ !![a⁻¹, -b * ξ ^ m; 0, a] := by
    intro ξ; rw [← differentiableWithinAt_univ]
    refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
      DifferentiableAt.differentiableWithinAt ?_
    match i, j with
    | 0, 0 => exact differentiableAt_const _
    | 0, 1 => exact (differentiableAt_id.pow m).const_mul (-b)
    | 1, 0 => exact differentiableAt_const _
    | 1, 1 => exact differentiableAt_const _
  constructor
  · intro hΨ
    obtain ⟨H, hH, hH'⟩ := hΨ.localBehavior
    refine isSolution_congr_local hD.symm rfl rfl rfl rfl hΨ ?_
    refine ⟨fun ξ ↦ H ξ * !![a, b * ξ ^ m; 0, a⁻¹], ?_, ?_⟩
    · filter_upwards [hH] with ξ hHξ using hHξ.mul (hdiff1 ξ)
    · filter_upwards [hH', self_mem_nhdsWithin] with ξ hξ hξc
      rw [hξ, hloc_eq ξ hξc, Matrix.mul_assoc]
  · intro hΨ
    obtain ⟨H, hH, hH'⟩ := hΨ.localBehavior
    refine isSolution_congr_local hD rfl rfl rfl rfl hΨ ?_
    refine ⟨fun ξ ↦ H ξ * !![a⁻¹, -b * ξ ^ m; 0, a], ?_, ?_⟩
    · filter_upwards [hH] with ξ hHξ using hHξ.mul (hdiff2 ξ)
    · filter_upwards [hH', self_mem_nhdsWithin] with ξ hξ hξc
      rw [hξ, hloc_eq ξ hξc, Matrix.mul_assoc,
        ← Matrix.mul_assoc !![a⁻¹, -b * ξ ^ m; 0, a], hinv_mat ξ, Matrix.one_mul]

/-- **Lower-triangular shear produces distinct solutions** (Remark 15.2): when `2ν = m ≥ 1`,
`c₀ = 0`, `det C₀ = 1`, and `γ ≠ 0`, no matrix function `Ψ` can simultaneously solve both
`pivRHP q s` and `pivRHP { q with C₀ := [[1, 0], [γ, 1]] * q.C₀ } s`. -/
theorem piv_lower_shear_distinct {q : PIVParam} {s γ : ℂ} {m : ℕ}
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : q.C₀.det = 1) (hν : 2 * q.ν = (m : ℂ)) (hm : 1 ≤ m)
    (hc₀ : q.c₀ = 0) (hγ : γ ≠ 0)
    (h1 : (pivRHP q s).IsSolution Ψ)
    (h2 : (pivRHP { q with C₀ := !![1, 0; γ, 1] * q.C₀ } s).IsSolution Ψ) : False := by
  set L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; γ, 1]
  set q' : PIVParam := { q with C₀ := L * q.C₀ }
  obtain ⟨H₁, hH₁, hH₁'⟩ := h1.localBehavior
  obtain ⟨H₂, hH₂, hH₂'⟩ := h2.localBehavior
  have hconn : ∀ k, q'.conn k = L * q.conn k := fun k ↦ by
    fin_cases k <;> simp [q', PIVParam.conn, Matrix.mul_assoc]
  have hLconj : ∀ {ξ : ℂ}, ξ ≠ 0 →
      logPow q.ν 0 (Complex.log ξ) * L * (logPow q.ν 0 (Complex.log ξ))⁻¹ =
        !![1, 0; γ * (ξ ^ m)⁻¹, 1] := fun {ξ} h0 ↦ by
    have hinv : (logPow q.ν 0 (Complex.log ξ))⁻¹ =
        !![exp (-(q.ν * Complex.log ξ)), 0; 0, exp (q.ν * Complex.log ξ)] := by
      rw [inv_eq_of_det_one (det_logPow _), logPow]; simp
    have he1 : exp (q.ν * Complex.log ξ) * exp (-(q.ν * Complex.log ξ)) = 1 := by
      rw [← exp_add]; simp
    have he2 : exp (-(q.ν * Complex.log ξ)) * exp (-(q.ν * Complex.log ξ)) = (ξ ^ m)⁻¹ := by
      have hξm : (ξ ^ m)⁻¹ = exp (-((m : ℂ) * Complex.log ξ)) := by
        rw [exp_neg, exp_natCast_mul, exp_log h0]
      rw [hξm, ← exp_add]
      congr 1; linear_combination -Complex.log ξ * hν
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [logPow, L]
    · exact he1
    · linear_combination γ * he2
    · rw [mul_comm]; exact he1
  have hpos_mem : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ (pivJumpData q).contourᶜ := fun x hx ↦ by
    rw [millerAngle_isSectorAngles.mem_contour_compl (pivRay q)]
    refine ⟨ofReal_ne_zero.2 hx.ne', fun k ↦ ?_⟩
    rw [arg_ofReal_of_nonneg hx.le]
    fin_cases k <;> simp [millerAngle] <;> linarith [Real.pi_pos]
  have hdet_q' : q'.C₀.det = 1 := by
    change (L * q.C₀).det = 1
    rw [Matrix.det_mul, hdet, mul_one, show L = !![1, 0; γ, 1] from rfl, Matrix.det_fin_two_of]
    ring
  have hdet_H₂ : (H₂ 0).det = 1 := by
    have hcont : ContinuousAt (fun z ↦ (H₂ z).det) 0 :=
      (ModelRHP.differentiable_det.continuous.continuousAt).comp
        hH₂.self_of_nhds.continuousAt
    have hlim : Tendsto (fun x : ℝ ↦ (H₂ x).det) (𝓝[>] 0) (𝓝 (H₂ 0).det) :=
      hcont.tendsto.comp ((continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, (H₂ x).det = 1 := by
      have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0)
          (𝓝[(pivJumpData q).contourᶜ] 0) :=
        tendsto_nhdsWithin_iff.2
          ⟨(continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
            by filter_upwards [self_mem_nhdsWithin] with x hx using hpos_mem x hx⟩
      filter_upwards [ht.eventually hH₂', self_mem_nhdsWithin] with x hx hxp
      have hΨdet : (Ψ x).det = 1 := piv_det_eq_one hdet h1 x (hpos_mem x hxp)
      have hloc_det : (pivLocal q' x).det = 1 :=
        det_sectorForm det_logPow (det_pivConn hdet_q') x
      rw [hx, Matrix.det_mul, hloc_det, mul_one] at hΨdet
      exact hΨdet
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hbound : Tendsto (fun x : ℝ ↦ (H₂ x)⁻¹ * H₁ x) (𝓝[>] 0)
      (𝓝 ((H₂ 0)⁻¹ * H₁ 0)) := by
    have hinv_cont : ContinuousAt (fun z ↦ (H₂ z)⁻¹) 0 := by
      have hdet0 : (H₂ 0).det ≠ 0 := by rw [hdet_H₂]; exact one_ne_zero
      have hcont_adj : ContinuousAt (fun z ↦ (H₂ z).adjugate) 0 :=
        (ModelRHP.differentiable_adjugate.continuous.continuousAt).comp
          hH₂.self_of_nhds.continuousAt
      have hcont_det : ContinuousAt (fun z ↦ ((H₂ z).det)⁻¹) 0 :=
        ((ModelRHP.differentiable_det.continuous.continuousAt).comp
          hH₂.self_of_nhds.continuousAt).inv₀ hdet0
      refine (hcont_det.smul hcont_adj).congr ?_
      filter_upwards [((ModelRHP.differentiable_det.continuous.continuousAt).comp
        hH₂.self_of_nhds.continuousAt).eventually_ne hdet0] with z hz
      rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    exact (hinv_cont.mul hH₁.self_of_nhds.continuousAt).tendsto.comp
      ((continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  have hentry : Tendsto (fun x : ℝ ↦ ((H₂ x)⁻¹ * H₁ x) 1 0) (𝓝[>] 0)
      (𝓝 (((H₂ 0)⁻¹ * H₁ 0) 1 0)) := by
    let proj10 : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun A ↦ A 1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact proj10.continuous_of_finiteDimensional.continuousAt.tendsto.comp hbound
  have heq_entry : ∀ᶠ x : ℝ in 𝓝[>] 0,
      ((H₂ x)⁻¹ * H₁ x) 1 0 = γ * ((x : ℂ) ^ m)⁻¹ := by
    have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0)
        (𝓝[(pivJumpData q).contourᶜ] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨(continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with x hx using hpos_mem x hx⟩
    have hdet_ev : ∀ᶠ x : ℝ in 𝓝[>] 0, (H₂ x).det ≠ 0 := by
      have hc : ContinuousAt (fun z ↦ (H₂ z).det) 0 :=
        (ModelRHP.differentiable_det.continuous.continuousAt).comp
          hH₂.self_of_nhds.continuousAt
      exact ((continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).eventually
        (hc.eventually_ne (by rw [hdet_H₂]; exact one_ne_zero))
    filter_upwards [ht.eventually hH₁', ht.eventually hH₂', hdet_ev, self_mem_nhdsWithin] with
      x hx1 hx2 hdx hxp
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hxp.ne'
    have hloc_det : (pivLocal q x).det = 1 :=
      det_sectorForm det_logPow (det_pivConn hdet) x
    have huL : IsUnit (pivLocal q x).det := by rw [hloc_det]; exact isUnit_one
    have huH₂ : IsUnit (H₂ x).det := isUnit_iff_ne_zero.2 hdx
    have hloc' : pivLocal q' x =
        logPow q.ν 0 (Complex.log x) * L * (logPow q.ν 0 (Complex.log x))⁻¹ *
          pivLocal q x := by
      obtain ⟨-, k, hk⟩ :=
        millerAngle_isSectorAngles.exists_sector (pivRay q) (hpos_mem x hxp)
      rw [pivLocal, pivLocal, sectorForm_isSectorial millerAngle_isSectorAngles _ _ k x hx0 hk,
        sectorForm_isSectorial millerAngle_isSectorAngles _ _ k x hx0 hk]
      dsimp only
      rw [hconn k, show q'.ν = q.ν from rfl, show q'.c₀ = 0 from hc₀]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (logPow q.ν 0 (Complex.log x))⁻¹ (logPow q.ν 0 (Complex.log x)),
        Matrix.nonsing_inv_mul _ (by rw [det_logPow]; exact isUnit_one), Matrix.one_mul]
    have hEq : H₁ x = H₂ x * (logPow q.ν 0 (Complex.log x) * L *
        (logPow q.ν 0 (Complex.log x))⁻¹) := by
      have h3 : H₁ x * pivLocal q x =
          H₂ x * (logPow q.ν 0 (Complex.log x) * L *
            (logPow q.ν 0 (Complex.log x))⁻¹) * pivLocal q x := by
        rw [← hx1, hx2, hloc']
        simp only [Matrix.mul_assoc]
      have h4 := congrArg (· * (pivLocal q x)⁻¹) h3
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huL, Matrix.mul_one] using h4
    have h5 : (H₂ x)⁻¹ * H₁ x = !![1, 0; γ * ((x : ℂ) ^ m)⁻¹, 1] := by
      rw [hEq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huH₂, Matrix.one_mul, hLconj hx0]
    rw [h5]; rfl
  have hlim_blow : Tendsto (fun x : ℝ ↦ γ * ((x : ℂ) ^ m)⁻¹) (𝓝[>] 0)
      (𝓝 (((H₂ 0)⁻¹ * H₁ 0) 1 0)) := hentry.congr' heq_entry
  have hxm : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ m) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ m) (𝓝[>] 0) (𝓝 ((0 : ℂ) ^ m)) :=
      ((continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).pow m
    rwa [zero_pow (by omega)] at h1
  have hprod : Tendsto (fun x : ℝ ↦ (γ * ((x : ℂ) ^ m)⁻¹) * (x : ℂ) ^ m) (𝓝[>] 0)
      (𝓝 0) := by
    simpa using hlim_blow.mul hxm
  have hconst : Tendsto (fun x : ℝ ↦ (γ * ((x : ℂ) ^ m)⁻¹) * (x : ℂ) ^ m) (𝓝[>] 0)
      (𝓝 γ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hxm0 : (x : ℂ) ^ m ≠ 0 := pow_ne_zero m (ofReal_ne_zero.2 hx.ne')
    field_simp [hxm0]
  exact hγ (tendsto_nhds_unique hconst hprod)

/-! ### 5b. Ch. 15: Rotated Jimbo–Miwa problem `Ψ^{JM}` (Remark 15.3) -/

/-- The rotation factor `e^(iπ/4)` of Remark 15.3 (`ξ = e^(iπ/4) w_{JM}`, `s = e^(iπ/4) st`). -/
noncomputable def pivJMRot : ℂ := exp (π / 4 * I)

/-- The five rays of the rotated Jimbo–Miwa contour (`-π/2, 0, π/2, 3π/4, π`). -/
noncomputable def pivJMAngle : Fin 5 → ℝ := ![-(π / 2), 0, π / 2, 3 * π / 4, π]

/-- Ray re-indexing from `pivJMAngle` to `millerAngle`:
`millerAngle (pivJMIndex k) ≡ pivJMAngle k + π/4 (mod 2π)`. -/
def pivJMIndex : Fin 5 → Fin 5 := ![1, 2, 3, 4, 0]

/-- The constant left gauge matrix `e^((iπ/4) κ σ₃)` of Remark 15.3. -/
noncomputable def pivJMLeft (κ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (π / 4 * I * κ), 0; 0, exp (-(π / 4 * I * κ))]

/-- The inverse of `pivJMLeft κ`. -/
noncomputable def pivJMLeftInv (κ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-(π / 4 * I * κ)), 0; 0, exp (π / 4 * I * κ)]

/-- The rotated jump data of Remark 15.3. -/
noncomputable def pivJMJumpData (q : PIVParam) : JumpData (Fin 2) (Fin 5) where
  ray k := Ray.ofAngle (pivJMAngle k)
  jump k _ := q.jump (pivJMIndex k)

/-- The rotated right factor `e^((iπ/4) κ σ₃) pivRight κ (e^(iπ/4) st) (e^(iπ/4) w)`. -/
noncomputable def pivJMRight (κ st w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pivJMLeft κ * pivRight κ (pivJMRot * st) (pivJMRot * w)

/-- **The rotated Jimbo–Miwa model RHP** `Ψ^{JM}` of Remark 15.3. -/
noncomputable def pivJMRHP (q : PIVParam) (st : ℂ) : ModelRHP (Fin 2) (Fin 5) where
  toJumpData := pivJMJumpData q
  localBehavior Ψ :=
    HasLocalForm (fun w ↦ pivLocal q (pivJMRot * w)) Ψ (pivJMJumpData q).contour 0
  leftFactor _ := 1
  rightFactor := pivJMRight q.κ st
  expansion _ := 1
  decay := 1

theorem pivJMRot_norm : ‖pivJMRot‖ = 1 := by
  rw [pivJMRot, show (π : ℂ) / 4 * I = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

theorem pivJMRot_ne_zero : pivJMRot ≠ 0 := exp_ne_zero _

theorem pivJMRot_sq : pivJMRot ^ 2 = I := exp_quarter_sq

theorem pivJMLeft_mul_inv (κ : ℂ) : pivJMLeft κ * pivJMLeftInv κ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pivJMLeft, pivJMLeftInv]
  · rw [← exp_add]; simp
  · rw [← exp_add]; simp

theorem pivJMLeftInv_mul (κ : ℂ) : pivJMLeftInv κ * pivJMLeft κ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pivJMLeft, pivJMLeftInv]
  · rw [← exp_add]; simp
  · rw [← exp_add]; simp

/-- The rotated phase has real exponent: `-pivPhase (e^(iπ/4) st) (e^(iπ/4) w) = w²/2 + st w`. -/
theorem pivPhase_rot (st w : ℂ) :
    -pivPhase (pivJMRot * st) (pivJMRot * w) = w ^ 2 / 2 + st * w := by
  rw [pivPhase]
  have h1 : (pivJMRot * w) ^ 2 = I * w ^ 2 := by rw [mul_pow, pivJMRot_sq]
  have h2 : pivJMRot * st * (pivJMRot * w) = I * st * w := by
    linear_combination (st * w) * pivJMRot_sq
  rw [h1, show 2 * (pivJMRot * st) * (pivJMRot * w) = 2 * (pivJMRot * st * (pivJMRot * w)) by ring,
    h2]
  linear_combination -((w ^ 2 / 2 + st * w)) * I_sq

/-- On the sector `-π < arg w < 3π/4`, the Jimbo–Miwa right factor is
`w^(-κ σ₃) exp((w²/2 + st w) σ₃)`. -/
theorem pivJMRight_eq_lt {κ st w : ℂ} (hw : w ≠ 0) (harg : arg w < 3 * π / 4) :
    pivJMRight κ st w =
      !![w ^ (-κ) * exp (w ^ 2 / 2 + st * w), 0;
        0, w ^ κ * exp (-(w ^ 2 / 2 + st * w))] := by
  have hπ := Real.pi_pos
  have hmem : arg w + π / 4 ∈ Ioc (-π) π := ⟨by linarith [neg_pi_lt_arg w], by linarith⟩
  have hr : pivJMRot = exp ((π / 4 : ℝ) * I) := by rw [pivJMRot]; push_cast; rfl
  have hp1 : (pivJMRot * w) ^ (-κ) = exp (-(π / 4 * I * κ)) * w ^ (-κ) := by
    rw [hr, exp_mul_cpow hw hmem (-κ)]; congr 2; push_cast; ring
  have hp2 : (pivJMRot * w) ^ κ = exp (π / 4 * I * κ) * w ^ κ := by
    rw [hr, exp_mul_cpow hw hmem κ]; congr 2; push_cast; ring
  have hph := pivPhase_rot st w
  have hph' : pivPhase (pivJMRot * st) (pivJMRot * w) = -(w ^ 2 / 2 + st * w) := by
    linear_combination -hph
  have e1 : exp (π / 4 * I * κ) * exp (-(π / 4 * I * κ)) = 1 := by rw [← exp_add]; simp
  rw [pivJMRight, pivRight_eq (mul_ne_zero pivJMRot_ne_zero hw), hp1, hp2, hph, hph']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pivJMLeft, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
  · linear_combination (w ^ (-κ) * exp (w ^ 2 / 2 + st * w)) * e1
  · linear_combination (w ^ κ * exp (-(w ^ 2 / 2 + st * w))) * e1

/-- On the wedge `3π/4 < arg w ≤ π`, the Jimbo–Miwa right factor carries the branch-cut
jump `J₃`. -/
theorem pivJMRight_eq_gt {κ st w : ℂ} (hw : w ≠ 0) (harg : 3 * π / 4 < arg w) :
    pivJMRight κ st w =
      !![w ^ (-κ) * exp (w ^ 2 / 2 + st * w), 0;
        0, w ^ κ * exp (-(w ^ 2 / 2 + st * w))] *
      !![exp (2 * π * I * κ), 0; 0, exp (-(2 * π * I * κ))] := by
  have hπ := Real.pi_pos
  have hmem : arg w + (-(7 * π / 4) : ℝ) ∈ Ioc (-π) π :=
    ⟨by linarith, by linarith [arg_le_pi w]⟩
  have hr : pivJMRot = exp ((-(7 * π / 4) : ℝ) * I) := by
    rw [pivJMRot, exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  have hp1 : (pivJMRot * w) ^ (-κ) = exp (7 * π / 4 * I * κ) * w ^ (-κ) := by
    rw [hr, exp_mul_cpow hw hmem (-κ)]; congr 2; push_cast; ring
  have hp2 : (pivJMRot * w) ^ κ = exp (-(7 * π / 4 * I * κ)) * w ^ κ := by
    rw [hr, exp_mul_cpow hw hmem κ]; congr 2; push_cast; ring
  have hph := pivPhase_rot st w
  have hph' : pivPhase (pivJMRot * st) (pivJMRot * w) = -(w ^ 2 / 2 + st * w) := by
    linear_combination -hph
  have e1 : exp (π / 4 * I * κ) * exp (7 * π / 4 * I * κ) = exp (2 * π * I * κ) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-(π / 4 * I * κ)) * exp (-(7 * π / 4 * I * κ)) = exp (-(2 * π * I * κ)) := by
    rw [← exp_add]; congr 1; ring
  rw [pivJMRight, pivRight_eq (mul_ne_zero pivJMRot_ne_zero hw), hp1, hp2, hph, hph']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pivJMLeft, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
  · linear_combination (w ^ (-κ) * exp (w ^ 2 / 2 + st * w)) * e1
  · linear_combination (w ^ κ * exp (-(w ^ 2 / 2 + st * w))) * e2

private theorem pivJM_dir {q : PIVParam} {st : ℂ} (k : Fin 5) :
    ((pivRHP q (pivJMRot * st)).ray (pivJMIndex k)).dir =
      (pivJMRot / ‖pivJMRot‖) * ((pivJMRHP q st).ray k).dir := by
  rw [pivJMRot_norm, ofReal_one, div_one]
  change (Ray.ofAngle (millerAngle (pivJMIndex k))).dir =
    pivJMRot * (Ray.ofAngle (pivJMAngle k)).dir
  rw [Ray.dir_ofAngle, Ray.dir_ofAngle, pivJMRot, ← exp_add]
  fin_cases k
  · simp [pivJMIndex, millerAngle, pivJMAngle]; congr 1; ring
  · simp [pivJMIndex, millerAngle, pivJMAngle]
  · simp [pivJMIndex, millerAngle, pivJMAngle]; congr 1; ring
  · simp [pivJMIndex, millerAngle, pivJMAngle]
    rw [show (π : ℂ) / 4 * I + 3 * π / 4 * I = π * I by ring, exp_pi_mul_I]
  · simp only [pivJMIndex, millerAngle, pivJMAngle, Fin.reduceFinMk, Matrix.cons_val]
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩

private theorem pivJM_mem_contour_iff (q : PIVParam) (w : ℂ) :
    pivJMRot * w ∈ (pivJumpData q).contour ↔ w ∈ (pivJMJumpData q).contour := by
  have hray : ∀ k : Fin 5,
      pivJMRot * w ∈ ((pivJumpData q).ray (pivJMIndex k)).closedCarrier ↔
      w ∈ ((pivJMJumpData q).ray k).closedCarrier := fun k ↦ by
    have hdir : ((pivJumpData q).ray (pivJMIndex k)).dir =
        pivJMRot * ((pivJMJumpData q).ray k).dir := by
      have h1 := pivJM_dir (q := q) (st := 0) k
      rw [pivJMRot_norm, ofReal_one, div_one] at h1
      exact h1
    simp only [Ray.closedCarrier, mem_ofPred_eq]
    have hbase1 : ((pivJumpData q).ray (pivJMIndex k)).base = 0 := rfl
    have hbase2 : ((pivJMJumpData q).ray k).base = 0 := rfl
    have hrot : (pivJMRot * w - ((pivJumpData q).ray (pivJMIndex k)).base) *
        conj ((pivJumpData q).ray (pivJMIndex k)).dir =
        (w - ((pivJMJumpData q).ray k).base) * conj ((pivJMJumpData q).ray k).dir := by
      rw [hbase1, hbase2, sub_zero, sub_zero, hdir, map_mul]
      have hcc : pivJMRot * conj pivJMRot = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pivJMRot_norm]; simp
      linear_combination (w * conj ((pivJMJumpData q).ray k).dir) * hcc
    rw [hrot]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain ⟨k, rfl⟩ := (by decide : Function.Surjective pivJMIndex) j
    exact mem_iUnion.2 ⟨k, (hray k).1 hj⟩
  · intro h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨pivJMIndex k, (hray k).2 hk⟩

/-- **Rotated Jimbo–Miwa equivalence** (Remark 15.3, proved via `Gauge.comp_affine`):
`Ψ` solves `pivRHP q (e^(iπ/4) st)` if and only if
`Ψ^{JM}(w) := e^((iπ/4) κ σ₃) Ψ(e^(iπ/4) w)` solves `pivJMRHP q st`. -/
theorem pivJM_isSolution_iff {q : PIVParam} {st : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} :
    (pivRHP q (pivJMRot * st)).IsSolution Ψ ↔
      (pivJMRHP q st).IsSolution (fun w ↦ pivJMLeft q.κ * Ψ (pivJMRot * w)) := by
  have hsurj : Function.Surjective pivJMIndex := by decide
  have hΓ : ∀ w ∈ (pivJMRHP q st).contourᶜ,
      pivJMRot * w + 0 ∈ (pivRHP q (pivJMRot * st)).contourᶜ := fun w hw hc ↦ by
    rw [add_zero] at hc
    exact hw ((pivJM_mem_contour_iff q w).1 hc)
  constructor
  · intro hΨ
    let M' : ModelRHP (Fin 2) (Fin 5) := { pivJMRHP q st with
      leftFactor := fun _ ↦ pivJMLeft q.κ
      rightFactor := fun w ↦ pivRight q.κ (pivJMRot * st) (pivJMRot * w) }
    have hM' : M'.IsSolution fun w ↦ pivJMLeft q.κ * Ψ (pivJMRot * w + 0) * 1 := by
      refine hΨ.comp_affine (M' := M') pivJMRot_ne_zero pivJMIndex hsurj
        (fun _ ↦ by simp [M', pivRHP, pivJMRHP, pivJumpData, pivJMJumpData])
        pivJM_dir hΓ (pivJMLeft q.κ) (pivJMLeftInv q.κ) 1 1
        (pivJMLeftInv_mul q.κ) (pivJMLeft_mul_inv q.κ) (Matrix.mul_one 1)
        (fun _ _ ↦ by simp [M', pivRHP, pivJMRHP, pivJumpData, pivJMJumpData])
        (fun _ ↦ by simp [M', pivRHP]) (fun _ ↦ by simp [M', pivRHP])
        (fun _ ↦ rfl) rfl ?_
      obtain ⟨H, hH, hH'⟩ := hΨ.localBehavior
      have haff0 : Tendsto (fun w : ℂ ↦ pivJMRot * w) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const_mul pivJMRot).tendsto (0 : ℂ)
      have haffΓ : Tendsto (fun w : ℂ ↦ pivJMRot * w)
          (𝓝[(pivJMJumpData q).contourᶜ] 0) (𝓝[(pivJumpData q).contourᶜ] 0) :=
        haff0.inf (tendsto_principal_principal.2 fun w hw hc ↦
          hw ((pivJM_mem_contour_iff q w).1 hc))
      refine ⟨fun w ↦ pivJMLeft q.κ * H (pivJMRot * w), ?_, ?_⟩
      · filter_upwards [haff0.eventually hH] with w hw
        exact (hw.comp w (differentiableAt_id.const_mul pivJMRot)).const_mul _
      · filter_upwards [haffΓ.eventually hH'] with w hw
        simp only [add_zero, Matrix.mul_one, hw, Matrix.mul_assoc]
    have hsimp : (fun w ↦ pivJMLeft q.κ * Ψ (pivJMRot * w + 0) * 1) =
        fun w ↦ pivJMLeft q.κ * Ψ (pivJMRot * w) := by
      funext w; simp
    rw [hsimp] at hM'
    refine ⟨hM'.differentiableOn, hM'.hasJump, hM'.localBehavior, ?_⟩
    have hO := isBigO_const_mul_right (L := pivJMLeft q.κ) (R := pivJMLeftInv q.κ) hM'.isBigO
    refine hO.congr_left fun w ↦ ?_
    change pivJMLeft q.κ * ((pivJMLeft q.κ)⁻¹ * (pivJMLeft q.κ * Ψ (pivJMRot * w)) *
        (pivRight q.κ (pivJMRot * st) (pivJMRot * w))⁻¹ - 1) * pivJMLeftInv q.κ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (pivJMLeft q.κ * Ψ (pivJMRot * w)) *
        (pivJMLeft q.κ * pivRight q.κ (pivJMRot * st) (pivJMRot * w))⁻¹ - 1
    rw [inv_one, Matrix.one_mul, Matrix.mul_inv_rev,
      Matrix.inv_eq_right_inv (pivJMLeft_mul_inv q.κ)]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [pivJMLeft_mul_inv, ← Matrix.mul_assoc (pivJMLeftInv q.κ) (pivJMLeft q.κ),
      pivJMLeftInv_mul, Matrix.one_mul]
  · intro hJM
    let invIdx : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]
    have hinv_surj : Function.Surjective invIdx := by decide
    have hinv_comp : ∀ k, pivJMIndex (invIdx k) = k := by decide
    have hc_ne : pivJMRot⁻¹ ≠ 0 := inv_ne_zero pivJMRot_ne_zero
    have hc_norm : ‖pivJMRot⁻¹‖ = 1 := by rw [norm_inv, pivJMRot_norm, inv_one]
    have hdir_inv : ∀ k, ((pivJMRHP q st).ray (invIdx k)).dir =
        (pivJMRot⁻¹ / ‖pivJMRot⁻¹‖) *
          ((pivRHP q (pivJMRot * st)).ray k).dir := fun k ↦ by
      rw [hc_norm, ofReal_one, div_one]
      have h1 := pivJM_dir (q := q) (st := st) (invIdx k)
      rw [hinv_comp, pivJMRot_norm, ofReal_one, div_one] at h1
      rw [h1, ← mul_assoc, inv_mul_cancel₀ pivJMRot_ne_zero, one_mul]
    have hΓ_inv : ∀ z ∈ (pivRHP q (pivJMRot * st)).contourᶜ,
        pivJMRot⁻¹ * z + 0 ∈ (pivJMRHP q st).contourᶜ := fun z hz hc ↦ by
      rw [add_zero] at hc
      have := (pivJM_mem_contour_iff q (pivJMRot⁻¹ * z)).2 hc
      rw [← mul_assoc, mul_inv_cancel₀ pivJMRot_ne_zero, one_mul] at this
      exact hz this
    let M'' : ModelRHP (Fin 2) (Fin 5) := { pivRHP q (pivJMRot * st) with
      leftFactor := fun _ ↦ pivJMLeftInv q.κ
      rightFactor := fun z ↦ pivJMRight q.κ st (pivJMRot⁻¹ * z) }
    have hM'' : M''.IsSolution fun z ↦
        pivJMLeftInv q.κ * (pivJMLeft q.κ * Ψ (pivJMRot * (pivJMRot⁻¹ * z + 0))) * 1 := by
      refine hJM.comp_affine (M' := M'') hc_ne invIdx hinv_surj
        (fun _ ↦ by simp [M'', pivRHP, pivJMRHP, pivJumpData, pivJMJumpData])
        hdir_inv hΓ_inv (pivJMLeftInv q.κ) (pivJMLeft q.κ) 1 1
        (pivJMLeft_mul_inv q.κ) (pivJMLeftInv_mul q.κ) (Matrix.mul_one 1)
        (fun k _ ↦ by simp [M'', pivRHP, pivJMRHP, pivJumpData, pivJMJumpData, hinv_comp])
        (fun _ ↦ by simp [M'', pivJMRHP]) (fun _ ↦ by simp [M'', pivJMRHP])
        (fun _ ↦ rfl) rfl ?_
      obtain ⟨H, hH, hH'⟩ := hJM.localBehavior
      have haff0 : Tendsto (fun z : ℂ ↦ pivJMRot⁻¹ * z) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const_mul pivJMRot⁻¹).tendsto (0 : ℂ)
      have haffΓ : Tendsto (fun z : ℂ ↦ pivJMRot⁻¹ * z)
          (𝓝[(pivJumpData q).contourᶜ] 0) (𝓝[(pivJMJumpData q).contourᶜ] 0) :=
        haff0.inf (tendsto_principal_principal.2 fun z hz hc ↦ by
          have := (pivJM_mem_contour_iff q (pivJMRot⁻¹ * z)).2 hc
          rw [← mul_assoc, mul_inv_cancel₀ pivJMRot_ne_zero, one_mul] at this
          exact hz this)
      refine ⟨fun z ↦ pivJMLeftInv q.κ * H (pivJMRot⁻¹ * z), ?_, ?_⟩
      · filter_upwards [haff0.eventually hH] with z hz
        exact (hz.comp z (differentiableAt_id.const_mul pivJMRot⁻¹)).const_mul _
      · filter_upwards [haffΓ.eventually hH'] with z hz
        simp only [add_zero, Matrix.mul_one, ← mul_assoc pivJMRot pivJMRot⁻¹,
          mul_inv_cancel₀ pivJMRot_ne_zero, one_mul] at hz ⊢
        rw [Matrix.mul_assoc, hz]
    have hsimp : (fun z ↦ pivJMLeftInv q.κ *
        (pivJMLeft q.κ * Ψ (pivJMRot * (pivJMRot⁻¹ * z + 0))) * 1) = Ψ := by
      funext z
      rw [add_zero, Matrix.mul_one, ← mul_assoc pivJMRot pivJMRot⁻¹,
        mul_inv_cancel₀ pivJMRot_ne_zero, one_mul, ← Matrix.mul_assoc, pivJMLeftInv_mul,
        Matrix.one_mul]
    rw [hsimp] at hM''
    refine ⟨hM''.differentiableOn, hM''.hasJump, hM''.localBehavior, ?_⟩
    have hO := isBigO_const_mul_right (L := pivJMLeftInv q.κ) (R := pivJMLeft q.κ) hM''.isBigO
    refine hO.congr_left fun z ↦ ?_
    change pivJMLeftInv q.κ * ((pivJMLeftInv q.κ)⁻¹ * Ψ z *
        (pivJMLeft q.κ *
          pivRight q.κ (pivJMRot * st) (pivJMRot * (pivJMRot⁻¹ * z)))⁻¹ - 1) *
        pivJMLeft q.κ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * Ψ z * (pivRight q.κ (pivJMRot * st) z)⁻¹ - 1
    rw [inv_one, Matrix.one_mul, ← mul_assoc pivJMRot pivJMRot⁻¹,
      mul_inv_cancel₀ pivJMRot_ne_zero, one_mul, Matrix.mul_inv_rev,
      Matrix.inv_eq_right_inv (pivJMLeftInv_mul q.κ),
      Matrix.inv_eq_right_inv (pivJMLeft_mul_inv q.κ)]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [pivJMLeftInv_mul, ← Matrix.mul_assoc (pivJMLeftInv q.κ) (pivJMLeft q.κ),
      pivJMLeftInv_mul, Matrix.one_mul, Matrix.mul_one]

end RiemannHilbert
