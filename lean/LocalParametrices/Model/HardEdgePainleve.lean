module

public import LocalParametrices.Model.HardEdgeAlgebra
public import LocalParametrices.Model.TacnodePainleve

/-!
# The hard-edge tacnode problem and the inhomogeneous Painlevé II equation

We take the symmetric case `r₁ = r₂ = 1`, `s₁ = s₂ = s` and move `(s, τ)` along a curve. With
`K = 2^(1/3)` put `σ = K² (2 s - τ²)`, `q = K d` and `p = K² ((c + τ) d - b)`, where
`(Ψ₁)₁₂ = b`, `(Ψ₁)₁₃ = i c` and `(Ψ₁)₁₄ = i d`.

* `htac_coeff_neg`: `S_J Ψ_k S_J = (-1)^k Ψ_k`.
* `IsHtacFamily.coeff_one_eq`: the form of `Ψ₁`.
* `IsHtacFamily.lax_z_symm`, `IsHtacFamily.lax_t_symm`: the Lax pair with explicit matrices.
* `IsHtacFamily.hasDerivAt_htacq`, `hasDerivAt_htacp`: `q̇ = σ̇ p` and `ṗ = σ̇ (σ q + 2 q³ - ν)`.
* `IsHtacFamily.painleveII`: `q̈ = σ q + 2 q³ - ν` when `σ` is the coordinate on the curve.
* `IsHtacFamily.entries`: the entries of `Ψ₁` in terms of `q` and `p`.

Which solution of Painlevé II this is (the Hastings-McLeod solution) is not proved here.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-- `K = 2^(1/3)`. -/
noncomputable def htacK : ℝ := 2 ^ (1 / 3 : ℝ)

theorem htacK_pos : 0 < htacK := Real.rpow_pos_of_pos two_pos _

theorem htacK_pow : (htacK : ℂ) ^ 3 = 2 := by
  have h : htacK ^ 3 = 2 := by
    rw [htacK, ← Real.rpow_natCast _ 3, ← Real.rpow_mul two_pos.le,
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact_mod_cast h

/-- `σ = 2^(2/3) (2 s - τ²)`. -/
noncomputable def htacσ (s τ : ℂ → ℂ) (t : ℂ) : ℂ := (htacK : ℂ) ^ 2 * (2 * s t - τ t ^ 2)

/-- The derivative of `σ` along the curve. -/
noncomputable def htacσ' (τ g g₃ : ℂ → ℂ) (t : ℂ) : ℂ :=
  2 * (htacK : ℂ) ^ 2 * (g t - τ t * g₃ t)

/-- `q = 2^(1/3) d`. -/
noncomputable def htacq (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ) : ℂ := htacK * tacd C t

/-- `p = 2^(2/3) ((c + τ) d - b)`. -/
noncomputable def htacp (τ : ℂ → ℂ) (C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ) : ℂ :=
  (htacK : ℂ) ^ 2 * ((tacc C t + τ t) * tacd C t - C 1 t 0 1)

variable {φ₁ φ₂ : ℝ} {ν c : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ} {s τ g g₃ : ℂ → ℂ} {t : ℂ}
  {U : Set ℂ} {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ}

theorem IsTacCurve.hasDerivAt_htacσ (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (t : ℂ) :
    HasDerivAt (htacσ s τ) (htacσ' τ g g₃ t) t := by
  refine ((((hD.hasDerivAt₁ t).const_mul 2).sub ((hD.hasDerivAt₃ t).pow 2)).const_mul
    ((htacK : ℂ) ^ 2)).congr_deriv ?_
  simp only [htacσ']
  push_cast
  ring

theorem htacRHP_rightFactor_neg {r : ℝ} {s l : ℂ} (z : ℂ) :
    (htacRHP φ₁ φ₂ r r ν c A s s l).rightFactor z =
      tacSJ * (htacRHP φ₁ φ₂ r r ν c A s s l).rightFactor (-z) * tacSJ := by
  simp only [htacRHP]
  exact tacGauge_neg z

theorem tendsto_neg_infinity_htac :
    Tendsto (fun z : ℂ ↦ -z) (cobounded ℂ ⊓ 𝓟 (htacData φ₁ φ₂ ν).contourᶜ)
      (cobounded ℂ ⊓ 𝓟 (htacData φ₁ φ₂ ν).contourᶜ) :=
  tendsto_neg_cobounded.inf (tendsto_principal_principal.2 fun _ hz ↦ htac_neg_mem hz)

/-- **Parity of the expansion**: `S_J Ψ_k S_J = (-1)^k Ψ_k`. -/
theorem htac_coeff_neg (hφ : IsTacAngles φ₁ φ₂) (hA : IsHtacConn ν c A) {r : ℝ} {s l : ℂ}
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ} {C : ℕ → Matrix (Fin 4) (Fin 4) ℂ}
    (hΨ : (htacRHP φ₁ φ₂ r r ν c A s s l).IsSolution Ψ)
    (hC : HasExpansion (cobounded ℂ ⊓ 𝓟 (htacData φ₁ φ₂ ν).contourᶜ) N C
      fun z ↦ Ψ z * ((htacRHP φ₁ φ₂ r r ν c A s s l).rightFactor z)⁻¹) :
    ∀ k < N, tacSJ * C k * tacSJ = (-1 : ℂ) ^ k • C k := by
  have := ((htacData φ₁ φ₂ ν).isPiecewiseLinear hφ.sector.disjoint).neBot_infinity
  have hinv : (tacSJ)⁻¹ = tacSJ := Matrix.inv_eq_right_inv tacSJ_mul_self
  have h1 := hC.comp_neg tendsto_neg_infinity_htac
  have h2 := (hC.const_mul tacSJ).mul_const tacSJ
  refine HasExpansion.unique inf_le_left (h2.congr ?_ fun _ _ ↦ rfl) h1
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  have h5 := htac_unique hφ hA.det (htac_isSolution_neg hφ hA hΨ) hΨ hz
  beta_reduce at h5
  rw [← h5, htacRHP_rightFactor_neg z, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv]
  generalize ((htacRHP φ₁ φ₂ r r ν c A s s l).rightFactor (-z))⁻¹ = F
  simp only [Matrix.mul_assoc, tacSJ_mul_self, Matrix.mul_one]
  simp only [← Matrix.mul_assoc, tacSJ_mul_self, Matrix.one_mul]

set_option linter.flexible false in
/-- A matrix which is odd for the conjugation by `S_J`. -/
theorem eq_htacMmat {M : Matrix (Fin 4) (Fin 4) ℂ} (h : tacSJ * M * tacSJ = (-1 : ℂ) ^ 1 • M) :
    M = htacMmat (M 0 0) (M 0 1) (-I * M 0 2) (-I * M 0 3) (-I * M 2 0) (-I * M 2 1) (M 3 3)
      (M 2 3) := by
  have H : ∀ i j, (tacSJ * M * tacSJ) i j = ((-1 : ℂ) ^ 1 • M) i j := fun i j ↦ by rw [h]
  have h1 := H 0 0
  have h2 := H 0 1
  have h3 := H 0 2
  have h4 := H 0 3
  have h5 := H 2 0
  have h6 := H 2 1
  have h7 := H 2 2
  have h8 := H 2 3
  simp [tacSJ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul,
    dotProduct] at h1 h2 h3 h4 h5 h6 h7 h8
  ext i j
  fin_cases i <;> fin_cases j <;> simp [htacMmat, ← mul_assoc] <;> first
    | linear_combination h1
    | linear_combination -h1
    | linear_combination h2
    | linear_combination -h2
    | linear_combination h3
    | linear_combination -h3
    | linear_combination h4
    | linear_combination -h4
    | linear_combination h5
    | linear_combination -h5
    | linear_combination h6
    | linear_combination -h6
    | linear_combination h7
    | linear_combination -h7
    | linear_combination h8

namespace IsHtacFamily

/-- The residue at the origin along the family. -/
theorem residue_symm (h : IsHtacFamily φ₁ φ₂ 1 1 ν c A s s τ U N Ψ C)
    (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) (ht : t ∈ U) :
    (fun z ↦ deriv (Ψ t) z * (Ψ t z)⁻¹ - z⁻¹ • (ν • tacSJ))
      =O[𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0] fun _ ↦ (1 : ℝ) :=
  htac_residue_symm hD.angles hA hν (h.isSolution t ht)

/-- `Ψ₁` and its relations. -/
theorem coeff_one_eq (h : IsHtacFamily φ₁ φ₂ 1 1 ν c A s s τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) (ht : t ∈ U) :
    ∃ a e f h' g' : ℂ, C 1 t = htacMmat a (C 1 t 0 1) (tacc C t) (tacd C t) e f g' h' ∧
      g' = -a - tacc C t ^ 2 + tacd C t ^ 2 + s t ∧ h' = C 1 t 0 1 - 2 * τ t * tacd C t ∧
      f = -2 * C 1 t 0 1 * tacc C t + tacc C t ^ 2 * tacd C t + 2 * τ t * tacc C t * tacd C t +
        2 * τ t ^ 2 * tacd C t - tacd C t ^ 3 - 2 * s t * tacd C t + ν := by
  have h1 := eq_htacMmat (htac_coeff_neg hD.angles hA (h.isSolution t ht)
    (h.expansion t ht).hasExpansion 1 (by omega))
  have h2 := h.coeff_two hD hA.det ht (h.residue_symm hD hA hν ht)
  refine ⟨_, _, _, _, _, h1, ?_⟩
  rw [tacU₀, tacA] at h2
  simp only [ofReal_one] at h2
  rw [h1] at h2
  exact htac_algebra h2

theorem tacU₀_eq (h : IsHtacFamily φ₁ φ₂ 1 1 ν c A s s τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) (ht : t ∈ U) :
    tacU₀ 1 1 s s τ C t = htacUmat (s t) (τ t) (C 1 t 0 1) (tacc C t) (tacd C t) := by
  obtain ⟨a, e, f, h', g', h1, h2, h3, -⟩ := h.coeff_one_eq hD hA hν ht
  rw [tacU₀, tacA, h1]
  simp only [ofReal_one]
  exact htacU_eq h2 h3

/-- **The equation in `ζ`** with the matrix of the literature. -/
theorem lax_z_symm (h : IsHtacFamily φ₁ φ₂ 1 1 ν c A s s τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) (ht : t ∈ U) :
    ∀ z ∈ (htacData φ₁ φ₂ ν).contourᶜ, HasDerivAt (Ψ t) ((z • tacL 1 1 +
      htacUmat (s t) (τ t) (C 1 t 0 1) (tacc C t) (tacd C t) + z⁻¹ • (ν • tacSJ)) * Ψ t z) z := by
  rw [← h.tacU₀_eq hD hA hν ht]
  exact lax_z (N := N + 1) h hD hA.det ht (h.residue_symm hD hA hν ht)

/-- The constant term of the equation in `t`. -/
theorem tacV₀_eq (h : IsHtacFamily φ₁ φ₂ 1 1 ν c A s s τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) (ht : t ∈ U) :
    tacV₀ 1 1 g g g₃ C t = g t • htacVmat (s t) (τ t) (tacc C t) (tacd C t) +
      g₃ t • htacWmat (C 1 t 0 1) (tacd C t) (-I * C 1 t 2 1)
        (C 1 t 0 1 - 2 * τ t * tacd C t) := by
  obtain ⟨a, e, f, h', g', h1, h2, h3, -⟩ := h.coeff_one_eq hD hA hν ht
  have h4 : -I * C 1 t 2 1 = f := by
    rw [h1]; simp [htacMmat, ← mul_assoc]
  rw [tacV₀, tacB, h4, ← h3]
  conv_lhs => rw [h1]
  simp only [ofReal_one]
  exact htacV_eq h2 h3 _ _

/-- **The equation in `t`** with the matrices of the literature: along `s` (`g = 1`, `g₃ = 0`) and
along `τ` (`g = 0`, `g₃ = 1`). -/
theorem lax_t_symm (h : IsHtacFamily φ₁ φ₂ 1 1 ν c A s s τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) (ht : t ∈ U) :
    ∀ z ∈ (htacData φ₁ φ₂ ν).contourᶜ, HasDerivAt (fun t ↦ Ψ t z)
      ((z • tacPL (g t) (g t) (g₃ t) +
        (g t • htacVmat (s t) (τ t) (tacc C t) (tacd C t) +
          g₃ t • htacWmat (C 1 t 0 1) (tacd C t) (-I * C 1 t 2 1)
            (C 1 t 0 1 - 2 * τ t * tacd C t))) * Ψ t z) t := by
  have h1 : tacB 1 1 g g g₃ t = tacPL (g t) (g t) (g₃ t) := by
    rw [tacB]; congr 1; push_cast; ring
  rw [← h.tacV₀_eq hD hA hν ht, ← h1]
  exact lax_t (N := N + 1) h hD hA.det ht

/-- The derivatives of three entries of the matrix of the equation in `ζ`. -/
theorem hasDerivAt_entries (h : IsHtacFamily φ₁ φ₂ 1 1 ν c A s s τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) (ht : t ∈ U) {X : ℂ}
    (hX : X = (tacc C t + τ t) * tacd C t - C 1 t 0 1) :
    HasDerivAt (tacd C) (4 * (g t - τ t * g₃ t) * X) t ∧
    HasDerivAt (tacc C) (4 * (g t - τ t * g₃ t) * tacd C t ^ 2 + 2 * g t * s t) t ∧
    HasDerivAt (fun t ↦ C 1 t 0 1 - τ t * tacd C t)
      ((4 * (g t - τ t * g₃ t) * tacd C t ^ 2 + 2 * g t * s t) * tacd C t +
        tacc C t * (4 * (g t - τ t * g₃ t) * X) - 4 * (g t - τ t * g₃ t) *
          ((2 * s t - τ t ^ 2) * tacd C t + 2 * tacd C t ^ 3 - ν / 2)) t := by
  have h1 := (compatibility (N := N + 1) h hD hA.det ht (X := fun _ ↦ ν • tacSJ)
    fun t ht ↦ h.residue_symm hD hA hν ht).1
  have h2 := h1.congr_of_eventuallyEq (f₁ := fun t ↦ htacUmat (s t) (τ t) (C 1 t 0 1) (tacc C t)
    (tacd C t)) (by
      filter_upwards [hD.isOpen.mem_nhds ht] with t ht
      exact (h.tacU₀_eq hD hA hν ht).symm)
  obtain ⟨a, e, f, h', g', h3, -, -, h4⟩ := h.coeff_one_eq hD hA hν ht
  have h5 : -I * C 1 t 2 1 = f := by
    rw [h3]; simp [htacMmat, ← mul_assoc]
  have h6 : tacB 1 1 g g g₃ t = tacPL (g t) (g t) ((1 ^ 2 + 1 ^ 2) / 2 * g₃ t) := by
    rw [tacB]; simp only [ofReal_one]
  obtain ⟨e1, e2, e3⟩ := htac_compat_algebra h4 h6 (h.tacV₀_eq hD hA hν ht |>.trans (by rw [h5]))
    (h.tacU₀_eq hD hA hν ht) rfl
  have d1 := hasDerivAt_entry h2 0 1
  have d2 := hasDerivAt_entry h2 0 0
  have d3 := hasDerivAt_entry h2 2 1
  rw [e1] at d1
  rw [e2] at d2
  rw [e3] at d3
  rw [hX]
  refine ⟨d1, ?_, ?_⟩
  · refine (((hD.hasDerivAt₃ t).sub d2).congr_of_eventuallyEq
      (.of_forall fun t ↦ ?_)).congr_deriv (by ring)
    change tacc C t = τ t - (-tacc C t + τ t)
    ring
  · refine ((d3.const_mul (I / 2)).congr_of_eventuallyEq
      (.of_forall fun t ↦ ?_)).congr_deriv ?_
    · change _ = I / 2 * -(I * (C 1 t 0 1 + (C 1 t 0 1 - 2 * τ t * tacd C t)))
      linear_combination (C 1 t 0 1 - τ t * tacd C t) * I_mul_I
    · linear_combination (-((4 * (g t - τ t * g₃ t) * tacd C t ^ 2 + 2 * g t * s t) * tacd C t +
        tacc C t * (4 * (g t - τ t * g₃ t) * ((tacc C t + τ t) * tacd C t - C 1 t 0 1)) -
          4 * (g t - τ t * g₃ t) *
          ((2 * s t - τ t ^ 2) * tacd C t + 2 * tacd C t ^ 3 - ν / 2))) * I_mul_I

/-- **`q̇ = σ̇ p`.** -/
theorem hasDerivAt_htacq (h : IsHtacFamily φ₁ φ₂ 1 1 ν c A s s τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) (ht : t ∈ U) :
    HasDerivAt (htacq C) (htacσ' τ g g₃ t * htacp τ C t) t := by
  refine ((h.hasDerivAt_entries hD hA hν ht rfl).1.const_mul (htacK : ℂ)).congr_deriv ?_
  simp only [htacσ', htacp]
  linear_combination (-2 * htacK * (g t - τ t * g₃ t) *
    ((tacc C t + τ t) * tacd C t - C 1 t 0 1)) * htacK_pow

/-- **`ṗ = σ̇ (σ q + 2 q³ - ν)`.** -/
theorem hasDerivAt_htacp (h : IsHtacFamily φ₁ φ₂ 1 1 ν c A s s τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) (ht : t ∈ U) :
    HasDerivAt (htacp τ C)
      (htacσ' τ g g₃ t * (htacσ s τ t * htacq C t + 2 * htacq C t ^ 3 - ν)) t := by
  obtain ⟨h1, h2, h3⟩ := h.hasDerivAt_entries hD hA hν ht rfl
  refine ((((h2.mul h1).sub h3).const_mul ((htacK : ℂ) ^ 2)).congr_of_eventuallyEq
    (.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [htacp, Pi.sub_apply, Pi.mul_apply]
    ring
  · simp only [htacσ', htacσ, htacq]
    linear_combination (-2 * (htacK : ℂ) ^ 2 * (g t - τ t * g₃ t) *
      ((2 * s t - τ t ^ 2) * tacd C t + 2 * tacd C t ^ 3)) * htacK_pow

/-- **The inhomogeneous Painlevé II equation** `q̈ = σ q + 2 q³ - ν`, when `σ` is the coordinate on
the curve. -/
theorem painleveII (h : IsHtacFamily φ₁ φ₂ 1 1 ν c A s s τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) (hσ : htacσ' τ g g₃ t = 1) (ht : t ∈ U) :
    HasDerivAt (htacq C) (htacp τ C t) t ∧
    HasDerivAt (htacp τ C) (htacσ s τ t * htacq C t + 2 * htacq C t ^ 3 - ν) t := by
  have h1 := h.hasDerivAt_htacq hD hA hν ht
  have h2 := h.hasDerivAt_htacp hD hA hν ht
  rw [hσ, one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- The relation for `c`. -/
theorem c_eq (h : IsHtacFamily φ₁ φ₂ 1 1 ν c A s s τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) (ht : t ∈ U) :
    tacc C t = s t ^ 2 - (2 * ((tacc C t + τ t) * tacd C t - C 1 t 0 1) ^ 2 -
      (4 * s t - 2 * τ t ^ 2) * tacd C t ^ 2 - 2 * tacd C t ^ 4 + 2 * ν * tacd C t) := by
  obtain ⟨a, e, f, h', g', h1, -⟩ := h.coeff_one_eq hD hA hν ht
  refine htac_trace_algebra h1 rfl (h.tacU₀_eq hD hA hν ht) rfl ?_ rfl
    (h.trace_four hD hA.det ht (h.residue_symm hD hA hν ht) rfl rfl rfl rfl)
  rw [tacA]; simp only [ofReal_one]

/-- **The entries of `Ψ₁`** in terms of `q`, `p` and `u = p² - σ q² - q⁴ + 2 ν q`. -/
theorem entries (h : IsHtacFamily φ₁ φ₂ 1 1 ν c A s s τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ 1 1 s s τ g g g₃ U) (hA : IsHtacConn ν c A)
    (hν : c = 0 ∨ 1 ≤ 2 * ν.re) (ht : t ∈ U) {K σ q p : ℂ} (hK : K = htacK)
    (hσ : σ = htacσ s τ t) (hq : q = htacq C t) (hp : p = htacp τ C t) :
    tacd C t = K⁻¹ * q ∧
    tacc C t = s t ^ 2 - K⁻¹ * (p ^ 2 - σ * q ^ 2 - q ^ 4 + 2 * ν * q) ∧
    C 1 t 0 1 = (tacc C t + τ t) * tacd C t - (K ^ 2)⁻¹ * p ∧
    C 1 t 2 3 = (tacc C t - τ t) * tacd C t - (K ^ 2)⁻¹ * p := by
  have hK0 : K ≠ 0 := hK ▸ ofReal_ne_zero.2 htacK_pos.ne'
  have hK3 : K ^ 3 = 2 := hK ▸ htacK_pow
  simp only [htacσ, htacq, htacp, ← hK] at hσ hq hp
  have e1 : tacd C t = K⁻¹ * q := by rw [hq]; field_simp
  have e2 : (tacc C t + τ t) * tacd C t - C 1 t 0 1 = (K ^ 2)⁻¹ * p := by rw [hp]; field_simp
  have e3 : C 1 t 0 1 = (tacc C t + τ t) * tacd C t - (K ^ 2)⁻¹ * p := by rw [← e2]; ring
  refine ⟨e1, ?_, e3, ?_⟩
  · have h1 := h.c_eq hD hA hν ht
    have e4 : 2 * s t - τ t ^ 2 = (K ^ 2)⁻¹ * σ := by rw [hσ]; field_simp
    have e5 : (4 * s t - 2 * τ t ^ 2) = K ^ 3 * ((K ^ 2)⁻¹ * σ) := by rw [← e4, hK3]; ring
    rw [h1, e2, e5, e1]
    have e6 : ∀ x : ℂ, 2 * x = K ^ 3 * x := fun x ↦ by rw [hK3]
    rw [e6 (((K ^ 2)⁻¹ * p) ^ 2), e6 ((K⁻¹ * q) ^ 4)]
    field_simp
  · obtain ⟨a, e, f, h', g', h1, -, h3, -⟩ := h.coeff_one_eq hD hA hν ht
    have e4 : C 1 t 2 3 = h' := by rw [h1]; rfl
    rw [e4, h3]
    linear_combination e3

end IsHtacFamily

end RiemannHilbert
