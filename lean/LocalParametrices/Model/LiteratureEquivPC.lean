module

public import LocalParametrices.Model.LiteratureEquivC
public import LocalParametrices.Model.ParabolicCylinderExt
public import LocalParametrices.Model.HermiteExt

/-!
# Primary-paper literature equivalences for Parabolic Cylinder, Airy, and Hermite

Exact jump, determinant, and asymptotic normalization equivalences completing the primary-literature
return maps for Chapters 1, 3, and 16:

1. **Chapter 16 (Parabolic Cylinder — Constant-jump `Q` & `[Miller2018, App. A, RHP A.1]`):**
   * `millerQSol`, `millerP_eq_millerQ_mul_exp`: exact relation `P = Q exp(i ξ² σ₃ / 2)`.
   * `millerConstJumpData`, `millerQ_hasJump`, `millerQ_classical_hasJump`: constant outward and
     `[Miller2018, Fig. 9]` inward-oriented jumps.
   * `millerQ_det`, `millerQ_asymp`, `millerQ_isBigO`: unit determinant and `∞` normalization.
2. **Chapter 16 (`[DiengMcLaughlinMiller2019, §3.4, RHP 3]`):**
   * `dmmP`, `dmmU` for `m ∈ (0, 1)`, `p = (2π)⁻¹ ln(1 - m²) < 0`, `τ = i m`, `κ = e^{iπ/4}`.
   * `dmmP_classical_hasJump`, `dmmU_hasJump`: all 5 jumps matching `[DiengMcLaughlinMiller2019, (61)]`
     (outward on `Σ₁, Σ₅`, inward on `Σ₂, Σ₃, Σ₄`).
   * `dmmP_det`, `dmmP_asymptotics`: unit determinant and `P_DMM(ζ) ζ^{i p σ₃} → I`.
3. **Chapter 16 (`[BorgheseJenkinsMcLaughlin2018, App. A, RHP A.1]`):**
   * `bjmM` for `r ∈ ℂ \ {0}`, `p = (2π)⁻¹ ln(1 + |r|²) > 0`, `τ = |r|`, `κ² = conj r / |r|`.
   * `bjmM_noJump_sigma3`, `bjmM_hasJump`, `bjmM_det`, `bjmM_asymptotics`: removal of `Σ₃`, all 4
     left-to-right jumps matching `[BorgheseJenkinsMcLaughlin2018, (A.3)]`, `det = 1`, and
     `bjmM r ζ → I`.
4. **Chapter 16 (`[DeiftZhou1993, §4, (4.18)–(4.21)]`):**
   * `dzPsi`, `dzH` for `0 < |r₀| < 1`, `ν = -(2π)⁻¹ ln(1 - |r₀|²) > 0`, `τ = i |r₀|`,
     `κ² = i conj r₀ / |r₀|`.
   * `dzPsi_hasJump_real`, `dzH_hasJump_real`: jump across `ℝ` oriented `-∞ → +∞`.
   * `dzPsi_asymptotics`, `dzH_asymptotics`: `∞` normalization away from `ℝ`.
5. **Chapter 1 (Airy — `[DKMVZ1999]` asymptotics completion):**
   * `dkmvzAiryP`, `dkmvzAiryLeft`, `dkmvzAiry_asymptotics`, `dkmvzAiry_expansion`, `dkmvzAiryP_det`.
6. **Chapter 3 (Birth-of-a-Cut Hermite — full `Ψ_k ↔ Y_k` & scaled `Y_k^(γ)` completion):**
   * `hermitePsiRHP`, `hermitePsi_isSolution_iff`, `hermitePsi_existsUnique`.
   * `hermiteScaledY_asymptotics`, `hermiteScaledY_tendsto_one`, `hermiteScaledY_det`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate Matrix

namespace RiemannHilbert

/-! ### Shared canonical coefficient constructors for real `p` -/

/-- Canonical coefficient `r(p, τ₋)` for real `p`. -/
noncomputable def millerR (p τm : ℂ) : ℂ :=
  exp (3 * π / 4 * I) / √π * τm * Gamma (1 - I * p) * exp (-(π * p / 2)) * 2 ^ (I * p)

/-- Canonical coefficient `s(p, τ₊)` for real `p`. -/
noncomputable def millerS (p τp : ℂ) : ℂ :=
  exp (π / 4 * I) / √π * τp * Gamma (1 + I * p) * exp (-(π * p / 2)) * 2 ^ (-(I * p))

/-- For real `p` and `τ₊ τ₋ = exp(2πp) - 1`, `(millerR p τ₋, millerS p τ₊)` satisfies
`MillerCoeff p τ₊ τ₋`. -/
theorem millerCoeff_canonical {p : ℝ} {τp τm : ℂ} (hc : τp * τm = exp (2 * π * p) - 1) :
    MillerCoeff (p : ℂ) τp τm (millerR p τm) (millerS p τp) := by
  obtain ⟨r, s, h⟩ := exists_millerCoeff hc (not_millerExceptional p τp τm)
  have hr : r = millerR p τm := h.r_eq (Gamma_real_ne_zero p).2
  have hs : s = millerS p τp := h.s_eq (Gamma_real_ne_zero p).1
  rwa [hr, hs] at h

private theorem cpow_one_div_two_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [← cpow_nat_mul]
  norm_num

private theorem cpow_div_sqrt_two (ζ c : ℂ) :
    ζ ^ c = 2 ^ (c / 2) * (ζ / √2) ^ c := by
  have h2 := sqrt_two_ne_zero'
  have hs : (0 : ℝ) < √2 := by positivity
  have e1 : ζ = ((√2 : ℝ) : ℂ) * (ζ / √2) := by field_simp
  have e2 : ((√2 : ℝ) : ℂ) ^ c = 2 ^ (c / 2) := by
    rw [cpow_def_of_ne_zero h2, cpow_def_of_ne_zero two_ne_zero, ← ofReal_log hs.le,
      Real.log_sqrt (by norm_num)]
    congr 1
    push_cast
    rw [ofReal_log (by norm_num)]
    push_cast
    ring
  conv_lhs => rw [e1]
  rw [ofReal_mul_cpow hs.le, e2]

private theorem div_sqrt_two_sq_half (z : ℂ) : I * (z / √2) ^ 2 / 2 = I * z ^ 2 / 4 := by
  have h2 := sqrt_two_ne_zero'
  field_simp
  linear_combination -2 * z ^ 2 * sqrt_two_mul_self'

private theorem div_sqrt_two_sq (z : ℂ) : I * (z / √2) ^ 2 = I * z ^ 2 / 2 := by
  have h2 := sqrt_two_ne_zero'
  field_simp
  linear_combination -z ^ 2 * sqrt_two_mul_self'

/-! ### 1. Chapter 16: Constant-jump `Q` and `[Miller2018, App. A, RHP A.1]` -/

section MillerConstQ

variable {p τp τm r s ξ : ℂ}

/-- The sectorial constant-jump parabolic cylinder matrix
`Q(ξ) := P(ξ) exp(-i ξ² σ₃ / 2)` (matching `millerQ` on each of the five sectors). -/
noncomputable def millerQSol (p r s ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  onSheets (millerQ p r s) ξ

/-- Constant outward jump data on `Σ₄, Σ₅, Σ₁, Σ₂, Σ₃` (eq. 16.1.1). -/
noncomputable def millerConstJumpData (p τp τm : ℂ) : JumpData (Fin 2) (Fin 5) where
  ray k := Ray.ofAngle (millerAngle k)
  jump := ![fun _ ↦ !![1, 0; -τp * exp (-(2 * π * p)), 1],
    fun _ ↦ !![1, τm; 0, 1],
    fun _ ↦ !![1, 0; τp, 1],
    fun _ ↦ !![1, -τm * exp (-(2 * π * p)); 0, 1],
    fun _ ↦ !![exp (-(2 * π * p)), 0; 0, exp (2 * π * p)]]

/-- `Q(ξ) = P(ξ) exp(-i ξ² σ₃ / 2)`. -/
theorem millerQSol_eq_millerP_mul_exp (p r s ξ : ℂ) :
    millerQSol p r s ξ =
      millerP p r s ξ * !![exp (-(I * ξ ^ 2 / 2)), 0; 0, exp (I * ξ ^ 2 / 2)] := by
  simp only [millerQSol, millerP, onSheets, millerQ]
  split_ifs <;> rfl

/-- Exact recovery of `[Miller2018, App. A, RHP A.1]` matrix `P` from constant-jump `Q`:
`P(ξ) = Q(ξ) exp(i ξ² σ₃ / 2)`. -/
theorem millerP_eq_millerQ_mul_exp (p r s ξ : ℂ) :
    millerP p r s ξ =
      millerQSol p r s ξ * !![exp (I * ξ ^ 2 / 2), 0; 0, exp (-(I * ξ ^ 2 / 2))] := by
  rw [millerQSol_eq_millerP_mul_exp, Matrix.mul_assoc]
  have h1 : exp (-(I * ξ ^ 2 / 2)) * exp (I * ξ ^ 2 / 2) = 1 := by rw [← exp_add]; simp
  have h2 : exp (I * ξ ^ 2 / 2) * exp (-(I * ξ ^ 2 / 2)) = 1 := by rw [← exp_add]; simp
  have hI : (!![exp (-(I * ξ ^ 2 / 2)), 0; 0, exp (I * ξ ^ 2 / 2)] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![exp (I * ξ ^ 2 / 2), 0; 0, exp (-(I * ξ ^ 2 / 2))] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2]
  rw [hI, Matrix.mul_one]

/-- **Constant outward jumps of `Q`** across `Σ₄, Σ₅, Σ₁, Σ₂, Σ₃` (Model RHP 16.1, eq. 16.1.1). -/
theorem millerQ_hasJump (h : MillerCoeff p τp τm r s) :
    (millerConstJumpData p τp τm).HasJump (millerQSol p r s) := by
  have heq : millerQSol p r s = fun z ↦
      millerP p r s z * !![exp (-(I * z ^ 2 / 2)), 0; 0, exp (I * z ^ 2 / 2)] :=
    funext fun z ↦ millerQSol_eq_millerP_mul_exp p r s z
  rw [heq]
  have hcont : Continuous fun z : ℂ ↦
      (!![exp (-(I * z ^ 2 / 2)), 0; 0, exp (I * z ^ 2 / 2)] : Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_fin_two (by fun_prop) continuous_const continuous_const (by fun_prop)
  refine (millerP_hasJump h).mul_right_holo (D' := millerConstJumpData p τp τm) rfl
    fun k z _ _ ↦ ?_
  refine ⟨!![exp (-(I * z ^ 2 / 2)), 0; 0, exp (I * z ^ 2 / 2)],
    !![exp (I * z ^ 2 / 2), 0; 0, exp (-(I * z ^ 2 / 2))],
    !![exp (-(I * z ^ 2 / 2)), 0; 0, exp (I * z ^ 2 / 2)], ?_,
    (hcont.tendsto z).mono_left nhdsWithin_le_nhds,
    (hcont.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
  · have e1 : exp (-(I * z ^ 2 / 2)) * exp (I * z ^ 2 / 2) = 1 := by rw [← exp_add]; simp
    have e2 : exp (I * z ^ 2 / 2) * exp (-(I * z ^ 2 / 2)) = 1 := by rw [← exp_add]; simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2]
  · have e1 : exp (-(I * z ^ 2 / 2)) * exp (I * z ^ 2 / 2) = 1 := by rw [← exp_add]; simp
    have e2 : exp (I * z ^ 2 / 2) * exp (-(I * z ^ 2 / 2)) = 1 := by rw [← exp_add]; simp
    have e3 : exp (I * z ^ 2 / 2) * exp (-(I * z ^ 2)) * exp (I * z ^ 2 / 2) = 1 := by
      rw [← exp_add, ← exp_add]; convert exp_zero; ring
    have e4 : exp (-(I * z ^ 2 / 2)) * exp (I * z ^ 2) * exp (-(I * z ^ 2 / 2)) = 1 := by
      rw [← exp_add, ← exp_add]; convert exp_zero; ring
    fin_cases k <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [millerConstJumpData, millerJumpData, Matrix.mul_apply, Fin.sum_univ_two, e1, e2])
    · linear_combination -τp * exp (-(2 * π * p)) * e4
    · linear_combination -τm * e3
    · linear_combination -τp * e4
    · linear_combination -τm * exp (-(2 * π * p)) * e3
    · linear_combination -exp (-(2 * π * p)) * e2
    · linear_combination -exp (2 * π * p) * e1

/-- Classical `[Miller2018, Fig. 9]` constant jump matrices for `Q` (inward on `Σ₄, Σ₂, Σ₃`,
outward on `Σ₅, Σ₁`). -/
noncomputable def millerQClassicalJump (p τp τm : ℂ) : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; τp * exp (-(2 * π * p)), 1],
    !![1, τm; 0, 1],
    !![1, 0; τp, 1],
    !![1, τm * exp (-(2 * π * p)); 0, 1],
    !![exp (2 * π * p), 0; 0, exp (-(2 * π * p))]]

/-- **Constant jumps of `Q` in `[Miller2018, Fig. 9]` orientation:** outward on `Σ₅, Σ₁`
(`k = 1, 2`) and inward on `Σ₄, Σ₂, Σ₃` (`k = 0, 3, 4`). -/
theorem millerQ_classical_hasJump (h : MillerCoeff p τp τm r s) :
    (∀ k : Fin 5, (k = 1 ∨ k = 2) → ∀ z ∈ (Ray.ofAngle (millerAngle k)).carrier,
      z ∉ (millerConstJumpData p τp τm).basePoints →
      ∃ A, HasBoundaryValue (millerQSol p r s) (Ray.ofAngle (millerAngle k)).right z A ∧
        HasBoundaryValue (millerQSol p r s) (Ray.ofAngle (millerAngle k)).left z
          (A * millerQClassicalJump p τp τm k)) ∧
    (∀ k : Fin 5, (k = 0 ∨ k = 3 ∨ k = 4) → ∀ z ∈ (Ray.ofAngle (millerAngle k)).carrier,
      z ∉ (millerConstJumpData p τp τm).basePoints →
      HasInwardJumpAt (Ray.ofAngle (millerAngle k)) (millerQSol p r s) z
        (millerQClassicalJump p τp τm k)) := by
  refine ⟨fun k hk z hz hzb ↦ ?_, fun k hk z hz hzb ↦ ?_⟩
  · have hj := millerQ_hasJump h k z hz hzb
    rcases hk with rfl | rfl <;> exact hj
  · refine hasInwardJumpAt_of_outward ?_ (millerQ_hasJump h k z hz hzb)
    have he1 : exp (-(2 * π * p)) * exp (2 * π * p) = 1 := by rw [← exp_add]; simp
    have he2 : exp (2 * π * p) * exp (-(2 * π * p)) = 1 := by rw [← exp_add]; simp
    rcases hk with rfl | rfl | rfl <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [millerConstJumpData, millerQClassicalJump, he1, he2])

/-- Unit determinant of `Q(ξ)` off the contour. -/
theorem millerQ_det (h : MillerCoeff p τp τm r s)
    (hξ : ξ ∈ (millerJumpData p τp τm).contourᶜ) : (millerQSol p r s ξ).det = 1 := by
  rw [millerQSol_eq_millerP_mul_exp, Matrix.det_mul,
    miller_det_eq_one (miller_existsUnique h).1 ξ hξ, one_mul, Matrix.det_fin_two_of, ← exp_add]
  simp

/-- **Normalization at infinity for `Q`** (eq. 16.1.2):
`Q(ξ) exp(i ξ² σ₃ / 2) ξ^{i p σ₃} → I` as `ξ → ∞` off the contour. -/
theorem millerQ_asymp (h : MillerCoeff p τp τm r s) :
    Tendsto (fun ξ ↦ millerQSol p r s ξ *
        !![exp (I * ξ ^ 2 / 2), 0; 0, exp (-(I * ξ ^ 2 / 2))] * (millerRight p ξ)⁻¹)
      (millerRHP p τp τm).atInfinity (𝓝 1) := by
  refine (miller_existsUnique h).1.tendsto.congr' (.of_forall fun ξ ↦ ?_)
  simp [millerRHP, millerP_eq_millerQ_mul_exp]

/-- Full `O(ξ⁻⁴)` expansion of `Q(ξ) exp(i ξ² σ₃ / 2) ξ^{i p σ₃}` at infinity (eq. 16.2.3). -/
theorem millerQ_isBigO (p r s : ℂ) :
    (fun ξ ↦ millerQSol p r s ξ *
        !![exp (I * ξ ^ 2 / 2), 0; 0, exp (-(I * ξ ^ 2 / 2))] * (millerRight p ξ)⁻¹ -
        millerExpansion p r s ξ)
      =O[(millerRHP p τp τm).atInfinity] fun ξ ↦ ‖ξ‖ ^ (-4 : ℝ) := by
  refine (millerP_isBigO (τp := τp) (τm := τm) p r s).congr_left fun ξ ↦ ?_
  rw [← millerP_eq_millerQ_mul_exp]

end MillerConstQ

/-! ### 2. Chapter 16: `[DiengMcLaughlinMiller2019, §3.4, RHP 3]` -/

section DMM2019

/-- The DMM logarithmic parameter `p(m) = (2π)⁻¹ ln(1 - m²) < 0` for `m ∈ (0, 1)`. -/
noncomputable def dmmParam (m : ℝ) : ℝ := Real.log (1 - m ^ 2) / (2 * π)

theorem exp_dmmParam {m : ℝ} (hm : |m| < 1) :
    exp (2 * π * (dmmParam m : ℂ)) = 1 - (m : ℂ) ^ 2 := by
  have hpos : (0 : ℝ) < 1 - m ^ 2 := by nlinarith [abs_lt.1 hm]
  have e : 2 * π * dmmParam m = Real.log (1 - m ^ 2) := by rw [dmmParam]; field_simp
  calc exp (2 * π * (dmmParam m : ℂ)) = (Real.exp (2 * π * dmmParam m) : ℂ) := by
        push_cast; rfl
    _ = ((1 - m ^ 2 : ℝ) : ℂ) := by rw [e, Real.exp_log hpos]
    _ = 1 - (m : ℂ) ^ 2 := by push_cast; rfl

theorem dmmCoeff {m : ℝ} (hm : |m| < 1) :
    MillerCoeff (dmmParam m : ℂ) (I * m) (I * m)
      (millerR (dmmParam m) (I * m)) (millerS (dmmParam m) (I * m)) := by
  refine millerCoeff_canonical ?_
  rw [exp_dmmParam hm]
  linear_combination (m : ℂ) ^ 2 * I_sq

/-- Constant diagonal gauge `κ^{σ₃} = diag(e^{iπ/4}, e^{-iπ/4})` for `[DiengMcLaughlinMiller2019]`. -/
noncomputable def dmmKappaMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (π / 4 * I), 0; 0, exp (-(π / 4 * I))]

/-- Inverse diagonal gauge `κ^{-σ₃} = diag(e^{-iπ/4}, e^{iπ/4})`. -/
noncomputable def dmmKappaMatInv : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-(π / 4 * I)), 0; 0, exp (π / 4 * I)]

theorem dmmKappaMat_mul_inv : dmmKappaMat * dmmKappaMatInv = 1 := by
  have e1 : exp (π / 4 * I) * exp (-(π / 4 * I)) = 1 := by rw [← exp_add]; simp
  have e2 : exp (-(π / 4 * I)) * exp (π / 4 * I) = 1 := by rw [← exp_add]; simp
  ext i j; fin_cases i <;> fin_cases j <;> simp [dmmKappaMat, dmmKappaMatInv, e1, e2]

theorem dmmKappaMatInv_mul : dmmKappaMatInv * dmmKappaMat = 1 := by
  have e1 : exp (π / 4 * I) * exp (-(π / 4 * I)) = 1 := by rw [← exp_add]; simp
  have e2 : exp (-(π / 4 * I)) * exp (π / 4 * I) = 1 := by rw [← exp_add]; simp
  ext i j; fin_cases i <;> fin_cases j <;> simp [dmmKappaMat, dmmKappaMatInv, e1, e2]

/-- The constant-jump DMM matrix `U(ζ; m) = e^{iπ/4 σ₃} Q(ζ; p, i m) e^{-iπ/4 σ₃}`
of `[DiengMcLaughlinMiller2019, §3.4]`. -/
noncomputable def dmmU (m : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dmmKappaMat *
    millerQSol (dmmParam m) (millerR (dmmParam m) (I * m)) (millerS (dmmParam m) (I * m)) ζ *
    dmmKappaMatInv

/-- The DMM parametrix `P_DMM(ζ; m) = U(ζ; m) exp(i ζ² σ₃ / 2)`
of `[DiengMcLaughlinMiller2019, §3.4, RHP 3]`. -/
noncomputable def dmmP (m : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dmmU m ζ * !![exp (I * ζ ^ 2 / 2), 0; 0, exp (-(I * ζ ^ 2 / 2))]

theorem dmmP_eq_conj_millerP (m : ℝ) (ζ : ℂ) :
    dmmP m ζ = dmmKappaMat *
      millerP (dmmParam m) (millerR (dmmParam m) (I * m)) (millerS (dmmParam m) (I * m)) ζ *
      dmmKappaMatInv := by
  rw [dmmP, dmmU, millerP_eq_millerQ_mul_exp]
  simp only [Matrix.mul_assoc]
  congr 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [dmmKappaMatInv, mul_comm]

/-- The 5 jump matrices of `[DiengMcLaughlinMiller2019, (61)]` in the `millerAngle` ordering
`Σ₄, Σ₅, Σ₁, Σ₂, Σ₃` (left-to-right orientation: outward on `Σ₅, Σ₁`, inward on `Σ₄, Σ₂, Σ₃`). -/
noncomputable def dmmPJump (m : ℝ) : Fin 5 → ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  ![fun ζ ↦ !![1, 0; (m : ℂ) / (1 - (m : ℂ) ^ 2) * exp (I * ζ ^ 2), 1],
    fun ζ ↦ !![1, -(m : ℂ) * exp (-(I * ζ ^ 2)); 0, 1],
    fun ζ ↦ !![1, 0; (m : ℂ) * exp (I * ζ ^ 2), 1],
    fun ζ ↦ !![1, -((m : ℂ) / (1 - (m : ℂ) ^ 2)) * exp (-(I * ζ ^ 2)); 0, 1],
    fun _ ↦ !![1 - (m : ℂ) ^ 2, 0; 0, (1 - (m : ℂ) ^ 2)⁻¹]]

/-- The 5 constant jump matrices of `dmmU` in `[DiengMcLaughlinMiller2019, §3.4]` orientation. -/
noncomputable def dmmUJump (m : ℝ) : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; (m : ℂ) / (1 - (m : ℂ) ^ 2), 1],
    !![1, -(m : ℂ); 0, 1],
    !![1, 0; (m : ℂ), 1],
    !![1, -((m : ℂ) / (1 - (m : ℂ) ^ 2)); 0, 1],
    !![1 - (m : ℂ) ^ 2, 0; 0, (1 - (m : ℂ) ^ 2)⁻¹]]

private theorem exp_pi_four_sq_facts :
    exp (π / 4 * I) * exp (π / 4 * I) = I ∧
    exp (-(π / 4 * I)) * exp (-(π / 4 * I)) = -I := by
  have h1 : exp (π / 4 * I) * exp (π / 4 * I) = I := by
    rw [← sq]; exact exp_quarter_sq
  have h2 : exp (-(π / 4 * I)) * exp (-(π / 4 * I)) = -I := by
    rw [← exp_add, show -(π / 4 * I) + -(π / 4 * I) = -(π / 2 * I) by ring, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
  exact ⟨h1, h2⟩

/-- **All 5 jumps of `dmmU`** matching `[DiengMcLaughlinMiller2019, §3.4]` (outward on `Σ₅, Σ₁`,
inward on `Σ₄, Σ₂, Σ₃`, i.e., all five rays oriented left-to-right). -/
theorem dmmU_hasJump {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    (∀ k : Fin 5, (k = 1 ∨ k = 2) → ∀ z ∈ (Ray.ofAngle (millerAngle k)).carrier,
      z ∉ (millerConstJumpData (dmmParam m) (I * m) (I * m)).basePoints →
      ∃ A, HasBoundaryValue (dmmU m) (Ray.ofAngle (millerAngle k)).right z A ∧
        HasBoundaryValue (dmmU m) (Ray.ofAngle (millerAngle k)).left z (A * dmmUJump m k)) ∧
    (∀ k : Fin 5, (k = 0 ∨ k = 3 ∨ k = 4) → ∀ z ∈ (Ray.ofAngle (millerAngle k)).carrier,
      z ∉ (millerConstJumpData (dmmParam m) (I * m) (I * m)).basePoints →
      HasInwardJumpAt (Ray.ofAngle (millerAngle k)) (dmmU m) z (dmmUJump m k)) := by
  have habs : |m| < 1 := abs_lt.2 ⟨by linarith, hm1⟩
  have hcoeff := dmmCoeff habs
  have hexp := exp_dmmParam habs
  have hne : (1 - (m : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 - m ^ 2 := by nlinarith
    exact_mod_cast this.ne'
  have hexp_neg : exp (-(2 * π * (dmmParam m : ℂ))) = (1 - (m : ℂ) ^ 2)⁻¹ := by
    rw [exp_neg, hexp]
  obtain ⟨hq1, hq2⟩ := exp_pi_four_sq_facts
  have h1 : exp (π / 4 * I) * exp (-(π / 4 * I)) = 1 := by rw [← exp_add]; simp
  have h2 : exp (-(π / 4 * I)) * exp (π / 4 * I) = 1 := by rw [← exp_add]; simp
  have hconj : ∀ k : Fin 5,
      dmmKappaMat * millerQClassicalJump (dmmParam m) (I * m) (I * m) k * dmmKappaMatInv =
        dmmUJump m k := by
    intro k
    fin_cases k <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [dmmKappaMat, dmmKappaMatInv, millerQClassicalJump, dmmUJump,
          Matrix.mul_apply, Fin.sum_univ_two, hexp, hexp_neg, h1, h2])
    · calc exp (-(π / 4 * I)) * (I * (m : ℂ) * (1 - (m : ℂ) ^ 2)⁻¹) * exp (-(π / 4 * I))
          = (exp (-(π / 4 * I)) * exp (-(π / 4 * I))) * I * ((m : ℂ) / (1 - (m : ℂ) ^ 2)) := by
              rw [div_eq_mul_inv]; ring
        _ = (m : ℂ) / (1 - (m : ℂ) ^ 2) := by rw [hq2]; linear_combination -((m : ℂ) / (1 - (m : ℂ) ^ 2)) * I_sq
    · calc exp (π / 4 * I) * (I * (m : ℂ)) * exp (π / 4 * I)
          = (exp (π / 4 * I) * exp (π / 4 * I)) * I * (m : ℂ) := by ring
        _ = -(m : ℂ) := by rw [hq1]; linear_combination (m : ℂ) * I_sq
    · calc exp (-(π / 4 * I)) * (I * (m : ℂ)) * exp (-(π / 4 * I))
          = (exp (-(π / 4 * I)) * exp (-(π / 4 * I))) * I * (m : ℂ) := by ring
        _ = (m : ℂ) := by rw [hq2]; linear_combination -(m : ℂ) * I_sq
    · calc exp (π / 4 * I) * (I * (m : ℂ) * (1 - (m : ℂ) ^ 2)⁻¹) * exp (π / 4 * I)
          = (exp (π / 4 * I) * exp (π / 4 * I)) * I * ((m : ℂ) / (1 - (m : ℂ) ^ 2)) := by
              rw [div_eq_mul_inv]; ring
        _ = -((m : ℂ) / (1 - (m : ℂ) ^ 2)) := by
              rw [hq1]; linear_combination ((m : ℂ) / (1 - (m : ℂ) ^ 2)) * I_sq
    · rw [mul_right_comm, h1, one_mul]
    · rw [mul_right_comm, h2, one_mul]
  obtain ⟨hout, hin⟩ := millerQ_classical_hasJump hcoeff
  refine ⟨fun k hk z hz hzb ↦ ?_, fun k hk z hz hzb ↦ ?_⟩
  · obtain ⟨A, hR, hL⟩ := hout k hk z hz hzb
    refine ⟨dmmKappaMat * A * dmmKappaMatInv, (hR.const_mul _).mul_const _, ?_⟩
    have heq : dmmKappaMat * A * dmmKappaMatInv * dmmUJump m k =
        dmmKappaMat * (A * millerQClassicalJump (dmmParam m) (I * m) (I * m) k) *
          dmmKappaMatInv := by
      rw [← hconj k]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc dmmKappaMatInv dmmKappaMat, dmmKappaMatInv_mul, Matrix.one_mul]
    rw [heq]
    exact (hL.const_mul _).mul_const _
  · obtain ⟨B, hL, hR⟩ := hin k hk z hz hzb
    refine ⟨dmmKappaMat * B * dmmKappaMatInv, (hL.const_mul _).mul_const _, ?_⟩
    have heq : dmmKappaMat * B * dmmKappaMatInv * dmmUJump m k =
        dmmKappaMat * (B * millerQClassicalJump (dmmParam m) (I * m) (I * m) k) *
          dmmKappaMatInv := by
      rw [← hconj k]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc dmmKappaMatInv dmmKappaMat, dmmKappaMatInv_mul, Matrix.one_mul]
    rw [heq]
    exact (hR.const_mul _).mul_const _

/-- **All 5 jumps of `dmmP`** matching `[DiengMcLaughlinMiller2019, §3.4, RHP 3, (61)]`
(outward on `Σ₅, Σ₁`, inward on `Σ₄, Σ₂, Σ₃`, i.e., all five rays oriented left-to-right). -/
theorem dmmP_classical_hasJump {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    (∀ k : Fin 5, (k = 1 ∨ k = 2) → ∀ z ∈ (Ray.ofAngle (millerAngle k)).carrier,
      z ∉ (millerJumpData (dmmParam m) (I * m) (I * m)).basePoints →
      ∃ A, HasBoundaryValue (dmmP m) (Ray.ofAngle (millerAngle k)).right z A ∧
        HasBoundaryValue (dmmP m) (Ray.ofAngle (millerAngle k)).left z (A * dmmPJump m k z)) ∧
    (∀ k : Fin 5, (k = 0 ∨ k = 3 ∨ k = 4) → ∀ z ∈ (Ray.ofAngle (millerAngle k)).carrier,
      z ∉ (millerJumpData (dmmParam m) (I * m) (I * m)).basePoints →
      HasInwardJumpAt (Ray.ofAngle (millerAngle k)) (dmmP m) z (dmmPJump m k z)) := by
  have hcont : Continuous fun z : ℂ ↦
      (!![exp (I * z ^ 2 / 2), 0; 0, exp (-(I * z ^ 2 / 2))] : Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_fin_two (by fun_prop) continuous_const continuous_const (by fun_prop)
  have hconj : ∀ (k : Fin 5) (z : ℂ),
      !![exp (-(I * z ^ 2 / 2)), 0; 0, exp (I * z ^ 2 / 2)] * dmmUJump m k *
        !![exp (I * z ^ 2 / 2), 0; 0, exp (-(I * z ^ 2 / 2))] = dmmPJump m k z := by
    intro k z
    have e1 : exp (-(I * z ^ 2 / 2)) * exp (I * z ^ 2 / 2) = 1 := by rw [← exp_add]; simp
    have e2 : exp (I * z ^ 2 / 2) * exp (-(I * z ^ 2 / 2)) = 1 := by rw [← exp_add]; simp
    have e3 : exp (-(I * z ^ 2 / 2)) * exp (-(I * z ^ 2 / 2)) = exp (-(I * z ^ 2)) := by
      rw [← exp_add]; congr 1; ring
    have e4 : exp (I * z ^ 2 / 2) * exp (I * z ^ 2 / 2) = exp (I * z ^ 2) := by
      rw [← exp_add]; congr 1; ring
    fin_cases k <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [dmmUJump, dmmPJump, Matrix.mul_apply, Fin.sum_univ_two, e1, e2])
    · rw [mul_right_comm, e4, mul_comm]
    · rw [mul_right_comm, e3, mul_comm]
    · rw [mul_right_comm, e4, mul_comm]
    · rw [mul_right_comm, e3, mul_comm]
    · rw [mul_right_comm, e1, one_mul]
    · rw [mul_right_comm, e2, one_mul]
  have heinv : ∀ z : ℂ,
      (!![exp (I * z ^ 2 / 2), 0; 0, exp (-(I * z ^ 2 / 2))] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![exp (-(I * z ^ 2 / 2)), 0; 0, exp (I * z ^ 2 / 2)] = 1 := fun z ↦ by
    have e1 : exp (-(I * z ^ 2 / 2)) * exp (I * z ^ 2 / 2) = 1 := by rw [← exp_add]; simp
    have e2 : exp (I * z ^ 2 / 2) * exp (-(I * z ^ 2 / 2)) = 1 := by rw [← exp_add]; simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2]
  obtain ⟨hout, hin⟩ := dmmU_hasJump hm0 hm1
  refine ⟨fun k hk z hz hzb ↦ ?_, fun k hk z hz hzb ↦ ?_⟩
  · obtain ⟨A, hR, hL⟩ := hout k hk z hz hzb
    refine ⟨A * !![exp (I * z ^ 2 / 2), 0; 0, exp (-(I * z ^ 2 / 2))],
      hR.mul ((hcont.tendsto z).mono_left nhdsWithin_le_nhds), ?_⟩
    have heq : A * !![exp (I * z ^ 2 / 2), 0; 0, exp (-(I * z ^ 2 / 2))] * dmmPJump m k z =
        A * dmmUJump m k * !![exp (I * z ^ 2 / 2), 0; 0, exp (-(I * z ^ 2 / 2))] := by
      rw [← hconj k z]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc _ !![exp (-(I * z ^ 2 / 2)), 0; 0, exp (I * z ^ 2 / 2)],
        heinv z, Matrix.one_mul]
    rw [heq]
    exact hL.mul ((hcont.tendsto z).mono_left nhdsWithin_le_nhds)
  · obtain ⟨B, hL, hR⟩ := hin k hk z hz hzb
    refine ⟨B * !![exp (I * z ^ 2 / 2), 0; 0, exp (-(I * z ^ 2 / 2))],
      hL.mul ((hcont.tendsto z).mono_left nhdsWithin_le_nhds), ?_⟩
    have heq : B * !![exp (I * z ^ 2 / 2), 0; 0, exp (-(I * z ^ 2 / 2))] * dmmPJump m k z =
        B * dmmUJump m k * !![exp (I * z ^ 2 / 2), 0; 0, exp (-(I * z ^ 2 / 2))] := by
      rw [← hconj k z]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc _ !![exp (-(I * z ^ 2 / 2)), 0; 0, exp (I * z ^ 2 / 2)],
        heinv z, Matrix.one_mul]
    rw [heq]
    exact hR.mul ((hcont.tendsto z).mono_left nhdsWithin_le_nhds)

/-- Unit determinant of `dmmP` off the 5-ray contour. -/
theorem dmmP_det {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) {ζ : ℂ}
    (hζ : ζ ∈ (millerJumpData (dmmParam m) (I * m) (I * m)).contourᶜ) :
    (dmmP m ζ).det = 1 := by
  have habs : |m| < 1 := abs_lt.2 ⟨by linarith, hm1⟩
  have hdetK : dmmKappaMat.det * dmmKappaMatInv.det = 1 := by
    rw [← Matrix.det_mul, dmmKappaMat_mul_inv, Matrix.det_one]
  rw [dmmP_eq_conj_millerP, Matrix.det_mul, Matrix.det_mul,
    miller_det_eq_one (miller_existsUnique (dmmCoeff habs)).1 ζ hζ, mul_one, hdetK]

/-- **Normalization at infinity for `[DiengMcLaughlinMiller2019, §3.4, RHP 3]`:**
`P_DMM(ζ; m) ζ^{i p σ₃} → I` as `ζ → ∞` off the contour (`p = (2π)⁻¹ ln(1 - m²)`). -/
theorem dmmP_asymptotics {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Tendsto (fun ζ ↦ dmmP m ζ * (millerRight (dmmParam m) ζ)⁻¹)
      (millerRHP (dmmParam m) (I * m) (I * m)).atInfinity (𝓝 1) := by
  have habs : |m| < 1 := abs_lt.2 ⟨by linarith, hm1⟩
  have h0 := (miller_existsUnique (dmmCoeff habs)).1.tendsto
  have h1 : Tendsto (fun ζ ↦ dmmKappaMat *
      (millerP (dmmParam m) (millerR (dmmParam m) (I * m)) (millerS (dmmParam m) (I * m)) ζ *
        (millerRight (dmmParam m) ζ)⁻¹) * dmmKappaMatInv)
      (millerRHP (dmmParam m) (I * m) (I * m)).atInfinity
      (𝓝 (dmmKappaMat * 1 * dmmKappaMatInv)) :=
    (h0.const_mul dmmKappaMat).mul_const dmmKappaMatInv
  rw [Matrix.mul_one, dmmKappaMat_mul_inv] at h1
  refine h1.congr' ?_
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with ζ hζ
  rw [dmmP_eq_conj_millerP, millerRight_inv hζ]
  simp only [Matrix.mul_assoc]
  congr 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [dmmKappaMatInv, mul_comm]

end DMM2019

/-! ### 3. Chapter 16: `[BorgheseJenkinsMcLaughlin2018, App. A, RHP A.1]` -/

section BJM2018

/-- Canonical `κ` with `κ² = conj r / |r|` for `[BorgheseJenkinsMcLaughlin2018]`. -/
noncomputable def bjmKappa (r : ℂ) : ℂ := (conj r / (‖r‖ : ℂ)) ^ (1 / 2 : ℂ)

theorem bjmKappa_sq (r : ℂ) : (bjmKappa r) ^ 2 = conj r / (‖r‖ : ℂ) := cpow_one_div_two_sq _

theorem bjmKappa_ne_zero {r : ℂ} (hr : r ≠ 0) : bjmKappa r ≠ 0 := by
  have h1 : conj r ≠ 0 := by simpa using hr
  have h2 : (‖r‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hr)
  simp [bjmKappa, cpow_eq_zero_iff, div_ne_zero h1 h2]

theorem bjmKappa_inv_sq {r : ℂ} (hr : r ≠ 0) : ((bjmKappa r) ^ 2)⁻¹ = r / (‖r‖ : ℂ) := by
  rw [bjmKappa_sq, inv_div]
  have h1 : conj r ≠ 0 := by simpa using hr
  have h2 : (‖r‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hr)
  have h3 : r * conj r = (‖r‖ : ℂ) ^ 2 := by
    rw [mul_conj, normSq_eq_norm_sq]; push_cast; ring
  field_simp [h1, h2]
  linear_combination -h3

theorem bjmCoeff (r : ℂ) :
    MillerCoeff (pcNu r : ℂ) (‖r‖ : ℂ) (‖r‖ : ℂ)
      (millerR (pcNu r) (‖r‖ : ℂ)) (millerS (pcNu r) (‖r‖ : ℂ)) := by
  refine millerCoeff_canonical ?_
  rw [exp_pcNu]
  ring

/-- Left constant diagonal factor `(2^(-i p / 2) κ)^{σ₃}` of `bjmM`. -/
noncomputable def bjmLeft (r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c := (2 : ℂ) ^ (-(I * (pcNu r : ℂ) / 2)) * bjmKappa r
  !![c, 0; 0, c⁻¹]

/-- Inverse of `bjmLeft r`. -/
noncomputable def bjmLeftInv (r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c := (2 : ℂ) ^ (-(I * (pcNu r : ℂ) / 2)) * bjmKappa r
  !![c⁻¹, 0; 0, c]

/-- Right constant diagonal factor `κ^{-σ₃}` of `bjmM`. -/
noncomputable def bjmRight (r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(bjmKappa r)⁻¹, 0; 0, bjmKappa r]

theorem bjmLeft_mul_inv {r : ℂ} (hr : r ≠ 0) : bjmLeft r * bjmLeftInv r = 1 := by
  have hT : (2 : ℂ) ^ (-(I * (pcNu r : ℂ) / 2)) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hκ := bjmKappa_ne_zero hr
  ext i j; fin_cases i <;> fin_cases j <;> simp [bjmLeft, bjmLeftInv] <;> field_simp [hT, hκ]

theorem bjmLeftInv_mul {r : ℂ} (hr : r ≠ 0) : bjmLeftInv r * bjmLeft r = 1 := by
  have hT : (2 : ℂ) ^ (-(I * (pcNu r : ℂ) / 2)) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hκ := bjmKappa_ne_zero hr
  ext i j; fin_cases i <;> fin_cases j <;> simp [bjmLeft, bjmLeftInv] <;> field_simp [hT, hκ]

/-- The 4-ray focusing parabolic cylinder parametrix
`M^{(PC)}(ζ; r) = (2^{-i p / 2} κ)^{σ₃} Q(ζ/√2; p, |r|) κ^{-σ₃} e^{i ζ² σ₃ / 4} ζ^{i p σ₃}`
of `[BorgheseJenkinsMcLaughlin2018, App. A, RHP A.1]`. -/
noncomputable def bjmM (r ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  bjmLeft r *
    millerQSol (pcNu r) (millerR (pcNu r) (‖r‖ : ℂ)) (millerS (pcNu r) (‖r‖ : ℂ)) (ζ / √2) *
    bjmRight r *
    !![exp (I * ζ ^ 2 / 4), 0; 0, exp (-(I * ζ ^ 2 / 4))] *
    !![ζ ^ (I * (pcNu r : ℂ)), 0; 0, ζ ^ (-(I * (pcNu r : ℂ)))]

/-- Exact identity linking `bjmM` to the 4-ray collapsed Miller matrix `millerZ` at `ζ / √2`. -/
theorem bjmM_eq_conj_millerZ {r ζ : ℂ} (hr : r ≠ 0) (hζ : ζ ≠ 0) :
    bjmM r ζ = bjmLeft r *
      millerZ (pcNu r)
        (millerP (pcNu r) (millerR (pcNu r) (‖r‖ : ℂ)) (millerS (pcNu r) (‖r‖ : ℂ)))
        (ζ / √2) *
      bjmLeftInv r := by
  have h2 := sqrt_two_ne_zero'
  have hζ2 : ζ / √2 ≠ 0 := div_ne_zero hζ h2
  have hκ := bjmKappa_ne_zero hr
  have hT : (2 : ℂ) ^ (I * (pcNu r : ℂ) / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hTn : (2 : ℂ) ^ (-(I * (pcNu r : ℂ) / 2)) = ((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2))⁻¹ :=
    cpow_neg _ _
  have hp1 : ζ ^ (I * (pcNu r : ℂ)) = 2 ^ (I * (pcNu r : ℂ) / 2) * (ζ / √2) ^ (I * (pcNu r : ℂ)) :=
    cpow_div_sqrt_two ζ _
  have hp2 : ζ ^ (-(I * (pcNu r : ℂ))) =
      2 ^ (-(I * (pcNu r : ℂ) / 2)) * (ζ / √2) ^ (-(I * (pcNu r : ℂ))) := by
    rw [cpow_div_sqrt_two ζ (-(I * (pcNu r : ℂ))), neg_div]
  rw [bjmM, millerZ, millerP_eq_millerQ_mul_exp, millerRight_inv hζ2, div_sqrt_two_sq_half]
  simp only [Matrix.mul_assoc]
  congr 2
  have hcomm :
      bjmRight r * !![exp (I * ζ ^ 2 / 4), 0; 0, exp (-(I * ζ ^ 2 / 4))] *
        !![ζ ^ (I * (pcNu r : ℂ)), 0; 0, ζ ^ (-(I * (pcNu r : ℂ)))] =
      !![exp (I * ζ ^ 2 / 4), 0; 0, exp (-(I * ζ ^ 2 / 4))] *
        !![(ζ / √2) ^ (I * (pcNu r : ℂ)), 0; 0, (ζ / √2) ^ (-(I * (pcNu r : ℂ)))] *
        bjmLeftInv r := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bjmRight, bjmLeftInv, hp1, hp2, hTn]
    · field_simp [hκ, hT]
    · field_simp [hκ, hT]
  rw [← Matrix.mul_assoc (bjmRight r), hcomm, Matrix.mul_assoc]

/-- The 4 left-to-right jump matrices of `[BorgheseJenkinsMcLaughlin2018, (A.3)]` in the
`millerAngle` ordering `Σ₄, Σ₅, Σ₁, Σ₂` (`p = -κ_BJM = pcNu r`). -/
noncomputable def bjmJump (r : ℂ) : Fin 4 → ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  ![fun ζ ↦ !![1, 0; r / (1 + (‖r‖ : ℂ) ^ 2) * ζ ^ (2 * (I * (pcNu r : ℂ))) *
        exp (I * ζ ^ 2 / 2), 1],
    fun ζ ↦ !![1, conj r * ζ ^ (-(2 * (I * (pcNu r : ℂ)))) * exp (-(I * ζ ^ 2 / 2)); 0, 1],
    fun ζ ↦ !![1, 0; r * ζ ^ (2 * (I * (pcNu r : ℂ))) * exp (I * ζ ^ 2 / 2), 1],
    fun ζ ↦ !![1, conj r / (1 + (‖r‖ : ℂ) ^ 2) * ζ ^ (-(2 * (I * (pcNu r : ℂ)))) *
        exp (-(I * ζ ^ 2 / 2)); 0, 1]]

private theorem tendsto_div_sqrt_two_ray_side (k : Fin 5) {z : ℂ} :
    Tendsto (fun w : ℂ ↦ w / √2)
      (𝓝[(Ray.ofAngle (millerAngle k)).right] z)
      (𝓝[(Ray.ofAngle (millerAngle k)).right] (z / √2)) ∧
    Tendsto (fun w : ℂ ↦ w / √2)
      (𝓝[(Ray.ofAngle (millerAngle k)).left] z)
      (𝓝[(Ray.ofAngle (millerAngle k)).left] (z / √2)) := by
  have hs : (0 : ℝ) < √2 := by positivity
  have hcont : Continuous fun w : ℂ ↦ w / √2 := continuous_id.div_const _
  have hsub : ∀ w : ℂ,
      (w / √2 - (Ray.ofAngle (millerAngle k)).base) * conj (Ray.ofAngle (millerAngle k)).dir =
      ((√2)⁻¹ : ℝ) * ((w - (Ray.ofAngle (millerAngle k)).base) *
        conj (Ray.ofAngle (millerAngle k)).dir) := fun w ↦ by
    simp [Ray.ofAngle, div_eq_mul_inv, ← ofReal_inv]; ring
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩,
    tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with w hw
    change ((w / √2 - _) * _).im < 0
    rw [hsub, im_ofReal_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hs) hw
  · filter_upwards [self_mem_nhdsWithin] with w hw
    change 0 < ((w / √2 - _) * _).im
    rw [hsub, im_ofReal_mul]
    exact mul_pos (inv_pos.2 hs) hw

/-- **No jump across `Σ₃ = (-∞, 0)`** for `bjmM` (`[BorgheseJenkinsMcLaughlin2018, App. A]`). -/
theorem bjmM_noJump_sigma3 {r : ℂ} (hr : r ≠ 0) {z : ℂ}
    (hz : z ∈ (Ray.ofAngle π).carrier) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      HasBoundaryValue (bjmM r) (Ray.ofAngle π).right z A ∧
      HasBoundaryValue (bjmM r) (Ray.ofAngle π).left z A := by
  have h2 := sqrt_two_ne_zero'
  have hs : (0 : ℝ) < √2 := by positivity
  obtain ⟨hre, him⟩ := Ray.re_neg_of_mem_pi hz
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hre
  have hz2 : z / √2 ∈ (Ray.ofAngle π).carrier := by
    rw [Ray.mem_carrier_ofAngle ⟨by linarith [Real.pi_pos], le_rfl⟩]
    exact ⟨div_ne_zero hz0 h2, by rw [arg_div_sqrt_two, arg_eq_pi_iff.2 ⟨hre, him⟩]⟩
  obtain ⟨A, hR, hL⟩ := millerZ_noJump_sigma3 (millerP_hasJump (bjmCoeff r)) hz2
  obtain ⟨tr, tl⟩ := tendsto_div_sqrt_two_ray_side 4 (z := z)
  have hcongr : ∀ S : Set ℂ, (bjmM r) =ᶠ[𝓝[S] z]
      (fun w ↦ bjmLeft r *
        millerZ (pcNu r)
          (millerP (pcNu r) (millerR (pcNu r) (‖r‖ : ℂ)) (millerS (pcNu r) (‖r‖ : ℂ)))
          (w / √2) *
        bjmLeftInv r) := fun S ↦ by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)] with w hw
    exact bjmM_eq_conj_millerZ hr hw
  refine ⟨bjmLeft r * A * bjmLeftInv r, ?_, ?_⟩
  · exact (((hR.comp tr).const_mul _).mul_const _).congr' (hcongr _).symm
  · exact (((hL.comp tl).const_mul _).mul_const _).congr' (hcongr _).symm

/-- **All 4 left-to-right jumps of `bjmM`** matching `[BorgheseJenkinsMcLaughlin2018, (A.3)]`:
outward on `Σ₅, Σ₁` (`k = 1, 2`) and inward on `Σ₄, Σ₂` (`k = 0, 3`). -/
theorem bjmM_hasJump {r : ℂ} (hr : r ≠ 0) :
    (∀ k : Fin 4, (k = 1 ∨ k = 2) → ∀ z ∈ (Ray.ofAngle (millerAngle k.castSucc)).carrier,
      ∃ A, HasBoundaryValue (bjmM r) (Ray.ofAngle (millerAngle k.castSucc)).right z A ∧
        HasBoundaryValue (bjmM r) (Ray.ofAngle (millerAngle k.castSucc)).left z
          (A * bjmJump r k z)) ∧
    (∀ k : Fin 4, (k = 0 ∨ k = 3) → ∀ z ∈ (Ray.ofAngle (millerAngle k.castSucc)).carrier,
      HasInwardJumpAt (Ray.ofAngle (millerAngle k.castSucc)) (bjmM r) z (bjmJump r k z)) := by
  have h2 := sqrt_two_ne_zero'
  have hκ := bjmKappa_ne_zero hr
  have hκsq := bjmKappa_sq r
  have hκinv := bjmKappa_inv_sq hr
  have hnr : (‖r‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hr)
  have hT : (2 : ℂ) ^ (I * (pcNu r : ℂ) / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hTn : (2 : ℂ) ^ (-(I * (pcNu r : ℂ) / 2)) = ((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2))⁻¹ :=
    cpow_neg _ _
  have hTsq : (2 : ℂ) ^ (I * (pcNu r : ℂ)) = ((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2)) ^ 2 :=
    (two_cpow_facts (pcNu r)).1
  have hTnsq : (2 : ℂ) ^ (-(I * (pcNu r : ℂ))) = (((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2)) ^ 2)⁻¹ :=
    (two_cpow_facts (pcNu r)).2.2
  have hexp_neg : exp (-(2 * π * (pcNu r : ℂ))) = (1 + (‖r‖ : ℂ) ^ 2)⁻¹ := by
    rw [exp_neg, exp_pcNu]
  have hZ := millerZ_hasJump_fourRay (millerP_hasJump (bjmCoeff r))
  have hout : ∀ (k : Fin 4) (z : ℂ), z ∈ (Ray.ofAngle (millerAngle k.castSucc)).carrier →
      ∃ A, HasBoundaryValue (bjmM r) (Ray.ofAngle (millerAngle k.castSucc)).right z A ∧
        HasBoundaryValue (bjmM r) (Ray.ofAngle (millerAngle k.castSucc)).left z
          (A * (bjmLeft r * (millerFourRayJumpData (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ)).jump k (z / √2) *
            bjmLeftInv r)) := by
    intro k z hz
    have hz0 : z ≠ 0 := ((Ray.mem_carrier_ofAngle (millerAngle_isSectorAngles.mem k.castSucc)).1 hz).1
    have hz2 : z / √2 ∈ ((millerFourRayJumpData (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ)).ray k).carrier := by
      change z / √2 ∈ (Ray.ofAngle (millerAngle k.castSucc)).carrier
      rw [Ray.mem_carrier_ofAngle (millerAngle_isSectorAngles.mem k.castSucc)]
      exact ⟨div_ne_zero hz0 h2, by
        rw [arg_div_sqrt_two]
        exact ((Ray.mem_carrier_ofAngle (millerAngle_isSectorAngles.mem k.castSucc)).1 hz).2⟩
    have hz2b := (millerFourRayJumpData (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ)).notMem_basePoints
      (fun _ ↦ rfl) hz2
    obtain ⟨A, hR, hL⟩ := hZ k (z / √2) hz2 hz2b
    obtain ⟨tr, tl⟩ := tendsto_div_sqrt_two_ray_side k.castSucc (z := z)
    have hcongr : ∀ S : Set ℂ, (bjmM r) =ᶠ[𝓝[S] z]
        (fun w ↦ bjmLeft r *
          millerZ (pcNu r)
            (millerP (pcNu r) (millerR (pcNu r) (‖r‖ : ℂ)) (millerS (pcNu r) (‖r‖ : ℂ)))
            (w / √2) *
          bjmLeftInv r) := fun S ↦ by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)] with w hw
      exact bjmM_eq_conj_millerZ hr hw
    refine ⟨bjmLeft r * A * bjmLeftInv r,
      (((hR.comp tr).const_mul _).mul_const _).congr' (hcongr _).symm, ?_⟩
    have heq : bjmLeft r * A * bjmLeftInv r *
        (bjmLeft r * (millerFourRayJumpData (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ)).jump k (z / √2) *
          bjmLeftInv r) =
        bjmLeft r * (A * (millerFourRayJumpData (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ)).jump k (z / √2)) *
          bjmLeftInv r := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (bjmLeftInv r) (bjmLeft r), bjmLeftInv_mul hr, Matrix.one_mul]
    rw [heq]
    exact (((hL.comp tl).const_mul _).mul_const _).congr' (hcongr _).symm
  have hJcalc : ∀ (k : Fin 4) (z : ℂ), z ≠ 0 →
      (k = 1 ∨ k = 2 →
        bjmLeft r * (millerFourRayJumpData (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ)).jump k (z / √2) *
          bjmLeftInv r = bjmJump r k z) ∧
      (k = 0 ∨ k = 3 →
        (bjmLeft r * (millerFourRayJumpData (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ)).jump k (z / √2) *
          bjmLeftInv r) * bjmJump r k z = 1) := by
    intro k z hz0
    have hz2 : z / √2 ≠ 0 := div_ne_zero hz0 h2
    have hj := congrFun (millerFourRayJumpData_jump (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ) hz2) k
    have hc : (2 : ℂ) ^ (-(I * (pcNu r : ℂ) / 2)) * bjmKappa r ≠ 0 :=
      mul_ne_zero (by simp [cpow_eq_zero_iff]) hκ
    have hp1 : z ^ (2 * (I * (pcNu r : ℂ))) =
        2 ^ (I * (pcNu r : ℂ)) * (z / √2) ^ (2 * (I * (pcNu r : ℂ))) := by
      have := cpow_div_sqrt_two z (2 * (I * (pcNu r : ℂ)))
      rwa [show 2 * (I * (pcNu r : ℂ)) / 2 = I * (pcNu r : ℂ) by ring] at this
    have hp2 : z ^ (-(2 * (I * (pcNu r : ℂ)))) =
        2 ^ (-(I * (pcNu r : ℂ))) * (z / √2) ^ (-(2 * (I * (pcNu r : ℂ)))) := by
      have := cpow_div_sqrt_two z (-(2 * (I * (pcNu r : ℂ))))
      rwa [show -(2 * (I * (pcNu r : ℂ))) / 2 = -(I * (pcNu r : ℂ)) by ring] at this
    have he1 := div_sqrt_two_sq z
    have he2 : -(I * (z / √2) ^ 2) = -(I * z ^ 2 / 2) := by rw [he1]
    constructor
    · intro hk
      rcases hk with rfl | rfl
      · rw [hj]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [bjmLeft, bjmLeftInv, bjmJump, Matrix.mul_apply, Fin.sum_univ_two,
            he2, hp2, hTn, hTnsq]
        · field_simp [hT, hκ]
        · calc ((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2))⁻¹ * bjmKappa r *
                ((‖r‖ : ℂ) * (z / √2) ^ (-(2 * (I * (pcNu r : ℂ)))) * exp (-(I * z ^ 2 / 2))) *
                (((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2))⁻¹ * bjmKappa r)
              = (bjmKappa r) ^ 2 * (‖r‖ : ℂ) *
                  ((((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2)) ^ 2)⁻¹ *
                    (z / √2) ^ (-(2 * (I * (pcNu r : ℂ)))) * exp (-(I * z ^ 2 / 2))) := by
                  field_simp [hT]
            _ = conj r * ((((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2)) ^ 2)⁻¹ *
                  (z / √2) ^ (-(2 * (I * (pcNu r : ℂ))))) * exp (-(I * z ^ 2 / 2)) := by
                  rw [hκsq, div_mul_cancel₀ _ hnr]; ring
        · field_simp [hT, hκ]
      · rw [hj]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [bjmLeft, bjmLeftInv, bjmJump, Matrix.mul_apply, Fin.sum_univ_two,
            he1, hp1, hTn, hTsq]
        · field_simp [hT, hκ]
        · calc (bjmKappa r)⁻¹ * (2 : ℂ) ^ (I * (pcNu r : ℂ) / 2) *
                ((‖r‖ : ℂ) * (z / √2) ^ (2 * (I * (pcNu r : ℂ))) * exp (I * z ^ 2 / 2)) *
                ((bjmKappa r)⁻¹ * (2 : ℂ) ^ (I * (pcNu r : ℂ) / 2))
              = ((bjmKappa r) ^ 2)⁻¹ * (‖r‖ : ℂ) *
                  (((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2)) ^ 2 *
                    (z / √2) ^ (2 * (I * (pcNu r : ℂ))) * exp (I * z ^ 2 / 2)) := by
                  field_simp [hT, hκ]
            _ = r * (((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2)) ^ 2 *
                  (z / √2) ^ (2 * (I * (pcNu r : ℂ)))) * exp (I * z ^ 2 / 2) := by
                  rw [hκinv, div_mul_cancel₀ _ hnr]; ring
        · field_simp [hT, hκ]
    · intro hk
      rcases hk with rfl | rfl
      · rw [hj]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [bjmLeft, bjmLeftInv, bjmJump, Matrix.mul_apply, Fin.sum_univ_two,
            he1, hp1, hTn, hTsq, hexp_neg]
        · field_simp [hT, hκ]
        · have hmul : (bjmKappa r)⁻¹ * (2 : ℂ) ^ (I * (pcNu r : ℂ) / 2) *
              ((‖r‖ : ℂ) * (1 + (‖r‖ : ℂ) ^ 2)⁻¹ * (z / √2) ^ (2 * (I * (pcNu r : ℂ))) *
                exp (I * z ^ 2 / 2)) *
              ((bjmKappa r)⁻¹ * (2 : ℂ) ^ (I * (pcNu r : ℂ) / 2)) =
              ((bjmKappa r) ^ 2)⁻¹ * (‖r‖ : ℂ) * (1 + (‖r‖ : ℂ) ^ 2)⁻¹ *
                (((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2)) ^ 2 * (z / √2) ^ (2 * (I * (pcNu r : ℂ)))) *
                exp (I * z ^ 2 / 2) := by field_simp [hT, hκ]
          have h1 : (bjmKappa r)⁻¹ * (2 : ℂ) ^ (I * (pcNu r : ℂ) / 2) *
              (((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2))⁻¹ * bjmKappa r) = 1 := by field_simp [hT, hκ]
          rw [h1, one_mul, hmul, hκinv, div_mul_cancel₀ _ hnr, div_eq_mul_inv]; ring
        · field_simp [hT, hκ]
      · rw [hj]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [bjmLeft, bjmLeftInv, bjmJump, Matrix.mul_apply, Fin.sum_univ_two,
            he2, hp2, hTn, hTnsq, hexp_neg]
        · field_simp [hT, hκ]
        · have hmul : ((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2))⁻¹ * bjmKappa r *
              ((‖r‖ : ℂ) * (1 + (‖r‖ : ℂ) ^ 2)⁻¹ * (z / √2) ^ (-(2 * (I * (pcNu r : ℂ)))) *
                exp (-(I * z ^ 2 / 2))) *
              (((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2))⁻¹ * bjmKappa r) =
              (bjmKappa r) ^ 2 * (‖r‖ : ℂ) * (1 + (‖r‖ : ℂ) ^ 2)⁻¹ *
                ((((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2)) ^ 2)⁻¹ *
                  (z / √2) ^ (-(2 * (I * (pcNu r : ℂ))))) *
                exp (-(I * z ^ 2 / 2)) := by field_simp [hT]
          have h1 : ((2 : ℂ) ^ (I * (pcNu r : ℂ) / 2))⁻¹ * bjmKappa r *
              ((bjmKappa r)⁻¹ * (2 : ℂ) ^ (I * (pcNu r : ℂ) / 2)) = 1 := by field_simp [hT, hκ]
          rw [h1, one_mul, hmul, hκsq, div_mul_cancel₀ _ hnr, div_eq_mul_inv]; ring
        · field_simp [hT, hκ]
  refine ⟨fun k hk z hz ↦ ?_, fun k hk z hz ↦ ?_⟩
  · have hz0 : z ≠ 0 := ((Ray.mem_carrier_ofAngle (millerAngle_isSectorAngles.mem k.castSucc)).1 hz).1
    obtain ⟨A, hR, hL⟩ := hout k z hz
    rw [(hJcalc k z hz0).1 hk] at hL
    exact ⟨A, hR, hL⟩
  · have hz0 : z ≠ 0 := ((Ray.mem_carrier_ofAngle (millerAngle_isSectorAngles.mem k.castSucc)).1 hz).1
    exact hasInwardJumpAt_of_outward ((hJcalc k z hz0).2 hk) (hout k z hz)

/-- Unit determinant of `bjmM` off the contour. -/
theorem bjmM_det {r ζ : ℂ} (hr : r ≠ 0)
    (hζ : ζ ∈ (millerJumpData (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ)).contourᶜ) :
    (bjmM r ζ).det = 1 := by
  have h2 := sqrt_two_ne_zero'
  obtain ⟨h0, h1⟩ := (millerAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).1 hζ
  have hζ2 : ζ / √2 ∈ (millerJumpData (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ)).contourᶜ :=
    (millerAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).2
      ⟨div_ne_zero h0 h2, by simpa only [arg_div_sqrt_two] using h1⟩
  have hdetL : (bjmLeft r).det * (bjmLeftInv r).det = 1 := by
    rw [← Matrix.det_mul, bjmLeft_mul_inv hr, Matrix.det_one]
  rw [bjmM_eq_conj_millerZ hr h0, Matrix.det_mul, Matrix.det_mul, millerZ, Matrix.det_mul,
    miller_det_eq_one (miller_existsUnique (bjmCoeff r)).1 (ζ / √2) hζ2, one_mul,
    Matrix.det_nonsing_inv, det_millerRight (div_ne_zero h0 h2), Ring.inverse_one, mul_one, hdetL]

/-- **Normalization at infinity for `[BorgheseJenkinsMcLaughlin2018, App. A, RHP A.1]`:**
`M^{(PC)}(ζ; r) → I` as `ζ → ∞` off the contour. -/
theorem bjmM_asymptotics {r : ℂ} (hr : r ≠ 0) :
    Tendsto (bjmM r) (millerRHP (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ)).atInfinity (𝓝 1) := by
  have ht := (millerZ_tendsto_one (miller_existsUnique (bjmCoeff r)).1).comp
    (tendsto_div_sqrt_two (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ))
  have h1 : Tendsto (fun ζ ↦ bjmLeft r *
      millerZ (pcNu r)
        (millerP (pcNu r) (millerR (pcNu r) (‖r‖ : ℂ)) (millerS (pcNu r) (‖r‖ : ℂ)))
        (ζ / √2) *
      bjmLeftInv r)
      (millerRHP (pcNu r) (‖r‖ : ℂ) (‖r‖ : ℂ)).atInfinity
      (𝓝 (bjmLeft r * 1 * bjmLeftInv r)) :=
    (ht.const_mul (bjmLeft r)).mul_const (bjmLeftInv r)
  rw [Matrix.mul_one, bjmLeft_mul_inv hr] at h1
  refine h1.congr' ?_
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with ζ hζ
  exact (bjmM_eq_conj_millerZ hr hζ).symm

end BJM2018

/-! ### 4. Chapter 16: `[DeiftZhou1993, §4, (4.18)–(4.21)]` -/

section DeiftZhou1993

/-- Positive Deift–Zhou defocusing exponent `ν = -(2π)⁻¹ ln(1 - |r₀|²) > 0` for `0 < |r₀| < 1`. -/
noncomputable def dzNu (r₀ : ℂ) : ℝ := -pcNuDefocusing r₀

/-- Canonical `κ` with `κ² = i conj r₀ / |r₀|` for `[DeiftZhou1993, §4]`. -/
noncomputable def dzKappa (r₀ : ℂ) : ℂ := (I * conj r₀ / (‖r₀‖ : ℂ)) ^ (1 / 2 : ℂ)

theorem dzKappa_sq (r₀ : ℂ) : (dzKappa r₀) ^ 2 = I * conj r₀ / (‖r₀‖ : ℂ) :=
  cpow_one_div_two_sq _

theorem dzKappa_ne_zero {r₀ : ℂ} (hr0 : r₀ ≠ 0) : dzKappa r₀ ≠ 0 := by
  have h1 : I * conj r₀ ≠ 0 := mul_ne_zero I_ne_zero (by simpa using hr0)
  have h2 : (‖r₀‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hr0)
  simp [dzKappa, cpow_eq_zero_iff, div_ne_zero h1 h2]

theorem dzKappa_inv_sq {r₀ : ℂ} (hr0 : r₀ ≠ 0) :
    ((dzKappa r₀) ^ 2)⁻¹ = -(I * r₀) / (‖r₀‖ : ℂ) := by
  rw [dzKappa_sq, inv_div]
  have h1 : conj r₀ ≠ 0 := by simpa using hr0
  have h2 : (‖r₀‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hr0)
  have h3 : r₀ * conj r₀ = (‖r₀‖ : ℂ) ^ 2 := by
    rw [mul_conj, normSq_eq_norm_sq]; push_cast; ring
  field_simp [h1, h2, I_ne_zero]
  rw [← h3]; ring_nf; simp [I_sq]

theorem dzCoeff {r₀ : ℂ} (hr1 : ‖r₀‖ < 1) :
    MillerCoeff (pcNuDefocusing r₀ : ℂ) (I * (‖r₀‖ : ℂ)) (I * (‖r₀‖ : ℂ))
      (millerR (pcNuDefocusing r₀) (I * (‖r₀‖ : ℂ)))
      (millerS (pcNuDefocusing r₀) (I * (‖r₀‖ : ℂ))) := by
  refine millerCoeff_canonical ?_
  rw [exp_pcNuDefocusing hr1]
  linear_combination (‖r₀‖ : ℂ) ^ 2 * I_sq

/-- Left constant diagonal factor `(2^(i ν / 2) κ)^{σ₃}` for `[DeiftZhou1993, §4]`. -/
noncomputable def dzLeft (r₀ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c := (2 : ℂ) ^ (I * (dzNu r₀ : ℂ) / 2) * dzKappa r₀
  !![c, 0; 0, c⁻¹]

/-- Inverse of `dzLeft r₀`. -/
noncomputable def dzLeftInv (r₀ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c := (2 : ℂ) ^ (I * (dzNu r₀ : ℂ) / 2) * dzKappa r₀
  !![c⁻¹, 0; 0, c]

/-- Right constant diagonal factor `κ^{-σ₃}` for `[DeiftZhou1993, §4]`. -/
noncomputable def dzRight (r₀ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(dzKappa r₀)⁻¹, 0; 0, dzKappa r₀]

theorem dzLeft_mul_inv {r₀ : ℂ} (hr0 : r₀ ≠ 0) : dzLeft r₀ * dzLeftInv r₀ = 1 := by
  have hT : (2 : ℂ) ^ (I * (dzNu r₀ : ℂ) / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hκ := dzKappa_ne_zero hr0
  ext i j; fin_cases i <;> fin_cases j <;> simp [dzLeft, dzLeftInv] <;> field_simp [hT, hκ]

theorem dzLeftInv_mul {r₀ : ℂ} (hr0 : r₀ ≠ 0) : dzLeftInv r₀ * dzLeft r₀ = 1 := by
  have hT : (2 : ℂ) ^ (I * (dzNu r₀ : ℂ) / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hκ := dzKappa_ne_zero hr0
  ext i j; fin_cases i <;> fin_cases j <;> simp [dzLeft, dzLeftInv] <;> field_simp [hT, hκ]

/-- Deift–Zhou constant-jump matrix `Ψ_DZ(z)` folded onto `ℂ⁺` (analytic continuation of sector
`S₁`) and `ℂ⁻` (analytic continuation of sector `S₋₁`). -/
noncomputable def dzPsi (r₀ z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let p : ℂ := (pcNuDefocusing r₀ : ℂ)
  let rm := millerR p (I * (‖r₀‖ : ℂ))
  let sm := millerS p (I * (‖r₀‖ : ℂ))
  dzLeft r₀ *
    (if 0 < z.im then millerQ p rm sm (-(3 * π / 4)) (-(π / 4)) (z / √2)
     else millerQ p rm sm (π / 4) (3 * π / 4) (z / √2)) *
    dzRight r₀

/-- Deift–Zhou matrix `H(z) = Ψ_DZ(z) exp(i z² σ₃ / 4)` of `[DeiftZhou1993, §4, (4.18)–(4.21)]`. -/
noncomputable def dzH (r₀ z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dzPsi r₀ z * !![exp (I * z ^ 2 / 4), 0; 0, exp (-(I * z ^ 2 / 4))]

theorem dzH_eq_millerMat (r₀ z : ℂ) :
    dzH r₀ z =
      let p : ℂ := (pcNuDefocusing r₀ : ℂ)
      let rm := millerR p (I * (‖r₀‖ : ℂ))
      let sm := millerS p (I * (‖r₀‖ : ℂ))
      dzLeft r₀ *
        (if 0 < z.im then millerMat p rm sm (-(3 * π / 4)) (-(π / 4)) (z / √2)
         else millerMat p rm sm (π / 4) (3 * π / 4) (z / √2)) *
        dzRight r₀ := by
  have he : ∀ w : ℂ,
      (!![exp (-(I * w ^ 2 / 4)), 0; 0, exp (I * w ^ 2 / 4)] : Matrix (Fin 2) (Fin 2) ℂ) *
        dzRight r₀ * !![exp (I * w ^ 2 / 4), 0; 0, exp (-(I * w ^ 2 / 4))] = dzRight r₀ := fun w ↦ by
    have e1 : exp (-(I * w ^ 2 / 4)) * exp (I * w ^ 2 / 4) = 1 := by rw [← exp_add]; simp
    have e2 : exp (I * w ^ 2 / 4) * exp (-(I * w ^ 2 / 4)) = 1 := by rw [← exp_add]; simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [dzRight]
    · rw [mul_right_comm, e1, one_mul]
    · rw [mul_right_comm, e2, one_mul]
  simp only [dzH, dzPsi]
  split_ifs <;>
    (rw [millerQ, div_sqrt_two_sq_half]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc _ (dzRight r₀), he z])

private theorem millerQ_S1_eq_Sneg1 {p τp τm r s : ℂ} (h : MillerCoeff p τp τm r s) (ξ : ℂ) :
    millerQ p r s (-(3 * π / 4)) (-(π / 4)) ξ =
      millerQ p r s (π / 4) (3 * π / 4) ξ * !![1, τm; 0, 1] * !![1, 0; τp, 1] := by
  have h1 := (millerMat_jump h ξ).1 1
  have h2 := (millerMat_jump h ξ).1 2
  change millerMat p r s (π / 4) (-(π / 4)) ξ =
    millerMat p r s (π / 4) (3 * π / 4) ξ * !![1, τm * exp (-(I * ξ ^ 2)); 0, 1] at h1
  change millerMat p r s (-(3 * π / 4)) (-(π / 4)) ξ =
    millerMat p r s (π / 4) (-(π / 4)) ξ * !![1, 0; τp * exp (I * ξ ^ 2), 1] at h2
  have e1 : exp (-(I * ξ ^ 2)) * exp (I * ξ ^ 2 / 2) = exp (-(I * ξ ^ 2 / 2)) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (I * ξ ^ 2) * exp (-(I * ξ ^ 2 / 2)) = exp (I * ξ ^ 2 / 2) := by
    rw [← exp_add]; congr 1; ring
  have hcomm1 : (!![1, τm * exp (-(I * ξ ^ 2)); 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![exp (-(I * ξ ^ 2 / 2)), 0; 0, exp (I * ξ ^ 2 / 2)] =
      !![exp (-(I * ξ ^ 2 / 2)), 0; 0, exp (I * ξ ^ 2 / 2)] * !![1, τm; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [mul_assoc, e1, mul_comm]
  have hcomm2 : (!![1, 0; τp * exp (I * ξ ^ 2), 1] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![exp (-(I * ξ ^ 2 / 2)), 0; 0, exp (I * ξ ^ 2 / 2)] =
      !![exp (-(I * ξ ^ 2 / 2)), 0; 0, exp (I * ξ ^ 2 / 2)] * !![1, 0; τp, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [mul_assoc, e2, mul_comm]
  rw [millerQ, millerQ, h2, h1, Matrix.mul_assoc, Matrix.mul_assoc, hcomm2,
    ← Matrix.mul_assoc _ _ !![1, 0; τp, 1], hcomm1]
  simp only [Matrix.mul_assoc]

/-- **Constant jump across `ℝ` (oriented `-∞ → +∞`) for `dzPsi`:**
`Ψ_{DZ,+}(x) = Ψ_{DZ,-}(x) * [[1, -conj r₀], [0, 1]] * [[1, 0], [r₀, 1]]`
(`[DeiftZhou1993, §4, (4.18)–(4.21)]`). -/
theorem dzPsi_hasJump_real {r₀ : ℂ} (hr0 : r₀ ≠ 0) (hr1 : ‖r₀‖ < 1) (x : ℝ) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
      HasBoundaryValue (dzPsi r₀) {w : ℂ | w.im < 0} (x : ℂ) B ∧
      HasBoundaryValue (dzPsi r₀) {w : ℂ | 0 < w.im} (x : ℂ)
        (B * (!![1, -conj r₀; 0, 1] * !![1, 0; r₀, 1])) := by
  set p : ℂ := (pcNuDefocusing r₀ : ℂ)
  set rm := millerR p (I * (‖r₀‖ : ℂ))
  set sm := millerS p (I * (‖r₀‖ : ℂ))
  have hκ := dzKappa_ne_zero hr0
  have hκsq := dzKappa_sq r₀
  have hκinv := dzKappa_inv_sq hr0
  have hnr : (‖r₀‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hr0)
  have hcontQ : ∀ γ₁ γ₂ : ℝ, Continuous fun w : ℂ ↦
      dzLeft r₀ * millerQ p rm sm γ₁ γ₂ (w / √2) * dzRight r₀ := fun γ₁ γ₂ ↦ by
    have hE : Continuous fun w : ℂ ↦
        (!![exp (-(I * (w / √2) ^ 2 / 2)), 0; 0, exp (I * (w / √2) ^ 2 / 2)] :
          Matrix (Fin 2) (Fin 2) ℂ) :=
      continuous_fin_two (by fun_prop) continuous_const continuous_const (by fun_prop)
    have hM : Continuous fun w : ℂ ↦ millerMat p rm sm γ₁ γ₂ (w / √2) :=
      (differentiable_millerMat p rm sm γ₁ γ₂).continuous.comp (continuous_id.div_const _)
    exact (continuous_const.mul (hM.mul hE)).mul continuous_const
  let U : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦
    dzLeft r₀ * millerQ p rm sm (-(3 * π / 4)) (-(π / 4)) (w / √2) * dzRight r₀
  let L : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦
    dzLeft r₀ * millerQ p rm sm (π / 4) (3 * π / 4) (w / √2) * dzRight r₀
  have hUlim : HasBoundaryValue (dzPsi r₀) {w : ℂ | 0 < w.im} (x : ℂ) (U x) := by
    refine ((hcontQ _ _).tendsto (x : ℂ) |>.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [dzPsi, ite_eq_left hw, p, rm, sm]
  have hLlim : HasBoundaryValue (dzPsi r₀) {w : ℂ | w.im < 0} (x : ℂ) (L x) := by
    refine ((hcontQ _ _).tendsto (x : ℂ) |>.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hn : ¬ (0 < w.im) := not_lt.2 (le_of_lt hw)
    simp only [dzPsi, ite_eq_right hn, p, rm, sm]
  refine ⟨L x, hLlim, ?_⟩
  have hRinv : (!![dzKappa r₀, 0; 0, (dzKappa r₀)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) * dzRight r₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dzRight, mul_inv_cancel₀ hκ, inv_mul_cancel₀ hκ]
  have hRinv' : dzRight r₀ * !![dzKappa r₀, 0; 0, (dzKappa r₀)⁻¹] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dzRight, mul_inv_cancel₀ hκ, inv_mul_cancel₀ hκ]
  have hJ1 : (!![dzKappa r₀, 0; 0, (dzKappa r₀)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![1, I * (‖r₀‖ : ℂ); 0, 1] * dzRight r₀ = !![1, -conj r₀; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dzRight, mul_inv_cancel₀ hκ, inv_mul_cancel₀ hκ]
    calc dzKappa r₀ * (I * (‖r₀‖ : ℂ)) * dzKappa r₀
        = (dzKappa r₀) ^ 2 * (I * (‖r₀‖ : ℂ)) := by ring
      _ = I * I * conj r₀ := by rw [hκsq]; field_simp [hnr]
      _ = -conj r₀ := by linear_combination conj r₀ * I_sq
  have hJ2 : (!![dzKappa r₀, 0; 0, (dzKappa r₀)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![1, 0; I * (‖r₀‖ : ℂ), 1] * dzRight r₀ = !![1, 0; r₀, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dzRight, mul_inv_cancel₀ hκ, inv_mul_cancel₀ hκ]
    calc (dzKappa r₀)⁻¹ * (I * (‖r₀‖ : ℂ)) * (dzKappa r₀)⁻¹
        = ((dzKappa r₀) ^ 2)⁻¹ * (I * (‖r₀‖ : ℂ)) := by field_simp [hκ]
      _ = -(I * I) * r₀ := by rw [hκinv]; field_simp [hnr]
      _ = r₀ := by linear_combination -r₀ * I_sq
  have hjump : U x = L x * (!![1, -conj r₀; 0, 1] * !![1, 0; r₀, 1]) := by
    simp only [U, L]
    rw [millerQ_S1_eq_Sneg1 (dzCoeff hr1), ← hJ1, ← hJ2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (dzRight r₀) !![dzKappa r₀, 0; 0, (dzKappa r₀)⁻¹], hRinv',
      Matrix.one_mul,
      ← Matrix.mul_assoc (dzRight r₀) !![dzKappa r₀, 0; 0, (dzKappa r₀)⁻¹], hRinv',
      Matrix.one_mul]
  rwa [← hjump]

/-- **Oscillatory jump across `ℝ` (oriented `-∞ → +∞`) for `dzH`:**
`H_+(x) = H_-(x) * [[1, -conj r₀ e^{-i x²/2}], [0, 1]] * [[1, 0], [r₀ e^{i x²/2}, 1]]`
(`[DeiftZhou1993, §4, (4.18)–(4.21)]`). -/
theorem dzH_hasJump_real {r₀ : ℂ} (hr0 : r₀ ≠ 0) (hr1 : ‖r₀‖ < 1) (x : ℝ) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
      HasBoundaryValue (dzH r₀) {w : ℂ | w.im < 0} (x : ℂ) B ∧
      HasBoundaryValue (dzH r₀) {w : ℂ | 0 < w.im} (x : ℂ)
        (B * (!![1, -conj r₀ * exp (-(I * (x : ℂ) ^ 2 / 2)); 0, 1] *
          !![1, 0; r₀ * exp (I * (x : ℂ) ^ 2 / 2), 1])) := by
  have hcont : Continuous fun w : ℂ ↦
      (!![exp (I * w ^ 2 / 4), 0; 0, exp (-(I * w ^ 2 / 4))] : Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_fin_two (by fun_prop) continuous_const continuous_const (by fun_prop)
  obtain ⟨B, hL, hU⟩ := dzPsi_hasJump_real hr0 hr1 x
  refine ⟨B * !![exp (I * (x : ℂ) ^ 2 / 4), 0; 0, exp (-(I * (x : ℂ) ^ 2 / 4))],
    hL.mul ((hcont.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds), ?_⟩
  have e1 : exp (-(I * (x : ℂ) ^ 2 / 4)) * exp (I * (x : ℂ) ^ 2 / 4) = 1 := by
    rw [← exp_add]; simp
  have e2 : exp (I * (x : ℂ) ^ 2 / 4) * exp (-(I * (x : ℂ) ^ 2 / 4)) = 1 := by
    rw [← exp_add]; simp
  have e3 : exp (-(I * (x : ℂ) ^ 2 / 4)) * exp (-(I * (x : ℂ) ^ 2 / 4)) =
      exp (-(I * (x : ℂ) ^ 2 / 2)) := by rw [← exp_add]; congr 1; ring
  have e4 : exp (I * (x : ℂ) ^ 2 / 4) * exp (I * (x : ℂ) ^ 2 / 4) =
      exp (I * (x : ℂ) ^ 2 / 2) := by rw [← exp_add]; congr 1; ring
  have hconj :
      !![exp (I * (x : ℂ) ^ 2 / 4), 0; 0, exp (-(I * (x : ℂ) ^ 2 / 4))] *
        (!![1, -conj r₀ * exp (-(I * (x : ℂ) ^ 2 / 2)); 0, 1] *
          !![1, 0; r₀ * exp (I * (x : ℂ) ^ 2 / 2), 1]) =
      (!![1, -conj r₀; 0, 1] * !![1, 0; r₀, 1]) *
        !![exp (I * (x : ℂ) ^ 2 / 4), 0; 0, exp (-(I * (x : ℂ) ^ 2 / 4))] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have h0 : exp (-(I * (x : ℂ) ^ 2 / 2)) * exp (I * (x : ℂ) ^ 2 / 2) = 1 := by
        rw [← exp_add]; simp
      linear_combination -(conj r₀ * r₀ * exp (I * (x : ℂ) ^ 2 / 4)) * h0
    · rw [← e3]; linear_combination (conj r₀ * exp (-(I * (x : ℂ) ^ 2 / 4))) * e2
    · rw [← e4]; linear_combination (r₀ * exp (I * (x : ℂ) ^ 2 / 4)) * e1
  rw [Matrix.mul_assoc, hconj, ← Matrix.mul_assoc]
  exact hU.mul ((hcont.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds)

private noncomputable def singleNormSum : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖Matrix.single i j (1 : ℂ)‖

private theorem singleNormSum_nonneg : 0 ≤ singleNormSum :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private theorem norm_matrix_le_singleNormSum {A : Matrix (Fin 2) (Fin 2) ℂ} {B : ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ B) : ‖A‖ ≤ singleNormSum * B := by
  have e : A = ∑ i : Fin 2, ∑ j : Fin 2, A i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    simp
  rw [e, singleNormSum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)

private theorem millerMat_tendsto_sheet {p r s : ℂ} (k : Fin 5) :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ →
      |(millerSheet k).1 + arg z| ≤ π / 2 → |(millerSheet k).2 + arg z| ≤ π / 2 →
      ‖millerMat p r s (millerSheet k).1 (millerSheet k).2 z * (millerRight p z)⁻¹ - 1‖ ≤
        C / ‖z‖ := by
  obtain ⟨Cu, hCu⟩ := exists_millerU_bound p s (millerSheet_sq k).1
  obtain ⟨Cv, hCv⟩ := exists_millerV_bound p r (millerSheet_sq k).2
  set M := max Cu Cv
  set K := max (max (|M| + ‖p * (1 + I * p) / 4‖)
      (|M| + ‖-(I * r / 2)‖ + ‖r * (1 - I * p) * (2 - I * p) / 8‖))
    (max (|M| + ‖I * s / 2‖ + ‖s * (1 + I * p) * (2 + I * p) / 8‖)
      (|M| + ‖p * (1 - I * p) / 4‖))
  refine ⟨singleNormSum * K, fun z hz ha1 ha2 ↦ ?_⟩
  have hπ := Real.pi_pos
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 h0
  obtain ⟨u0, u1⟩ := hCu z (log z) (exp_log h0) hz (by rw [log_im]; linarith)
  obtain ⟨v0, v1⟩ := hCv z (log z) (exp_log h0) hz (by rw [log_im]; linarith)
  rw [← cpow_def_of_ne_zero h0] at u0 u1 v0 v1
  have hpow4 : ‖‖z‖ ^ (-4 : ℝ)‖ ≤ ‖z‖⁻¹ := by
    rw [Real.rpow_neg hpos.le, Real.rpow_ofNat, Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ hpos (le_self_pow₀ hz (by norm_num))
  have hpow5 : ‖‖z‖ ^ (-5 : ℝ)‖ ≤ ‖z‖⁻¹ := by
    rw [Real.rpow_neg hpos.le, Real.rpow_ofNat, Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ hpos (le_self_pow₀ hz (by norm_num))
  have hpow2 : ‖(z ^ 2)⁻¹‖ ≤ ‖z‖⁻¹ := by
    rw [norm_inv, norm_pow]; exact inv_anti₀ hpos (le_self_pow₀ hz (by norm_num))
  have hpow3 : ‖(z ^ 3)⁻¹‖ ≤ ‖z‖⁻¹ := by
    rw [norm_inv, norm_pow]; exact inv_anti₀ hpos (le_self_pow₀ hz (by norm_num))
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have hCuM : Cu ≤ |M| := (le_max_left Cu Cv).trans (le_abs_self M)
  have hCvM : Cv ≤ |M| := (le_max_right Cu Cv).trans (le_abs_self M)
  have hentry : ∀ i j : Fin 2,
      ‖(millerMat p r s (millerSheet k).1 (millerSheet k).2 z * (millerRight p z)⁻¹ - 1) i j‖ ≤
        K / ‖z‖ := by
    intro i j
    rw [millerRight_inv h0, div_eq_mul_inv]
    match i, j with
    | 0, 0 =>
      have hsub : (millerMat p r s (millerSheet k).1 (millerSheet k).2 z *
          !![z ^ (I * p), 0; 0, z ^ (-(I * p))] - 1) 0 0 =
          (millerU p s (millerSheet k).1 z 0 * z ^ (I * p) -
            (1 - p * (1 + I * p) / 4 * (z ^ 2)⁻¹)) -
          p * (1 + I * p) / 4 * (z ^ 2)⁻¹ := by
        simp [millerMat]; ring
      rw [hsub]
      calc _ ≤ ‖millerU p s (millerSheet k).1 z 0 * z ^ (I * p) -
              (1 - p * (1 + I * p) / 4 * (z ^ 2)⁻¹)‖ +
            ‖p * (1 + I * p) / 4 * (z ^ 2)⁻¹‖ := norm_sub_le _ _
        _ ≤ Cu * ‖‖z‖ ^ (-4 : ℝ)‖ + ‖p * (1 + I * p) / 4‖ * ‖(z ^ 2)⁻¹‖ := by
            rw [norm_mul]; gcongr
        _ ≤ |M| * ‖z‖⁻¹ + ‖p * (1 + I * p) / 4‖ * ‖z‖⁻¹ := by
            have h1 : Cu * ‖‖z‖ ^ (-4 : ℝ)‖ ≤ |M| * ‖z‖⁻¹ := by
              calc Cu * ‖‖z‖ ^ (-4 : ℝ)‖ ≤ |M| * ‖‖z‖ ^ (-4 : ℝ)‖ := by gcongr
                _ ≤ |M| * ‖z‖⁻¹ := by gcongr
            gcongr
        _ = (|M| + ‖p * (1 + I * p) / 4‖) * ‖z‖⁻¹ := by ring
        _ ≤ K * ‖z‖⁻¹ := by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
    | 0, 1 =>
      have hsub : (millerMat p r s (millerSheet k).1 (millerSheet k).2 z *
          !![z ^ (I * p), 0; 0, z ^ (-(I * p))] - 1) 0 1 =
          (millerV p r (millerSheet k).2 z 0 * z ^ (-(I * p)) -
            (-(I * r / 2) * z⁻¹ - r * (1 - I * p) * (2 - I * p) / 8 * (z ^ 3)⁻¹)) +
          (-(I * r / 2) * z⁻¹ - r * (1 - I * p) * (2 - I * p) / 8 * (z ^ 3)⁻¹) := by
        simp [millerMat]
      rw [hsub]
      calc _ ≤ ‖millerV p r (millerSheet k).2 z 0 * z ^ (-(I * p)) -
              (-(I * r / 2) * z⁻¹ - r * (1 - I * p) * (2 - I * p) / 8 * (z ^ 3)⁻¹)‖ +
            (‖-(I * r / 2) * z⁻¹‖ + ‖r * (1 - I * p) * (2 - I * p) / 8 * (z ^ 3)⁻¹‖) :=
            (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        _ ≤ Cv * ‖‖z‖ ^ (-5 : ℝ)‖ +
            (‖-(I * r / 2)‖ * ‖z‖⁻¹ + ‖r * (1 - I * p) * (2 - I * p) / 8‖ * ‖(z ^ 3)⁻¹‖) := by
            rw [norm_mul, norm_inv, norm_mul]; gcongr
        _ ≤ |M| * ‖z‖⁻¹ +
            (‖-(I * r / 2)‖ * ‖z‖⁻¹ + ‖r * (1 - I * p) * (2 - I * p) / 8‖ * ‖z‖⁻¹) := by
            have h1 : Cv * ‖‖z‖ ^ (-5 : ℝ)‖ ≤ |M| * ‖z‖⁻¹ := by
              calc Cv * ‖‖z‖ ^ (-5 : ℝ)‖ ≤ |M| * ‖‖z‖ ^ (-5 : ℝ)‖ := by gcongr
                _ ≤ |M| * ‖z‖⁻¹ := by gcongr
            gcongr
        _ = (|M| + ‖-(I * r / 2)‖ + ‖r * (1 - I * p) * (2 - I * p) / 8‖) * ‖z‖⁻¹ := by ring
        _ ≤ K * ‖z‖⁻¹ := by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
    | 1, 0 =>
      have hsub : (millerMat p r s (millerSheet k).1 (millerSheet k).2 z *
          !![z ^ (I * p), 0; 0, z ^ (-(I * p))] - 1) 1 0 =
          (millerU p s (millerSheet k).1 z 1 * z ^ (I * p) -
            (I * s / 2 * z⁻¹ - s * (1 + I * p) * (2 + I * p) / 8 * (z ^ 3)⁻¹)) +
          (I * s / 2 * z⁻¹ - s * (1 + I * p) * (2 + I * p) / 8 * (z ^ 3)⁻¹) := by
        simp [millerMat]
      rw [hsub]
      calc _ ≤ ‖millerU p s (millerSheet k).1 z 1 * z ^ (I * p) -
              (I * s / 2 * z⁻¹ - s * (1 + I * p) * (2 + I * p) / 8 * (z ^ 3)⁻¹)‖ +
            (‖I * s / 2 * z⁻¹‖ + ‖s * (1 + I * p) * (2 + I * p) / 8 * (z ^ 3)⁻¹‖) :=
            (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        _ ≤ Cu * ‖‖z‖ ^ (-5 : ℝ)‖ +
            (‖I * s / 2‖ * ‖z‖⁻¹ + ‖s * (1 + I * p) * (2 + I * p) / 8‖ * ‖(z ^ 3)⁻¹‖) := by
            rw [norm_mul, norm_inv, norm_mul]; gcongr
        _ ≤ |M| * ‖z‖⁻¹ +
            (‖I * s / 2‖ * ‖z‖⁻¹ + ‖s * (1 + I * p) * (2 + I * p) / 8‖ * ‖z‖⁻¹) := by
            have h1 : Cu * ‖‖z‖ ^ (-5 : ℝ)‖ ≤ |M| * ‖z‖⁻¹ := by
              calc Cu * ‖‖z‖ ^ (-5 : ℝ)‖ ≤ |M| * ‖‖z‖ ^ (-5 : ℝ)‖ := by gcongr
                _ ≤ |M| * ‖z‖⁻¹ := by gcongr
            gcongr
        _ = (|M| + ‖I * s / 2‖ + ‖s * (1 + I * p) * (2 + I * p) / 8‖) * ‖z‖⁻¹ := by ring
        _ ≤ K * ‖z‖⁻¹ := by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
    | 1, 1 =>
      have hsub : (millerMat p r s (millerSheet k).1 (millerSheet k).2 z *
          !![z ^ (I * p), 0; 0, z ^ (-(I * p))] - 1) 1 1 =
          (millerV p r (millerSheet k).2 z 1 * z ^ (-(I * p)) -
            (1 - p * (1 - I * p) / 4 * (z ^ 2)⁻¹)) -
          p * (1 - I * p) / 4 * (z ^ 2)⁻¹ := by
        simp [millerMat]; ring
      rw [hsub]
      calc _ ≤ ‖millerV p r (millerSheet k).2 z 1 * z ^ (-(I * p)) -
              (1 - p * (1 - I * p) / 4 * (z ^ 2)⁻¹)‖ +
            ‖p * (1 - I * p) / 4 * (z ^ 2)⁻¹‖ := norm_sub_le _ _
        _ ≤ Cv * ‖‖z‖ ^ (-4 : ℝ)‖ + ‖p * (1 - I * p) / 4‖ * ‖(z ^ 2)⁻¹‖ := by
            rw [norm_mul]; gcongr
        _ ≤ |M| * ‖z‖⁻¹ + ‖p * (1 - I * p) / 4‖ * ‖z‖⁻¹ := by
            have h1 : Cv * ‖‖z‖ ^ (-4 : ℝ)‖ ≤ |M| * ‖z‖⁻¹ := by
              calc Cv * ‖‖z‖ ^ (-4 : ℝ)‖ ≤ |M| * ‖‖z‖ ^ (-4 : ℝ)‖ := by gcongr
                _ ≤ |M| * ‖z‖⁻¹ := by gcongr
            gcongr
        _ = (|M| + ‖p * (1 - I * p) / 4‖) * ‖z‖⁻¹ := by ring
        _ ≤ K * ‖z‖⁻¹ := by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
  simpa [mul_div_assoc] using norm_matrix_le_singleNormSum hentry

private theorem norm_cpow_two_I_real (p : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖z ^ (2 * (I * (p : ℂ)))‖ ≤ Real.exp (2 * |p| * π) ∧
    ‖z ^ (-(2 * (I * (p : ℂ))))‖ ≤ Real.exp (2 * |p| * π) := by
  have harg : |arg z| ≤ π := abs_le.2 ⟨(neg_pi_lt_arg z).le, arg_le_pi z⟩
  have h1 : (log z * (2 * (I * (p : ℂ)))).re = -(2 * p * arg z) := by
    simp [mul_re, log_im]; ring
  have h2 : (log z * -(2 * (I * (p : ℂ)))).re = 2 * p * arg z := by
    simp [mul_re, log_im]; ring
  constructor
  · rw [cpow_def_of_ne_zero hz, norm_exp, h1]
    exact Real.exp_le_exp.2 (by
      calc -(2 * p * arg z) ≤ |-(2 * p * arg z)| := le_abs_self _
        _ = 2 * |p| * |arg z| := by rw [abs_neg, abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * |p| * π := by gcongr)
  · rw [cpow_def_of_ne_zero hz, norm_exp, h2]
    exact Real.exp_le_exp.2 (by
      calc 2 * p * arg z ≤ |2 * p * arg z| := le_abs_self _
        _ = 2 * |p| * |arg z| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * |p| * π := by gcongr)

private theorem norm_exp_I_sq_decay {w : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    (0 < arg w → arg w < π / 4 → δ ≤ w.im →
      ‖exp (I * w ^ 2)‖ ≤ Real.exp (-(√2 * δ) * ‖w‖)) ∧
    (3 * π / 4 < arg w → arg w < π → δ ≤ w.im →
      ‖exp (-(I * w ^ 2))‖ ≤ Real.exp (-(√2 * δ) * ‖w‖)) ∧
    (-(π / 4) < arg w → arg w < 0 → w.im ≤ -δ →
      ‖exp (-(I * w ^ 2))‖ ≤ Real.exp (-(√2 * δ) * ‖w‖)) ∧
    (-π < arg w → arg w < -(3 * π / 4) → w.im ≤ -δ →
      ‖exp (I * w ^ 2)‖ ≤ Real.exp (-(√2 * δ) * ‖w‖)) := by
  have hre_pos : (I * w ^ 2).re = -(2 * w.re * w.im) := by
    simp [sq, mul_re, mul_im]; ring
  have hre_neg : (-(I * w ^ 2)).re = 2 * w.re * w.im := by
    simp [sq, mul_re, mul_im]; ring
  have hcos_pos : ∀ θ : ℝ, |θ| < π / 4 → 1 / √2 ≤ Real.cos θ := fun θ hθ ↦ by
    have h1 : Real.cos (π / 4) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hθ.le.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.le
    rw [Real.cos_pi_div_four] at h1
    have hsq : √2 / 2 = 1 / √2 := by
      have : (0 : ℝ) < √2 := by positivity
      field_simp; rw [Real.sq_sqrt (by norm_num)]
    rwa [← hsq]
  have hcos_neg : ∀ θ : ℝ, 3 * π / 4 < |θ| → |θ| ≤ π → Real.cos θ ≤ -(1 / √2) := fun θ h1 h2 ↦ by
    have h3 : Real.cos θ ≤ Real.cos (3 * π / 4) := by
      rw [← Real.cos_abs θ]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨abs_nonneg _, h2⟩ h1.le
    have h4 : Real.cos (3 * π / 4) = -(1 / √2) := by
      rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
      have : (0 : ℝ) < √2 := by positivity
      field_simp; rw [Real.sq_sqrt (by norm_num)]
    rwa [← h4]
  have h2sq : 2 * (1 / √2) = √2 := by
    have : (0 : ℝ) < √2 := by positivity
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  have hinv_pos : (0 : ℝ) ≤ 1 / √2 := by positivity
  refine ⟨fun h1 h2 him ↦ ?_, fun h1 h2 him ↦ ?_, fun h1 h2 him ↦ ?_, fun h1 h2 him ↦ ?_⟩
  · rw [norm_exp, hre_pos]
    refine Real.exp_le_exp.2 ?_
    have hc : 1 / √2 ≤ Real.cos (arg w) := hcos_pos _ (abs_lt.2 ⟨by linarith, h2⟩)
    have hre : ‖w‖ * (1 / √2) ≤ w.re := by
      rw [← norm_mul_cos_arg w]; exact mul_le_mul_of_nonneg_left hc (norm_nonneg w)
    have hw0 : 0 ≤ ‖w‖ * (1 / √2) := mul_nonneg (norm_nonneg w) hinv_pos
    have : √2 * δ * ‖w‖ ≤ 2 * w.re * w.im := by
      have : 2 * (‖w‖ * (1 / √2)) * δ ≤ 2 * w.re * w.im := by nlinarith
      calc √2 * δ * ‖w‖ = 2 * (1 / √2) * δ * ‖w‖ := by rw [h2sq]
        _ = 2 * (‖w‖ * (1 / √2)) * δ := by ring
        _ ≤ 2 * w.re * w.im := this
    linarith
  · rw [norm_exp, hre_neg]
    refine Real.exp_le_exp.2 ?_
    have hc : Real.cos (arg w) ≤ -(1 / √2) :=
      hcos_neg _ (by rw [abs_of_pos (by linarith [Real.pi_pos])]; exact h1)
        (by rw [abs_of_pos (by linarith [Real.pi_pos])]; exact h2.le)
    have hre : w.re ≤ -(‖w‖ * (1 / √2)) := by
      rw [← norm_mul_cos_arg w]; nlinarith [norm_nonneg w]
    have hw0 : 0 ≤ ‖w‖ * (1 / √2) := mul_nonneg (norm_nonneg w) hinv_pos
    have : 2 * w.re * w.im ≤ -(√2 * δ * ‖w‖) := by
      have : 2 * w.re * w.im ≤ 2 * (-(‖w‖ * (1 / √2))) * δ := by nlinarith
      calc 2 * w.re * w.im ≤ 2 * (-(‖w‖ * (1 / √2))) * δ := this
        _ = -(2 * (1 / √2) * δ * ‖w‖) := by ring
        _ = -(√2 * δ * ‖w‖) := by rw [h2sq]
    linarith
  · rw [norm_exp, hre_neg]
    refine Real.exp_le_exp.2 ?_
    have hc : 1 / √2 ≤ Real.cos (arg w) := hcos_pos _ (abs_lt.2 ⟨h1, by linarith⟩)
    have hre : ‖w‖ * (1 / √2) ≤ w.re := by
      rw [← norm_mul_cos_arg w]; exact mul_le_mul_of_nonneg_left hc (norm_nonneg w)
    have hw0 : 0 ≤ ‖w‖ * (1 / √2) := mul_nonneg (norm_nonneg w) hinv_pos
    have : 2 * w.re * w.im ≤ -(√2 * δ * ‖w‖) := by
      have : 2 * w.re * w.im ≤ 2 * (‖w‖ * (1 / √2)) * (-δ) := by nlinarith
      calc 2 * w.re * w.im ≤ 2 * (‖w‖ * (1 / √2)) * (-δ) := this
        _ = -(2 * (1 / √2) * δ * ‖w‖) := by ring
        _ = -(√2 * δ * ‖w‖) := by rw [h2sq]
    linarith
  · rw [norm_exp, hre_pos]
    refine Real.exp_le_exp.2 ?_
    have hc : Real.cos (arg w) ≤ -(1 / √2) :=
      hcos_neg _ (by rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith)
        (by rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith)
    have hre : w.re ≤ -(‖w‖ * (1 / √2)) := by
      rw [← norm_mul_cos_arg w]; nlinarith [norm_nonneg w]
    have hw0 : 0 ≤ ‖w‖ * (1 / √2) := mul_nonneg (norm_nonneg w) hinv_pos
    have : √2 * δ * ‖w‖ ≤ 2 * w.re * w.im := by
      have : 2 * (-(‖w‖ * (1 / √2))) * (-δ) ≤ 2 * w.re * w.im := by nlinarith
      calc √2 * δ * ‖w‖ = 2 * (1 / √2) * δ * ‖w‖ := by rw [h2sq]
        _ = 2 * (-(‖w‖ * (1 / √2))) * (-δ) := by ring
        _ ≤ 2 * w.re * w.im := this
    linarith

/-- **Normalization at infinity for `dzH`** (`[DeiftZhou1993, §4, (4.20)]`):
`H(z) z^{-i ν σ₃} → I` as `z → ∞` with `|Im z| ≥ δ > 0`. -/
theorem dzH_asymptotics {r₀ : ℂ} (hr0 : r₀ ≠ 0) (hr1 : ‖r₀‖ < 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun z ↦ dzH r₀ z * !![z ^ (-(I * (dzNu r₀ : ℂ))), 0; 0, z ^ (I * (dzNu r₀ : ℂ))])
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | δ ≤ |z.im|}) (𝓝 1) := by
  set p : ℝ := pcNuDefocusing r₀
  set rm := millerR p (I * (‖r₀‖ : ℂ))
  set sm := millerS p (I * (‖r₀‖ : ℂ))
  have hcoeff := dzCoeff hr1
  have h2 := sqrt_two_ne_zero'
  have hs : (0 : ℝ) < √2 := by positivity
  have hκ := dzKappa_ne_zero hr0
  have hT : (2 : ℂ) ^ (I * (dzNu r₀ : ℂ) / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hpnu : (p : ℂ) = -(dzNu r₀ : ℂ) := by simp [p, dzNu]
  -- Define the un-conjugated matrix `F(w)` on `w = z / √2`
  let F : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦
    (if 0 < w.im then millerMat p rm sm (-(3 * π / 4)) (-(π / 4)) w
     else millerMat p rm sm (π / 4) (3 * π / 4) w) * (millerRight p w)⁻¹
  -- First show `F(w) → 1` as `w → ∞` with `|w.im| ≥ δ / √2`
  have hF : Tendsto F (cobounded ℂ ⊓ 𝓟 {w : ℂ | δ / √2 ≤ |w.im|}) (𝓝 1) := by
    obtain ⟨C0, hC0⟩ := millerMat_tendsto_sheet (p := (p : ℂ)) (r := rm) (s := sm) 0
    obtain ⟨C1, hC1⟩ := millerMat_tendsto_sheet (p := (p : ℂ)) (r := rm) (s := sm) 1
    obtain ⟨C2, hC2⟩ := millerMat_tendsto_sheet (p := (p : ℂ)) (r := rm) (s := sm) 2
    obtain ⟨C3, hC3⟩ := millerMat_tendsto_sheet (p := (p : ℂ)) (r := rm) (s := sm) 3
    obtain ⟨C4, hC4⟩ := millerMat_tendsto_sheet (p := (p : ℂ)) (r := rm) (s := sm) 4
    set C := max (max (max (max C0 C1) C2) C3) C4
    have hC0' : C0 ≤ C := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hC1' : C1 ≤ C := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hC2' : C2 ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hC3' : C3 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hC4' : C4 ≤ C := le_max_right _ _
    set M := max (‖I * (‖r₀‖ : ℂ)‖) (‖-(I * (‖r₀‖ : ℂ)) * exp (-(2 * π * (p : ℂ)))‖) *
      Real.exp (2 * |p| * π)
    have hM0 : 0 ≤ M := by positivity
    have hδ' : 0 < δ / √2 := div_pos hδ hs
    -- Show `‖F w - 1‖ → 0` via an explicit decaying upper bound
    let B1 : ℝ := ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖
    let g : ℂ → ℝ := fun w ↦ max 0 C / ‖w‖ + (B1 + max 0 C / ‖w‖) *
        (singleNormSum * M * Real.exp (-(√2 * (δ / √2)) * ‖w‖))
    have hbound : Tendsto g (cobounded ℂ ⊓ 𝓟 {w : ℂ | δ / √2 ≤ |w.im|}) (𝓝 0) := by
      have ht1 : Tendsto (fun w : ℂ ↦ max 0 C / ‖w‖)
          (cobounded ℂ ⊓ 𝓟 {w : ℂ | δ / √2 ≤ |w.im|}) (𝓝 0) :=
        (tendsto_const_nhds.div_atTop tendsto_norm_cobounded_atTop).mono_left inf_le_left
      have ht2 : Tendsto (fun w : ℂ ↦ Real.exp (-(√2 * (δ / √2)) * ‖w‖))
          (cobounded ℂ ⊓ 𝓟 {w : ℂ | δ / √2 ≤ |w.im|}) (𝓝 0) := by
        have hneg : Tendsto (fun w : ℂ ↦ -(√2 * (δ / √2)) * ‖w‖) (cobounded ℂ) atBot :=
          Tendsto.const_mul_atTop_of_neg (by positivity |> fun h ↦ neg_lt_zero.2 h)
            tendsto_norm_cobounded_atTop
        exact (Real.tendsto_exp_atBot.comp hneg).mono_left inf_le_left
      have ht3 := ht1.add (((tendsto_const_nhds (x := B1)).add ht1).mul
        (ht2.const_mul (singleNormSum * M)))
      simpa [g] using ht3
    have hO : (fun w ↦ F w - 1) =O[cobounded ℂ ⊓ 𝓟 {w : ℂ | δ / √2 ≤ |w.im|}] g := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono inf_le_left,
        mem_inf_of_right (mem_principal_self _)] with w hw hwim
      have h0 : w ≠ 0 := by rintro rfl; norm_num at hw
      have hpos : 0 < ‖w‖ := norm_pos_iff.2 h0
      have hπ := Real.pi_pos
      have hCmax : 0 ≤ max 0 C := le_max_left 0 C
      have hS0 : 0 ≤ singleNormSum := singleNormSum_nonneg
      have hB1 : 0 ≤ B1 := norm_nonneg _
      have hdecay0 : 0 ≤ (B1 + max 0 C / ‖w‖) *
          (singleNormSum * M * Real.exp (-(√2 * (δ / √2)) * ‖w‖)) := by positivity
      have hg0 : 0 ≤ g w := by dsimp [g]; positivity
      rw [one_mul, Real.norm_of_nonneg hg0]
      -- Helper for perturbation `A * (1 + E) - 1 = (A - 1) + A * E`
      have hpert : ∀ (A E : Matrix (Fin 2) (Fin 2) ℂ),
          ‖A - 1‖ ≤ max 0 C / ‖w‖ →
          ‖E‖ ≤ singleNormSum * M * Real.exp (-(√2 * (δ / √2)) * ‖w‖) →
          ‖A * (1 + E) - 1‖ ≤ g w := by
        intro A E hA hE
        have hAn : ‖A‖ ≤ B1 + max 0 C / ‖w‖ := by
          have h1 : A = 1 + (A - 1) := by abel
          calc ‖A‖ = ‖1 + (A - 1)‖ := congrArg norm h1
            _ ≤ B1 + ‖A - 1‖ := norm_add_le _ _
            _ ≤ B1 + max 0 C / ‖w‖ := by linarith
        have hsplit : A * (1 + E) - 1 = (A - 1) + A * E := by
          rw [Matrix.mul_add, Matrix.mul_one]; abel
        rw [hsplit]
        calc ‖(A - 1) + A * E‖ ≤ ‖A - 1‖ + ‖A * E‖ := norm_add_le _ _
          _ ≤ ‖A - 1‖ + ‖A‖ * ‖E‖ := by gcongr; exact norm_mul_le _ _
          _ ≤ g w := by dsimp [g]; gcongr
      have hnormE_lower : ∀ (c : ℂ), ‖c‖ ≤ M * Real.exp (-(√2 * (δ / √2)) * ‖w‖) →
          ‖(!![0, 0; c, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
            singleNormSum * M * Real.exp (-(√2 * (δ / √2)) * ‖w‖) := fun c hc ↦ by
        rw [mul_assoc]
        refine norm_matrix_le_singleNormSum fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp <;>
          first | simpa [neg_mul] using hc | exact mul_nonneg hM0 (Real.exp_pos _).le
      have hnormE_upper : ∀ (c : ℂ), ‖c‖ ≤ M * Real.exp (-(√2 * (δ / √2)) * ‖w‖) →
          ‖(!![0, c; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
            singleNormSum * M * Real.exp (-(√2 * (δ / √2)) * ‖w‖) := fun c hc ↦ by
        rw [mul_assoc]
        refine norm_matrix_le_singleNormSum fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp <;>
          first | simpa [neg_mul] using hc | exact mul_nonneg hM0 (Real.exp_pos _).le
      have hconj_lower : ∀ c : ℂ,
          (!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) ℂ) * (millerRight p w)⁻¹ =
            (millerRight p w)⁻¹ * (1 + !![0, 0; c * w ^ (2 * (I * (p : ℂ))), 0]) := fun c ↦ by
        have hp2 : w ^ (I * (p : ℂ)) * w ^ (I * (p : ℂ)) = w ^ (2 * (I * (p : ℂ))) := by
          rw [← cpow_add _ _ h0]; congr 1; ring
        have hp0 : w ^ (-(I * (p : ℂ))) * w ^ (I * (p : ℂ)) = 1 := by
          rw [← cpow_add _ _ h0]; simp
        rw [millerRight_inv h0]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [← hp2]; linear_combination -c * w ^ (I * (p : ℂ)) * hp0
      have hconj_upper : ∀ c : ℂ,
          (!![1, c; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * (millerRight p w)⁻¹ =
            (millerRight p w)⁻¹ * (1 + !![0, c * w ^ (-(2 * (I * (p : ℂ)))); 0, 0]) := fun c ↦ by
        have hp2 : w ^ (-(I * (p : ℂ))) * w ^ (-(I * (p : ℂ))) =
            w ^ (-(2 * (I * (p : ℂ)))) := by
          rw [← cpow_add _ _ h0]; congr 1; ring
        have hp0 : w ^ (I * (p : ℂ)) * w ^ (-(I * (p : ℂ))) = 1 := by
          rw [← cpow_add _ _ h0]; simp
        rw [millerRight_inv h0]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [← hp2]; linear_combination -c * w ^ (-(I * (p : ℂ))) * hp0
      obtain ⟨hcp1, hcp2⟩ := norm_cpow_two_I_real p h0
      obtain ⟨hd1, hd2, hd3, hd4⟩ := norm_exp_I_sq_decay (w := w) hδ'
      have him_ne : w.im ≠ 0 := by
        intro h; rw [h, abs_zero] at hwim; linarith
      rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
      · -- Lower half-plane: `w.im ≤ -(δ / √2) < 0`, so `-π < arg w < 0`
        have harg_neg : arg w < 0 := arg_neg_iff.2 him_neg
        have harg_gt : -π < arg w := neg_pi_lt_arg w
        have hwim' : w.im ≤ -(δ / √2) := by rw [abs_of_neg him_neg] at hwim; linarith
        have hFw : F w = millerMat p rm sm (π / 4) (3 * π / 4) w * (millerRight p w)⁻¹ := by
          simp only [F, ite_eq_right (not_lt.2 him_neg.le)]
        rw [hFw]
        by_cases hA : arg w < -(3 * π / 4)
        · -- `S_{-2}`: `millerMat S_{-1} = millerMat S_{-2} * J_0`
          have hj := (millerMat_jump hcoeff w).1 0
          change millerMat p rm sm (π / 4) (3 * π / 4) w =
            millerMat p rm sm (5 * π / 4) (3 * π / 4) w *
              !![1, 0; -(I * (‖r₀‖ : ℂ)) * exp (-(2 * π * (p : ℂ))) * exp (I * w ^ 2), 1] at hj
          rw [hj, Matrix.mul_assoc, hconj_lower, ← Matrix.mul_assoc]
          refine hpert _ _ ?_ (hnormE_lower _ ?_)
          · have hb := hC0 w hw (abs_le.2 ⟨by change _ ≤ 5 * π / 4 + _; linarith,
                by change 5 * π / 4 + _ ≤ _; linarith⟩)
              (abs_le.2 ⟨by change _ ≤ 3 * π / 4 + _; linarith,
                by change 3 * π / 4 + _ ≤ _; linarith⟩)
            exact hb.trans (div_le_div_of_nonneg_right (hC0'.trans (le_max_right 0 C)) hpos.le)
          · rw [norm_mul, norm_mul]
            calc ‖-(I * (‖r₀‖ : ℂ)) * exp (-(2 * π * (p : ℂ)))‖ * ‖exp (I * w ^ 2)‖ *
                  ‖w ^ (2 * (I * (p : ℂ)))‖
                ≤ ‖-(I * (‖r₀‖ : ℂ)) * exp (-(2 * π * (p : ℂ)))‖ *
                    Real.exp (-(√2 * (δ / √2)) * ‖w‖) * Real.exp (2 * |p| * π) := by
                  have := hd4 harg_gt hA hwim'
                  gcongr
              _ = (‖-(I * (‖r₀‖ : ℂ)) * exp (-(2 * π * (p : ℂ)))‖ * Real.exp (2 * |p| * π)) *
                    Real.exp (-(√2 * (δ / √2)) * ‖w‖) := by ring
              _ ≤ M * Real.exp (-(√2 * (δ / √2)) * ‖w‖) := by
                  dsimp [M]; gcongr; exact le_max_right _ _
        · push Not at hA
          by_cases hB : arg w ≤ -(π / 4)
          · -- `S_{-1}` directly
            have hb := hC1 w hw (abs_le.2 ⟨by change _ ≤ π / 4 + _; linarith,
                by change π / 4 + _ ≤ _; linarith⟩)
              (abs_le.2 ⟨by change _ ≤ 3 * π / 4 + _; linarith,
                by change 3 * π / 4 + _ ≤ _; linarith⟩)
            have hb' := hb.trans (div_le_div_of_nonneg_right (hC1'.trans (le_max_right 0 C)) hpos.le)
            exact hb'.trans (le_add_of_nonneg_right hdecay0)
          · -- `S_0 ∩ ℂ⁻`: `millerMat S_0 = millerMat S_{-1} * J_1`, so `S_{-1} = S_0 * J_1⁻¹`
            push Not at hB
            have hj := (millerMat_jump hcoeff w).1 1
            change millerMat p rm sm (π / 4) (-(π / 4)) w =
              millerMat p rm sm (π / 4) (3 * π / 4) w *
                !![1, I * (‖r₀‖ : ℂ) * exp (-(I * w ^ 2)); 0, 1] at hj
            have hj' : millerMat p rm sm (π / 4) (3 * π / 4) w =
                millerMat p rm sm (π / 4) (-(π / 4)) w *
                  !![1, -(I * (‖r₀‖ : ℂ)) * exp (-(I * w ^ 2)); 0, 1] := by
              rw [hj, Matrix.mul_assoc]
              have : (!![1, I * (‖r₀‖ : ℂ) * exp (-(I * w ^ 2)); 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
                  !![1, -(I * (‖r₀‖ : ℂ)) * exp (-(I * w ^ 2)); 0, 1] = 1 := by
                ext i j; fin_cases i <;> fin_cases j <;> simp
              rw [this, Matrix.mul_one]
            rw [hj', Matrix.mul_assoc, hconj_upper, ← Matrix.mul_assoc]
            refine hpert _ _ ?_ (hnormE_upper _ ?_)
            · have hb := hC2 w hw (abs_le.2 ⟨by change _ ≤ π / 4 + _; linarith,
                  by change π / 4 + _ ≤ _; linarith⟩)
                (abs_le.2 ⟨by change _ ≤ -(π / 4) + _; linarith,
                  by change -(π / 4) + _ ≤ _; linarith⟩)
              exact hb.trans (div_le_div_of_nonneg_right (hC2'.trans (le_max_right 0 C)) hpos.le)
            · rw [norm_mul, norm_mul, norm_neg]
              calc ‖I * (‖r₀‖ : ℂ)‖ * ‖exp (-(I * w ^ 2))‖ * ‖w ^ (-(2 * (I * (p : ℂ))))‖
                  ≤ ‖I * (‖r₀‖ : ℂ)‖ * Real.exp (-(√2 * (δ / √2)) * ‖w‖) *
                      Real.exp (2 * |p| * π) := by
                    have := hd3 hB harg_neg hwim'
                    gcongr
                _ = (‖I * (‖r₀‖ : ℂ)‖ * Real.exp (2 * |p| * π)) *
                      Real.exp (-(√2 * (δ / √2)) * ‖w‖) := by ring
                _ ≤ M * Real.exp (-(√2 * (δ / √2)) * ‖w‖) := by
                    dsimp [M]; gcongr; exact le_max_left _ _
      · -- Upper half-plane: `w.im ≥ δ / √2 > 0`, so `0 < arg w < π`
        have harg_pos : 0 < arg w :=
          lt_of_le_of_ne (arg_nonneg_iff.2 him_pos.le) fun h ↦
            him_pos.ne' (arg_eq_zero_iff.1 h.symm).2
        have harg_lt : arg w < π := lt_of_le_of_ne (arg_le_pi w) fun h ↦ by
          have := (arg_eq_pi_iff.1 h).2; linarith
        have hwim' : δ / √2 ≤ w.im := by rwa [abs_of_pos him_pos] at hwim
        have hFw : F w = millerMat p rm sm (-(3 * π / 4)) (-(π / 4)) w * (millerRight p w)⁻¹ := by
          simp only [F, ite_eq_left him_pos]
        rw [hFw]
        by_cases hA : arg w < π / 4
        · -- `S_0 ∩ ℂ⁺`: `millerMat S_1 = millerMat S_0 * J_2`
          have hj := (millerMat_jump hcoeff w).1 2
          change millerMat p rm sm (-(3 * π / 4)) (-(π / 4)) w =
            millerMat p rm sm (π / 4) (-(π / 4)) w *
              !![1, 0; I * (‖r₀‖ : ℂ) * exp (I * w ^ 2), 1] at hj
          rw [hj, Matrix.mul_assoc, hconj_lower, ← Matrix.mul_assoc]
          refine hpert _ _ ?_ (hnormE_lower _ ?_)
          · have hb := hC2 w hw (abs_le.2 ⟨by change _ ≤ π / 4 + _; linarith,
                by change π / 4 + _ ≤ _; linarith⟩)
              (abs_le.2 ⟨by change _ ≤ -(π / 4) + _; linarith,
                by change -(π / 4) + _ ≤ _; linarith⟩)
            exact hb.trans (div_le_div_of_nonneg_right (hC2'.trans (le_max_right 0 C)) hpos.le)
          · rw [norm_mul, norm_mul]
            calc ‖I * (‖r₀‖ : ℂ)‖ * ‖exp (I * w ^ 2)‖ * ‖w ^ (2 * (I * (p : ℂ)))‖
                ≤ ‖I * (‖r₀‖ : ℂ)‖ * Real.exp (-(√2 * (δ / √2)) * ‖w‖) *
                    Real.exp (2 * |p| * π) := by
                  have := hd1 harg_pos hA hwim'
                  gcongr
              _ = (‖I * (‖r₀‖ : ℂ)‖ * Real.exp (2 * |p| * π)) *
                    Real.exp (-(√2 * (δ / √2)) * ‖w‖) := by ring
              _ ≤ M * Real.exp (-(√2 * (δ / √2)) * ‖w‖) := by
                  dsimp [M]; gcongr; exact le_max_left _ _
        · push Not at hA
          by_cases hB : arg w ≤ 3 * π / 4
          · -- `S_1` directly
            have hb := hC3 w hw (abs_le.2 ⟨by change _ ≤ -(3 * π / 4) + _; linarith,
                by change -(3 * π / 4) + _ ≤ _; linarith⟩)
              (abs_le.2 ⟨by change _ ≤ -(π / 4) + _; linarith,
                by change -(π / 4) + _ ≤ _; linarith⟩)
            have hb' := hb.trans (div_le_div_of_nonneg_right (hC3'.trans (le_max_right 0 C)) hpos.le)
            exact hb'.trans (le_add_of_nonneg_right hdecay0)
          · -- `S_2`: `millerMat S_2 = millerMat S_1 * J_3`, so `S_1 = S_2 * J_3⁻¹`
            push Not at hB
            have hj := (millerMat_jump hcoeff w).1 3
            change millerMat p rm sm (-(3 * π / 4)) (-(5 * π / 4)) w =
              millerMat p rm sm (-(3 * π / 4)) (-(π / 4)) w *
                !![1, -(I * (‖r₀‖ : ℂ)) * exp (-(2 * π * (p : ℂ))) * exp (-(I * w ^ 2)); 0, 1] at hj
            have hj' : millerMat p rm sm (-(3 * π / 4)) (-(π / 4)) w =
                millerMat p rm sm (-(3 * π / 4)) (-(5 * π / 4)) w *
                  !![1, I * (‖r₀‖ : ℂ) * exp (-(2 * π * (p : ℂ))) * exp (-(I * w ^ 2)); 0, 1] := by
              rw [hj, Matrix.mul_assoc]
              have : (!![1, -(I * (‖r₀‖ : ℂ)) * exp (-(2 * π * (p : ℂ))) * exp (-(I * w ^ 2)); 0, 1] :
                  Matrix (Fin 2) (Fin 2) ℂ) *
                  !![1, I * (‖r₀‖ : ℂ) * exp (-(2 * π * (p : ℂ))) * exp (-(I * w ^ 2)); 0, 1] = 1 := by
                ext i j; fin_cases i <;> fin_cases j <;> simp
              rw [this, Matrix.mul_one]
            rw [hj', Matrix.mul_assoc, hconj_upper, ← Matrix.mul_assoc]
            refine hpert _ _ ?_ (hnormE_upper _ ?_)
            · have hb := hC4 w hw (abs_le.2 ⟨by change _ ≤ -(3 * π / 4) + _; linarith,
                  by change -(3 * π / 4) + _ ≤ _; linarith⟩)
                (abs_le.2 ⟨by change _ ≤ -(5 * π / 4) + _; linarith,
                  by change -(5 * π / 4) + _ ≤ _; linarith⟩)
              exact hb.trans (div_le_div_of_nonneg_right (hC4'.trans (le_max_right 0 C)) hpos.le)
            · rw [norm_mul, norm_mul]
              have hnorm_eq : ‖I * (‖r₀‖ : ℂ) * exp (-(2 * π * (p : ℂ)))‖ =
                  ‖-(I * (‖r₀‖ : ℂ)) * exp (-(2 * π * (p : ℂ)))‖ := by
                rw [neg_mul, norm_neg]
              calc ‖I * (‖r₀‖ : ℂ) * exp (-(2 * π * (p : ℂ)))‖ * ‖exp (-(I * w ^ 2))‖ *
                    ‖w ^ (-(2 * (I * (p : ℂ))))‖
                  ≤ ‖-(I * (‖r₀‖ : ℂ)) * exp (-(2 * π * (p : ℂ)))‖ *
                      Real.exp (-(√2 * (δ / √2)) * ‖w‖) * Real.exp (2 * |p| * π) := by
                    rw [hnorm_eq]
                    have := hd2 hB harg_lt hwim'
                    gcongr
                _ = (‖-(I * (‖r₀‖ : ℂ)) * exp (-(2 * π * (p : ℂ)))‖ * Real.exp (2 * |p| * π)) *
                      Real.exp (-(√2 * (δ / √2)) * ‖w‖) := by ring
                _ ≤ M * Real.exp (-(√2 * (δ / √2)) * ‖w‖) := by
                    dsimp [M]; gcongr; exact le_max_right _ _
    have hF0 : Tendsto (fun w ↦ F w - 1) (cobounded ℂ ⊓ 𝓟 {w : ℂ | δ / √2 ≤ |w.im|}) (𝓝 0) :=
      hO.trans_tendsto hbound
    simpa using hF0.add (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℂ)))
  -- Pull back along `z ↦ z / √2` and conjugate by `dzLeft r₀ · dzLeftInv r₀`
  have hdiv : Tendsto (fun z : ℂ ↦ z / √2)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | δ ≤ |z.im|})
      (cobounded ℂ ⊓ 𝓟 {w : ℂ | δ / √2 ≤ |w.im|}) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · refine Tendsto.mono_left ?_ inf_le_left
      simp only [div_eq_mul_inv]
      exact tendsto_mul_right_cobounded (inv_ne_zero h2)
    · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      have him2 : (z / √2).im = z.im / √2 := by
        rw [div_eq_mul_inv, mul_comm, ← ofReal_inv, im_ofReal_mul, inv_mul_eq_div]
      rw [him2, abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right hz hs.le
  have hconj : Tendsto (fun z ↦ dzLeft r₀ * F (z / √2) * dzLeftInv r₀)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | δ ≤ |z.im|}) (𝓝 (dzLeft r₀ * 1 * dzLeftInv r₀)) :=
    ((hF.comp hdiv).const_mul (dzLeft r₀)).mul_const (dzLeftInv r₀)
  rw [Matrix.mul_one, dzLeft_mul_inv hr0] at hconj
  refine hconj.congr' ?_
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz0
  have hz2 : z / √2 ≠ 0 := div_ne_zero hz0 h2
  have him_iff : (0 < (z / √2).im) ↔ (0 < z.im) := by
    rw [div_eq_mul_inv, mul_comm, ← ofReal_inv, im_ofReal_mul]
    exact mul_pos_iff_of_pos_left (inv_pos.2 hs)
  have hTn : (2 : ℂ) ^ (-(I * (dzNu r₀ : ℂ) / 2)) = ((2 : ℂ) ^ (I * (dzNu r₀ : ℂ) / 2))⁻¹ :=
    cpow_neg _ _
  have hp1 : z ^ (-(I * (dzNu r₀ : ℂ))) =
      2 ^ (-(I * (dzNu r₀ : ℂ) / 2)) * (z / √2) ^ (-(I * (dzNu r₀ : ℂ))) := by
    rw [cpow_div_sqrt_two z (-(I * (dzNu r₀ : ℂ))), neg_div]
  have hp2 : z ^ (I * (dzNu r₀ : ℂ)) =
      2 ^ (I * (dzNu r₀ : ℂ) / 2) * (z / √2) ^ (I * (dzNu r₀ : ℂ)) :=
    cpow_div_sqrt_two z _
  have hright : (millerRight p (z / √2))⁻¹ * dzLeftInv r₀ =
      dzRight r₀ * !![z ^ (-(I * (dzNu r₀ : ℂ))), 0; 0, z ^ (I * (dzNu r₀ : ℂ))] := by
    rw [millerRight_inv hz2, hpnu, hp1, hp2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dzRight, dzLeftInv, hTn, mul_neg, neg_neg]
    · field_simp [hκ, hT]
    · field_simp [hκ, hT]
  simp only [F, dzH_eq_millerMat, him_iff, Matrix.mul_assoc, hright, p, rm, sm]

/-- **Normalization at infinity for `dzPsi`** (`[DeiftZhou1993, §4, (4.18)–(4.21)]`):
`Ψ_DZ(z) exp(i z² σ₃ / 4) z^{-i ν σ₃} → I` as `z → ∞` with `|Im z| ≥ δ > 0`. -/
theorem dzPsi_asymptotics {r₀ : ℂ} (hr0 : r₀ ≠ 0) (hr1 : ‖r₀‖ < 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun z ↦ dzPsi r₀ z * !![exp (I * z ^ 2 / 4), 0; 0, exp (-(I * z ^ 2 / 4))] *
        !![z ^ (-(I * (dzNu r₀ : ℂ))), 0; 0, z ^ (I * (dzNu r₀ : ℂ))])
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | δ ≤ |z.im|}) (𝓝 1) :=
  dzH_asymptotics hr0 hr1 hδ

end DeiftZhou1993

/-! ### 5. Chapter 1 (Airy): `[DKMVZ1999]` asymptotics completion -/

section AiryDKMVZAsymp

/-- The `[DKMVZ1999]` Airy parametrix
`P_DKMVZ(ζ) = e^(-iπ/4) diag(1, i) Ψ(ζ) e^((2/3) ζ^(3/2) σ₃)`. -/
noncomputable def dkmvzAiryP (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  airyDKMVZLeft * airyPsi ζ * (airyRight ζ)⁻¹

/-- The `[DKMVZ1999]` left asymptotic prefactor
`ζ^(-σ₃/4) (1/√2) !![1, 1; -1, 1] e^(-iπ σ₃ / 4)`. -/
noncomputable def dkmvzAiryLeft (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ζ ^ (-1 / 4 : ℂ), 0; 0, ζ ^ (1 / 4 : ℂ)] *
    ((Real.sqrt 2 : ℂ)⁻¹ • !![1, 1; -1, 1]) *
    !![exp (-(π / 4 : ℂ) * I), 0; 0, exp ((π / 4 : ℂ) * I)]

theorem dkmvzAiryLeft_eq (ζ : ℂ) : dkmvzAiryLeft ζ = airyDKMVZLeft * airyLeft ζ :=
  (airyDKMVZLeft_mul_airyLeft ζ).symm

theorem dkmvzAiryP_det {ζ : ℂ} (hζ : ζ ∈ airyRHP.contourᶜ) : (dkmvzAiryP ζ).det = 1 := by
  rw [dkmvzAiryP, Matrix.det_mul, Matrix.det_mul, det_airyDKMVZLeft,
    airy_det_eq_one airyPsi_isSolution ζ hζ, Matrix.det_nonsing_inv, det_airyRight,
    Ring.inverse_one, mul_one, mul_one]

/-- **All-orders asymptotic expansion for `[DKMVZ1999]` Airy parametrix `P_DKMVZ`:**
`(dkmvzAiryLeft ζ)⁻¹ * P_DKMVZ(ζ) = ∑_{k=0}^m Ψ_k ζ^{-3k/2} + O(ζ^{-3(m+1)/2})`. -/
theorem dkmvzAiry_expansion (m : ℕ) :
    (fun ζ ↦ (dkmvzAiryLeft ζ)⁻¹ * dkmvzAiryP ζ -
        ∑ k ∈ Finset.range (m + 1), ((ζ ^ (3 / 2 : ℂ)) ^ k)⁻¹ • airyPsiCoeff k)
      =O[airyRHP.atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(3 / 2 * (m + 1)) : ℝ) := by
  have hL : IsUnit airyDKMVZLeft.det := by rw [det_airyDKMVZLeft]; exact isUnit_one
  refine (airy_expansion m).congr' ?_ .rfl
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with ζ hζ
  have hA : IsUnit (airyLeft ζ).det := by rw [det_airyLeft hζ]; exact isUnit_one
  rw [dkmvzAiryLeft_eq, dkmvzAiryP, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc airyDKMVZLeft⁻¹ airyDKMVZLeft, Matrix.nonsing_inv_mul _ hL,
    Matrix.one_mul]

/-- **Asymptotic normalization for `[DKMVZ1999]` Airy parametrix `P_DKMVZ`:**
`(dkmvzAiryLeft ζ)⁻¹ * P_DKMVZ(ζ) = I + O(ζ^{-3/2})` uniformly off the contour. -/
theorem dkmvzAiry_asymptotics :
    (fun ζ ↦ (dkmvzAiryLeft ζ)⁻¹ * dkmvzAiryP ζ - 1)
      =O[airyRHP.atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(3 / 2) : ℝ) := by
  simpa [airyPsiCoeff_zero] using dkmvzAiry_expansion 0

end AiryDKMVZAsymp

/-! ### 6. Chapter 3 (Birth-of-a-Cut Hermite): full `Ψ_k ↔ Y_k` & scaled `Y_k^(γ)` completion -/

section HermiteCompletion

/-- The right factor `ζ^{k σ₃} exp(-ζ² σ₃ / 2)` for the constant-jump Hermite Model RHP 3.1. -/
noncomputable def hermitePsiRight (k : ℕ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermiteRight k ζ * !![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)]

/-- **Model RHP 3.1 (constant-jump Hermite problem)** for `Ψ_k` (eqs. 3.1.3–3.1.5). -/
noncomputable def hermitePsiRHP (k : ℕ) : ModelRHP (Fin 2) (Fin 2) where
  toJumpData := hermitePsiJumpData
  localBehavior Ψ := Ψ =O[𝓝[hermitePsiJumpData.contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor := hermitePsiRight k
  expansion ζ := 1 + ζ⁻¹ • hermiteYOne k + (ζ ^ 2)⁻¹ • hermiteYTwo k
  decay := 3

private theorem hermiteExp_mul_inv (ζ : ℂ) :
    (!![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![exp (ζ ^ 2 / 2), 0; 0, exp (-ζ ^ 2 / 2)] = 1 := by
  have e1 : exp (-ζ ^ 2 / 2) * exp (ζ ^ 2 / 2) = 1 := by rw [← exp_add]; simp [neg_div]
  have e2 : exp (ζ ^ 2 / 2) * exp (-ζ ^ 2 / 2) = 1 := by rw [← exp_add]; simp [neg_div]
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2]

private theorem hermiteExp_inv_mul (ζ : ℂ) :
    (!![exp (ζ ^ 2 / 2), 0; 0, exp (-ζ ^ 2 / 2)] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] = 1 := by
  have e1 : exp (-ζ ^ 2 / 2) * exp (ζ ^ 2 / 2) = 1 := by rw [← exp_add]; simp [neg_div]
  have e2 : exp (ζ ^ 2 / 2) * exp (-ζ ^ 2 / 2) = 1 := by rw [← exp_add]; simp [neg_div]
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2]

private theorem det_hermitePsiRight (k : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (hermitePsiRight k ζ).det = 1 := by
  rw [hermitePsiRight, Matrix.det_mul, det_hermiteRight hζ, one_mul, Matrix.det_fin_two_of,
    ← exp_add]
  simp [neg_div]

private theorem hermitePsiRight_inv (k : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (hermitePsiRight k ζ)⁻¹ =
      !![exp (ζ ^ 2 / 2), 0; 0, exp (-ζ ^ 2 / 2)] * (hermiteRight k ζ)⁻¹ := by
  have h1 : hermitePsiRight k ζ *
      (!![exp (ζ ^ 2 / 2), 0; 0, exp (-ζ ^ 2 / 2)] * (hermiteRight k ζ)⁻¹) = 1 := by
    rw [hermitePsiRight, Matrix.mul_assoc, ← Matrix.mul_assoc _ !![exp (ζ ^ 2 / 2), 0; 0, exp (-ζ ^ 2 / 2)],
      hermiteExp_mul_inv, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ (by rw [det_hermiteRight hζ]; exact isUnit_one)]
  exact Matrix.inv_eq_right_inv h1

/-- **Full RHP equivalence `Ψ_k ↔ Y_k` (Chapter 3):**
`Ψ` solves the constant-jump Birth-of-a-Cut Hermite Model RHP 3.1 (`hermitePsiRHP k`) if and only
if `Y(ζ) = Ψ(ζ) exp(ζ² σ₃ / 2)` solves the Gaussian-jump Fokas–Its–Kitaev problem (`hermiteRHP k`). -/
theorem hermitePsi_isSolution_iff (k : ℕ) (Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    (hermitePsiRHP k).IsSolution Ψ ↔
      (hermiteRHP k).IsSolution fun ζ ↦ Ψ ζ * !![exp (ζ ^ 2 / 2), 0; 0, exp (-ζ ^ 2 / 2)] := by
  have hdiffE : Differentiable ℂ fun ζ : ℂ ↦
      (!![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] : Matrix (Fin 2) (Fin 2) ℂ) := fun z ↦ by
    rw [← differentiableWithinAt_univ]
    refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
      DifferentiableAt.differentiableWithinAt ?_
    match i, j with
    | 0, 0 => change DifferentiableAt ℂ (fun ζ : ℂ ↦ exp (-ζ ^ 2 / 2)) z; fun_prop
    | 0, 1 => exact differentiableAt_const _
    | 1, 0 => exact differentiableAt_const _
    | 1, 1 => change DifferentiableAt ℂ (fun ζ : ℂ ↦ exp (ζ ^ 2 / 2)) z; fun_prop
  have hdiffEinv : Differentiable ℂ fun ζ : ℂ ↦
      (!![exp (ζ ^ 2 / 2), 0; 0, exp (-ζ ^ 2 / 2)] : Matrix (Fin 2) (Fin 2) ℂ) := fun z ↦ by
    rw [← differentiableWithinAt_univ]
    refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
      DifferentiableAt.differentiableWithinAt ?_
    match i, j with
    | 0, 0 => change DifferentiableAt ℂ (fun ζ : ℂ ↦ exp (ζ ^ 2 / 2)) z; fun_prop
    | 0, 1 => exact differentiableAt_const _
    | 1, 0 => exact differentiableAt_const _
    | 1, 1 => change DifferentiableAt ℂ (fun ζ : ℂ ↦ exp (-ζ ^ 2 / 2)) z; fun_prop
  have hlocE : (fun ζ : ℂ ↦ (!![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] :
      Matrix (Fin 2) (Fin 2) ℂ)) =O[𝓝[hermiteJumpData.contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
    have ht := ((hdiffE.continuous.tendsto 0).norm.eventually
      (Iic_mem_nhds (lt_add_one _))).filter_mono
      (nhdsWithin_le_nhds (s := hermiteJumpData.contourᶜ))
    refine IsBigO.of_bound (‖(!![exp (-(0 : ℂ) ^ 2 / 2), 0; 0, exp ((0 : ℂ) ^ 2 / 2)] :
      Matrix (Fin 2) (Fin 2) ℂ)‖ + 1) ?_
    filter_upwards [ht] with z hz
    simpa using hz
  have hlocEinv : (fun ζ : ℂ ↦ (!![exp (ζ ^ 2 / 2), 0; 0, exp (-ζ ^ 2 / 2)] :
      Matrix (Fin 2) (Fin 2) ℂ)) =O[𝓝[hermiteJumpData.contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
    have ht := ((hdiffEinv.continuous.tendsto 0).norm.eventually
      (Iic_mem_nhds (lt_add_one _))).filter_mono
      (nhdsWithin_le_nhds (s := hermiteJumpData.contourᶜ))
    refine IsBigO.of_bound (‖(!![exp ((0 : ℂ) ^ 2 / 2), 0; 0, exp (-(0 : ℂ) ^ 2 / 2)] :
      Matrix (Fin 2) (Fin 2) ℂ)‖ + 1) ?_
    filter_upwards [ht] with z hz
    simpa using hz
  have hJ1 : ∀ (j : Fin 2) (z : ℂ),
      !![exp (-z ^ 2 / 2), 0; 0, exp (z ^ 2 / 2)] * hermitePsiJumpData.jump j z *
        !![exp (z ^ 2 / 2), 0; 0, exp (-z ^ 2 / 2)] = hermiteJumpData.jump j z := by
    intro j z
    have e1 : exp (-z ^ 2 / 2) * exp (z ^ 2 / 2) = 1 := by rw [← exp_add]; simp [neg_div]
    have e2 : exp (z ^ 2 / 2) * exp (-z ^ 2 / 2) = 1 := by rw [← exp_add]; simp [neg_div]
    have e3 : exp (-z ^ 2 / 2) * exp (-z ^ 2 / 2) = exp (-z ^ 2) := by
      rw [← exp_add]; congr 1; ring
    fin_cases j <;>
      (ext i l; fin_cases i <;> fin_cases l <;>
        simp [hermitePsiJumpData, hermiteJumpData, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, e3])
  have hJ2 : ∀ (j : Fin 2) (z : ℂ),
      !![exp (z ^ 2 / 2), 0; 0, exp (-z ^ 2 / 2)] * hermiteJumpData.jump j z *
        !![exp (-z ^ 2 / 2), 0; 0, exp (z ^ 2 / 2)] = hermitePsiJumpData.jump j z := by
    intro j z
    have e1 : exp (-z ^ 2 / 2) * exp (z ^ 2 / 2) = 1 := by rw [← exp_add]; simp [neg_div]
    have e2 : exp (z ^ 2 / 2) * exp (-z ^ 2 / 2) = 1 := by rw [← exp_add]; simp [neg_div]
    have e3 : exp (z ^ 2 / 2) * exp (-z ^ 2) * exp (z ^ 2 / 2) = 1 := by
      rw [← exp_add, ← exp_add]; convert exp_zero; ring
    fin_cases j <;>
      (ext i l; fin_cases i <;> fin_cases l <;>
        simp [hermitePsiJumpData, hermiteJumpData, Matrix.mul_apply, Fin.sum_univ_two, e1, e2])
    · exact e3
    · linear_combination e3
  constructor
  · intro h
    refine ⟨h.differentiableOn.mul hdiffEinv.differentiableOn, ?_, ?_, ?_⟩
    · exact h.hasJump.mul_right_holo (D' := hermiteJumpData) rfl fun j z _ _ ↦
        ⟨_, _, _, hermiteExp_inv_mul z,
          (hdiffEinv.continuous.tendsto z).mono_left nhdsWithin_le_nhds,
          (hdiffEinv.continuous.tendsto z).mono_left nhdsWithin_le_nhds, (hJ1 j z).symm⟩
    · exact (h.localBehavior.mul hlocEinv).congr_right fun _ ↦ mul_one 1
    · refine h.isBigO.congr' ?_ .rfl
      filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
      simp only [hermitePsiRHP, hermiteRHP, inv_one, Matrix.one_mul, hermitePsiRight_inv k hz,
        Matrix.mul_assoc]
  · intro h
    have hback : Ψ = fun ζ ↦ (Ψ ζ * !![exp (ζ ^ 2 / 2), 0; 0, exp (-ζ ^ 2 / 2)]) *
        !![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] := funext fun ζ ↦ by
      rw [Matrix.mul_assoc, hermiteExp_inv_mul, Matrix.mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hback]; exact h.differentiableOn.mul hdiffE.differentiableOn
    · rw [hback]
      exact h.hasJump.mul_right_holo (D' := hermitePsiJumpData) rfl fun j z _ _ ↦
        ⟨_, _, _, hermiteExp_mul_inv z,
          (hdiffE.continuous.tendsto z).mono_left nhdsWithin_le_nhds,
          (hdiffE.continuous.tendsto z).mono_left nhdsWithin_le_nhds, (hJ2 j z).symm⟩
    · rw [hback]
      exact (h.localBehavior.mul hlocE).congr_right fun _ ↦ mul_one 1
    · refine h.isBigO.congr' ?_ .rfl
      filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
      simp only [hermitePsiRHP, hermiteRHP, inv_one, Matrix.one_mul, hermitePsiRight_inv k hz,
        Matrix.mul_assoc]

/-- Direct existence and uniqueness for the constant-jump Birth-of-a-Cut Hermite Model RHP 3.1. -/
theorem hermitePsi_existsUnique (k : ℕ) :
    (hermitePsiRHP k).IsSolution (hermitePsi k) ∧
      ∀ Ψ, (hermitePsiRHP k).IsSolution Ψ → ∀ ζ : ℂ, ζ.im ≠ 0 → Ψ ζ = hermitePsi k ζ := by
  constructor
  · rw [hermitePsi_isSolution_iff]
    have heq : (fun ζ ↦ hermitePsi k ζ * !![exp (ζ ^ 2 / 2), 0; 0, exp (-ζ ^ 2 / 2)]) =
        hermiteY k := funext fun ζ ↦ by
      rw [hermitePsi, Matrix.mul_assoc, hermiteExp_mul_inv, Matrix.mul_one]
    rw [heq]
    exact hermiteY_isSolution k
  · intro Ψ hΨ ζ hζ
    have hY := (hermitePsi_isSolution_iff k Ψ).1 hΨ
    have heq := (hermite_existsUnique k).2 _ hY ζ hζ
    calc Ψ ζ = Ψ ζ * !![exp (ζ ^ 2 / 2), 0; 0, exp (-ζ ^ 2 / 2)] *
            !![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] := by
          rw [Matrix.mul_assoc, hermiteExp_inv_mul, Matrix.mul_one]
      _ = hermiteY k ζ * !![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] := by rw [heq]
      _ = hermitePsi k ζ := rfl

/-- The `ζ⁻¹` expansion coefficient of `Y_k^{(γ)}(ζ) = γ^{-k σ₃ / 2} Y_k(√γ ζ)`. -/
noncomputable def hermiteScaledYOne (k : ℕ) (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt γ : ℂ)⁻¹) •
    (!![((Real.sqrt γ : ℂ) ^ k)⁻¹, 0; 0, (Real.sqrt γ : ℂ) ^ k] * hermiteYOne k *
      !![(Real.sqrt γ : ℂ) ^ k, 0; 0, ((Real.sqrt γ : ℂ) ^ k)⁻¹])

/-- The `ζ⁻²` expansion coefficient of `Y_k^{(γ)}(ζ)`. -/
noncomputable def hermiteScaledYTwo (k : ℕ) (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((γ : ℂ)⁻¹) • hermiteYTwo k

/-- **Asymptotics of the rescaled Gaussian-weight Hermite parametrix `Y_k^{(γ)}`** (`γ > 0`):
`Y_k^{(γ)}(ζ) ζ^{-k σ₃} = I + Y_{k,1}^{(γ)} ζ⁻¹ + Y_{k,2}^{(γ)} ζ⁻² + O(ζ⁻³)` uniformly off `ℝ`. -/
theorem hermiteScaledY_asymptotics (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (fun ζ ↦ hermiteScaledY k γ ζ * (hermiteRight k ζ)⁻¹ -
        (1 + ζ⁻¹ • hermiteScaledYOne k γ + (ζ ^ 2)⁻¹ • hermiteScaledYTwo k γ))
      =O[(hermiteRHP k).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-3 : ℝ) := by
  set s : ℂ := (Real.sqrt γ : ℂ)
  have hs_pos : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hs : s ≠ 0 := ofReal_ne_zero.2 hs_pos.ne'
  have hsk : s ^ k ≠ 0 := pow_ne_zero k hs
  have hsq : s ^ 2 = (γ : ℂ) := by
    simp only [s, ← ofReal_pow, Real.sq_sqrt hγ.le]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![(s ^ k)⁻¹, 0; 0, s ^ k]
  let Dinv : Matrix (Fin 2) (Fin 2) ℂ := !![s ^ k, 0; 0, (s ^ k)⁻¹]
  have hDD : D * Dinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, inv_mul_cancel₀ hsk, mul_inv_cancel₀ hsk]
  have hscale : Tendsto (fun ζ : ℂ ↦ s * ζ) (hermiteRHP k).atInfinity (hermiteRHP k).atInfinity := by
    refine tendsto_inf.2 ⟨(tendsto_mul_left_cobounded hs).mono_left inf_le_left,
      tendsto_principal.2 ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
    have him : ζ.im ≠ 0 := mem_hermite_contour_compl.1 hζ
    refine mem_hermite_contour_compl.2 ?_
    rw [im_ofReal_mul]
    exact mul_ne_zero hs_pos.ne' him
  have hbase := ((hermiteY_isSolution k).isBigO.comp_tendsto hscale)
  have hnorm : (fun ζ : ℂ ↦ ‖s * ζ‖ ^ (-3 : ℝ)) =O[(hermiteRHP k).atInfinity]
      fun ζ ↦ ‖ζ‖ ^ (-3 : ℝ) := by
    refine IsBigO.of_bound (‖s‖ ^ (-3 : ℝ)) (.of_forall fun ζ ↦ le_of_eq ?_)
    rw [norm_mul, Real.mul_rpow (norm_nonneg s) (norm_nonneg ζ), norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖s‖ ^ (-3 : ℝ))]
  have h1 := isBigO_const_mul_right (L := D) (R := Dinv) (hbase.trans hnorm)
  refine h1.congr' ?_ .rfl
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with ζ hζ
  have hsζ : s * ζ ≠ 0 := mul_ne_zero hs hζ
  have hR : (hermiteRight k ζ)⁻¹ = (hermiteRight k (s * ζ))⁻¹ * Dinv := by
    rw [hermiteRight_inv hζ, hermiteRight_inv hsζ, mul_pow, mul_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Dinv, mul_comm, mul_assoc, mul_left_comm]
    · rw [mul_inv_cancel₀ hsk, mul_one]
    · rw [mul_inv_cancel₀ hsk, mul_one]
  have hTwo : D * hermiteYTwo k * Dinv = hermiteYTwo k := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Dinv, hermiteYTwo, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [mul_right_comm, inv_mul_cancel₀ hsk, one_mul]
    · rw [mul_right_comm, mul_inv_cancel₀ hsk, one_mul]
  simp only [Function.comp_apply, hermiteRHP, inv_one, Matrix.one_mul, hermiteScaledY,
    hermiteScaledYOne, hermiteScaledYTwo, D, Dinv] at *
  rw [hR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hDD,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    hTwo, smul_smul, smul_smul, mul_inv, mul_pow, mul_inv, hsq]
  simp only [Matrix.mul_assoc, mul_comm, s]

/-- Leading normalization `Y_k^{(γ)}(ζ) ζ^{-k σ₃} → I` as `ζ → ∞` off `ℝ`. -/
theorem hermiteScaledY_tendsto_one (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun ζ ↦ hermiteScaledY k γ ζ * (hermiteRight k ζ)⁻¹)
      (hermiteRHP k).atInfinity (𝓝 1) := by
  have hl : (hermiteRHP k).atInfinity ≤ cobounded ℂ := inf_le_left
  have ht3 : Tendsto (fun ζ : ℂ ↦ ‖ζ‖ ^ (-3 : ℝ)) (hermiteRHP k).atInfinity (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp
      tendsto_norm_cobounded_atTop).mono_left hl
  have h1 : Tendsto (fun ζ ↦ hermiteScaledY k γ ζ * (hermiteRight k ζ)⁻¹ -
      (1 + ζ⁻¹ • hermiteScaledYOne k γ + (ζ ^ 2)⁻¹ • hermiteScaledYTwo k γ))
      (hermiteRHP k).atInfinity (𝓝 0) := (hermiteScaledY_asymptotics k hγ).trans_tendsto ht3
  have ht_inv : Tendsto (fun ζ : ℂ ↦ ζ⁻¹) (hermiteRHP k).atInfinity (𝓝 0) :=
    tendsto_inv₀_cobounded.mono_left hl
  have ht_inv2 : Tendsto (fun ζ : ℂ ↦ (ζ ^ 2)⁻¹) (hermiteRHP k).atInfinity (𝓝 0) :=
    (tendsto_inv₀_cobounded.comp (tendsto_pow_cobounded_cobounded two_ne_zero)).mono_left hl
  have h2 : Tendsto (fun ζ ↦ 1 + ζ⁻¹ • hermiteScaledYOne k γ + (ζ ^ 2)⁻¹ • hermiteScaledYTwo k γ)
      (hermiteRHP k).atInfinity (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℂ))).add
      (ht_inv.smul_const (hermiteScaledYOne k γ))).add
      (ht_inv2.smul_const (hermiteScaledYTwo k γ))
    simpa using this
  simpa using h1.add h2

/-- Unit determinant of `Y_k^{(γ)}(ζ)` for `ζ ∉ ℝ` and `γ > 0`. -/
theorem hermiteScaledY_det (k : ℕ) {γ : ℝ} (hγ : 0 < γ) {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    (hermiteScaledY k γ ζ).det = 1 := by
  have hs_pos : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hsk : ((Real.sqrt γ : ℂ) ^ k) ≠ 0 := pow_ne_zero k (ofReal_ne_zero.2 hs_pos.ne')
  have him : ((Real.sqrt γ : ℂ) * ζ).im ≠ 0 := by
    rw [im_ofReal_mul]; exact mul_ne_zero hs_pos.ne' hζ
  rw [hermiteScaledY, Matrix.det_mul, hermiteY_det him, mul_one, Matrix.det_fin_two_of]
  simp [inv_mul_cancel₀ hsk]

end HermiteCompletion

end RiemannHilbert
