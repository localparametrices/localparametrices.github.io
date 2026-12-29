module

public import LocalParametrices.Model.PainleveIIISymmetry

/-!
# The hard-edge Painlevé III (D₇) parametrix in the form of the text

In `Model/PainleveIII.lean` the local form at the origin is `exp (-s/(2ζ) σ₃) ζ ^ (β/2 σ₃) E k`, for
any `β` and any consistent matrices `E k`. This file states the problem of Chapter 18 itself, with
`Ψ = (Q + O(ζ)) exp (s/(2ζ) σ₃) ζ ^ (α/2 σ₃) E k` and the matrices `E = 1, J₁, J₃⁻¹` in
`Ω₁, Ω₂, Ω₃`, and its results with the signs of the text.

* `hardEdgePIIIRHP α s`: the model problem.
* `hardEdgePIIIForm_one`, `hardEdgePIIIForm_two`, `hardEdgePIIIForm_three`: the local form in the
  three sectors.
* `isEssForm_hardEdgePIIIConn`: the matrices `E k` are consistent with the jumps for `re s > 0`.
* `hardEdgePIII_isSolution_iff`: the solutions are those of `piiiRHP` for `β = -α`.
* `hardEdgePIII_unique`, `hardEdgePIII_det_eq_one`, `hardEdgePIII_schwarz`.
* `IsHardEdgePIIIFamily`: a holomorphic family of solutions. Its existence is a hypothesis.
* `IsHardEdgePIIIFamily.lax_zeta`, `lax_s`: the Lax pair.
* `IsHardEdgePIIIFamily.det_A₂`, `trace_A₁_mul_A₂`: `det A₂ = -s² / 4` and `tr (A₁ A₂) = -α s / 2`.
* `IsHardEdgePIIIFamily.painleveIII`:
  `y'' = y'² / y - y' / s + 2 y² / s + α / s² - 1 / (s² y)`.
* `IsHardEdgePIIIFamily.painleveIII_canonical`: `w(t) = t y(t²)` satisfies
  `w'' = w'² / w - w' / t + (8 w² + 4 α) / t - 4 / w`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {α s : ℂ}

/-! ### The local form -/

/-- The connection matrices `J₃⁻¹, 1, J₁` in the sectors `Ω₃, Ω₁, Ω₂`. -/
noncomputable def hardEdgePIIIConn (α : ℂ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; exp (-(I * π * α)), 1], 1, !![1, 0; -exp (I * π * α), 1]]

/-- `E₃ = J₃⁻¹`. -/
theorem hardEdgePIIIConn_zero (α : ℂ) : hardEdgePIIIConn α 0 = (piiiJump α 0)⁻¹ := by
  change _ = (!![1, 0; -exp (-(I * π * α)), 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
  rw [lower_inv, neg_neg]; rfl

/-- `E₂ = J₁`. -/
theorem hardEdgePIIIConn_two (α : ℂ) : hardEdgePIIIConn α 2 = piiiJump α 1 := rfl

theorem det_hardEdgePIIIConn (α : ℂ) (k : Fin 3) : (hardEdgePIIIConn α k).det = 1 := by
  fin_cases k <;> simp [hardEdgePIIIConn, Matrix.det_fin_two]

/-- The local form `exp (s/(2ζ) σ₃) ζ ^ (α/2 σ₃) E k`. -/
noncomputable def hardEdgePIIIForm (α s : ℂ) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  essForm piiiAngle (hardEdgePIIIConn α) ![α / 2, -(α / 2)] ![s / 2, -(s / 2)]

theorem hardEdgePIIIForm_eq {ζ : ℂ} (h0 : ζ ≠ 0) {k : Fin 3}
    (hk : arg ζ ∈ Ioo (sectorLo piiiAngle k) (piiiAngle k)) :
    hardEdgePIIIForm α s ζ = !![exp (s / (2 * ζ)), 0; 0, exp (-(s / (2 * ζ)))] *
      !![ζ ^ (α / 2), 0; 0, ζ ^ (-(α / 2))] * hardEdgePIIIConn α k := by
  rw [hardEdgePIIIForm, essForm, sectorMat_eq piiiAngle_sector hk]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [essGauge, cpow_def_of_ne_zero h0, ← exp_add] <;>
    ring_nf

/-- The local form in `Ω₁`, where `E₁ = 1`. -/
theorem hardEdgePIIIForm_one {ζ : ℂ} (h0 : ζ ≠ 0) (h : |arg ζ| < 2 * π / 3) :
    hardEdgePIIIForm α s ζ = !![exp (s / (2 * ζ)), 0; 0, exp (-(s / (2 * ζ)))] *
      !![ζ ^ (α / 2), 0; 0, ζ ^ (-(α / 2))] := by
  rw [hardEdgePIIIForm_eq (k := 1) h0 (abs_lt.1 h)]
  exact Matrix.mul_one _

/-- The local form in `Ω₂`, where `E₂ = J₁`. -/
theorem hardEdgePIIIForm_two {ζ : ℂ} (h1 : 2 * π / 3 < arg ζ) (h2 : arg ζ < π) :
    hardEdgePIIIForm α s ζ = !![exp (s / (2 * ζ)), 0; 0, exp (-(s / (2 * ζ)))] *
      !![ζ ^ (α / 2), 0; 0, ζ ^ (-(α / 2))] * !![1, 0; -exp (I * π * α), 1] := by
  have h0 : ζ ≠ 0 := fun h ↦ by
    rw [h, arg_zero] at h1; linarith [Real.pi_pos]
  exact hardEdgePIIIForm_eq (k := 2) h0 ⟨h1, h2⟩

/-- The local form in `Ω₃`, where `E₃ = J₃⁻¹`. -/
theorem hardEdgePIIIForm_three {ζ : ℂ} (h : arg ζ < -(2 * π / 3)) :
    hardEdgePIIIForm α s ζ = !![exp (s / (2 * ζ)), 0; 0, exp (-(s / (2 * ζ)))] *
      !![ζ ^ (α / 2), 0; 0, ζ ^ (-(α / 2))] * !![1, 0; exp (-(I * π * α)), 1] := by
  have h0 : ζ ≠ 0 := fun h' ↦ by
    rw [h', arg_zero] at h; linarith [Real.pi_pos]
  exact hardEdgePIIIForm_eq (k := 0) h0 ⟨neg_pi_lt_arg ζ, h⟩

/-- The matrix which exchanges the two exponentials. -/
theorem swap_mul_essGauge (a c z : ℂ) :
    !![0, 1; -1, 0] * essGauge ![a, -a] ![c, -c] z =
      essGauge ![-a, a] ![-c, c] z * !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [essGauge]

theorem piiiConn_eq_swap_mul (α : ℂ) (k : Fin 3) :
    piiiConn α !![0, 1; -1, 0] k = !![0, 1; -1, 0] * hardEdgePIIIConn α k := by
  fin_cases k
  · change _ * (piiiJump α 0)⁻¹ = _ * hardEdgePIIIConn α 0
    rw [hardEdgePIIIConn_zero]
  · exact (Matrix.mul_one _).symm
  · rfl

/-- The relation to the local form in `Model/PainleveIII.lean`, for `β = -α`. -/
theorem piiiForm_eq_swap_mul {ζ : ℂ} (hζ : ζ ∈ (piiiJumpData α).contourᶜ) :
    piiiForm (-α) (piiiConn α !![0, 1; -1, 0]) s ζ =
      !![0, 1; -1, 0] * hardEdgePIIIForm α s ζ := by
  obtain ⟨-, k, hk⟩ := piiiAngle_sector.exists_sector (fun _ ↦ rfl) hζ
  rw [piiiForm, hardEdgePIIIForm, essForm, essForm, sectorMat_eq piiiAngle_sector hk,
    sectorMat_eq piiiAngle_sector hk, piiiConn_eq_swap_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, swap_mul_essGauge, neg_div, neg_neg]

theorem det_hardEdgePIIIForm (α s ζ : ℂ) : (hardEdgePIIIForm α s ζ).det = 1 := by
  classical
  rw [hardEdgePIIIForm, essForm, Matrix.det_mul, det_essGauge (by simp) (by simp), one_mul,
    sectorMat]
  split_ifs
  exacts [det_hardEdgePIIIConn _ _, Matrix.det_one]

/-- **The connection matrices are consistent with the jumps** for `re s > 0`: exactly on `Σ₁` and
`Σ₃`, and up to an exponentially small term on `Σ₂`. -/
theorem isEssForm_hardEdgePIIIConn (α : ℂ) (hs : 0 < s.re) :
    IsEssForm piiiAngle (piiiJump α) (hardEdgePIIIConn α) ![α / 2, -(α / 2)]
      ![s / 2, -(s / 2)] := by
  set q := exp (I * π * α) with hq
  have hq' : exp (-(I * π * α)) = q⁻¹ := exp_neg _
  have hq0 : q ≠ 0 := exp_ne_zero _
  have hΔ : (Matrix.diagonal fun i ↦ exp (-(2 * π * I * (![α / 2, -(α / 2)] : Fin 2 → ℂ) i))) =
      !![q⁻¹, 0; 0, q] := by
    rw [← hq', hq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  refine ⟨by simp, by simp, det_hardEdgePIIIConn α, ![1, 1, !![1, -q⁻¹; 0, 1]],
    ![1, 1, !![1, -q; 0, 1]], fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, fun k i j hij ↦ ?_⟩
  · fin_cases j
    · change hardEdgePIIIConn α 0 * piiiJump α 0 = 1 * 1
      rw [hardEdgePIIIConn_zero, Matrix.nonsing_inv_mul _ (by
        rw [det_piiiJump]; exact isUnit_one), Matrix.mul_one]
    · rfl
  · fin_cases j <;> rfl
  · rw [hΔ]
    change (!![1, 0; -q, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, -1; 1, 0] =
      !![1, -q⁻¹; 0, 1] * !![q⁻¹, 0; 0, q] * !![1, 0; exp (-(I * π * α)), 1]
    rw [hq']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq0]
  · rw [hΔ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq0]
  · fin_cases k
    · simp at hij
    · simp at hij
    · have h3 : i = 0 ∧ j = 1 := by
        have e : (!![1, -q; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1, q; 0, 1] := by
          refine Matrix.inv_eq_right_inv ?_
          ext i j
          fin_cases i <;> fin_cases j <;> simp
        change ((!![1, -q⁻¹; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0 ∨
          ((!![1, -q; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ - 1) i j ≠ 0 at hij
        rw [e] at hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      obtain ⟨rfl, rfl⟩ := h3
      change (conj (s / 2 - -(s / 2)) * exp ((π : ℝ) * I)).re < 0
      rw [sub_neg_eq_add, add_halves, exp_pi_mul_I, mul_neg_one, neg_re, conj_re]
      linarith

/-! ### The problem -/

/-- **The hard-edge Painlevé III model problem of the text.** The jumps on `Σ₁, Σ₂, Σ₃` are
`J₁, J₂, J₃`, `Ψ = (1 + O(1/ζ)) ζ ^ (-σ₃/4) M₀ exp (2 ζ ^ (1/2) σ₃)` at infinity, and
`Ψ = (Q + O(ζ)) exp (s/(2ζ) σ₃) ζ ^ (α/2 σ₃) E k` with `det Q = 1` at the origin. -/
noncomputable def hardEdgePIIIRHP (α s : ℂ) : ModelRHP (Fin 2) (Fin 3) where
  toJumpData := piiiJumpData α
  localBehavior Ψ := ∃ Q : Matrix (Fin 2) (Fin 2) ℂ, Q.det = 1 ∧
    (fun ζ ↦ Ψ ζ * (hardEdgePIIIForm α s ζ)⁻¹ - Q) =O[𝓝[(piiiJumpData α).contourᶜ] 0]
      fun ζ ↦ ‖ζ‖
  leftFactor _ := 1
  rightFactor := sqrtGauge (fun _ _ ↦ -2) 0
  expansion _ := 1
  decay := 1

/-- The right factor at infinity is `ζ ^ (-σ₃/4) M₀ exp (2 ζ ^ (1/2) σ₃)`. -/
theorem hardEdgePIIIRHP_rightFactor (α s ζ : ℂ) : (hardEdgePIIIRHP α s).rightFactor ζ =
    !![ζ ^ (-1 / 4 : ℂ), 0; 0, ζ ^ (1 / 4 : ℂ)] * ((Real.sqrt 2 : ℂ)⁻¹ • !![1, I; I, 1]) *
      !![exp (2 * ζ ^ (1 / 2 : ℂ)), 0; 0, exp (-(2 * ζ ^ (1 / 2 : ℂ)))] := by
  change sqrtGauge (fun _ _ ↦ -2) 0 ζ = _
  rw [sqrtGauge, airyLeft, sqrtPhase, mul_neg, neg_neg, mul_comm (ζ ^ (1 / 2 : ℂ))]

theorem swap_mul_self_neg :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, -1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The two local forms lead to the same quotient, up to the constant matrix. -/
theorem mul_inv_hardEdgePIIIForm {ζ : ℂ} (hζ : ζ ∈ (piiiJumpData α).contourᶜ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : X * (piiiForm (-α) (piiiConn α !![0, 1; -1, 0]) s ζ)⁻¹ =
      X * (hardEdgePIIIForm α s ζ)⁻¹ * !![0, -1; 1, 0] := by
  rw [piiiForm_eq_swap_mul hζ, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv swap_mul_self_neg,
    Matrix.mul_assoc]

/-- **The same problem.** The solutions are those of `piiiRHP` for `β = -α` and the matrices
`[[0, 1], [-1, 0]] E k`. -/
theorem hardEdgePIII_isSolution_iff {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} :
    (hardEdgePIIIRHP α s).IsSolution Ψ ↔
      (piiiRHP α (-α) (piiiConn α !![0, 1; -1, 0]) s).IsSolution Ψ := by
  have hc : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (fun _ : ℂ ↦ X) =O[𝓝[(piiiJumpData α).contourᶜ] 0] fun _ ↦ (1 : ℝ) := fun X ↦
    isBigO_const_const _ one_ne_zero _
  have hm : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X * !![0, -1; 1, 0] * !![0, 1; -1, 0] = X := fun X ↦ by
    rw [Matrix.mul_assoc, mul_eq_one_comm.1 swap_mul_self_neg, Matrix.mul_one]
  constructor
  · rintro ⟨h1, h2, ⟨Q, hQ, h3⟩, h4⟩
    refine ⟨h1, h2, ⟨Q * !![0, -1; 1, 0], by simp [hQ, Matrix.det_fin_two_of], ?_⟩, h4⟩
    refine (h3.mul (hc !![0, -1; 1, 0])).congr' ?_ (.of_forall fun ζ ↦ mul_one _)
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [mul_inv_hardEdgePIIIForm hζ, Matrix.sub_mul]
  · rintro ⟨h1, h2, ⟨Q, hQ, h3⟩, h4⟩
    refine ⟨h1, h2, ⟨Q * !![0, 1; -1, 0], by simp [hQ, Matrix.det_fin_two_of], ?_⟩, h4⟩
    refine (h3.mul (hc !![0, 1; -1, 0])).congr' ?_ (.of_forall fun ζ ↦ mul_one _)
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [mul_inv_hardEdgePIIIForm hζ, Matrix.sub_mul, hm]

theorem det_piiiConn_swap (α : ℂ) (k : Fin 3) : (piiiConn α !![0, 1; -1, 0] k).det = 1 := by
  rw [piiiConn_eq_swap_mul, Matrix.det_mul, det_hardEdgePIIIConn]
  simp [Matrix.det_fin_two_of]

/-- **Uniqueness.** -/
theorem hardEdgePIII_unique {Ψ Ψ' : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (hardEdgePIIIRHP α s).IsSolution Ψ) (h' : (hardEdgePIIIRHP α s).IsSolution Ψ') :
    ∀ ζ ∈ (piiiJumpData α).contourᶜ, Ψ ζ = Ψ' ζ :=
  piii_unique (det_piiiConn_swap α) (hardEdgePIII_isSolution_iff.1 h)
    (hardEdgePIII_isSolution_iff.1 h')

/-- **Determinant one.** -/
theorem hardEdgePIII_det_eq_one {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (hardEdgePIIIRHP α s).IsSolution Ψ) :
    ∀ ζ ∈ (piiiJumpData α).contourᶜ, (Ψ ζ).det = 1 :=
  piii_det_eq_one (det_piiiConn_swap α) (hardEdgePIII_isSolution_iff.1 h)

/-- **Schwarz symmetry**: `Ψ (conj ζ) = σ₃ conj (Ψ ζ) σ₃` for real `α` and `s`. -/
theorem hardEdgePIII_schwarz {α s : ℝ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (hardEdgePIIIRHP α s).IsSolution Ψ) {ζ : ℂ} (hζ : ζ ∈ (piiiJumpData α).contourᶜ) :
    Ψ (conj ζ) = pauli₃ * (Ψ ζ).map conj * pauli₃ := by
  have h1 := piii_schwarz (det_piiiConn_swap α) (conj_ofReal α)
    (by rw [map_neg, conj_ofReal]) (conj_ofReal s) (isPIIIReflection_neg (conj_ofReal α))
    (hardEdgePIII_isSolution_iff.1 h) (piii_conj_mem (conj_ofReal α) hζ)
  rw [conj_conj] at h1
  exact h1.symm

/-! ### The Lax pair and the Painlevé equation -/

/-- A holomorphic family of solutions of the model problem of the text, `s ∈ U`, whose expansions at
infinity and at the origin are locally uniform in `s`. -/
structure IsHardEdgePIIIFamily (α : ℂ) (U : Set ℂ) (N : ℕ)
    (Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (Q : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  isOpen : IsOpen U
  re_pos : ∀ s ∈ U, 0 < s.re
  family : IsSolutionFamily (hardEdgePIIIRHP α) (piiiJumpData α) U (N + 2) Ψ C
  origin : ∀ s ∈ U, HasEssExpansion (piiiJumpData α) (hardEdgePIIIForm α) Ψ Q s

namespace IsHardEdgePIIIFamily

variable {U : Set ℂ} {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {Q : ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- Such a family is one of `Model/PainleveIIILax.lean`, for `β = -α`. -/
theorem isPIIIFamily (h : IsHardEdgePIIIFamily α U N Ψ C Q) :
    IsPIIIFamily α (-α) (piiiConn α !![0, 1; -1, 0]) U N Ψ C fun s ↦ Q s * !![0, -1; 1, 0] where
  isOpen := h.isOpen
  ne_zero s hs := fun h0 ↦ by simpa [h0] using h.re_pos s hs
  isData s hs := isPIIIData_neg α (h.re_pos s hs)
  family := ⟨fun s hs ↦ hardEdgePIII_isSolution_iff.1 (h.family.isSolution s hs),
    h.family.differentiableAt, h.family.expansion⟩
  origin s hs := by
    refine ((h.origin s hs).mul (isBigO_const_const
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (one_ne_zero (α := ℝ)) _)).congr' ?_
      (.of_forall fun p ↦ mul_one _)
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p hp
    rw [mul_inv_hardEdgePIIIForm hp, Matrix.sub_mul]

/-- For real `α`, `y` is real on the real axis. -/
theorem conj_y {α : ℝ} (h : IsHardEdgePIIIFamily α U N Ψ C Q) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    conj (piiiY C x) = piiiY C x :=
  piii_real h.isPIIIFamily (conj_ofReal α) (by rw [map_neg, conj_ofReal])
    (isPIIIReflection_neg (conj_ofReal α)) hx

section

variable (h : IsHardEdgePIIIFamily α U N Ψ C Q)
include h

/-- **The equation in `ζ`**: `∂_ζ Ψ = A Ψ`. -/
theorem lax_zeta (hs : s ∈ U) : ∀ ζ ∈ (piiiJumpData α).contourᶜ,
    HasDerivAt (Ψ s) (piiiA C s ζ * Ψ s ζ) ζ := h.isPIIIFamily.lax_zeta hs

/-- **The equation in `s`**: `∂_s Ψ = B Ψ`. -/
theorem lax_s (hs : s ∈ U) : ∀ ζ ∈ (piiiJumpData α).contourᶜ,
    HasDerivAt (fun s ↦ Ψ s ζ) (piiiB C s ζ * Ψ s ζ) s := h.isPIIIFamily.lax_s hs

/-- **The first invariant.** -/
theorem det_A₂ (hs : s ∈ U) : (piiiA₂ C s).det = -s ^ 2 / 4 := h.isPIIIFamily.det_A₂ hs

/-- **The second invariant.** -/
theorem trace_A₁_mul_A₂ (hs : s ∈ U) : (piiiA₁ C s * piiiA₂ C s).trace = -(α * s / 2) := by
  rw [h.isPIIIFamily.trace_A₁_mul_A₂ hs]; ring

end

variable (h : IsHardEdgePIIIFamily α U (N + 1) Ψ C Q)
include h

/-- `a₁' = y`, where `a₁` is the upper left entry of `A₁`. -/
theorem hasDerivAt_a₁ (hs : s ∈ U) : HasDerivAt (fun s ↦ piiiA₁ C s 0 0) (piiiY C s) s :=
  h.isPIIIFamily.hasDerivAt_a₁ hs

/-- **The Painlevé III (D₇) equation**, with the sign `+α / s²` of the text. -/
theorem painleveIII (hs : s ∈ U) (hy : piiiY C s ≠ 0) : HasDerivAt (deriv (piiiY C))
    (deriv (piiiY C) s ^ 2 / piiiY C s - deriv (piiiY C) s / s + 2 * piiiY C s ^ 2 / s +
      α / s ^ 2 - 1 / (s ^ 2 * piiiY C s)) s :=
  (h.isPIIIFamily.painleveIII hs hy).congr_deriv (by ring)

/-- **The canonical form.** `w(t) = t y(t²)` satisfies the Painlevé III equation with the parameters
`(8, 4α, 0, -4)`. -/
theorem painleveIII_canonical {t : ℂ} (ht : t ^ 2 ∈ U) (hy : piiiY C (t ^ 2) ≠ 0) :
    HasDerivAt (deriv fun t ↦ t * piiiY C (t ^ 2))
      (deriv (fun t ↦ t * piiiY C (t ^ 2)) t ^ 2 / (t * piiiY C (t ^ 2)) -
        deriv (fun t ↦ t * piiiY C (t ^ 2)) t / t +
        (8 * (t * piiiY C (t ^ 2)) ^ 2 + 4 * α) / t - 4 / (t * piiiY C (t ^ 2))) t :=
  (h.isPIIIFamily.painleveIII_canonical ht hy).congr_deriv (by ring)

end IsHardEdgePIIIFamily

end RiemannHilbert
