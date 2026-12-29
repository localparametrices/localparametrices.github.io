module

public import LocalParametrices.Model.PainleveIVThreeSymmetry
public import LocalParametrices.Model.PainleveIVEquation

/-!
# The Lax pair of the three by three problem, and the Painlevé IV equation

A family of solutions which is holomorphic in `y`, with an expansion at infinity which is locally
uniform in `y`, is an assumption here: the existence of solutions is not proved.

* `IsP43Family`: such a family; `φ₁, φ₂, φ₃` are the entries of the last row of `Ψ₁`.
* `IsP43Family.lax_zeta`: `∂_ζ Ψ = (27/2 ζ Λ² + 3 y Λ + 27/2 [Ψ₁, Λ²]) Ψ`.
* `IsP43Family.lax_y`: `∂_y Ψ = (3 ζ Λ + 3 [Ψ₁, Λ]) Ψ`.
* `IsP43Family.hasDerivAt_U`: the compatibility condition.
* `IsP43Family.deriv_phi₁`, `deriv_phi₂`, `deriv_phi₃`: `φ₁' = 9 φ₂² + 2i/√3 y φ₁`,
  `φ₂' = 9 φ₁² - 2i/√3 y φ₂` and `φ₃' = 9 φ₁ φ₂`.
* `IsP43Family.isP4Solution`: `P = 3√3 i (φ₂ - φ₁) - 2y/3` solves Painlevé IV with `α = 0` and
  `β = -2/9`; `IsP43Family.painleveIV` is the usual form, where `P ≠ 0`.
* `IsP43Family.conj_P`: `P` is real for real `y` and real data.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-! ### The system of ordinary differential equations -/

/-- `3√3 i (φ₂ - φ₁) - 2y/3`. -/
noncomputable def p43P (φ₁ φ₂ : ℂ → ℂ) (y : ℂ) : ℂ :=
  3 * (√3 : ℝ) * I * (φ₂ y - φ₁ y) - 2 / 3 * y

/-- The derivative of `P`. -/
noncomputable def p43P' (φ₁ φ₂ : ℂ → ℂ) (y : ℂ) : ℂ :=
  -(9 * p43P φ₁ φ₂ y * (φ₁ y + φ₂ y)) - 2 / 3

/-- **From the system to the Painlevé IV equation.** -/
theorem p43_system_isP4Solution {φ₁ φ₂ : ℂ → ℂ} {U : Set ℂ}
    (h1 : ∀ y ∈ U, HasDerivAt φ₁ (9 * φ₂ y ^ 2 + 2 * I / (√3 : ℝ) * y * φ₁ y) y)
    (h2 : ∀ y ∈ U, HasDerivAt φ₂ (9 * φ₁ y ^ 2 - 2 * I / (√3 : ℝ) * y * φ₂ y) y) :
    IsP4Solution 0 (-2 / 9) U (p43P φ₁ φ₂) (p43P' φ₁ φ₂) := by
  have h3 := sqrt_three_sq
  have h0 : ((√3 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h3; norm_num at h3
  have hP : ∀ y ∈ U, HasDerivAt (p43P φ₁ φ₂) (p43P' φ₁ φ₂ y) y := by
    intro y hy
    refine ((((h2 y hy).sub (h1 y hy)).const_mul (3 * (√3 : ℝ) * I)).sub
      ((hasDerivAt_id' y).const_mul (2 / 3 : ℂ))).congr_deriv ?_
    rw [p43P', p43P]
    field_simp
    linear_combination (-(18 * y * (φ₁ y + φ₂ y))) * I_sq
  intro y hy
  refine ⟨hP y hy, _, ((((hP y hy).const_mul 9).mul ((h1 y hy).add (h2 y hy))).neg.sub_const
    (2 / 3)), ?_⟩
  have e : p43P φ₁ φ₂ y = 3 * (√3 : ℝ) * I * (φ₂ y - φ₁ y) - 2 / 3 * y := rfl
  have e2 : 2 * I / ((√3 : ℝ) : ℂ) * (φ₁ y - φ₂ y) * 9 = -2 * (p43P φ₁ φ₂ y + 2 / 3 * y) := by
    rw [e]; field_simp; linear_combination (-(9 * I * (φ₁ y - φ₂ y))) * h3
  have e3 : (p43P φ₁ φ₂ y + 2 / 3 * y) ^ 2 = -(27 * (φ₂ y - φ₁ y) ^ 2) := by
    rw [e]
    linear_combination (9 * I ^ 2 * (φ₂ y - φ₁ y) ^ 2) * h3 + (27 * (φ₂ y - φ₁ y) ^ 2) * I_sq
  rw [p43P']
  simp only [Pi.add_apply]
  generalize p43P φ₁ φ₂ y = P at e2 e3 ⊢
  generalize φ₁ y = a at e2 e3 ⊢
  generalize φ₂ y = b at e2 e3 ⊢
  generalize 2 * I / ((√3 : ℝ) : ℂ) = κ at e2 ⊢
  linear_combination (-(2 * P ^ 2 * y)) * e2 - (3 * P ^ 2) * e3

/-! ### The Lax pair -/

/-- The matrix `Λ`. -/
noncomputable def p43Λ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal p43Lam

/-- The coefficient `27/2 Λ²` of `ζ`. -/
noncomputable def p43L : Matrix (Fin 3) (Fin 3) ℂ := (27 / 2 : ℂ) • p43Λ ^ 2

/-- The coefficient `3 Λ` of `ζ`. -/
noncomputable def p43B₁ : Matrix (Fin 3) (Fin 3) ℂ := (3 : ℂ) • p43Λ

/-- `3 y Λ + 27/2 [Ψ₁, Λ²]`. -/
noncomputable def p43U₀ (C : ℕ → ℂ → Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ := y • p43B₁ + (C 1 y * p43L - p43L * C 1 y)

/-- `3 [Ψ₁, Λ]`. -/
noncomputable def p43V₀ (C : ℕ → ℂ → Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ := C 1 y * p43B₁ - p43B₁ * C 1 y

/-- A holomorphic family of solutions for `y ∈ U`, with a locally uniform expansion with `N` terms
at infinity. -/
structure IsP43Family (s₁ s₂ s₃ s₄ : ℂ) (U : Set ℂ) (N : ℕ)
    (Ψ : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ) (C : ℕ → ℂ → Matrix (Fin 3) (Fin 3) ℂ) : Prop where
  isOpen : IsOpen U
  cyclic : IsP43Cyclic s₁ s₂ s₃ s₄
  family : IsSolutionFamily (p43RHP s₁ s₂ s₃ s₄) (p43Data s₁ s₂ s₃ s₄) U N Ψ C

theorem p43Q_eq (y z : ℂ) :
    (Matrix.diagonal fun i ↦ p43PhaseZ i y z) = z • p43L + y • p43B₁ := by
  ext i j
  by_cases h : i = j
  · subst h; simp [p43L, p43B₁, p43Λ, Matrix.diagonal_pow, p43PhaseZ]; ring
  · simp [p43L, p43B₁, p43Λ, Matrix.diagonal_pow, h]

theorem p43Q'_eq (z : ℂ) : (Matrix.diagonal fun i ↦ 3 * z * p43Lam i) = z • p43B₁ + 0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [p43B₁, p43Λ]; ring
  · simp [p43B₁, p43Λ, h]

theorem p43B₁_comm_L : p43B₁ * p43L = p43L * p43B₁ := by
  simp only [p43B₁, p43L, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_comm, ← pow_succ', ← pow_succ]

theorem expansion_linear {n : Type*} [Fintype n] [DecidableEq n] {F : Filter ℂ}
    (hF : F ≤ cobounded ℂ) (N : ℕ) (A B : Matrix n n ℂ) :
    HasExpansion F N (coeff₃ A B 0) fun z ↦ (z ^ 1)⁻¹ • (z • A + B) :=
  .of_laurent hF N (.of_forall fun z ↦ by rw [smul_zero, add_zero])

namespace IsP43Family

variable {s₁ s₂ s₃ s₄ y z : ℂ} {U : Set ℂ} {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 3) (Fin 3) ℂ}

/-- **The Lax equation in `ζ`.** -/
theorem lax_zeta (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 2) Ψ C) (hy : y ∈ U) :
    ∀ ζ ∈ offRays piiAngle 0, HasDerivAt (Ψ y) ((ζ • p43L + p43U₀ C y) * Ψ y ζ) ζ := by
  have hR := p43_isLaxProblem (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄) h.isOpen
  have h0 : C 0 y = 1 := h.family.coeff_zero hR hy
  have hpl := (p43Data s₁ s₂ s₃ s₄).isPiecewiseLinear p43_disjoint
  have hP : Differentiable ℂ fun z : ℂ ↦ z • p43L + p43U₀ C y := by fun_prop
  rw [← p43Data_contour (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄)]
  refine h.family.lax_z hR hy (d := 1) hP.differentiableOn ?_ (expansion_linear inf_le_left _ _ _)
    (q := coeff₃ p43L (y • p43B₁) 0) ?_ (by omega) ?_
  · intro w hw
    obtain rfl : w = 0 := by rwa [p43_basePoints] at hw
    have : (𝓝[(p43Data s₁ s₂ s₃ s₄).contourᶜ] (0 : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hpl.dense_compl 0)
    refine .of_isBigO_one (hpl.subset hw) (IsBigO.sub ?_
      (((hP 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ))
    rw [p43Data_contour]
    exact p43_isBigO_logDeriv h.cyclic (h.family.isSolution y hy)
  · simp only [p43Q_eq]; exact expansion_linear inf_le_left _ _ _
  · intro k hk
    match k with
    | 0 => rw [defectCoeff_zero, h0]; simp [coeff₃]
    | 1 =>
      rw [defectCoeff_one, h0]
      simp only [coeff₃, Matrix.one_mul, Matrix.mul_one, p43U₀, derivCoeff]
      abel

/-- **The Lax equation in `y`.** -/
theorem lax_y (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 2) Ψ C) (hy : y ∈ U) :
    ∀ ζ ∈ offRays piiAngle 0,
      HasDerivAt (fun y ↦ Ψ y ζ) ((ζ • p43B₁ + p43V₀ C y) * Ψ y ζ) y := by
  have hR := p43_isLaxProblem (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄) h.isOpen
  have h0 : C 0 y = 1 := h.family.coeff_zero hR hy
  rw [← p43Data_contour (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄)]
  refine h.family.lax_s hR (fun _ _ ↦ rfl) hy (d := 1)
    (P := fun z : ℂ ↦ z • p43B₁ + p43V₀ C y) (by fun_prop) (expansion_linear inf_le_left _ _ _)
    (q := coeff₃ p43B₁ 0 0) ?_ (by omega) ?_
  · simp only [p43Q'_eq]; exact expansion_linear inf_le_left _ _ _
  · intro k hk
    match k with
    | 0 => rw [defectCoeff_zero, h0]; simp [coeff₃]
    | 1 =>
      rw [defectCoeff_one, h0, h.family.deriv_coeff_zero hR hy]
      simp only [coeff₃, Matrix.one_mul, Matrix.mul_one, p43V₀]
      abel

/-- **The compatibility condition** `U₀' = 3 Λ + [V₀, U₀]`. -/
theorem hasDerivAt_U (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 2) Ψ C) (hy : y ∈ U) :
    HasDerivAt (p43U₀ C) (p43B₁ + (p43V₀ C y * p43U₀ C y - p43U₀ C y * p43V₀ C y)) y := by
  have hR := p43_isLaxProblem (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄) h.isOpen
  have hc := p43Data_contour (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄)
  have hB : ∀ z, HasDerivAt (fun z ↦ z • p43B₁ + p43V₀ C y) p43B₁ z := fun z ↦ by
    have h1 : HasDerivAt (fun z : ℂ ↦ z • p43B₁) ((1 : ℂ) • p43B₁) z :=
      (hasDerivAt_id' z).smul_const _
    exact (h1.add_const (p43V₀ C y)).congr_deriv (one_smul _ _)
  have h1 := h.family.compatibility hR hy (A := fun y z ↦ z • p43L + p43U₀ C y)
    (fun t ht ↦ by rw [hc]; exact h.lax_zeta ht) (by rw [hc]; exact h.lax_y hy)
    fun z ↦ (hB z).differentiableAt
  have := hR.neBot hy
  obtain ⟨z, hz⟩ := h1.exists
  rw [(hB z).deriv] at hz
  have h2 := (hz.sub_const (z • p43L)).congr_of_eventuallyEq
    (f₁ := p43U₀ C) (.of_forall fun t ↦ by simp)
  refine h2.congr_deriv ?_
  have e1 := p43B₁_comm_L
  have e3 : p43B₁ * p43U₀ C y - p43U₀ C y * p43B₁ + (p43V₀ C y * p43L - p43L * p43V₀ C y) = 0 := by
    rw [p43U₀, p43V₀]
    generalize p43B₁ = B at *
    generalize p43L = L at *
    generalize C 1 y = M
    calc _ = (M * (B * L) - M * (L * B)) + ((L * B) * M - (B * L) * M) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          abel
      _ = 0 := by rw [e1]; abel
  generalize p43B₁ = B at *
  generalize p43V₀ C y = V at *
  generalize p43U₀ C y = W at *
  generalize p43L = L at *
  have e4 : (z • B + V) * (z • L + W) - (z • L + W) * (z • B + V) =
      z ^ 2 • (B * L - L * B) + z • (B * W - W * B + (V * L - L * V)) + (V * W - W * V) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
      smul_smul, pow_two]
    abel
  rw [add_sub_assoc, e4, e1, e3, sub_self, smul_zero, smul_zero, zero_add, zero_add]

/-! ### The three functions -/

/-- **The form of `Ψ₁`.** -/
theorem coeff_form (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 2) Ψ C) (hy : y ∈ U) :
    C 1 y = !![p43w ^ 2 * C 1 y 2 2, p43w ^ 2 * C 1 y 2 0, p43w ^ 2 * C 1 y 2 1;
      p43w * C 1 y 2 1, p43w * C 1 y 2 2, p43w * C 1 y 2 0;
      C 1 y 2 0, C 1 y 2 1, C 1 y 2 2] := by
  have h1 := (h.family.expansion y hy).hasExpansion
  rw [p43Data_contour] at h1
  exact p43_coeff_one (c := fun k ↦ C k y) (h.family.isSolution y hy) h1

theorem two_I_div : 2 * I / ((√3 : ℝ) : ℂ) = 2 / 3 * (p43w - p43w ^ 2) := by
  have h3 := sqrt_three_sq
  have h0 : ((√3 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h3; norm_num at h3
  have h1 : p43w - p43w ^ 2 = (√3 : ℝ) * I := by
    have := p43w_eq
    push_cast at this
    linear_combination 2 * this - p43w_sum
  rw [h1, div_eq_iff h0]
  linear_combination (-(2 / 3 * I)) * h3

theorem p43w_sq_sub_one_ne : p43w ^ 2 - 1 ≠ 0 ∧ p43w - 1 ≠ 0 := by
  have h1 : p43w - 1 ≠ 0 := by
    intro h
    have h2 := p43w_sum
    rw [sub_eq_zero.1 h] at h2
    norm_num at h2
  refine ⟨fun h ↦ h1 ?_, h1⟩
  linear_combination (-p43w) * h + p43w_cube

private theorem entries (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 2) Ψ C) (hy : y ∈ U) (i j : Fin 3) :
    HasDerivAt (fun y ↦ p43U₀ C y i j)
      ((p43B₁ + (p43V₀ C y * p43U₀ C y - p43U₀ C y * p43V₀ C y)) i j) y :=
  hasDerivAt_entry (h.hasDerivAt_U hy) i j

theorem p43Lam_zero : p43Lam 0 = p43w := rfl

theorem p43Lam_one : p43Lam 1 = p43w ^ 2 := rfl

theorem p43Lam_two : p43Lam 2 = 1 := rfl

theorem p43V₀_apply (C : ℕ → ℂ → Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) (i j : Fin 3) :
    p43V₀ C y i j = 3 * C 1 y i j * (p43Lam j - p43Lam i) := by
  simp only [p43V₀, p43B₁, p43Λ, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  ring

theorem p43U₀_apply (C : ℕ → ℂ → Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) (i j : Fin 3) :
    p43U₀ C y i j = (if i = j then 3 * y * p43Lam i else 0) +
      27 / 2 * C 1 y i j * (p43Lam j ^ 2 - p43Lam i ^ 2) := by
  simp only [p43U₀, p43L, p43B₁, p43Λ, Matrix.diagonal_pow, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul, Matrix.diagonal_apply, Pi.pow_apply]
  split_ifs <;> ring

/-- **The first equation** `φ₁' = 9 φ₂² + 2i/√3 y φ₁`. -/
theorem deriv_phi₁ (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 2) Ψ C) (hy : y ∈ U) :
    HasDerivAt (fun y ↦ C 1 y 2 0)
      (9 * C 1 y 2 1 ^ 2 + 2 * I / (√3 : ℝ) * y * C 1 y 2 0) y := by
  have h1 := (h.entries hy 2 0).const_mul (2 / 27 / (p43w ^ 2 - 1))
  have hw := p43w_sq_sub_one_ne.1
  have hc := h.coeff_form hy
  refine (h1.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
  · beta_reduce
    rw [p43U₀_apply, ite_eq_right (by decide)]
    simp only [p43Lam_zero, p43Lam_two]
    field_simp
    ring
  · have e00 : C 1 y 0 0 = p43w ^ 2 * C 1 y 2 2 := congrFun (congrFun hc 0) 0
    have e10 : C 1 y 1 0 = p43w * C 1 y 2 1 := congrFun (congrFun hc 1) 0
    have hB : p43B₁ 2 0 = 0 := by simp [p43B₁, p43Λ]
    rw [two_I_div, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, hB,
      Fin.sum_univ_three, Fin.sum_univ_three, div_mul_eq_mul_div, div_eq_iff hw]
    simp only [p43U₀_apply, p43V₀_apply, e00, e10, p43Lam_zero, p43Lam_one, p43Lam_two,
      Fin.isValue, Fin.reduceEq, ite_false, ite_true]
    linear_combination (2 / 27 * (9 / 2 * (p43w - 1) * (2 * C 1 y 2 0 * y * (p43w - 1) -
      9 * C 1 y 2 1 ^ 2 * (p43w ^ 3 - 2 * p43w ^ 2 + 3)))) * p43w_sum

/-- **The second equation** `φ₂' = 9 φ₁² - 2i/√3 y φ₂`. -/
theorem deriv_phi₂ (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 2) Ψ C) (hy : y ∈ U) :
    HasDerivAt (fun y ↦ C 1 y 2 1)
      (9 * C 1 y 2 0 ^ 2 - 2 * I / (√3 : ℝ) * y * C 1 y 2 1) y := by
  have h1 := (h.entries hy 2 1).const_mul (2 / 27 / (p43w - 1))
  have hw := p43w_sq_sub_one_ne.2
  have hc := h.coeff_form hy
  refine (h1.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
  · beta_reduce
    rw [p43U₀_apply, ite_eq_right (by decide)]
    simp only [p43Lam_one, p43Lam_two]
    field_simp
    linear_combination (-27 * C 1 t 2 1 * p43w) * p43w_cube
  · have e01 : C 1 y 0 1 = p43w ^ 2 * C 1 y 2 0 := congrFun (congrFun hc 0) 1
    have e11 : C 1 y 1 1 = p43w * C 1 y 2 2 := congrFun (congrFun hc 1) 1
    have hB : p43B₁ 2 1 = 0 := by simp [p43B₁, p43Λ]
    rw [two_I_div, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, hB,
      Fin.sum_univ_three, Fin.sum_univ_three, div_mul_eq_mul_div, div_eq_iff hw]
    simp only [p43U₀_apply, p43V₀_apply, e01, e11, p43Lam_zero, p43Lam_one, p43Lam_two,
      Fin.isValue, Fin.reduceEq, ite_false, ite_true]
    linear_combination (2 / 27 * (9 / 2 * (p43w - 1) * (2 * C 1 y 2 1 * y * (p43w - 1) +
      9 * C 1 y 2 0 ^ 2 * (p43w ^ 4 - 2 * p43w ^ 3 + 3 * p43w - 3)))) * p43w_sum

/-- **The third equation** `φ₃' = 9 φ₁ φ₂`. -/
theorem deriv_phi₃ (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 3) Ψ C) (hy : y ∈ U) :
    HasDerivAt (fun y ↦ C 1 y 2 2) (9 * C 1 y 2 0 * C 1 y 2 1) y := by
  have hR := p43_isLaxProblem (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄) h.isOpen
  have h' : IsP43Family s₁ s₂ s₃ s₄ U (N + 1 + 2) Ψ C := h
  have h0 : C 0 y = 1 := h.family.coeff_zero hR hy
  have h2 := h.family.coeff_s hR hy (d := 1)
    (P := fun z : ℂ ↦ z • p43B₁ + p43V₀ C y) (expansion_linear inf_le_left _ _ _)
    (q := coeff₃ p43B₁ 0 0) (by simp only [p43Q'_eq]; exact expansion_linear inf_le_left _ _ _)
    (by rw [p43Data_contour]; exact h'.lax_y hy) 2 (by omega)
  rw [defectCoeff_two, h0] at h2
  have h3 := hasDerivAt_entry (h.family.differentiableAt_coeff hR hy (k := 1)
    (by omega)).hasDerivAt 2 2
  refine h3.congr_deriv ?_
  have hc := h'.coeff_form hy
  have h4 := congrFun (congrFun h2 2) 2
  simp only [coeff₃, p43V₀] at h4
  have e02 : C 1 y 0 2 = p43w ^ 2 * C 1 y 2 1 := congrFun (congrFun hc 0) 2
  have e12 : C 1 y 1 2 = p43w * C 1 y 2 0 := congrFun (congrFun hc 1) 2
  simp [p43B₁, p43Λ, p43Lam, Matrix.mul_apply, Fin.sum_univ_three, e02, e12] at h4
  linear_combination h4 + (3 * C 1 y 2 0 * C 1 y 2 1 * (2 * p43w - 3)) * p43w_sum

/-- **Painlevé IV** with `α = 0` and `β = -2/9` for `P = 3√3 i (φ₂ - φ₁) - 2y/3`. -/
theorem isP4Solution (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 2) Ψ C) :
    IsP4Solution 0 (-2 / 9) U (p43P (fun y ↦ C 1 y 2 0) fun y ↦ C 1 y 2 1)
      (p43P' (fun y ↦ C 1 y 2 0) fun y ↦ C 1 y 2 1) :=
  p43_system_isP4Solution (fun _ hy ↦ h.deriv_phi₁ hy) fun _ hy ↦ h.deriv_phi₂ hy

/-- **The Painlevé IV equation**
`P'' = P'² / (2P) + 3/2 P³ + 4 y P² + 2 y² P - 2 / (9 P)`, where `P ≠ 0`. -/
theorem painleveIV (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 2) Ψ C) (hy : y ∈ U) {P : ℂ → ℂ}
    (hP : P = p43P (fun y ↦ C 1 y 2 0) fun y ↦ C 1 y 2 1) (h0 : P y ≠ 0) :
    deriv (deriv P) y = deriv P y ^ 2 / (2 * P y) + 3 / 2 * P y ^ 3 + 4 * y * P y ^ 2 +
      2 * y ^ 2 * P y - 2 / (9 * P y) := by
  subst hP
  have h1 := h.isP4Solution
  have h2 : deriv (p43P (fun y ↦ C 1 y 2 0) fun y ↦ C 1 y 2 1) =ᶠ[𝓝 y]
      p43P' (fun y ↦ C 1 y 2 0) fun y ↦ C 1 y 2 1 := by
    filter_upwards [h.isOpen.mem_nhds hy] with t ht using (h1 t ht).1.deriv
  rw [h2.deriv_eq, h2.self_of_nhds, h1.eq_div hy h0]
  field_simp
  ring

/-- `φ₁ + φ₂ = -(P' + 2/3) / (9 P)`, where `P ≠ 0`. -/
theorem phi_add (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 2) Ψ C) (hy : y ∈ U) {P : ℂ → ℂ}
    (hP : P = p43P (fun y ↦ C 1 y 2 0) fun y ↦ C 1 y 2 1) (h0 : P y ≠ 0) :
    C 1 y 2 0 + C 1 y 2 1 = -(deriv P y + 2 / 3) / (9 * P y) := by
  subst hP
  rw [(h.isP4Solution y hy).1.deriv, p43P', eq_div_iff (mul_ne_zero (by norm_num) h0)]
  ring

/-- For real `y` and real data, `P` is real. -/
theorem conj_P (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 2) Ψ C) (hy : y ∈ U) (hr : conj y = y)
    (h2 : s₂ = -conj s₁) (h4 : s₄ = -conj s₃) :
    conj (p43P (fun y ↦ C 1 y 2 0) (fun y ↦ C 1 y 2 1) y) =
      p43P (fun y ↦ C 1 y 2 0) (fun y ↦ C 1 y 2 1) y := by
  have h1 := (h.family.expansion y hy).hasExpansion
  rw [p43Data_contour] at h1
  have h3 := (p43_coeff_real (c := fun k ↦ C k y) (h.family.isSolution y hy) hr h2 h4 h1).1
  have h5 : conj (C 1 y 2 0) = C 1 y 2 1 := by rw [h3, conj_conj]
  have h6 : conj (2 / 3 : ℂ) = 2 / 3 := by rw [map_div₀]; simp only [map_ofNat]
  simp only [p43P, map_sub, map_mul, h5, ← h3, h6, hr, conj_I, conj_ofReal, map_ofNat]
  ring

end IsP43Family

end RiemannHilbert
