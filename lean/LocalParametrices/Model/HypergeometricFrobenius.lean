module

public import LocalParametrices.Model.HypergeometricEquation
public import LocalParametrices.RiemannHilbert.FuchsianSolution

/-!
# Local forms at a singular point of the hypergeometric equation (chapter 21)

At each singular point the equation has a solution `H w * w ^ (x σ₃)` with `H` holomorphic on the
whole unit disk. This follows from the explicit matrix of `₂F₁` functions, since every pair of
traceless residues is conjugate to one of that shape.
-/

@[expose] public section

open Complex Filter Topology Set Metric
open scoped Matrix.Norms.Operator

namespace RiemannHilbert

/-- A traceless matrix with determinant `- x²`, `x ≠ 0`, is diagonalizable. -/
theorem exists_diagonalize {R : Matrix (Fin 2) (Fin 2) ℂ} {x : ℂ} (ht : R.trace = 0)
    (hd : R.det = -x ^ 2) (hx : x ≠ 0) :
    ∃ T : Matrix (Fin 2) (Fin 2) ℂ, T.det ≠ 0 ∧ R * T = T * diagPM x := by
  have h1 : R 1 1 = -R 0 0 := by rw [Matrix.trace_fin_two] at ht; linear_combination ht
  rw [Matrix.det_fin_two, h1] at hd
  by_cases h : R 0 0 + x = 0
  · have h0 : R 0 0 = -x := by linear_combination h
    rw [h0] at hd h1
    refine ⟨!![R 0 1, -(2 * x); 2 * x, R 1 0], ?_, ?_⟩
    · have : 4 * x ^ 2 ≠ 0 := by positivity
      rw [Matrix.det_fin_two_of]
      intro h2; exact this (by linear_combination h2 - hd * (-1))
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, diagPM, h0, h1] <;> grind
  · refine ⟨!![R 0 0 + x, -R 0 1; R 1 0, R 0 0 + x], ?_, ?_⟩
    · have : 2 * x * (R 0 0 + x) ≠ 0 := by positivity
      rw [Matrix.det_fin_two_of]
      intro h2; exact this (by linear_combination h2 + hd)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, diagPM, h1] <;> grind

namespace HGData

/-- Every traceless matrix is the residue `A₁` for some choice of the parameters. -/
theorem exists_A₁_eq (S : Matrix (Fin 2) (Fin 2) ℂ) (ht : S.trace = 0) {x : ℂ}
    (hx : ∀ k : ℤ, 2 * x ≠ k) : ∃ P : HGData, P.θ = x ∧ P.A₁ = S := by
  have h1 : S 1 1 = -S 0 0 := by rw [Matrix.trace_fin_two] at ht; linear_combination ht
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u ^ 2 = S 0 0 ^ 2 + S 0 1 * S 1 0 :=
    ⟨_, cpow_nat_inv_pow _ two_ne_zero⟩
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v ^ 2 = (x + S 0 0) ^ 2 + S 0 1 * S 1 0 :=
    ⟨_, cpow_nat_inv_pow _ two_ne_zero⟩
  have h0 : x ≠ 0 := fun h ↦ hx 0 (by simp [h])
  have h2 : 2 * x - 1 ≠ 0 := fun h ↦ hx 1 (by push_cast; linear_combination h)
  have h3 : 2 * x + 1 ≠ 0 := fun h ↦ hx (-1) (by push_cast; linear_combination h)
  let P : HGData :=
    { θ₀ := v
      θ₁ := u
      θ := x
      p := S 0 1 / (2 * x - 1)
      q := -S 1 0 / (2 * x + 1)
      two_θ := hx
      prod_eq := by
        rw [hu, hv]
        have : (2 * x - 1) * (2 * x + 1) * (S 0 1 / (2 * x - 1) * (-S 1 0 / (2 * x + 1))) =
            -(S 0 1 * S 1 0) := by field_simp
        linear_combination 4 * x ^ 2 * this }
  refine ⟨P, rfl, ?_⟩
  have ha : P.a₁ = S 0 0 := by
    simp only [a₁, P]
    rw [hu, hv]
    field_simp
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [A₁] using ha
  · simp [A₁, P]; field_simp
  · simp [A₁, P]; field_simp
  · simp [A₁, ha, h1]

variable (P : HGData)

theorem differentiableAt_diagFun {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ P.diagFun w :=
  (hasDerivAt_one_sub_cpow hw P.θ₁).differentiableAt.mul
    (GaussHypergeometric.analyticAt_gauss P.two_θ_ne hw).differentiableAt

theorem differentiableAt_offFun {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ P.offFun w := by
  have hc := GaussHypergeometric.succ_ne (GaussHypergeometric.succ_ne P.two_θ_ne)
  have e : 2 * P.θ + 1 + 1 = 2 * P.θ + 2 := by ring
  rw [e] at hc
  exact (hasDerivAt_one_sub_cpow hw P.θ₁).differentiableAt.mul
    (differentiableAt_id.mul (GaussHypergeometric.analyticAt_gauss hc hw).differentiableAt)

theorem differentiableAt_hgMat {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ P.hgMat w := by
  rw [← differentiableWithinAt_univ]
  refine ModelRHP.differentiableWithinAt_matrix fun i j ↦ ?_
  rw [differentiableWithinAt_univ]
  fin_cases i <;> fin_cases j
  · exact P.differentiableAt_diagFun hw
  · exact (P.swap.differentiableAt_offFun hw).const_mul _
  · exact (P.differentiableAt_offFun hw).const_mul _
  · exact P.swap.differentiableAt_diagFun hw

/-- The matrix of hypergeometric functions has determinant one. -/
theorem det_hgMat {w : ℂ} (hw : ‖w‖ < 1) : (P.hgMat w).det = 1 := by
  have hd : DifferentiableOn ℂ (fun w ↦ (P.hgMat w).det) (ball 0 1) := fun w hw ↦
    ((ModelRHP.differentiable_det _).comp w (P.differentiableAt_hgMat
      (mem_ball_zero_iff.1 hw))).differentiableWithinAt
  have h1 : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → deriv (fun w ↦ (P.hgMat w).det) w = 0 := by
    intro w hw hw0
    have h := P.hasDerivAt_hgMat (mem_ball_zero_iff.1 hw) hw0
    refine HasDerivAt.deriv ?_
    simp only [Matrix.det_fin_two]
    refine (((h.matrix_apply 0 0).mul (h.matrix_apply 1 1)).sub
      ((h.matrix_apply 0 1).mul (h.matrix_apply 1 0))).congr_deriv ?_
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, A₁]
    ring
  have h2 : ∀ w ∈ ball (0 : ℂ) 1, deriv (fun w ↦ (P.hgMat w).det) w = 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      have hc : ContinuousAt (deriv fun w ↦ (P.hgMat w).det) 0 :=
        ((hd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hw)).continuousAt
      refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw)]
        with z hz0 hz
      exact (h1 z hz hz0).symm
    · exact h1 w hw hw0
  have h3 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected hd h2
    (mem_ball_zero_iff.2 hw) (mem_ball_self one_pos)
  simpa [hgMat_zero] using h3

end HGData

/-- **The local form at a singular point.** If `R` and `S` are traceless and `det R = - x²` with
`2 x` not an integer, then `dY / dw = (R / w + S / (w - 1)) Y` has a solution `H w * w ^ (x σ₃)`
with `H` holomorphic and invertible on the unit disk. -/
theorem exists_frobenius {R S : Matrix (Fin 2) (Fin 2) ℂ} {x : ℂ} (hR : R.trace = 0)
    (hS : S.trace = 0) (hd : R.det = -x ^ 2) (hx : ∀ k : ℤ, 2 * x ≠ k) :
    ∃ H : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ H w) ∧
      (∀ w ∈ ball (0 : ℂ) 1, (H w).det ≠ 0) ∧ ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 →
        HasDerivAt H (w⁻¹ • (R * H w - H w * diagPM x) + ((w - 1)⁻¹ • S) * H w) w := by
  have h0 : x ≠ 0 := fun h ↦ hx 0 (by simp [h])
  obtain ⟨T, hT, hRT⟩ := exists_diagonalize hR hd h0
  have hu : IsUnit T.det := hT.isUnit
  obtain ⟨P, hP, hPS⟩ := HGData.exists_A₁_eq (T⁻¹ * S * T) (by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul,
      hS]) hx
  refine ⟨fun w ↦ T * P.hgMat w, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw hw0 ↦ ?_⟩
  · exact (P.differentiableAt_hgMat (mem_ball_zero_iff.1 hw)).const_mul T
  · rw [Matrix.det_mul, P.det_hgMat (mem_ball_zero_iff.1 hw), mul_one]; exact hT
  · refine ((P.hasDerivAt_hgMat (mem_ball_zero_iff.1 hw) hw0).const_mul T).congr_deriv ?_
    have e1 : T * (T⁻¹ * S * T) = S * T := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [hP, hPS, ← diagPM, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub,
      ← Matrix.mul_assoc T, ← hRT, ← Matrix.mul_assoc T (_ * _), e1]
    simp only [Matrix.mul_assoc, Matrix.smul_mul]

end RiemannHilbert
