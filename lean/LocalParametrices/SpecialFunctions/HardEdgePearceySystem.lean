module

public import LocalParametrices.RiemannHilbert.Basic
public import LocalParametrices.SpecialFunctions.HardEdgePearceySeries
public import LocalParametrices.SpecialFunctions.SegmentEstimate

/-!
# The hard-edge Pearcey system at infinity

With `ζ = t ^ 3`, remove the factor `exp θ(t) t ^ (α - 1 - j)` from the derivative of order `j` of a
solution. The result is a solution of a linear system `IsHepSystem`. In the coordinates of the three
formal solutions the system is diagonal, up to a small perturbation.

* `IsHepSystem.hasDerivAt_coord`: the equations in these coordinates.
-/

@[expose] public section

open Filter Topology Set Complex
open scoped Matrix Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The cube roots of unity -/

/-- The cube root of unity `ω = exp (2 π i / 3)`. -/
noncomputable def hepOmega : ℂ := exp (2 * π * I / 3)

theorem hepOmega_eq : hepOmega = -(1 / 2) + (√3 / 2 : ℝ) * I := by
  have h1 : (2 * π * I / 3 : ℂ) = ((π - π / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [hepOmega, h1, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

theorem sqrt_three_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem hepOmega_sum : 1 + hepOmega + hepOmega ^ 2 = 0 := by
  rw [hepOmega_eq]; push_cast
  linear_combination (1 / 4) * I ^ 2 * sqrt_three_sq + 3 / 4 * I_sq

theorem hepOmega_pow_three : hepOmega ^ 3 = 1 := by
  linear_combination (hepOmega - 1) * hepOmega_sum

/-- The numbers `ω ^ (2 k)`. -/
noncomputable def hepRoot : Fin 3 → ℂ := ![1, hepOmega ^ 2, hepOmega]

theorem hepRoot_pow_three (k : Fin 3) : hepRoot k ^ 3 = 1 := by
  have h := hepOmega_pow_three
  fin_cases k
  · change (1 : ℂ) ^ 3 = 1; norm_num
  · change (hepOmega ^ 2) ^ 3 = 1; linear_combination (hepOmega ^ 3 + 1) * h
  · exact h

theorem norm_hepRoot (k : Fin 3) : ‖hepRoot k‖ = 1 := by
  have h := congrArg norm (hepRoot_pow_three k)
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h

/-! ### The formal solutions -/

/-- The normalized formal solutions, `x = 1 / t`. -/
noncomputable def hepH (σ α : ℂ) (S : Polynomial ℂ) (u : ℂ) (j : ℕ) (x : ℂ) : ℂ :=
  u ^ j * (hepS σ α S j).eval (u * x)

/-- The difference of the derivatives of the exponents `θ_k` and `θ_0`. -/
noncomputable def hepMu (σ u t : ℂ) : ℂ := 3 * t * (1 - u) + σ * (u ^ 2 - 1)

variable {σ α : ℂ} {S : Polynomial ℂ}

theorem hasDerivAt_hepH {u : ℂ} (hu : u ^ 3 = 1) (j : ℕ) {t : ℂ} (ht : t ≠ 0) :
    HasDerivAt (fun t ↦ hepH σ α S u j t⁻¹) (-3 * t * hepH σ α S u (j + 1) t⁻¹ +
      (3 * t - σ - (α - 1 - j) * t⁻¹ - hepMu σ u t) * hepH σ α S u j t⁻¹) t := by
  have h1 := (((hepS σ α S j).hasDerivAt (u * t⁻¹)).comp t
    ((hasDerivAt_inv ht).const_mul u)).const_mul (u ^ j)
  refine h1.congr_deriv ?_
  have h2 : (-(t ^ 2)⁻¹ : ℂ) = -(t⁻¹) ^ 2 := by rw [inv_pow]
  have h3 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  rw [hepH, hepH, hepMu, h2]
  simp only [hepS, hepT, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  generalize Polynomial.eval (u * t⁻¹) (Polynomial.derivative (hepS σ α S j)) = P'
  generalize Polynomial.eval (u * t⁻¹) (hepS σ α S j) = P
  generalize t⁻¹ = s at h3 ⊢
  linear_combination (u ^ j * (-σ * u ^ 2 * P - (α - 1 - j) * s * P + u * s ^ 2 * P')) * h3 +
    (u ^ j * t * s * (-(α - 1 - j) * s * P + u * s ^ 2 * P')) * hu

theorem hepH_three {u : ℂ} (hu : u ^ 3 = 1) (x : ℂ) : hepH σ α S u 3 x =
    hepH σ α S u 0 x - σ * x * hepH σ α S u 1 x + (2 - α) * x ^ 2 * hepH σ α S u 2 x +
      (hepOp σ α S).eval (u * x) := by
  have h1 : (hepOp σ α S).eval (u * x) = (hepS σ α S 3).eval (u * x) - (hepS σ α S 0).eval (u * x) +
      σ * (u * x * (hepS σ α S 1).eval (u * x)) -
      (2 - α) * ((u * x) ^ 2 * (hepS σ α S 2).eval (u * x)) := by
    simp only [hepOp, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    rfl
  rw [h1]
  simp only [hepH]
  linear_combination (hepS σ α S 3).eval (u * x) * hu

/-- The matrix of the formal solutions. -/
noncomputable def hepG0 (σ α : ℂ) (S : Polynomial ℂ) (x : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  .of fun j k ↦ hepH σ α S (hepRoot k) j x

theorem differentiable_hepG0 : Differentiable ℂ (hepG0 σ α S) := by
  refine differentiable_pi.2 fun j ↦ differentiable_pi.2 fun k ↦ ?_
  have h1 : Differentiable ℂ fun x ↦ (hepS σ α S j).eval (hepRoot k * x) :=
    (hepS σ α S j).differentiable.comp (differentiable_id.const_mul _)
  exact h1.const_mul _

theorem hepS_eval_zero (j : ℕ) : (hepS σ α S j).eval 0 = S.coeff 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  induction j with
  | zero => rfl
  | succ j ih => rw [hepS, coeff_hepT_zero, ih]

theorem isUnit_det_hepG0 (h : S.coeff 0 = 1) : (hepG0 σ α S 0).det ≠ 0 := by
  have h1 : hepG0 σ α S 0 = !![1, 1, 1; 1, hepOmega ^ 2, hepOmega; 1, hepOmega, hepOmega ^ 2] := by
    have h3 := hepOmega_pow_three
    ext j k
    simp only [hepG0, Matrix.of_apply, hepH, mul_zero, hepS_eval_zero, h, mul_one]
    fin_cases j <;> fin_cases k <;> simp [hepRoot]
    linear_combination hepOmega * h3
  have h3 := hepOmega_pow_three
  have h2 : (hepG0 σ α S 0).det = 3 * (hepOmega - hepOmega ^ 2) := by
    rw [h1, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination hepOmega * h3
  intro h4
  rw [h2] at h4
  have h5 : (3 : ℂ) = 0 := by
    linear_combination -(hepOmega - hepOmega ^ 2) / 3 * h4 + (hepOmega - 2) * h3 + hepOmega_sum
  norm_num at h5

/-! ### The system -/

/-- The equations for the normalized derivatives of a solution. -/
structure IsHepSystem (σ α : ℂ) (q : ℕ → ℂ → ℂ) (U : Set ℂ) : Prop where
  hasDerivAt : ∀ t ∈ U, ∀ j, HasDerivAt (q j)
    (-3 * t * q (j + 1) t + (3 * t - σ - (α - 1 - j) * t⁻¹) * q j t) t
  three : ∀ t ∈ U, q 3 t = q 0 t - σ * t⁻¹ * q 1 t + (2 - α) * t⁻¹ ^ 2 * q 2 t

/-- The coordinates of a solution with respect to the formal solutions. -/
noncomputable def hepCoord (σ α : ℂ) (S : Polynomial ℂ) (q : ℕ → ℂ → ℂ) (t : ℂ) : Fin 3 → ℂ :=
  (hepG0 σ α S t⁻¹)⁻¹ *ᵥ fun j ↦ q j t

variable {q : ℕ → ℂ → ℂ} {U : Set ℂ} {t : ℂ}

theorem hepG0_mulVec_coord (h : (hepG0 σ α S t⁻¹).det ≠ 0) (j : Fin 3) :
    ∑ k, hepH σ α S (hepRoot k) j t⁻¹ * hepCoord σ α S q t k = q j t := by
  have h1 : hepG0 σ α S t⁻¹ *ᵥ hepCoord σ α S q t = fun j : Fin 3 ↦ q j t := by
    rw [hepCoord, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h),
      Matrix.one_mulVec]
  exact congrFun h1 j

theorem IsHepSystem.hasDerivAt_coord (hq : IsHepSystem σ α q U) (ht : t ∈ U) (ht0 : t ≠ 0)
    (h : (hepG0 σ α S t⁻¹).det ≠ 0) (k : Fin 3) : HasDerivAt (fun t ↦ hepCoord σ α S q t k)
      (hepMu σ (hepRoot k) t * hepCoord σ α S q t k + 3 * t * (hepG0 σ α S t⁻¹)⁻¹ k 2 *
        ∑ m, (hepOp σ α S).eval (hepRoot m * t⁻¹) * hepCoord σ α S q t m) t := by
  have hG : DifferentiableAt ℂ (fun t ↦ hepG0 σ α S t⁻¹) t :=
    (differentiable_hepG0 _).comp t (differentiableAt_inv ht0)
  have hdet : DifferentiableAt ℂ (fun t ↦ (hepG0 σ α S t⁻¹).det) t :=
    (ModelRHP.differentiable_det _).comp t hG
  have hinv : DifferentiableAt ℂ (fun t ↦ (hepG0 σ α S t⁻¹)⁻¹) t := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hdet.inv h).smul ((ModelRHP.differentiable_adjugate _).comp t hG)
  have hX : ∀ k, DifferentiableAt ℂ (fun t ↦ hepCoord σ α S q t k) t := fun k ↦ by
    simp only [hepCoord, Matrix.mulVec, dotProduct]
    refine DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.mul ?_
      (hq.hasDerivAt t ht j).differentiableAt
    exact differentiableAt_pi.1 (differentiableAt_pi.1 hinv k) j
  set X' : Fin 3 → ℂ := fun k ↦ deriv (fun t ↦ hepCoord σ α S q t k) t
  set Q := ∑ m, (hepOp σ α S).eval (hepRoot m * t⁻¹) * hepCoord σ α S q t m
  have hev : ∀ᶠ s in 𝓝 t, (hepG0 σ α S s⁻¹).det ≠ 0 := hdet.continuousAt.eventually_ne h
  have key : ∀ j : Fin 3, ∑ k, hepH σ α S (hepRoot k) j t⁻¹ *
      (X' k - hepMu σ (hepRoot k) t * hepCoord σ α S q t k) =
        if j = 2 then 3 * t * Q else 0 := by
    intro j
    have h1 : HasDerivAt (fun s ↦ ∑ k, hepH σ α S (hepRoot k) j s⁻¹ * hepCoord σ α S q s k)
        (∑ k, ((-3 * t * hepH σ α S (hepRoot k) (j + 1) t⁻¹ + (3 * t - σ - (α - 1 - j) * t⁻¹ -
          hepMu σ (hepRoot k) t) * hepH σ α S (hepRoot k) j t⁻¹) * hepCoord σ α S q t k +
            hepH σ α S (hepRoot k) j t⁻¹ * X' k)) t :=
      HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_hepH (hepRoot_pow_three k) j ht0).mul
        (hX k).hasDerivAt
    have h2 : (fun s ↦ ∑ k, hepH σ α S (hepRoot k) j s⁻¹ * hepCoord σ α S q s k) =ᶠ[𝓝 t] q j :=
      hev.mono fun s hs ↦ hepG0_mulVec_coord hs j
    have h3 := h1.unique ((hq.hasDerivAt t ht j).congr_of_eventuallyEq h2)
    have h4 := hepG0_mulVec_coord (q := q) h j
    have h5 : ∑ k, hepH σ α S (hepRoot k) (j + 1) t⁻¹ * hepCoord σ α S q t k =
        q (j + 1) t + if j = 2 then Q else 0 := by
      fin_cases j
      · simpa using hepG0_mulVec_coord (q := q) h 1
      · simpa using hepG0_mulVec_coord (q := q) h 2
      · have a0 := hepG0_mulVec_coord (q := q) h 0
        have a1 := hepG0_mulVec_coord (q := q) h 1
        have a2 := hepG0_mulVec_coord (q := q) h 2
        have a3 := hq.three t ht
        simp only [Fin.sum_univ_three] at a0 a1 a2
        change ∑ k, hepH σ α S (hepRoot k) 3 t⁻¹ * hepCoord σ α S q t k = q 3 t + Q
        simp only [Q, Fin.sum_univ_three, hepH_three (hepRoot_pow_three _), a3]
        change _ = q ((0 : Fin 3) : ℕ) t - σ * t⁻¹ * q ((1 : Fin 3) : ℕ) t +
          (2 - α) * t⁻¹ ^ 2 * q ((2 : Fin 3) : ℕ) t + _
        rw [← a0, ← a1, ← a2]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
        ring
    have h6 : (if j = 2 then 3 * t * Q else 0) = 3 * t * (if j = 2 then Q else 0) := by
      split_ifs <;> simp
    rw [h6]
    simp only [Fin.sum_univ_three] at h3 h4 h5 ⊢
    linear_combination h3 + 3 * t * h5 - (3 * t - σ - (α - 1 - j) * t⁻¹) * h4
  have h7 : hepG0 σ α S t⁻¹ *ᵥ (fun k ↦ X' k - hepMu σ (hepRoot k) t * hepCoord σ α S q t k) =
      Pi.single 2 (3 * t * Q) := funext fun j ↦ by
    rw [Pi.single_apply]; exact key j
  have h8 := congrArg ((hepG0 σ α S t⁻¹)⁻¹ *ᵥ ·) h7
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h),
    Matrix.one_mulVec, Matrix.mulVec_single] at h8
  have h9 := congrFun h8 k
  refine (hX k).hasDerivAt.congr_deriv ?_
  simp only [Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op] at h9
  linear_combination h9

/-! ### Bounds for large `t` -/

theorem continuousAt_inv_hepG0 (h : S.coeff 0 = 1) :
    ContinuousAt (fun x ↦ (hepG0 σ α S x)⁻¹) 0 := by
  have hc : Continuous (hepG0 σ α S) := differentiable_hepG0.continuous
  have hd : ContinuousAt (fun x ↦ (hepG0 σ α S x).det) 0 :=
    (ModelRHP.differentiable_det.continuous.comp hc).continuousAt
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hd.inv₀ (isUnit_det_hepG0 h)).smul
    (ModelRHP.differentiable_adjugate.continuous.comp hc).continuousAt

/-- The bounds which are needed in the estimates. -/
structure HepBounds (σ α : ℂ) (S : Polynomial ℂ) (M : ℕ) (K : ℝ) (t : ℂ) : Prop where
  det_ne : (hepG0 σ α S t⁻¹).det ≠ 0
  norm_le : ∀ j k, ‖hepG0 σ α S t⁻¹ j k‖ ≤ K
  norm_inv_le : ∀ j k, ‖(hepG0 σ α S t⁻¹)⁻¹ j k‖ ≤ K
  norm_op_le : ∀ k, ‖(hepOp σ α S).eval (hepRoot k * t⁻¹)‖ ≤ K * (‖t‖⁻¹) ^ M

theorem exists_hepBounds {M : ℕ} (hS : IsHepSeries σ α M S) : ∃ K T : ℝ, 0 ≤ K ∧ 1 ≤ T ∧
    ∀ t : ℂ, T ≤ ‖t‖ → HepBounds σ α S M K t := by
  have hc : Continuous (hepG0 σ α S) := differentiable_hepG0.continuous
  have hd : ContinuousAt (fun x ↦ (hepG0 σ α S x).det) 0 :=
    (ModelRHP.differentiable_det.continuous.comp hc).continuousAt
  have h0 := isUnit_det_hepG0 (σ := σ) (α := α) hS.zero
  have hi := continuousAt_inv_hepG0 (σ := σ) (α := α) hS.zero
  obtain ⟨Q, hQ⟩ := hS.dvd
  set K₁ := ∑ j, ∑ k, (‖hepG0 σ α S 0 j k‖ + 1)
  set K₂ := ∑ j, ∑ k, (‖(hepG0 σ α S 0)⁻¹ j k‖ + 1)
  have e1 : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ j k, ‖hepG0 σ α S x j k‖ ≤ ‖hepG0 σ α S 0 j k‖ + 1 := by
    refine eventually_all.2 fun j ↦ eventually_all.2 fun k ↦ ?_
    have : ContinuousAt (fun x ↦ ‖hepG0 σ α S x j k‖) 0 :=
      ((continuous_apply k).comp ((continuous_apply j).comp hc)).norm.continuousAt
    exact this.eventually_le_const (lt_add_one _)
  have e2 : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ j k, ‖(hepG0 σ α S x)⁻¹ j k‖ ≤ ‖(hepG0 σ α S 0)⁻¹ j k‖ + 1 := by
    refine eventually_all.2 fun j ↦ eventually_all.2 fun k ↦ ?_
    have : ContinuousAt (fun x ↦ ‖(hepG0 σ α S x)⁻¹ j k‖) 0 :=
      (((continuous_apply k).comp (continuous_apply j)).continuousAt.comp hi).norm
    exact this.eventually_le_const (lt_add_one _)
  have e3 : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ k, ‖Q.eval (hepRoot k * x)‖ ≤ ‖Q.eval 0‖ + 1 := by
    refine eventually_all.2 fun k ↦ ?_
    have : ContinuousAt (fun x ↦ ‖Q.eval (hepRoot k * x)‖) 0 :=
      (Q.differentiable.continuous.comp (continuous_const.mul continuous_id)).norm.continuousAt
    refine this.eventually_le_const ?_
    simp only [mul_zero]; exact lt_add_one _
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hd.eventually_ne h0).and (e1.and (e2.and e3)))
  have p1 : ∀ j k, ‖hepG0 σ α S 0 j k‖ + 1 ≤ K₁ := fun j k ↦
    (Finset.single_le_sum (f := fun k ↦ ‖hepG0 σ α S 0 j k‖ + 1) (fun _ _ ↦ by positivity)
      (Finset.mem_univ k)).trans (Finset.single_le_sum
        (f := fun j ↦ ∑ k, (‖hepG0 σ α S 0 j k‖ + 1)) (fun _ _ ↦ by positivity)
        (Finset.mem_univ j))
  have p2 : ∀ j k, ‖(hepG0 σ α S 0)⁻¹ j k‖ + 1 ≤ K₂ := fun j k ↦
    (Finset.single_le_sum (f := fun k ↦ ‖(hepG0 σ α S 0)⁻¹ j k‖ + 1) (fun _ _ ↦ by positivity)
      (Finset.mem_univ k)).trans (Finset.single_le_sum
        (f := fun j ↦ ∑ k, (‖(hepG0 σ α S 0)⁻¹ j k‖ + 1)) (fun _ _ ↦ by positivity)
        (Finset.mem_univ j))
  have q1 : 0 ≤ K₁ := by positivity
  have q2 : 0 ≤ K₂ := by positivity
  have q3 := norm_nonneg (Q.eval 0)
  refine ⟨K₁ + K₂ + (‖Q.eval 0‖ + 1), max 1 (2 / ε), by positivity, le_max_left _ _,
    fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ ‖t‖ := (le_max_left _ _).trans ht
  have ht2 : ‖t⁻¹‖ < ε := by
    have h1 : 2 / ε ≤ ‖t‖ := (le_max_right _ _).trans ht
    rw [norm_inv, inv_lt_comm₀ (by linarith) hε]
    refine lt_of_lt_of_le ?_ h1
    rw [inv_eq_one_div]; gcongr; norm_num
  obtain ⟨a0, a1, a2, a3⟩ := hball (y := t⁻¹) (by simpa using ht2)
  refine ⟨a0, fun j k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_⟩
  · linarith [a1 j k, p1 j k]
  · linarith [a2 j k, p2 j k]
  · rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow,
      norm_mul, norm_hepRoot, one_mul, norm_inv, mul_comm]
    gcongr
    linarith [a3 k]

end RiemannHilbert
