module

public import LocalParametrices.Model.PainleveXXXIV

/-!
# The Lax pair and the Painlevé XXXIV equation

For a family of solutions of the Painlevé XXXIV model problem which is holomorphic in `s`, with an
expansion `Ψ R⁻¹ = 1 + Ψ₁ / ζ + Ψ₂ / ζ² + O(ζ⁻³)` which is locally uniform in `s`, this file proves

* `p34_lax_zeta`, `p34_lax_s`: `∂_ζ Ψ = A Ψ` and `∂_s Ψ = B Ψ`, with `A` and `B` explicit in terms
  of `Ψ₁ = [[p, iq], [r, -p]]` and of the residue `[[a, -iu], [d, -a]]` of `A` at the origin;
* `p34_det_residue`: `a² - i u d = α² / 4`;
* `hasDerivAt_p34q`, `p34p_eq`, `hasDerivAt_p34u`, `hasDerivAt_p34a`: the relations
  `q' = u + s/2`, `p = (q² - q') / 2`, `u' = 2 (a + q u)`, `a' = i d - 2 p u`;
* `p34_equation`: `2 u u'' - (u')² = 8 u³ + 4 s u² - α²`, and
  `u'' = ((u')² - α²) / (2u) + 4u² + 2su` where `u ≠ 0`.

The entry which the chapter calls `c` is called `d` here.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {α b κ c s : ℂ} {U : Set ℂ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-! ### The functions of `s` -/

/-- `p = (Ψ₁)₁₁`. -/
def p34p (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ := C 1 s 0 0

/-- `q = -i (Ψ₁)₁₂`. -/
noncomputable def p34q (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ := -I * C 1 s 0 1

/-- The leading coefficient of `A` and `B`. -/
noncomputable def p34Lead : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; -I, 0]

/-- The constant term of `A`. -/
noncomputable def p34A₀ (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![p34q C s, I; 2 * I * p34p C s - I * s / 2, -p34q C s]

/-- The constant term of `B`. -/
noncomputable def p34B₀ (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![p34q C s, I; 2 * I * p34p C s, -p34q C s]

/-- The residue of `A` at the origin, in terms of the expansion at infinity. -/
noncomputable def p34Res (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(1 / 4), I * s / 2; 0, 1 / 4] + (C 1 s * !![0, I; -I * s / 2, 0] + C 2 s * p34Lead) -
    (p34Lead * C 2 s + p34A₀ C s * C 1 s)

/-- `u = i (A₋₁)₁₂`. -/
noncomputable def p34u (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ := I * p34Res C s 0 1

/-- `a = (A₋₁)₁₁`. -/
noncomputable def p34a (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ := p34Res C s 0 0

/-- `d = (A₋₁)₂₁`. -/
noncomputable def p34d (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ := p34Res C s 1 0

/-- The matrix `A` of `∂_ζ Ψ = A Ψ`. -/
noncomputable def p34A (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := ζ • p34Lead + p34A₀ C s + ζ⁻¹ • p34Res C s

/-- The matrix `B` of `∂_s Ψ = B Ψ`. -/
noncomputable def p34B (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := ζ • p34Lead + p34B₀ C s

/-- A family of solutions, with an expansion to the order `ζ⁻²`. -/
abbrev IsP34Family (α b κ c : ℂ) (U : Set ℂ) (Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsSolutionFamily (p34RHP α b κ c) (p34JumpData α b) U 3 Ψ C

/-! ### The singularity at the origin -/

/-- The logarithmic derivative of the local form has a simple pole, whose residue has trace zero and
determinant `-α²/4`. -/
theorem p34Local_pole (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re) :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℂ) (Λ : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      K 1 1 = -K 0 0 ∧ K.det = -(α / 2) ^ 2 ∧
      (∀ ζ ∈ (p34JumpData α b).contourᶜ, HasDerivAt (p34Local α b κ c)
        (((ζ - 0)⁻¹ • K + Λ ζ) * p34Local α b κ c ζ) ζ) ∧
      Λ =O[𝓝[(p34JumpData α b).contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
  by_cases h : κ = 0 ∨ α = 0
  · refine ⟨!![α / 2, κ; 0, -(α / 2)], 0, by simp, by simp [Matrix.det_fin_two]; ring,
      fun ζ hζ ↦ ?_, isBigO_zero _ _⟩
    refine (p34Local_hasDerivAt hζ).congr_deriv ?_
    have : κ * exp (α * log ζ) = κ := by rcases h with rfl | rfl <;> simp
    rw [this, sub_zero, Pi.zero_apply, add_zero]
  · obtain ⟨h1, h2⟩ := not_or.1 h
    have h3 := (hκ.resolve_left h1).resolve_left h2
    refine ⟨!![α / 2, 0; 0, -(α / 2)], fun ζ ↦ !![0, κ * ζ ^ (α - 1); 0, 0], by simp,
      by simp [Matrix.det_fin_two]; ring, fun ζ hζ ↦ ?_, ?_⟩
    · have h0 := slitPlane_ne_zero (p34_mem_slitPlane hζ)
      refine (p34Local_hasDerivAt hζ).congr_deriv ?_
      congr 1
      have e : ζ ^ (α - 1) = ζ⁻¹ * exp (α * log ζ) := by
        rw [cpow_sub _ _ h0, cpow_one, cpow_def_of_ne_zero h0, mul_comm (log ζ)]; field_simp
      change _ = (ζ - 0)⁻¹ • _ + !![0, κ * ζ ^ (α - 1); 0, 0]
      rw [e, sub_zero]
      ext i j
      fin_cases i <;> fin_cases j <;> simp; ring
    · refine isBigO_matrix fun i j ↦ ?_
      have key : (fun ζ : ℂ ↦ κ * ζ ^ (α - 1)) =O[𝓝[(p34JumpData α b).contourᶜ] 0]
          fun _ ↦ (1 : ℝ) := by
        refine IsBigO.const_mul_left (IsBigO.of_bound (Real.exp (π * |α.im|)) ?_) κ
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)]
          with ζ hζ hζ1
        have h0 := slitPlane_ne_zero (p34_mem_slitPlane hζ)
        rw [norm_cpow_of_ne_zero h0, norm_one, mul_one, div_eq_mul_inv, ← Real.exp_neg]
        have h4 : ‖ζ‖ ^ (α - 1).re ≤ 1 := Real.rpow_le_one (norm_nonneg _)
          (mem_ball_zero_iff.1 hζ1).le (by simpa using h3)
        have h5 : -(arg ζ * (α - 1).im) ≤ π * |α.im| := by
          rw [sub_im, one_im, sub_zero, ← neg_mul]
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_neg]
          gcongr
          exact abs_arg_le_pi ζ
        calc _ ≤ 1 * Real.exp (π * |α.im|) := by gcongr
          _ = _ := one_mul _
      match i, j with
      | 0, 0 => exact isBigO_zero _ _
      | 0, 1 => exact key
      | 1, 0 => exact isBigO_zero _ _
      | 1, 1 => exact isBigO_zero _ _

/-- `Ψ' Ψ⁻¹` has a simple pole at the origin. Its residue has trace zero and determinant
`-α²/4`. -/
theorem p34_exists_residue (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re)
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : (p34RHP α b κ c s).IsSolution Ψ) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X 1 1 = -X 0 0 ∧ X.det = -(α / 2) ^ 2 ∧
      (fun z ↦ deriv Ψ z * (Ψ z)⁻¹ - z⁻¹ • X) =O[𝓝[(p34JumpData α b).contourᶜ] 0]
        fun _ ↦ (1 : ℝ) := by
  obtain ⟨K, Λ, h1, h2, h3, h4⟩ := p34Local_pole (b := b) (c := c) hκ
  have hpl := p34_isPiecewiseLinear (α := α) (b := b)
  obtain ⟨T, hT, h⟩ := HasLocalForm.exists_residue (K := K) (Λ := Λ) hΨ.localBehavior
    hpl.isClosed.isOpen_compl (hpl.subset (by rw [p34_basePoints]; rfl)) hpl.dense_compl
    (.of_forall det_p34Local) (by
      filter_upwards [self_mem_nhdsWithin] with z hz using p34_det_eq_one hΨ z hz)
    (by filter_upwards [self_mem_nhdsWithin] with z hz using h3 z hz) h4
  have hu : IsUnit T.det := by rw [hT]; exact isUnit_one
  refine ⟨T * K * T⁻¹, ?_, ?_, by simpa using h⟩
  · have e : (T * K * T⁻¹).trace = K.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, h1] at e
    linear_combination e
  · rw [Matrix.det_mul, Matrix.det_mul, hT, Matrix.det_nonsing_inv, hT, Ring.inverse_one, h2]
    ring

/-! ### The Lax pair -/

theorem p34Q_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) (s : ℂ) :
    HasExpansion l N (coeff₃ p34Lead !![0, I; -I * s / 2, 0] !![-(1 / 4), I * s / 2; 0, 1 / 4])
      fun z ↦ (z ^ 1)⁻¹ • p34Q s z := by
  refine .of_laurent hl N (.of_forall fun z ↦ ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p34Q, p34Lead] <;> ring

theorem p34Qs_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) :
    HasExpansion l N (coeff₃ p34Lead !![0, I; 0, 0] 0) fun z ↦ (z ^ 1)⁻¹ • p34Qs z := by
  refine .of_laurent hl N (.of_forall fun z ↦ ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p34Qs, p34Lead]; ring

private theorem p34_commutator (h1 : C 1 s 1 1 = -C 1 s 0 0) (t : ℂ) :
    !![0, I; -I * t / 2, 0] + C 1 s * p34Lead - p34Lead * C 1 s =
      !![p34q C s, I; 2 * I * p34p C s - I * t / 2, -p34q C s] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [p34Lead, p34q, p34p, Matrix.mul_apply, Matrix.vecMul, dotProduct, h1] <;> ring

/-- The Lax equation in `ζ`, before the residue is known. -/
private theorem p34_lax_aux (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re) (h : IsP34Family α b κ c U Ψ C)
    (hU : IsOpen U) (hs : s ∈ U) :
    (p34Res C s 1 1 = -p34Res C s 0 0 ∧ (p34Res C s).det = -(α / 2) ^ 2) ∧
    ∀ ζ ∈ (p34JumpData α b).contourᶜ, HasDerivAt (Ψ s) (p34A C s ζ * Ψ s ζ) ζ := by
  have hR := p34_isLaxProblem (α := α) (b := b) (κ := κ) (c := c) hU
  obtain ⟨X, hX1, hX2, hX⟩ := p34_exists_residue hκ (h.isSolution s hs)
  have hpl := p34_isPiecewiseLinear (α := α) (b := b)
  have h0Γ : (0 : ℂ) ∈ (p34JumpData α b).contour := hpl.subset (by rw [p34_basePoints]; rfl)
  have h0 : C 0 s = 1 := h.coeff_zero hR hs
  have h1 := h.coeff_trace hR hs
  have hcomm := p34_commutator h1 s
  have hP : ∀ N, HasExpansion (cobounded ℂ ⊓ 𝓟 (p34JumpData α b).contourᶜ) N
      (coeff₃ p34Lead (p34A₀ C s) X)
      fun z ↦ (z ^ 1)⁻¹ • (z • p34Lead + p34A₀ C s + z⁻¹ • X) := fun N ↦
    .of_laurent inf_le_left N (.of_forall fun z ↦ rfl)
  have hlax : ∀ ζ ∈ (p34JumpData α b).contourᶜ,
      HasDerivAt (Ψ s) ((ζ • p34Lead + p34A₀ C s + ζ⁻¹ • X) * Ψ s ζ) ζ := by
    refine h.lax_z (d := 1) hR hs (P := fun ζ ↦ ζ • p34Lead + p34A₀ C s + ζ⁻¹ • X) ?_ ?_
      (hP _) (p34Q_expansion inf_le_left _ s) (by norm_num) ?_
    · rw [p34_basePoints]
      intro ζ hζ
      have : DifferentiableAt ℂ (fun ζ : ℂ ↦ ζ⁻¹) ζ := differentiableAt_inv hζ
      exact ((((differentiableAt_id.smul_const _).add_const _).add
        (this.smul_const X))).differentiableWithinAt
    · intro w hw
      obtain rfl : w = 0 := by rwa [p34_basePoints] at hw
      have : (𝓝[(p34JumpData α b).contourᶜ] (0 : ℂ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (hpl.dense_compl 0)
      have h2 : ContinuousAt (fun ζ : ℂ ↦ ζ • p34Lead + p34A₀ C s) 0 := by fun_prop
      refine .of_isBigO_one h0Γ ((hX.sub
        ((h2.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ)).congr_left fun z ↦ ?_)
      abel
    · intro k hk
      match k with
      | 0 => rw [defectCoeff_zero, h0]; simp [coeff₃]
      | 1 =>
        rw [defectCoeff_one, h0]
        simp only [coeff₃, derivCoeff, Matrix.one_mul, Matrix.mul_one, p34A₀, ← hcomm]
        abel
  have hres : X = p34Res C s := by
    have h2 := h.coeff_z (d := 1) hR hs (hP _) (p34Q_expansion inf_le_left _ s) hlax 2
      (by norm_num)
    rw [defectCoeff_two, h0] at h2
    simp only [coeff₃, derivCoeff, Matrix.one_mul, Matrix.mul_one, CharP.cast_eq_zero, neg_zero,
      zero_smul, zero_add] at h2
    rw [p34Res, ← sub_eq_zero, ← neg_eq_zero, ← h2]
    abel
  rw [← hres]
  refine ⟨⟨hX1, hX2⟩, fun ζ hζ ↦ ?_⟩
  rw [p34A, ← hres]
  exact hlax ζ hζ

/-- **The Lax equation in `ζ`**: `∂_ζ Ψ = A Ψ`. -/
theorem p34_lax_zeta (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re) (h : IsP34Family α b κ c U Ψ C)
    (hU : IsOpen U) (hs : s ∈ U) :
    ∀ ζ ∈ (p34JumpData α b).contourᶜ, HasDerivAt (Ψ s) (p34A C s ζ * Ψ s ζ) ζ :=
  (p34_lax_aux hκ h hU hs).2

/-- The residue is `[[a, -iu], [d, -a]]`. -/
theorem p34Res_eq (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re) (h : IsP34Family α b κ c U Ψ C)
    (hU : IsOpen U) (hs : s ∈ U) :
    p34Res C s = !![p34a C s, -I * p34u C s; p34d C s, -p34a C s] := by
  have h1 := (p34_lax_aux hκ h hU hs).1.1
  ext i j
  match i, j with
  | 0, 0 => rfl
  | 0, 1 =>
    change p34Res C s 0 1 = -I * (I * p34Res C s 0 1)
    linear_combination p34Res C s 0 1 * I_sq
  | 1, 0 => rfl
  | 1, 1 => exact h1

/-- The determinant of the residue: `-a² + i u d = -α²/4`. -/
theorem p34_det_residue (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re) (h : IsP34Family α b κ c U Ψ C)
    (hU : IsOpen U) (hs : s ∈ U) :
    -p34a C s ^ 2 + I * p34u C s * p34d C s = -α ^ 2 / 4 := by
  have h1 := (p34_lax_aux hκ h hU hs).1.2
  rw [p34Res_eq hκ h hU hs, Matrix.det_fin_two_of] at h1
  linear_combination h1

/-- **The Lax equation in `s`**: `∂_s Ψ = B Ψ`. -/
theorem p34_lax_s (h : IsP34Family α b κ c U Ψ C) (hU : IsOpen U) (hs : s ∈ U) :
    ∀ ζ ∈ (p34JumpData α b).contourᶜ, HasDerivAt (fun s ↦ Ψ s ζ) (p34B C s ζ * Ψ s ζ) s := by
  have hR := p34_isLaxProblem (α := α) (b := b) (κ := κ) (c := c) hU
  have h0 : C 0 s = 1 := h.coeff_zero hR hs
  have hcomm := p34_commutator (h.coeff_trace hR hs) 0
  refine h.lax_s (d := 1) (p := coeff₃ p34Lead (p34B₀ C s) 0) hR (fun _ _ ↦ rfl) hs
    (P := p34B C s) ?_
    (.of_laurent inf_le_left _ (.of_forall fun z ↦ by rw [p34B, smul_zero, add_zero]))
    (p34Qs_expansion inf_le_left _) (by norm_num) ?_
  · unfold p34B; fun_prop
  · intro k hk
    match k with
    | 0 => rw [defectCoeff_zero, h0]; simp [coeff₃]
    | 1 =>
      rw [defectCoeff_one, h0, h.deriv_coeff_zero hR hs]
      simp only [mul_zero, zero_div, sub_zero] at hcomm
      simp only [coeff₃, Matrix.one_mul, Matrix.mul_one, p34B₀, ← hcomm]
      abel

/-! ### The equations in `s` -/

/-- `u = q² - 2p - s/2`. -/
theorem p34u_eq (h : IsP34Family α b κ c U Ψ C) (hU : IsOpen U) (hs : s ∈ U) :
    p34u C s = p34q C s ^ 2 - 2 * p34p C s - s / 2 := by
  have hR := p34_isLaxProblem (α := α) (b := b) (κ := κ) (c := c) hU
  have h1 := h.coeff_trace hR hs
  simp only [p34u, p34Res, p34A₀, p34Lead, p34q, p34p, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h1]
  linear_combination (s / 2 + 2 * C 1 s 0 0) * I_sq

/-- `q' = q² - 2p`. -/
private theorem hasDerivAt_p34q_aux (h : IsP34Family α b κ c U Ψ C) (hU : IsOpen U) (hs : s ∈ U) :
    HasDerivAt (p34q C) (p34q C s ^ 2 - 2 * p34p C s) s := by
  have hR := p34_isLaxProblem (α := α) (b := b) (κ := κ) (c := c) hU
  have h0 : C 0 s = 1 := h.coeff_zero hR hs
  have h1 := h.coeff_trace hR hs
  have hd : HasDerivAt (fun s ↦ C 1 s 0 1) (deriv (C 1) s 0 1) s :=
    hasDerivAt_entry (h.differentiableAt_coeff hR hs (k := 1) (by norm_num)).hasDerivAt 0 1
  have h2 := h.coeff_s (d := 1) (P := p34B C s) (p := coeff₃ p34Lead (p34B₀ C s) 0) hR hs
    (.of_laurent inf_le_left _ (.of_forall fun z ↦ by rw [p34B, smul_zero, add_zero]))
    (p34Qs_expansion inf_le_left _) (p34_lax_s h hU hs) 2 (by norm_num)
  rw [defectCoeff_two, h0] at h2
  have h3 := congrFun (congrFun h2 0) 1
  simp only [coeff₃, p34B₀, p34Lead, p34q, p34p, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply, h1] at h3
  refine (hd.const_mul (-I)).congr_deriv ?_
  simp only [p34q, p34p]
  linear_combination (-I) * h3 + 2 * C 1 s 0 0 * I_sq

/-- `q' = u + s/2`. -/
theorem hasDerivAt_p34q (h : IsP34Family α b κ c U Ψ C) (hU : IsOpen U) (hs : s ∈ U) :
    HasDerivAt (p34q C) (p34u C s + s / 2) s :=
  (hasDerivAt_p34q_aux h hU hs).congr_deriv (by rw [p34u_eq h hU hs]; ring)

/-- `p = (q² - q') / 2`. -/
theorem p34p_eq (h : IsP34Family α b κ c U Ψ C) (hU : IsOpen U) (hs : s ∈ U) :
    p34p C s = (p34q C s ^ 2 - deriv (p34q C) s) / 2 := by
  rw [(hasDerivAt_p34q_aux h hU hs).deriv]; ring

/-- The residue satisfies `(A₋₁)' = B₀ A₋₁ - A₋₁ B₀`. -/
theorem hasDerivAt_p34Res (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re) (h : IsP34Family α b κ c U Ψ C)
    (hU : IsOpen U) (hs : s ∈ U) :
    HasDerivAt (p34Res C) (p34B₀ C s * p34Res C s - p34Res C s * p34B₀ C s) s := by
  have hR := p34_isLaxProblem (α := α) (b := b) (κ := κ) (c := c) hU
  have := hR.neBot hs
  have hB : ∀ z, HasDerivAt (p34B C s) p34Lead z := fun z ↦ by
    exact (((hasDerivAt_id z).smul_const p34Lead).add_const (p34B₀ C s)).congr_deriv
      (one_smul _ _)
  have h1 := h.compatibility hR hs (A := p34A C) (B := p34B C s)
    (fun s hs ↦ p34_lax_zeta hκ h hU hs) (p34_lax_s h hU hs) fun z ↦ (hB z).differentiableAt
  refine (hasDerivAt_of_laurent (l := cobounded ℂ ⊓ 𝓟 (p34JumpData α b).contourᶜ)
    inf_le_left (X := p34A₀ C) (Y := p34Res C)
    (X' := p34Lead + (p34Lead * p34Res C s - p34Res C s * p34Lead) +
      (p34B₀ C s * p34A₀ C s - p34A₀ C s * p34B₀ C s)) ?_).2
  have hoff : ∀ᶠ ζ in cobounded ℂ ⊓ 𝓟 (p34JumpData α b).contourᶜ, ζ ≠ 0 := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
    exact slitPlane_ne_zero (p34_mem_slitPlane hζ)
  filter_upwards [h1, hoff] with ζ hζ h0
  have e : (p34Lead * p34A₀ C s - p34A₀ C s * p34Lead) +
      (p34B₀ C s * p34Lead - p34Lead * p34B₀ C s) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p34Lead, p34A₀, p34B₀]; ring
  have h2 := hζ.sub (hasDerivAt_const s (ζ • p34Lead))
  refine (h2.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [p34A, Pi.sub_apply]; abel
  · rw [(hB ζ).deriv, sub_zero, p34A, p34B]
    have e2 : p34Lead + (ζ • p34Lead + p34B₀ C s) * (ζ • p34Lead + p34A₀ C s + ζ⁻¹ • p34Res C s) -
        (ζ • p34Lead + p34A₀ C s + ζ⁻¹ • p34Res C s) * (ζ • p34Lead + p34B₀ C s) =
        p34Lead + ζ • ((p34Lead * p34A₀ C s - p34A₀ C s * p34Lead) +
          (p34B₀ C s * p34Lead - p34Lead * p34B₀ C s)) +
        (ζ * ζ⁻¹) • (p34Lead * p34Res C s - p34Res C s * p34Lead) +
        (p34B₀ C s * p34A₀ C s - p34A₀ C s * p34B₀ C s) +
        ζ⁻¹ • (p34B₀ C s * p34Res C s - p34Res C s * p34B₀ C s) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      module
    rw [e2, e, smul_zero, add_zero, mul_inv_cancel₀ h0, one_smul]

/-- `u' = 2 (a + q u)`. -/
theorem hasDerivAt_p34u (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re) (h : IsP34Family α b κ c U Ψ C)
    (hU : IsOpen U) (hs : s ∈ U) :
    HasDerivAt (p34u C) (2 * (p34a C s + p34q C s * p34u C s)) s := by
  refine ((hasDerivAt_entry (hasDerivAt_p34Res hκ h hU hs) 0 1).const_mul I).congr_deriv ?_
  rw [p34Res_eq hκ h hU hs]
  simp [p34B₀]
  linear_combination (-2 * p34a C s - 2 * p34q C s * p34u C s) * I_sq

/-- `a' = i d - 2 p u`. -/
theorem hasDerivAt_p34a (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re) (h : IsP34Family α b κ c U Ψ C)
    (hU : IsOpen U) (hs : s ∈ U) :
    HasDerivAt (p34a C) (I * p34d C s - 2 * p34p C s * p34u C s) s := by
  refine (hasDerivAt_entry (hasDerivAt_p34Res hκ h hU hs) 0 0).congr_deriv ?_
  rw [p34Res_eq hκ h hU hs]
  simp [p34B₀]
  linear_combination (2 * p34p C s * p34u C s) * I_sq

/-- The first derivative of `u`, as a function near `s`, is differentiable. -/
theorem hasDerivAt_deriv_p34u (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re) (h : IsP34Family α b κ c U Ψ C)
    (hU : IsOpen U) (hs : s ∈ U) :
    HasDerivAt (deriv (p34u C)) (2 * (I * p34d C s - 2 * p34p C s * p34u C s +
      ((p34u C s + s / 2) * p34u C s +
        p34q C s * (2 * (p34a C s + p34q C s * p34u C s))))) s := by
  refine (((hasDerivAt_p34a hκ h hU hs).add ((hasDerivAt_p34q h hU hs).mul
    (hasDerivAt_p34u hκ h hU hs))).const_mul 2).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hs] with t ht using (hasDerivAt_p34u hκ h hU ht).deriv

/-- **The Painlevé XXXIV equation**, without denominators. -/
theorem p34_equation (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re) (h : IsP34Family α b κ c U Ψ C)
    (hU : IsOpen U) (hs : s ∈ U) :
    2 * p34u C s * deriv (deriv (p34u C)) s - deriv (p34u C) s ^ 2 =
      8 * p34u C s ^ 3 + 4 * s * p34u C s ^ 2 - α ^ 2 := by
  rw [(hasDerivAt_deriv_p34u hκ h hU hs).deriv, (hasDerivAt_p34u hκ h hU hs).deriv]
  linear_combination 4 * p34_det_residue hκ h hU hs - 4 * p34u C s ^ 2 * p34u_eq h hU hs

/-- **The Painlevé XXXIV equation**, where `u ≠ 0`. -/
theorem p34_equation' (hκ : κ = 0 ∨ α = 0 ∨ 1 ≤ α.re) (h : IsP34Family α b κ c U Ψ C)
    (hU : IsOpen U) (hs : s ∈ U) (hu : p34u C s ≠ 0) :
    deriv (deriv (p34u C)) s = (deriv (p34u C) s ^ 2 - α ^ 2) / (2 * p34u C s) +
      4 * p34u C s ^ 2 + 2 * s * p34u C s := by
  have := p34_equation hκ h hU hs
  field_simp
  linear_combination this

end RiemannHilbert
