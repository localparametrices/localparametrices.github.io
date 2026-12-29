module

public import LocalParametrices.Model.PainleveV
public import LocalParametrices.Model.PainleveIISymmetry

/-!
# The Lax pair of the Painlevé V model problem

For a family of solutions of the model problem which is holomorphic in `s`, with an expansion
`Ψ R⁻¹ = 1 + Ψ₁ / ζ + Ψ₂ / ζ² + O(ζ⁻³)` which is locally uniform in `s`, this file proves

* `IsPVFamily.lax_zeta`: `∂_ζ Ψ = A Ψ` with `A = (i s / 2) σ₃ + A₋₁ / (ζ + 1) + A₁ / (ζ - 1)`;
* `IsPVFamily.lax_s`: `∂_s Ψ = B Ψ` with `B = (i ζ / 2) σ₃ + B₀`;
* `IsPVFamily.det_ALeft`, `IsPVFamily.det_ARight`: `det A₋₁ = -α₁²` and `det A₁ = -α₂²`;
* `pvA_sum`, `pvB₀_eq`: `A₋₁ + A₁ = β σ₃ - (i s / 2) [σ₃, Ψ₁]` and `B₀ = -(i / 2) [σ₃, Ψ₁]`;
* `IsPVFamily.hasDerivAt_ALeft`, `IsPVFamily.hasDerivAt_ARight`: the equations in `s`,
  `A₋₁' = [B₀ - (i / 2) σ₃, A₋₁]` and `A₁' = [B₀ + (i / 2) σ₃, A₁]`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {q : PVParam} {s : ℂ} {U : Set ℂ} {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-! ### The functions of `s` -/

/-- The matrix `(i / 2) σ₃`. -/
noncomputable def pvLead : Matrix (Fin 2) (Fin 2) ℂ := !![I / 2, 0; 0, -(I / 2)]

/-- The matrix `β σ₃`. -/
def pvExp (β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![β, 0; 0, -β]

/-- The coefficient of `1 / ζ` in `A`, which is `A₋₁ + A₁`. -/
noncomputable def pvSum (β : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := pvExp β + s • (C 1 s * pvLead - pvLead * C 1 s)

/-- The coefficient of `1 / ζ²` in `A`, which is `A₁ - A₋₁`. -/
noncomputable def pvDiff (β : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -C 1 s + C 1 s * pvExp β + s • (C 2 s * pvLead - pvLead * C 2 s) - pvSum β C s * C 1 s

/-- The residue `A₋₁` of `A` at `-1`. -/
noncomputable def pvALeft (β : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (pvSum β C s - pvDiff β C s)

/-- The residue `A₁` of `A` at `1`. -/
noncomputable def pvARight (β : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (pvSum β C s + pvDiff β C s)

/-- The constant term of `B`. -/
noncomputable def pvB₀ (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := C 1 s * pvLead - pvLead * C 1 s

/-- The matrix `A` of `∂_ζ Ψ = A Ψ`. -/
noncomputable def pvA (β : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  s • pvLead + (ζ + 1)⁻¹ • pvALeft β C s + (ζ - 1)⁻¹ • pvARight β C s

/-- The matrix `B` of `∂_s Ψ = B Ψ`. -/
noncomputable def pvB (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := ζ • pvLead + pvB₀ C s

private theorem smul_sub_mul_eq (X : Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    s • (X * pvLead - pvLead * X) = -((I * s / 2) • (pauli₃ * X - X * pauli₃)) := by
  rw [Matrix.eta_fin_two X]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pvLead, pauli₃, -mul_eq_zero, -zero_eq_mul,
    mul_comm I] <;> ring

/-- `A₋₁ + A₁ = β σ₃ - (i s / 2) [σ₃, Ψ₁]`. -/
theorem pvA_sum (β : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    pvALeft β C s + pvARight β C s =
      β • pauli₃ - (I * s / 2) • (pauli₃ * C 1 s - C 1 s * pauli₃) := by
  have h1 : pvALeft β C s + pvARight β C s = pvSum β C s := by
    rw [pvALeft, pvARight, ← smul_add, sub_add_add_cancel, ← two_smul ℂ, smul_smul]; norm_num
  rw [h1, pvSum, smul_sub_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pvExp, pauli₃, sub_eq_add_neg]

/-- `B₀ = -(i / 2) [σ₃, Ψ₁]`. -/
theorem pvB₀_eq (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    pvB₀ C s = -(I / 2) • (pauli₃ * C 1 s - C 1 s * pauli₃) := by
  rw [pvB₀, Matrix.eta_fin_two (C 1 s)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pvLead, pauli₃] <;> ring

theorem pvSum_eq (β : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    pvALeft β C s + pvARight β C s = pvExp β + s • pvB₀ C s := by
  rw [pvALeft, pvARight, ← smul_add, sub_add_add_cancel, ← two_smul ℂ, smul_smul, pvSum, pvB₀]
  norm_num

theorem pvDiff_eq (β : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    pvARight β C s - pvALeft β C s = pvDiff β C s := by
  rw [pvALeft, pvARight, ← smul_sub, add_sub_sub_cancel, ← two_smul ℂ, smul_smul]; norm_num

private theorem half_add_sub_sub (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 / 2 : ℂ) • (X + Y - (Y - X)) = X := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

private theorem half_add_add_sub (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 / 2 : ℂ) • (X + Y + (Y - X)) = Y := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- A family of solutions, with an expansion with `N + 3` terms. The chapter has `N = 0`. -/
structure IsPVFamily (q : PVParam) (U : Set ℂ) (N : ℕ) (Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  isOpen : IsOpen U
  subset : U ⊆ pvSector
  re_α₁ : -(1 / 2) < q.α₁.re
  re_α₂ : -(1 / 2) < q.α₂.re
  family : IsSolutionFamily (pvRHP q) (pvJumpData q) U (N + 3) Ψ C

theorem ne_zero_of_mem_pvSector (h : s ∈ pvSector) : s ≠ 0 := by
  rintro rfl
  simp [pvSector] at h

/-! ### Expansions -/

theorem HasExpansion.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Filter ℂ}
    (hl : l ≤ cobounded ℂ) (N : ℕ) (x : E) :
    HasExpansion l N (fun k ↦ if k = 0 then x else 0) fun _ ↦ x :=
  .of_sum hl N 1 (fun k hk ↦ ite_eq_right (by omega)) (.of_forall fun z ↦ by simp)

theorem pvQ_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) (β s : ℂ) :
    HasExpansion l N (coeffs [s • pvLead, pvExp β]) fun z ↦ (z ^ 0)⁻¹ • pvQ β s z := by
  refine .of_list hl N 0 _ (.of_forall fun z _ ↦ ?_)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pvQ, pvLead, pvExp, coeffs, Finset.sum_range_succ] <;> ring

theorem pvQs_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) :
    HasExpansion l N (coeff₃ pvLead 0 0) fun z ↦ (z ^ 1)⁻¹ • pvQs z := by
  refine .of_laurent hl N (.of_forall fun z ↦ ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pvQs, pvLead] <;> ring

/-- The coefficients of `K + X / (ζ + 1) + Y / (ζ - 1)`. -/
def pvPole (K X Y : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if k = 0 then K else 0) + poleCoeff (-1) k • X + poleCoeff 1 k • Y

theorem pvPole_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ)
    (K X Y : Matrix (Fin 2) (Fin 2) ℂ) : HasExpansion l N (pvPole K X Y)
      fun z ↦ (z ^ 0)⁻¹ • (K + (z + 1)⁻¹ • X + (z - 1)⁻¹ • Y) := by
  have h1 := ((HasExpansion.const hl N K).add ((hasExpansion_inv_sub hl (-1) N).smul_const X)).add
    ((hasExpansion_inv_sub hl 1 N).smul_const Y)
  simp only [sub_neg_eq_add] at h1
  simp only [pow_zero, inv_one, one_smul]
  exact h1

theorem defectCoeff_zero_eq {n : Type*} [Fintype n] (p q c c' : ℕ → Matrix n n ℂ)
    (k : ℕ) : defectCoeff 0 p q c c' k = c' k + mulCoeff c q k - mulCoeff p c k := rfl

namespace IsPVFamily

variable (h : IsPVFamily q U N Ψ C)
include h

theorem isLaxProblem : IsLaxProblem (pvRHP q) (pvJumpData q) (pvJumpInf q) U (pvQ q.β)
    fun _ ↦ pvQs := pv_isLaxProblem h.isOpen h.subset

theorem ne_zero (hs : s ∈ U) : s ≠ 0 := ne_zero_of_mem_pvSector (h.subset hs)

theorem coeff_zero (hs : s ∈ U) : C 0 s = 1 := h.family.coeff_zero h.isLaxProblem hs

theorem coeff_trace (hs : s ∈ U) : C 1 s 1 1 = -C 1 s 0 0 :=
  h.family.coeff_trace (N := N + 1) h.isLaxProblem hs

theorem det_eq_one (hs : s ∈ U) : ∀ ζ ∈ (pvJumpData q).contourᶜ, (Ψ s ζ).det = 1 :=
  h.family.det_eq_one h.isLaxProblem hs

omit h in
private theorem pv_pole {α c : ℂ} (hα : -(1 / 2) < α.re) :
    -pvMu α c = 0 ∨ α = 0 ∨ 1 ≤ 2 * α.re := by
  by_cases h1 : ∃ k : ℤ, 2 * α = k
  · obtain ⟨k, hk⟩ := h1
    have h2 : 2 * α.re = k := by simpa using congrArg re hk
    have h3 : (-1 : ℝ) < k := by linarith
    have h4 : 0 ≤ k := by
      have : -1 < k := by exact_mod_cast h3
      omega
    rcases h4.eq_or_lt with h5 | h5
    · rw [← h5] at hk
      exact Or.inr (Or.inl (by simpa using hk))
    · refine Or.inr (Or.inr ?_)
      rw [h2]; exact_mod_cast h5
  · left; rw [pvMu, ite_eq_right h1, neg_zero]

/-- The residues at `±1` have trace zero and the prescribed determinants. -/
private theorem exists_residues (hs : s ∈ U) : ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ,
    (X 1 1 = -X 0 0 ∧ X.det = -q.α₁ ^ 2 ∧ (fun z ↦ deriv (Ψ s) z * (Ψ s z)⁻¹ - (z + 1)⁻¹ • X)
      =O[𝓝[(pvJumpData q).contourᶜ] (-1)] fun _ ↦ (1 : ℝ)) ∧
    (Y 1 1 = -Y 0 0 ∧ Y.det = -q.α₂ ^ 2 ∧ (fun z ↦ deriv (Ψ s) z * (Ψ s z)⁻¹ - (z - 1)⁻¹ • Y)
      =O[𝓝[(pvJumpData q).contourᶜ] 1] fun _ ↦ (1 : ℝ)) := by
  have hpl := pv_isPiecewiseLinear (q := q)
  obtain ⟨hl, hr⟩ := (h.family.isSolution s hs).localBehavior
  obtain ⟨X, hX⟩ := exists_logResidue_at pvAngleLeft_sector
    (D := rayJumpData pvAngleLeft q.jumpLeft)
    (fun _ ↦ rfl) det_pvConnLeft (pv_pole h.re_α₁) hpl.isClosed.isOpen_compl hpl.dense_compl
    (hpl.subset (by rw [pv_basePoints]; simp)) (fun _ ↦ pv_mem_left) hl (h.det_eq_one hs)
  obtain ⟨Y, hY⟩ := exists_logResidue_at pvAngleRight_sector
    (D := rayJumpData pvAngleRight q.jumpRight)
    (fun _ ↦ rfl) det_pvConnRight (pv_pole h.re_α₂) hpl.isClosed.isOpen_compl hpl.dense_compl
    (hpl.subset (by rw [pv_basePoints]; simp)) (fun _ ↦ pv_mem_right) hr (h.det_eq_one hs)
  simp only [sub_neg_eq_add] at hX
  exact ⟨X, Y, hX, hY⟩

private theorem lax_aux (hs : s ∈ U) :
    (pvALeft q.β C s).det = -q.α₁ ^ 2 ∧ (pvARight q.β C s).det = -q.α₂ ^ 2 ∧
    pvALeft q.β C s 1 1 = -pvALeft q.β C s 0 0 ∧ pvARight q.β C s 1 1 = -pvARight q.β C s 0 0 ∧
    ∀ ζ ∈ (pvJumpData q).contourᶜ, HasDerivAt (Ψ s) (pvA q.β C s ζ * Ψ s ζ) ζ := by
  have hR := h.isLaxProblem
  have hpl := pv_isPiecewiseLinear (q := q)
  have h0 := h.coeff_zero hs
  obtain ⟨X, Y, ⟨hX1, hX2, hX⟩, hY1, hY2, hY⟩ := h.exists_residues hs
  set P : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun ζ ↦ s • pvLead + (ζ + 1)⁻¹ • X + (ζ - 1)⁻¹ • Y with hP
  have hP' : ∀ N, HasExpansion (cobounded ℂ ⊓ 𝓟 (pvJumpData q).contourᶜ) N
      (pvPole (s • pvLead) X Y) fun z ↦ (z ^ 0)⁻¹ • P z := fun N ↦
    pvPole_expansion inf_le_left N _ X Y
  have hbig : ∀ {b : ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}, ContinuousAt F b →
      F =O[𝓝[(pvJumpData q).contourᶜ] b] fun _ ↦ (1 : ℝ) := fun hF ↦
    (hF.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hlax : ∀ ζ ∈ (pvJumpData q).contourᶜ, HasDerivAt (Ψ s) (P ζ * Ψ s ζ) ζ := by
    refine h.family.lax_z (d := 0) hR hs ?_ ?_ (hP' _) (pvQ_expansion inf_le_left _ q.β s)
      (by omega) ?_
    · rw [pv_basePoints]
      intro ζ hζ
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hζ
      have h1 : ζ + 1 ≠ 0 := fun e ↦ hζ.1 (eq_neg_of_add_eq_zero_left e)
      have h2 : ζ - 1 ≠ 0 := sub_ne_zero.2 hζ.2
      have h3 : DifferentiableAt ℂ (fun ζ : ℂ ↦ (ζ + 1)⁻¹) ζ := by fun_prop (disch := assumption)
      have h4 : DifferentiableAt ℂ (fun ζ : ℂ ↦ (ζ - 1)⁻¹) ζ := by fun_prop (disch := assumption)
      exact (((h3.smul_const X).const_add _).add (h4.smul_const Y)).differentiableWithinAt
    · intro b hb
      have : (𝓝[(pvJumpData q).contourᶜ] b).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (hpl.dense_compl b)
      refine .of_isBigO_one (hpl.subset hb) ?_
      rw [pv_basePoints] at hb
      rcases hb with rfl | rfl
      · have h2 : ContinuousAt (fun ζ : ℂ ↦ s • pvLead + (ζ - 1)⁻¹ • Y) (-1) := by
          have : (-1 : ℂ) - 1 ≠ 0 := by norm_num
          fun_prop (disch := assumption)
        refine (hX.sub (hbig h2)).congr_left fun z ↦ ?_
        ext i j
        simp only [hP, Matrix.sub_apply, Matrix.add_apply]
        ring
      · have h2 : ContinuousAt (fun ζ : ℂ ↦ s • pvLead + (ζ + 1)⁻¹ • X) 1 := by
          have : (1 : ℂ) + 1 ≠ 0 := by norm_num
          fun_prop (disch := assumption)
        refine (hY.sub (hbig h2)).congr_left fun z ↦ ?_
        ext i j
        simp only [hP, Matrix.sub_apply, Matrix.add_apply]
        ring
    · intro k hk
      obtain rfl : k = 0 := by omega
      rw [defectCoeff_zero_eq, mulCoeff_zero, mulCoeff_zero, h0]
      simp [pvPole, poleCoeff, coeffs, derivCoeff]
  have hc := h.family.coeff_z (d := 0) hR hs (hP' _) (pvQ_expansion inf_le_left _ q.β s) hlax
  have h1 : X + Y = pvSum q.β C s := by
    have := hc 1 (by omega)
    rw [defectCoeff_zero_eq, mulCoeff_one, mulCoeff_one, h0] at this
    simp only [pvPole, poleCoeff, coeffs, derivCoeff, List.getD_cons_zero, List.getD_cons_succ,
      Matrix.one_mul, Matrix.mul_one, one_ne_zero, ite_false, ite_true, zero_smul, add_zero,
      zero_add, pow_zero, one_smul, CharP.cast_eq_zero, neg_zero, Matrix.mul_smul,
      Matrix.smul_mul] at this
    rw [pvSum, smul_sub, ← sub_eq_zero, ← neg_eq_zero, ← this]
    abel
  have h2 : Y - X = pvDiff q.β C s := by
    have := hc 2 (by omega)
    rw [defectCoeff_zero_eq, mulCoeff_two, mulCoeff_two, h0] at this
    simp only [pvPole, poleCoeff, coeffs, derivCoeff, List.getD_cons_zero, List.getD_cons_succ,
      List.getD_nil, Matrix.one_mul, Matrix.mul_one, one_ne_zero, two_ne_zero, ite_false, ite_true,
      zero_smul, add_zero, zero_add, pow_zero, pow_one, one_smul, Nat.cast_one, neg_smul,
      Matrix.mul_smul, Matrix.smul_mul, h1] at this
    rw [pvDiff, smul_sub, ← sub_eq_zero, ← neg_eq_zero, ← this]
    abel
  have hXe : X = pvALeft q.β C s := by
    rw [pvALeft, ← h1, ← h2, half_add_sub_sub]
  have hYe : Y = pvARight q.β C s := by
    rw [pvARight, ← h1, ← h2, half_add_add_sub]
  rw [← hXe, ← hYe]
  refine ⟨hX2, hY2, hX1, hY1, fun ζ hζ ↦ ?_⟩
  have := hlax ζ hζ
  rwa [hP, hXe, hYe] at this

/-- **The Lax equation in `ζ`**: `∂_ζ Ψ = A Ψ`. -/
theorem lax_zeta (hs : s ∈ U) :
    ∀ ζ ∈ (pvJumpData q).contourᶜ, HasDerivAt (Ψ s) (pvA q.β C s ζ * Ψ s ζ) ζ :=
  (h.lax_aux hs).2.2.2.2

/-- `det A₋₁ = -α₁²`. -/
theorem det_ALeft (hs : s ∈ U) : (pvALeft q.β C s).det = -q.α₁ ^ 2 := (h.lax_aux hs).1

/-- `det A₁ = -α₂²`. -/
theorem det_ARight (hs : s ∈ U) : (pvARight q.β C s).det = -q.α₂ ^ 2 := (h.lax_aux hs).2.1

/-- `A₋₁` has trace zero. -/
theorem trace_ALeft (hs : s ∈ U) : pvALeft q.β C s 1 1 = -pvALeft q.β C s 0 0 :=
  (h.lax_aux hs).2.2.1

/-- `A₁` has trace zero. -/
theorem trace_ARight (hs : s ∈ U) : pvARight q.β C s 1 1 = -pvARight q.β C s 0 0 :=
  (h.lax_aux hs).2.2.2.1

/-- **The Lax equation in `s`**: `∂_s Ψ = B Ψ`. -/
theorem lax_s (hs : s ∈ U) :
    ∀ ζ ∈ (pvJumpData q).contourᶜ, HasDerivAt (fun s ↦ Ψ s ζ) (pvB C s ζ * Ψ s ζ) s := by
  have hR := h.isLaxProblem
  have h0 := h.coeff_zero hs
  refine h.family.lax_s (d := 1) (p := coeff₃ pvLead (pvB₀ C s) 0) hR (fun _ _ ↦ rfl) hs
    (P := pvB C s) ?_
    (.of_laurent inf_le_left _ (.of_forall fun z ↦ by rw [pvB, smul_zero, add_zero]))
    (pvQs_expansion inf_le_left _) (by omega) ?_
  · unfold pvB; fun_prop
  · intro k hk
    match k with
    | 0 => rw [defectCoeff_zero, h0]; simp [coeff₃]
    | 1 =>
      rw [defectCoeff_one, h0, h.family.deriv_coeff_zero hR hs]
      simp only [coeff₃, Matrix.one_mul, Matrix.mul_one, pvB₀]
      abel

/-- `Ψ₁' = (i / 2) [σ₃, Ψ₂] + B₀ Ψ₁`. -/
theorem hasDerivAt_coeff_one (hs : s ∈ U) :
    HasDerivAt (C 1) (pvLead * C 2 s - C 2 s * pvLead + pvB₀ C s * C 1 s) s := by
  have hR := h.isLaxProblem
  have h2 := h.family.coeff_s (d := 1) (P := pvB C s) (p := coeff₃ pvLead (pvB₀ C s) 0) hR hs
    (.of_laurent inf_le_left _ (.of_forall fun z ↦ by rw [pvB, smul_zero, add_zero]))
    (pvQs_expansion inf_le_left _) (h.lax_s hs) 2 (by omega)
  rw [defectCoeff_two, h.coeff_zero hs] at h2
  simp only [coeff₃, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h2
  refine (h.family.differentiableAt_coeff hR hs (k := 1) (by omega)).hasDerivAt.congr_deriv ?_
  rw [← sub_eq_zero, ← h2]
  abel

private theorem compatibility_aux (hs : s ∈ U) :
    HasDerivAt (pvALeft q.β C) ((pvB₀ C s - pvLead) * pvALeft q.β C s -
        pvALeft q.β C s * (pvB₀ C s - pvLead)) s ∧
      HasDerivAt (pvARight q.β C) ((pvB₀ C s + pvLead) * pvARight q.β C s -
        pvARight q.β C s * (pvB₀ C s + pvLead)) s := by
  have hR := h.isLaxProblem
  have := hR.neBot hs
  have hBd : Differentiable ℂ (pvB C s) := by unfold pvB; fun_prop
  have h1 := h.family.compatibility hR hs (A := pvA q.β C) (B := pvB C s)
    (fun s hs ↦ h.lax_zeta hs) (h.lax_s hs) hBd
  set X := pvALeft q.β C with hX
  set Y := pvARight q.β C with hY
  set L := pvLead with hL
  set B := pvB₀ C s with hB
  set X' := (B - L) * X s - X s * (B - L)
  set Y' := (B + L) * Y s - Y s * (B + L)
  have hsum : L * (X s + Y s) - (X s + Y s) * L = s • (L * B - B * L) := by
    rw [hX, hY, pvSum_eq]
    have : L * pvExp q.β = pvExp q.β * L := by
      rw [hL, pvLead, pvExp, Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
    rw [Matrix.mul_add, Matrix.add_mul, this, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    abel
  have hdB : ∀ z, deriv (pvB C s) z = L := fun z ↦ by
    have : HasDerivAt (pvB C s) ((1 : ℂ) • L) z := ((hasDerivAt_id z).smul_const _).add_const _
    rw [this.deriv, one_smul]
  have h2 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (pvJumpData q).contourᶜ,
      HasDerivAt (fun s ↦ (X s + Y s) + z⁻¹ • (Y s - X s)) ((X' + Y') + z⁻¹ • (Y' - X')) s := by
    filter_upwards [h1,
      (tendsto_norm_cobounded_atTop.eventually_gt_atTop 1).filter_mono inf_le_left] with z hz hz1
    have hz0 : z ≠ 0 := fun e ↦ by rw [e, norm_zero] at hz1; linarith
    have hzp : z + 1 ≠ 0 := fun e ↦ by
      rw [eq_neg_of_add_eq_zero_left e, norm_neg, norm_one] at hz1; exact lt_irrefl _ hz1
    have hzm : z - 1 ≠ 0 := fun e ↦ by
      rw [sub_eq_zero.1 e, norm_one] at hz1; exact lt_irrefl _ hz1
    have h3 : HasDerivAt (fun s : ℂ ↦ s • L) L s :=
      ((hasDerivAt_id' s).smul_const L).congr_deriv (one_smul _ _)
    refine (((hz.sub h3).const_smul (z⁻¹ * (z + 1) * (z - 1))).congr_of_eventuallyEq
      (.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp only [Pi.smul_apply, Pi.sub_apply, pvA]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      field_simp
      ring
    · have e1 : pvB C s z * pvA q.β C s z - pvA q.β C s z * pvB C s z =
          (z + 1)⁻¹ • X' + (z - 1)⁻¹ • Y' := by
        have e2 : z • ((z + 1)⁻¹ • (L * X s - X s * L)) =
            (L * X s - X s * L) - (z + 1)⁻¹ • (L * X s - X s * L) := by
          rw [smul_smul, eq_sub_iff_add_eq, ← add_smul]
          rw [show z * (z + 1)⁻¹ + (z + 1)⁻¹ = 1 by field_simp, one_smul]
        have e3 : z • ((z - 1)⁻¹ • (L * Y s - Y s * L)) =
            (L * Y s - Y s * L) + (z - 1)⁻¹ • (L * Y s - Y s * L) := by
          rw [smul_smul, ← sub_eq_iff_eq_add, ← sub_smul]
          rw [show z * (z - 1)⁻¹ - (z - 1)⁻¹ = 1 by field_simp, one_smul]
        calc _ = s • (B * L - L * B) + z • ((z + 1)⁻¹ • (L * X s - X s * L)) +
              z • ((z - 1)⁻¹ • (L * Y s - Y s * L)) + (z + 1)⁻¹ • (B * X s - X s * B) +
              (z - 1)⁻¹ • (B * Y s - Y s * B) := by
              simp only [pvA, pvB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
                Matrix.smul_mul, smul_sub, smul_add, smul_comm z]
              abel
          _ = s • (B * L - L * B) + (L * (X s + Y s) - (X s + Y s) * L) +
              ((z + 1)⁻¹ • X' + (z - 1)⁻¹ • Y') := by
              rw [e2, e3]
              simp only [X', Y', Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
                smul_sub, smul_add]
              abel
          _ = _ := by rw [hsum, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero, zero_add]
      rw [hdB, add_sub_assoc, e1, add_sub_cancel_left]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      field_simp
      ring
  obtain ⟨h3, h4⟩ := hasDerivAt_of_laurent inf_le_left h2
  constructor
  · refine (((h3.sub h4).const_smul (1 / 2 : ℂ)).congr_of_eventuallyEq
      (.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp only [Pi.smul_apply, Pi.sub_apply]
      rw [half_add_sub_sub]
    · rw [half_add_sub_sub]
  · refine (((h3.add h4).const_smul (1 / 2 : ℂ)).congr_of_eventuallyEq
      (.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp only [Pi.smul_apply, Pi.add_apply]
      rw [half_add_add_sub]
    · rw [half_add_add_sub]

/-- `A₋₁' = [B₀ - (i / 2) σ₃, A₋₁]`. -/
theorem hasDerivAt_ALeft (hs : s ∈ U) : HasDerivAt (pvALeft q.β C)
    ((pvB₀ C s - pvLead) * pvALeft q.β C s - pvALeft q.β C s * (pvB₀ C s - pvLead)) s :=
  (h.compatibility_aux hs).1

/-- `A₁' = [B₀ + (i / 2) σ₃, A₁]`. -/
theorem hasDerivAt_ARight (hs : s ∈ U) : HasDerivAt (pvARight q.β C)
    ((pvB₀ C s + pvLead) * pvARight q.β C s - pvARight q.β C s * (pvB₀ C s + pvLead)) s :=
  (h.compatibility_aux hs).2

end IsPVFamily

end RiemannHilbert
