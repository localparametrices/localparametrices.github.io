module

public import LocalParametrices.Model.Airy
public import LocalParametrices.RiemannHilbert.Gauge
public import LocalParametrices.RiemannHilbert.RealAxis

/-!
# Chapter 1 (extensions): ODE, symmetries, gauge freedom, and `u_k` product formula

Additional results for the Airy local parametrix (`Model/Airy.lean`):

* `hasDerivAt_airyPsi`: the traceless matrix ODE `Ψ'(ζ) = !![0, i; -iζ, 0] * Ψ(ζ)` (eq. 1.3.4).
* `airyJump_cyclic`: the cyclic compatibility relation `J₁ J₂ J₃ J₄ = 1` (Remark 1.2(ii)).
* `airyPsi_conj`: the Schwarz reflection symmetry `Ψ(ζ) = σ₃ conj(Ψ(conj ζ)) σ₃`
  (Remark 1.2(iii)).
* `airyLeftGauge_existsUnique`: left-gauge freedom `L * Ψ` for any invertible constant `L`,
  together with the DKMVZ, column-swap, and left-pushed expansion identities (Remark 1.2(iv)).
* `airyU_succ` and `airyU_eq_prod`: recurrence and DLMF (9.7.2) product formula for `u_k`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

/-! ### Matrix differential equation (1.3.4) -/

/-- The traceless coefficient matrix `A(ζ) = !![0, i; -iζ, 0]` of the Airy ODE (1.3.4). -/
def airyA (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, I; -I * ζ, 0]

theorem trace_airyA (ζ : ℂ) : (airyA ζ).trace = 0 := by
  simp [airyA, Matrix.trace_fin_two]

theorem hasDerivAt_airyMat (a : ℂ) (j : ℕ) (b : ℂ) (k : ℕ) (ζ : ℂ) :
    HasDerivAt (airyMat a j b k) (airyA ζ * airyMat a j b k ζ) ζ := by
  refine hasDerivAt_matrix fun r c ↦ ?_
  match r, c with
  | 0, 0 =>
    refine (((hasDerivAt_airyY j ζ).const_mul a).const_mul
      (Real.sqrt (2 * π) : ℂ)).congr_deriv ?_
    simp only [airyA, airyMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, zero_add]
    linear_combination ((Real.sqrt (2 * π) : ℂ) * (a * airyY' j ζ)) * I_sq
  | 0, 1 =>
    refine (((hasDerivAt_airyY k ζ).const_mul b).const_mul
      (Real.sqrt (2 * π) : ℂ)).congr_deriv ?_
    simp only [airyA, airyMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, zero_add]
    linear_combination ((Real.sqrt (2 * π) : ℂ) * (b * airyY' k ζ)) * I_sq
  | 1, 0 =>
    refine ((((hasDerivAt_airyY' j ζ).const_mul a).const_mul (-I)).const_mul
      (Real.sqrt (2 * π) : ℂ)).congr_deriv ?_
    simp only [airyA, airyMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, add_zero]
    ring
  | 1, 1 =>
    refine ((((hasDerivAt_airyY' k ζ).const_mul b).const_mul (-I)).const_mul
      (Real.sqrt (2 * π) : ℂ)).congr_deriv ?_
    simp only [airyA, airyMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, add_zero]
    ring

/-- **Matrix ODE (1.3.4).** Off the contour, `airyPsi` satisfies
`Ψ'(ζ) = !![0, i; -iζ, 0] * Ψ(ζ)`. -/
theorem hasDerivAt_airyPsi {ζ : ℂ} (hζ : ζ ∈ airyRHP.contourᶜ) :
    HasDerivAt airyPsi (airyA ζ * airyPsi ζ) ζ := by
  have hπ := Real.pi_pos
  obtain ⟨h0, h1, h2, h3, h4⟩ := notMem_airy_contour.1 hζ
  have h5 := neg_pi_lt_arg ζ
  have h6 : arg ζ < π := lt_of_le_of_ne (arg_le_pi ζ) h3
  have key : ∀ (a b : ℝ) (c₁ : ℂ) (j : ℕ) (c₂ : ℂ) (k : ℕ), b ≤ π →
      arg ζ ∈ Ioo a b →
      (∀ w, arg w ∈ Ioo a b → airyPsi w = airyMat c₁ j c₂ k w) →
      HasDerivAt airyPsi (airyA ζ * airyPsi ζ) ζ := by
    intro a b c₁ j c₂ k hb hab he
    rw [he ζ hab]
    refine (hasDerivAt_airyMat c₁ j c₂ k ζ).congr_of_eventuallyEq ?_
    filter_upwards [eventually_arg_mem hb h0 hab] with w hw using he w hw.2
  rcases lt_or_gt_of_ne h1 with h | h
  · rcases lt_or_gt_of_ne h4 with h' | h'
    · exact key (-π) (-(2 * π / 3)) (-1) 2 1 1 (by linarith) ⟨h5, h'⟩
        fun w hw ↦ airyPsi_three hw.2
    · exact key (-(2 * π / 3)) 0 1 0 1 1 (by linarith) ⟨h', h⟩ fun w hw ↦ airyPsi_four hw
  · rcases lt_or_gt_of_ne h2 with h' | h'
    · exact key 0 (2 * π / 3) 1 0 (-1) 2 (by linarith) ⟨h, h'⟩ fun w hw ↦ airyPsi_one hw
    · exact key (2 * π / 3) π (-1) 1 (-1) 2 le_rfl ⟨h', h6⟩ fun w hw ↦ airyPsi_two hw.1

/-! ### Cyclic compatibility (Remark 1.2(ii)) -/

/-- **Cyclic relation (Remark 1.2(ii)).** `J₁ J₂ J₃ J₄ = I`. -/
theorem airyJump_cyclic : airyJump 0 * airyJump 1 * airyJump 2 * airyJump 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [airyJump, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Schwarz reflection symmetry (Remark 1.2(iii)) -/

private def airyRefl : Fin 4 → Fin 4 := ![0, 3, 2, 1]

private theorem airyRefl_surjective : Function.Surjective airyRefl := by
  intro k
  fin_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩

private theorem airy_conj_mem {ζ : ℂ} (hζ : ζ ∈ airyRHP.contourᶜ) :
    conj ζ ∈ airyRHP.contourᶜ := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := notMem_airy_contour.1 hζ
  have h0' : conj ζ ≠ 0 := by simpa using h0
  have harg : arg (conj ζ) = -arg ζ := by rw [arg_conj, ite_eq_right h3]
  refine notMem_airy_contour.2 ⟨h0', ?_, ?_, ?_, ?_⟩
  · rw [harg]; exact neg_ne_zero.2 h1
  · rw [harg]; intro h; exact h4 (by linarith)
  · rw [harg]; linarith [neg_pi_lt_arg ζ]
  · rw [harg]; intro h; exact h2 (by linarith)

private theorem airy_sigma3_sq :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem airy_conj_cpow_real {ζ : ℂ} (hζ : ζ ∈ airyRHP.contourᶜ) (a : ℝ) :
    conj ((conj ζ) ^ (a : ℂ)) = ζ ^ (a : ℂ) := by
  obtain ⟨-, -, -, h3, -⟩ := notMem_airy_contour.1 hζ
  have h1 := cpow_conj ζ (a : ℂ) h3
  rw [conj_ofReal] at h1
  exact h1.symm

private theorem airyLeft_conj {ζ : ℂ} (hζ : ζ ∈ airyRHP.contourᶜ) :
    !![1, 0; 0, -1] * (airyLeft (conj ζ)).map conj * !![1, 0; 0, -1] = airyLeft ζ := by
  have hm : conj ((conj ζ) ^ (-1 / 4 : ℂ)) = ζ ^ (-1 / 4 : ℂ) := by
    simpa using airy_conj_cpow_real hζ (-1 / 4)
  have hp : conj ((conj ζ) ^ (1 / 4 : ℂ)) = ζ ^ (1 / 4 : ℂ) := by
    simpa using airy_conj_cpow_real hζ (1 / 4)
  rw [Matrix.eta_fin_two (Matrix.map _ _)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [airyLeft_eq]
  · exact hm
  · exact hm
  · simpa [one_div] using hp
  · simpa [one_div] using hp

private theorem airyRight_conj {ζ : ℂ} (hζ : ζ ∈ airyRHP.contourᶜ) :
    !![1, 0; 0, -1] * (airyRight (conj ζ)).map conj * !![1, 0; 0, -1] = airyRight ζ := by
  have h32 : conj ((conj ζ) ^ (3 / 2 : ℂ)) = ζ ^ (3 / 2 : ℂ) := by
    simpa using airy_conj_cpow_real hζ (3 / 2)
  rw [Matrix.eta_fin_two (Matrix.map _ _)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [airyRight, ← exp_conj, map_ofNat, h32]

/-- **Schwarz reflection symmetry (Remark 1.2(iii)).**
`Ψ(ζ) = σ₃ conj(Ψ(conj ζ)) σ₃` for all `ζ ∈ ℂ \ Σ̄`. -/
theorem airyPsi_conj {ζ : ℂ} (hζ : ζ ∈ airyRHP.contourᶜ) :
    airyPsi ζ = !![1, 0; 0, -1] * (airyPsi (conj ζ)).map conj * !![1, 0; 0, -1] := by
  set S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hS : S * S = 1 := airy_sigma3_sq
  have hopen : IsOpen airyRHP.contourᶜ :=
    (airyJumpData.isPiecewiseLinear airy_disjoint).isClosed.isOpen_compl
  have hsol : airyRHP.IsSolution fun z ↦ S * (airyPsi (conj z)).map conj * S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (DifferentiableOn.const_mul (fun z hz ↦ ?_) S).mul_const S
      refine ModelRHP.differentiableWithinAt_matrix fun i j ↦ ?_
      have h1 : DifferentiableAt ℂ (fun w ↦ airyPsi w i j) (conj z) :=
        ((LinearMap.toContinuousLinearMap
          (Matrix.entryLinearMap ℂ ℂ i j)).differentiable _).comp _
            (airyPsi_isSolution.differentiableOn.differentiableAt
              (hopen.mem_nhds (airy_conj_mem hz)))
      have h2 := h1.conj_conj
      rw [conj_conj] at h2
      exact h2.differentiableWithinAt
    · refine airyPsi_isSolution.hasJump.comp_conj airyRefl airyRefl_surjective
        (fun k ↦ by simp [airyRHP, airyJumpData]) (fun k ↦ ?_) hS (fun k z ↦ ?_)
      · fin_cases k <;> simp [airyRHP, airyJumpData, Ray.dir_ofAngle, airyRefl, airyAngle,
          ← exp_conj, exp_pi_mul_I, map_ofNat]
      · rw [Matrix.eta_fin_two (Matrix.map _ _)]
        ext i j
        fin_cases k <;> fin_cases i <;> fin_cases j <;>
          simp [airyRHP, airyJumpData, airyRefl, airyJump, S]
    · have hconj : Tendsto (fun z : ℂ ↦ conj z)
          (𝓝[airyJumpData.contourᶜ] 0) (𝓝[airyJumpData.contourᶜ] 0) :=
        tendsto_nhdsWithin_iff.2
          ⟨by simpa using (continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds, by
            filter_upwards [self_mem_nhdsWithin] with w hw using airy_conj_mem hw⟩
      have h1 : (fun z ↦ (airyPsi (conj z)).map conj) =O[𝓝[airyJumpData.contourᶜ] 0]
          fun _ ↦ (1 : ℝ) := by
        refine isBigO_matrix fun i j ↦ ?_
        have h2 := (isBigO_entry (g := fun _ ↦ (1 : ℝ))
          (airyPsi_isSolution.localBehavior.comp_tendsto hconj) i j).norm_left
        exact (h2.congr_left fun z ↦ (norm_conj _).symm).of_norm_left
      exact isBigO_const_mul_right (L := S) (R := S) h1
    · have ht : Tendsto (fun z : ℂ ↦ conj z) airyRHP.atInfinity airyRHP.atInfinity :=
        tendsto_conj_cobounded.inf
          (tendsto_principal_principal.2 fun _ h ↦ airy_conj_mem h)
      have h0 := airyPsi_isSolution.isBigO.comp_tendsto ht
      have h0' : (fun z ↦ ((airyLeft (conj z))⁻¹ * airyPsi (conj z) *
          (airyRight (conj z))⁻¹ - (1 : Matrix (Fin 2) (Fin 2) ℂ)).map conj)
            =O[airyRHP.atInfinity] fun z ↦ ‖z‖ ^ (-airyRHP.decay) := by
        refine isBigO_matrix fun i j ↦ ?_
        have h1 := (isBigO_entry (g := fun z ↦ ‖z‖ ^ (-airyRHP.decay))
          (h0.congr_right fun z ↦ by simp) i j).norm_left
        exact (h1.congr_left fun z ↦ (norm_conj _).symm).of_norm_left
      refine (isBigO_const_mul_right (L := S) (R := S) h0').congr' ?_ .rfl
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      have hL := airyLeft_conj hz
      have hR := airyRight_conj hz
      have hinvS : S⁻¹ = S := Matrix.inv_eq_right_inv hS
      have hLinv : (airyLeft z)⁻¹ = S * ((airyLeft (conj z))⁻¹).map conj * S := by
        rw [← hL, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinvS, map_conj_inv, Matrix.mul_assoc]
      have hRinv : (airyRight z)⁻¹ = S * ((airyRight (conj z))⁻¹).map conj * S := by
        rw [← hR, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinvS, map_conj_inv, Matrix.mul_assoc]
      symm
      change (airyLeft z)⁻¹ * (S * (airyPsi (conj z)).map conj * S) * (airyRight z)⁻¹ - 1 = _
      rw [hLinv, hRinv, Matrix.map_sub _ (map_sub _), map_conj_mul, map_conj_mul]
      have h1map : ((1 : Matrix (Fin 2) (Fin 2) ℂ).map conj) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [h1map, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S S, hS, Matrix.one_mul, ← Matrix.mul_assoc S S, hS,
        Matrix.one_mul, Matrix.one_mul, hS]
  exact airy_unique airyPsi_isSolution hsol ζ hζ

/-- Equivalent form of Schwarz reflection: `Ψ(conj ζ) = σ₃ conj(Ψ(ζ)) σ₃`. -/
theorem airyPsi_conj' {ζ : ℂ} (hζ : ζ ∈ airyRHP.contourᶜ) :
    airyPsi (conj ζ) = !![1, 0; 0, -1] * (airyPsi ζ).map conj * !![1, 0; 0, -1] := by
  simpa using airyPsi_conj (airy_conj_mem hζ)

/-! ### Left-gauge freedom and alternative normalizations (Remark 1.2(iv)) -/

/-- The Airy model RHP with left factor multiplied on the left by a constant matrix `L`. -/
noncomputable def airyLeftGaugeRHP (L : Matrix (Fin 2) (Fin 2) ℂ) : ModelRHP (Fin 2) (Fin 4) where
  toJumpData := airyJumpData
  localBehavior Ψ := Ψ =O[𝓝[airyJumpData.contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor ζ := L * airyLeft ζ
  rightFactor := airyRight
  expansion _ := 1
  decay := 3 / 2

/-- **Left-gauge normalization (Remark 1.2(iv)).** Multiplying `airyPsi` on the left by any
invertible constant matrix `L` gives the unique solution with `leftFactor ζ = L * airyLeft ζ`. -/
theorem airyLeftGauge_existsUnique {L L' : Matrix (Fin 2) (Fin 2) ℂ}
    (hLL' : L' * L = 1) (hLL'' : L * L' = 1) :
    (airyLeftGaugeRHP L).IsSolution (fun ζ ↦ L * airyPsi ζ) ∧
    ∀ Ψ, (airyLeftGaugeRHP L).IsSolution Ψ →
      ∀ ζ ∈ airyRHP.contourᶜ, Ψ ζ = L * airyPsi ζ := by
  have hlocL : (airyLeftGaugeRHP L).localBehavior (fun z ↦ L * airyPsi z * 1) :=
    isBigO_const_mul_right (L := L) (R := 1) airyPsi_isSolution.localBehavior
  have hsol : (airyLeftGaugeRHP L).IsSolution (fun ζ ↦ L * airyPsi ζ) := by
    have h := airyPsi_isSolution.const_gauge (M' := airyLeftGaugeRHP L) rfl L L' 1 1 hLL' hLL''
      (Matrix.mul_one 1) (fun _ _ ↦ by simp [airyLeftGaugeRHP, airyRHP])
      (fun _ ↦ rfl) (fun _ ↦ by simp [airyLeftGaugeRHP, airyRHP]) (fun _ ↦ rfl) rfl hlocL
    simpa [Matrix.mul_one] using h
  refine ⟨hsol, fun Ψ hΨ ζ hζ ↦ ?_⟩
  have hlocL' : airyRHP.localBehavior (fun z ↦ L' * Ψ z * 1) :=
    isBigO_const_mul_right (L := L') (R := 1) hΨ.localBehavior
  have hback : airyRHP.IsSolution (fun z ↦ L' * Ψ z) := by
    have h := hΨ.const_gauge (M' := airyRHP) rfl L' L 1 1 hLL'' hLL' (Matrix.mul_one 1)
      (fun _ _ ↦ by simp [airyLeftGaugeRHP, airyRHP])
      (fun z ↦ by simp [airyLeftGaugeRHP, airyRHP, ← Matrix.mul_assoc, hLL'])
      (fun _ ↦ by simp [airyLeftGaugeRHP, airyRHP]) (fun _ ↦ rfl) rfl hlocL'
    simpa [Matrix.mul_one] using h
  have hu := airy_unique hback airyPsi_isSolution ζ hζ
  calc Ψ ζ = (L * L') * Ψ ζ := by rw [hLL'', Matrix.one_mul]
    _ = L * (L' * Ψ ζ) := Matrix.mul_assoc L L' (Ψ ζ)
    _ = L * airyPsi ζ := by rw [hu]

theorem airyLeftGauge_det (L : Matrix (Fin 2) (Fin 2) ℂ) {ζ : ℂ}
    (hζ : ζ ∈ airyRHP.contourᶜ) : (L * airyPsi ζ).det = L.det := by
  rw [Matrix.det_mul, airy_det_eq_one airyPsi_isSolution ζ hζ, mul_one]

/-- The constant left-gauge matrix `e^(-iπ/4) diag(1, i)` recovering the DKMVZ normalization
(Remark 1.2(iv)). -/
noncomputable def airyDKMVZLeft : Matrix (Fin 2) (Fin 2) ℂ :=
  exp (-(π / 4 : ℂ) * I) • !![1, 0; 0, I]

theorem det_airyDKMVZLeft : airyDKMVZLeft.det = 1 := by
  rw [airyDKMVZLeft, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero, one_mul]
  rw [sq, ← exp_add,
    show -(π / 4 : ℂ) * I + -(π / 4 : ℂ) * I = -(π / 2 * I) by ring, exp_neg,
    exp_pi_div_two_mul_I, inv_I]
  linear_combination -I_sq

/-- `airyDKMVZLeft * airyLeft ζ` equals the DKMVZ prefactor
`ζ^(-σ₃/4) (1/√2) !![1, 1; -1, 1] e^(-iπ σ₃ / 4)` (Remark 1.2(iv)). -/
theorem airyDKMVZLeft_mul_airyLeft (ζ : ℂ) :
    airyDKMVZLeft * airyLeft ζ =
      !![ζ ^ (-1 / 4 : ℂ), 0; 0, ζ ^ (1 / 4 : ℂ)] *
        ((Real.sqrt 2 : ℂ)⁻¹ • !![1, 1; -1, 1]) *
        !![exp (-(π / 4 : ℂ) * I), 0; 0, exp ((π / 4 : ℂ) * I)] := by
  have hI : exp (-(π / 4 : ℂ) * I) * I = exp ((π / 4 : ℂ) * I) := by
    nth_rw 2 [← exp_pi_div_two_mul_I]
    rw [← exp_add]
    congr 1; ring
  have hneg : -(π / 4 : ℂ) * I = -(π / 4 * I) := by ring
  have h14 : (-1 / 4 : ℂ) = -4⁻¹ := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [airyDKMVZLeft, airyLeft_eq, Matrix.mul_apply, Fin.sum_univ_two, hneg, h14, one_div]
  · ring
  · rw [← hneg]; linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (-4⁻¹ : ℂ)) * hI
  · linear_combination
      ((Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (4⁻¹ : ℂ) * exp (-(π / 4 * I))) * I_sq
  · rw [← hneg]; linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (4⁻¹ : ℂ)) * hI

/-- Pushing the `k = 1, 2` expansion terms to the left of `airyLeft ζ` (Remark 1.2(iv)). -/
theorem airyLeft_mul_expansion_two {ζ : ℂ} (hζ : ζ ≠ 0) :
    airyLeft ζ * (1 + (ζ ^ (3 / 2 : ℂ))⁻¹ • airyPsiCoeff 1 +
        ((ζ ^ (3 / 2 : ℂ)) ^ 2)⁻¹ • airyPsiCoeff 2) =
      !![1 + 385 / 4608 * (ζ ^ 3)⁻¹, 5 * I / 48 * (ζ ^ 2)⁻¹;
        7 * I / 48 * ζ⁻¹, 1 - 455 / 4608 * (ζ ^ 3)⁻¹] * airyLeft ζ := by
  have h1 : (ζ ^ (3 / 2 : ℂ)) ^ 2 = ζ ^ 3 := by rw [← cpow_nat_mul]; norm_num
  have h2 : (ζ ^ 2)⁻¹ * ζ ^ (1 / 4 : ℂ) =
      ζ ^ (-1 / 4 : ℂ) * (ζ ^ (3 / 2 : ℂ))⁻¹ := by
    rw [← cpow_neg, ← cpow_add _ _ hζ, ← cpow_natCast ζ 2, ← cpow_neg,
      ← cpow_add _ _ hζ]
    congr 1; norm_num
  have h3 : ζ⁻¹ * ζ ^ (-1 / 4 : ℂ) = ζ ^ (1 / 4 : ℂ) * (ζ ^ (3 / 2 : ℂ))⁻¹ := by
    rw [← cpow_neg, ← cpow_add _ _ hζ, ← cpow_neg_one, ← cpow_add _ _ hζ]
    congr 1; norm_num
  rw [airyPsiCoeff_one, airyPsiCoeff_two, h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [airyLeft_eq, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero]
  · rw [show 5 * I / 48 * (ζ ^ 2)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (1 / 4 : ℂ) * I) =
      5 * I ^ 2 / 48 * (Real.sqrt 2 : ℂ)⁻¹ * ((ζ ^ 2)⁻¹ * ζ ^ (1 / 4 : ℂ)) by ring, h2]
    ring_nf; simp only [I_sq]; ring
  · rw [show 5 * I / 48 * (ζ ^ 2)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (1 / 4 : ℂ)) =
      5 * I / 48 * (Real.sqrt 2 : ℂ)⁻¹ * ((ζ ^ 2)⁻¹ * ζ ^ (1 / 4 : ℂ)) by ring, h2]
    ring
  · rw [show 7 * I / 48 * ζ⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (-1 / 4 : ℂ)) =
      7 * I / 48 * (Real.sqrt 2 : ℂ)⁻¹ * (ζ⁻¹ * ζ ^ (-1 / 4 : ℂ)) by ring, h3]
    ring
  · rw [show 7 * I / 48 * ζ⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (-1 / 4 : ℂ) * I) =
      7 * I ^ 2 / 48 * (Real.sqrt 2 : ℂ)⁻¹ * (ζ⁻¹ * ζ ^ (-1 / 4 : ℂ)) by ring, h3]
    ring_nf; simp only [I_sq]; ring

/-- Swapping columns `Ψ(ζ) σ₁` flips the determinant to `-1` (Remark 1.2(iv)). -/
theorem airyPsi_mul_sigma1_det {ζ : ℂ} (hζ : ζ ∈ airyRHP.contourᶜ) :
    (airyPsi ζ * !![0, 1; 1, 0]).det = -1 := by
  rw [Matrix.det_mul, airy_det_eq_one airyPsi_isSolution ζ hζ, Matrix.det_fin_two_of]
  norm_num

/-- Conjugating `airyRight ζ` by `σ₁` inverts it (Remark 1.2(iv)). -/
theorem sigma1_mul_airyRight_mul_sigma1 (ζ : ℂ) :
    !![0, 1; 1, 0] * airyRight ζ * !![0, 1; 1, 0] = (airyRight ζ)⁻¹ := by
  rw [airyRight_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [airyRight, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Product formula for `u_k` (DLMF 9.7.2) -/

/-- Recurrence relation for the Airy asymptotic coefficients `u_k`. -/
theorem airyU_succ (k : ℕ) :
    airyU (k + 1) = (6 * (k : ℝ) + 1) * (6 * k + 5) / (72 * (k + 1)) * airyU k := by
  have hG1 : Real.Gamma (3 * ((k + 1 : ℕ) : ℝ) + 1 / 2) =
      (3 * (k : ℝ) + 5 / 2) * (3 * k + 3 / 2) * (3 * k + 1 / 2) * Real.Gamma (3 * k + 1 / 2) := by
    have e1 := Real.Gamma_add_one (s := 3 * (k : ℝ) + 5 / 2) (by positivity)
    have e2 := Real.Gamma_add_one (s := 3 * (k : ℝ) + 3 / 2) (by positivity)
    have e3 := Real.Gamma_add_one (s := 3 * (k : ℝ) + 1 / 2) (by positivity)
    rw [show 3 * ((k + 1 : ℕ) : ℝ) + 1 / 2 = (3 * (k : ℝ) + 5 / 2) + 1 by push_cast; ring, e1,
      show 3 * (k : ℝ) + 5 / 2 = (3 * k + 3 / 2) + 1 by ring, e2,
      show 3 * (k : ℝ) + 3 / 2 = (3 * k + 1 / 2) + 1 by ring, e3]
    ring
  have hG2 : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2) = (k + 1 / 2) * Real.Gamma (k + 1 / 2) := by
    rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = (k + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  have hG0 : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Gamma_half_pos k).ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [airyU, airyU, hG1, hG2, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **Product formula [DLMF 9.7.2].**
`u_k = ((2k + 1)(2k + 3)⋯(6k - 1)) / (216^k * k!)` for every `k : ℕ`. -/
theorem airyU_eq_prod (k : ℕ) :
    airyU k = (∏ j ∈ Finset.range (2 * k), (2 * ((k + j : ℕ) : ℝ) + 1)) /
      (216 ^ k * (k.factorial : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprod : (2 * (k : ℝ) + 1) *
        (∏ j ∈ Finset.range (2 * (k + 1)), (2 * ((k + 1 + j : ℕ) : ℝ) + 1)) =
        (∏ j ∈ Finset.range (2 * k), (2 * ((k + j : ℕ) : ℝ) + 1)) *
          ((6 * (k : ℝ) + 1) * (6 * k + 3) * (6 * k + 5)) := by
      have h1 : ∏ j ∈ Finset.range (2 * (k + 1)), (2 * ((k + 1 + j : ℕ) : ℝ) + 1) =
          (∏ j ∈ Finset.range (2 * k - 1), (2 * ((k + 1 + j : ℕ) : ℝ) + 1)) *
            ((6 * (k : ℝ) + 1) * (6 * k + 3) * (6 * k + 5)) := by
        cases k with
        | zero =>
          simp [Finset.prod_range_succ]
          norm_num
        | succ m =>
          have e : 2 * (m + 1 + 1) = (2 * (m + 1) - 1) + 3 := by omega
          rw [e, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
          have a1 : (m + 1 + 1 + (2 * (m + 1) - 1) : ℕ) = 3 * m + 3 := by omega
          have a2 : (m + 1 + 1 + (2 * (m + 1) - 1 + 1) : ℕ) = 3 * m + 4 := by omega
          have a3 : (m + 1 + 1 + (2 * (m + 1) - 1 + 2) : ℕ) = 3 * m + 5 := by omega
          rw [a1, a2, a3]
          push_cast
          ring
      have h2 : (2 * (k : ℝ) + 1) *
          (∏ j ∈ Finset.range (2 * k - 1), (2 * ((k + 1 + j : ℕ) : ℝ) + 1)) =
          ∏ j ∈ Finset.range (2 * k), (2 * ((k + j : ℕ) : ℝ) + 1) := by
        cases k with
        | zero => simp
        | succ m =>
          have e : 2 * (m + 1) = (2 * (m + 1) - 1) + 1 := by omega
          rw [e, Finset.prod_range_succ', mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have : m + 1 + (j + 1) = m + 1 + 1 + j := by omega
          rw [this]
      rw [h1, ← mul_assoc, h2]
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hprod' : ∏ j ∈ Finset.range (2 * (k + 1)), (2 * ((k + 1 + j : ℕ) : ℝ) + 1) =
        3 * (6 * (k : ℝ) + 1) * (6 * k + 5) *
          ∏ j ∈ Finset.range (2 * k), (2 * ((k + j : ℕ) : ℝ) + 1) := by
      refine mul_left_cancel₀ hk2 ?_
      rw [hprod]; ring
    rw [airyU_succ, ih, hprod', pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

end RiemannHilbert
