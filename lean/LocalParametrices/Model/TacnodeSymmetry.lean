module

public import LocalParametrices.Model.SqrtSymmetry
public import LocalParametrices.Model.TacnodeLax
public import LocalParametrices.RiemannHilbert.Symmetry

/-!
# Symmetries of the tacnode problem

* `ModelRHP.IsSolution.inv_transpose`: the inverse transpose of a solution, for any problem.
* `tac_inv_transpose`: `M(ζ; s₁, s₂, l)⁻ᵀ = K⁻¹ M(ζ; s₁, s₂, -l) K`.
* `tac_coeff_symm`: the same for the first coefficients, `Ψ₁(-l) K = -K Ψ₁(l)ᵀ`.
* `tac_schwarz`: `conj M(conj ζ) = S M(ζ) S` for real parameters, with `S = diag (1, 1, -1, -1)`.
* `tac_isSolution_neg`: `M(-ζ; r₁, r₂, s₁, s₂, l) = S_J M(ζ; r₂, r₁, s₂, s₁, l) S_J`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real ComplexConjugate Matrix

namespace RiemannHilbert

/-! ### The inverse transpose -/

section General

variable {n ι : Type*} [Fintype n] [DecidableEq n]

theorem inv_eq_adjugate_of_det {A : Matrix n n ℂ} (h : A.det = 1) : A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul]

theorem norm_mul_mul_le (S A T : Matrix n n ℂ) : ‖S * A * T‖ ≤ ‖S‖ * ‖T‖ * ‖A‖ :=
  calc _ ≤ ‖S‖ * ‖A‖ * ‖T‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ = _ := by ring

theorem isBigO_transpose {l : Filter ℂ} {F : ℂ → Matrix n n ℂ} {g : ℂ → ℝ} (h : F =O[l] g) :
    (fun z ↦ (F z)ᵀ) =O[l] g :=
  isBigO_matrix fun i j ↦ isBigO_entry h j i

theorem isBigO_mul_mul {l : Filter ℂ} {F : ℂ → Matrix n n ℂ} {g : ℂ → ℝ} (S T : Matrix n n ℂ)
    (h : F =O[l] g) : (fun z ↦ S * F z * T) =O[l] g :=
  (IsBigO.of_bound (‖S‖ * ‖T‖) (.of_forall fun _ ↦ norm_mul_mul_le _ _ _)).trans h

/-- **The inverse transpose of a solution.** Since `det Ψ = 1`, the adjugate is the inverse. -/
theorem ModelRHP.IsSolution.inv_transpose [Finite ι] {R R' : ModelRHP n ι} {Ψ : ℂ → Matrix n n ℂ}
    (h : R.IsSolution Ψ) (hadm : R.Admissible) {S T : Matrix n n ℂ} (hST : S * T = 1)
    (hray : R'.ray = R.ray) (hJ1 : ∀ k z, (R.jump k z).det = 1)
    (hJ : ∀ k z, R'.jump k z = S * (R.jump k z)⁻¹ᵀ * T)
    (hL : ∀ z, R.leftFactor z = 1) (hL' : ∀ z, R'.leftFactor z = 1)
    (hR1 : ∀ᶠ z in R.atInfinity, (R.rightFactor z).det = 1)
    (hR : ∀ᶠ z in R.atInfinity, R'.rightFactor z = S * (R.rightFactor z)⁻¹ᵀ * T)
    (hE : ∀ z, R.expansion z = 1) (hE' : ∀ z, R'.expansion z = 1) (hdec : R'.decay = R.decay)
    (hloc : R'.localBehavior fun z ↦ S * (Ψ z).adjugateᵀ * T) :
    R'.IsSolution fun z ↦ S * (Ψ z).adjugateᵀ * T := by
  have hc : R'.contour = R.contour := by simp only [JumpData.contour, hray]
  have hb : R'.basePoints = R.basePoints := by simp only [JumpData.basePoints, hray]
  have hdet := hadm.det_eq_one h
  have hTS : T * S = 1 := mul_eq_one_comm.1 hST
  have hinv : ∀ X : Matrix n n ℂ, (S * X * T)⁻¹ = S * X⁻¹ * T := fun X ↦ by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hST,
      Matrix.inv_eq_right_inv hTS, Matrix.mul_assoc]
  have hmul : ∀ X Y : Matrix n n ℂ, S * X * T * (S * Y * T) = S * (X * Y) * T := fun X Y ↦ by
    rw [show S * X * T * (S * Y * T) = S * X * (T * S) * Y * T by simp only [Matrix.mul_assoc],
      hTS, Matrix.mul_one, Matrix.mul_assoc S X Y]
  have hcont : Continuous fun X : Matrix n n ℂ ↦ S * X.adjugateᵀ * T :=
    (continuous_const.mul differentiable_adjugate.continuous.matrix_transpose).mul
      continuous_const
  refine ⟨?_, ?_, hloc, ?_⟩
  · rw [hc]
    have h2 := differentiable_adjugate.comp_differentiableOn h.differentiableOn
    intro z hz
    have h3 : DifferentiableWithinAt ℂ (fun z ↦ (Ψ z).adjugateᵀ) R.contourᶜ z :=
      differentiableWithinAt_matrix fun i j ↦
        differentiableWithinAt_pi.1 (differentiableWithinAt_pi.1 (h2 z hz) j) i
    exact ((differentiableWithinAt_const S).mul h3).mul (differentiableWithinAt_const T)
  · intro k z hz hz'
    rw [hb] at hz'
    rw [hray] at hz ⊢
    obtain ⟨A, h1, h2⟩ := h.hasJump k z hz hz'
    refine ⟨S * A.adjugateᵀ * T, (hcont.tendsto A).comp h1, ?_⟩
    rw [hJ, hmul, inv_eq_adjugate_of_det (hJ1 k z), ← Matrix.transpose_mul,
      ← Matrix.adjugate_mul_distrib]
    exact (hcont.tendsto _).comp h2
  · have e1 : R'.atInfinity = R.atInfinity := by rw [atInfinity, hc]; rfl
    rw [e1, hdec]
    set G := fun z ↦ Ψ z * (R.rightFactor z)⁻¹ with hG
    have h1 : (fun z ↦ G z - 1) =O[R.atInfinity] fun z ↦ ‖z‖ ^ (-R.decay) :=
      h.isBigO.congr_left fun z ↦ by rw [hL, hE, inv_one, Matrix.one_mul]
    have h2 : Tendsto G R.atInfinity (𝓝 1) := by
      have h3 := h1.trans_tendsto (((tendsto_rpow_neg_atTop hadm.decay_pos).comp
        tendsto_norm_cobounded_atTop).mono_left inf_le_left)
      exact tendsto_sub_nhds_zero_iff.1 h3
    have h3 : (fun z ↦ (G z).adjugate) =O[R.atInfinity] fun _ ↦ (1 : ℝ) :=
      ((differentiable_adjugate.continuous.tendsto _).comp h2).isBigO_one ℝ
    have h4 := isBigO_mul_mul (-S) T (isBigO_transpose (h3.mul h1))
    simp only [one_mul] at h4
    refine h4.congr' ?_ .rfl
    filter_upwards [hR1, hR, mem_inf_of_right (mem_principal_self _)] with z h5 h6 h7
    have h8 : IsUnit (R.rightFactor z).det := by rw [h5]; exact isUnit_one
    have h9 : (G z).det = 1 := by
      rw [hG, Matrix.det_mul, hdet z h7, Matrix.det_nonsing_inv, h5, Ring.inverse_one, one_mul]
    have e2 : (G z).adjugate * (G z - 1) = 1 - (G z).adjugate := by
      rw [Matrix.mul_sub, Matrix.adjugate_mul, h9, one_smul, Matrix.mul_one]
    have e3 : (G z).adjugate = R.rightFactor z * (Ψ z).adjugate := by
      rw [hG, Matrix.adjugate_mul_distrib, ← inv_eq_adjugate_of_det (A := (R.rightFactor z)⁻¹)
        (by rw [Matrix.det_nonsing_inv, h5, Ring.inverse_one]), Matrix.nonsing_inv_nonsing_inv _ h8]
    rw [e2, hL', hE', h6, hinv, inv_one, Matrix.one_mul, hmul, Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ (by rwa [Matrix.det_transpose]), ← Matrix.transpose_mul,
      ← e3,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, hST, neg_sub]

end General

/-! ### The tacnode problem -/

variable {φ₁ φ₂ r₁ r₂ : ℝ} {s₁ s₂ l : ℂ} {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}

/-- The symplectic matrix `[[0, 1], [-1, 0]]`, with two by two blocks. -/
def tacK : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

theorem tacK_mul_neg : tacK * -tacK = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tacK]

theorem tacK_sandwich {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det = 1) (hB : B.det = 1) {e : ℂ}
    (he : e ≠ 0) : tacK * (tacBlock (e • A) (e⁻¹ • B))⁻¹ᵀ * -tacK = tacBlock (e⁻¹ • A) (e • B) := by
  have h1 : (tacBlock (e • A) (e⁻¹ • B))⁻¹ = tacBlock (e⁻¹ • A⁻¹) (e • B⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [tacBlock_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_inv_cancel₀ he, inv_mul_cancel₀ he, one_smul, one_smul,
      Matrix.mul_nonsing_inv _ (by rw [hA]; exact isUnit_one),
      Matrix.mul_nonsing_inv _ (by rw [hB]; exact isUnit_one), tacBlock_one]
  rw [h1, inv_eq_of_det_one hA, inv_eq_of_det_one hB]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [tacK, tacBlock]

/-- The jumps and `K` with integer entries. -/
private def jumpZ : Fin 10 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, 0, 1],
    !![1, -1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 1, 1],
    !![1, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1],
    !![0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1],
    !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, -1, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, 0, 1],
    !![1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0]]

private def symZ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

private theorem jumpZ_symZ : ∀ k, jumpZ k * symZ * (jumpZ k)ᵀ = symZ := by decide

private theorem tacJump_eq_map (k : Fin 10) :
    tacJump k = (jumpZ k).map (Int.castRingHom ℂ) := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [tacJump, jumpZ]

/-- The jumps are symplectic. -/
theorem tacJump_symplectic (k : Fin 10) : tacJump k * tacK * (tacJump k)ᵀ = tacK := by
  have h1 : tacK = symZ.map (Int.castRingHom ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tacK, symZ]
  rw [tacJump_eq_map, h1, ← Matrix.map_mul, ← Matrix.transpose_map, ← Matrix.map_mul, jumpZ_symZ]

theorem tacJump_inv_transpose (k : Fin 10) : tacJump k = tacK * (tacJump k)⁻¹ᵀ * -tacK := by
  have h1 : IsUnit (tacJump k).det := by rw [det_tacJump]; exact isUnit_one
  have h2 : tacJump k * tacK = tacK * (tacJump k)⁻¹ᵀ := by
    nth_rw 2 [← tacJump_symplectic k]
    rw [Matrix.mul_assoc _ (tacJump k)ᵀ, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ h1,
      Matrix.transpose_one, Matrix.mul_one]
  rw [← h2, Matrix.mul_assoc, tacK_mul_neg, Matrix.mul_one]

theorem tacGauge_inv_transpose {z : ℂ} (hz : z ≠ 0) :
    tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ -l) 0 z =
      tacK * (tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 z)⁻¹ᵀ * -tacK := by
  have h1 : (pauli₃ * sqrtGauge (tacP r₁ fun _ ↦ s₁) 0 (-z) * pauli₃).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, det_sqrtGauge (neg_ne_zero.2 hz)]; simp [pauli₃]
  rw [tacGauge, tacGauge, tacK_sandwich h1 (det_sqrtGauge hz) (exp_ne_zero _), neg_mul, exp_neg,
    inv_inv]

/-- **The symplectic symmetry** `M(ζ; l)⁻ᵀ = K⁻¹ M(ζ; -l) K`. -/
theorem tac_isSolution_inv_transpose (hφ : IsTacAngles φ₁ φ₂)
    (h : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution Ψ) :
    (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ (-l)).IsSolution fun z ↦ tacK * (Ψ z).adjugateᵀ * -tacK := by
  have hz : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ, z ≠ 0 :=
    (eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left
  refine h.inv_transpose (tac_admissible hφ _ _ _ _ _) tacK_mul_neg rfl
    (fun k _ ↦ det_tacJump k) (fun k _ ↦ tacJump_inv_transpose k) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (hz.mono fun z hz ↦ ?_) (hz.mono fun z hz ↦ ?_) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl ?_
  · simp only [tacRHP]; exact det_tacGauge hz
  · simp only [tacRHP]; exact tacGauge_inv_transpose hz
  · have h1 : Ψ =O[𝓝[(tacData φ₁ φ₂).contourᶜ] 0] fun _ ↦ (1 : ℝ) := h.localBehavior
    obtain ⟨c, hc⟩ := h1.bound
    have hK : IsCompact (closedBall (0 : Matrix (Fin 4) (Fin 4) ℂ) c) := isCompact_closedBall _ _
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (ModelRHP.differentiable_adjugate (n := Fin 4)).continuous.continuousOn
    have h2 : (fun z ↦ (Ψ z).adjugate) =O[𝓝[(tacData φ₁ φ₂).contourᶜ] 0] fun _ ↦ (1 : ℝ) :=
      IsBigO.of_bound B (hc.mono fun z hz ↦ by
        simpa using hB (Ψ z) (by simpa using hz))
    exact isBigO_mul_mul tacK (-tacK) (isBigO_transpose h2)

/-- **The symplectic symmetry**, as an identity for two solutions. -/
theorem tac_inv_transpose (hφ : IsTacAngles φ₁ φ₂) {Ψ' : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (h : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution Ψ)
    (h' : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ (-l)).IsSolution Ψ') {z : ℂ}
    (hz : z ∈ (tacData φ₁ φ₂).contourᶜ) : Ψ' z = tacK * (Ψ z)⁻¹ᵀ * -tacK := by
  rw [inv_eq_adjugate_of_det ((tac_admissible hφ _ _ _ _ _).det_eq_one h z hz)]
  exact (tac_admissible hφ _ _ _ _ _).unique h' (tac_isSolution_inv_transpose hφ h) z hz

theorem HasExpansion.tendsto_smul_sub_one {n : Type*} [Fintype n] [DecidableEq n] {f : Filter ℂ}
    (hf : f ≤ cobounded ℂ) {c : ℕ → Matrix n n ℂ} {M : ℂ → Matrix n n ℂ}
    (h : HasExpansion f 2 c M) (hc : c 0 = 1) : Tendsto (fun z ↦ z • (M z - 1)) f (𝓝 (c 1)) := by
  have h1 : HasExpansion f 2 (fun k ↦ if k = 0 then 0 else c k) fun z ↦ M z - 1 := by
    refine IsBigO.congr_left h fun z ↦ ?_
    simp [Finset.sum_range_succ, hc, sub_sub]
  have h2 := h1.tendsto_pow_smul hf (m := 1) fun k hk ↦ by simp [Nat.lt_one_iff.1 hk]
  simp only [pow_one, one_ne_zero, ↓reduceIte] at h2
  exact h2

theorem tacRHP_rightFactor_apply (z : ℂ) : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).rightFactor z =
    tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 z := by
  simp only [tacRHP]

theorem tacK_mul_transpose {P P' R R' : Matrix (Fin 4) (Fin 4) ℂ} (h1 : R.det = 1)
    (h2 : P.det = 1) (h3 : R' = tacK * R⁻¹ᵀ * -tacK) (h5 : P' = tacK * P⁻¹ᵀ * -tacK) :
    P' * R'⁻¹ * tacK * (P * R⁻¹)ᵀ = tacK := by
  have hK' : -tacK * tacK = 1 := mul_eq_one_comm.1 tacK_mul_neg
  have hu1 : IsUnit R.det := by rw [h1]; exact isUnit_one
  have hu2 : IsUnit P.det := by rw [h2]; exact isUnit_one
  have h4 : R'⁻¹ = tacK * Rᵀ * -tacK := by
    refine Matrix.inv_eq_right_inv ?_
    calc _ = tacK * R⁻¹ᵀ * (-tacK * tacK) * Rᵀ * -tacK := by
          rw [h3]; simp only [Matrix.mul_assoc]
      _ = tacK * (R * R⁻¹)ᵀ * -tacK := by
          rw [hK', Matrix.mul_one, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hu1, Matrix.transpose_one, Matrix.mul_one, tacK_mul_neg]
  calc _ = tacK * P⁻¹ᵀ * (-tacK * tacK) * Rᵀ * (-tacK * tacK) * (R⁻¹ᵀ * Pᵀ) := by
        rw [h5, h4, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = tacK * (P * (R⁻¹ * R) * P⁻¹)ᵀ := by
        rw [hK']; simp only [Matrix.mul_one, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = tacK := by
        rw [Matrix.nonsing_inv_mul _ hu1, Matrix.mul_one, Matrix.mul_nonsing_inv _ hu2,
          Matrix.transpose_one, Matrix.mul_one]

/-- **The symplectic symmetry of the first coefficients**: `Ψ₁(-l) K = -K Ψ₁(l)ᵀ`. -/
theorem tac_coeff_symm (hφ : IsTacAngles φ₁ φ₂) {Ψ' : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {c c' : ℕ → Matrix (Fin 4) (Fin 4) ℂ}
    (h : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution Ψ)
    (h' : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ (-l)).IsSolution Ψ')
    (hc : HasExpansion (cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ) 2 c
      fun z ↦ Ψ z * ((tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).rightFactor z)⁻¹)
    (hc' : HasExpansion (cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ) 2 c'
      fun z ↦ Ψ' z * ((tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ (-l)).rightFactor z)⁻¹)
    (h0 : c 0 = 1) (h0' : c' 0 = 1) : c' 1 * tacK = -(tacK * (c 1)ᵀ) := by
  have hl : cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ ≤ cobounded ℂ := inf_le_left
  have := ((tacData φ₁ φ₂).isPiecewiseLinear hφ.sector.disjoint).neBot_infinity
  obtain ⟨R, hR⟩ : ∃ R, R = (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).rightFactor := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ (-l)).rightFactor := ⟨_, rfl⟩
  rw [← hR] at hc
  rw [← hR'] at hc'
  have key : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ,
      Ψ' z * (R' z)⁻¹ * tacK * (Ψ z * (R z)⁻¹)ᵀ = tacK := by
    filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono hl,
      mem_inf_of_right (mem_principal_self _)] with z hz hz'
    refine tacK_mul_transpose ?_ ((tac_admissible hφ _ _ _ _ _).det_eq_one h z hz') ?_
      (tac_inv_transpose hφ h h' hz')
    · rw [hR, tacRHP_rightFactor_apply]; exact det_tacGauge hz
    · rw [hR, hR', tacRHP_rightFactor_apply, tacRHP_rightFactor_apply]
      exact tacGauge_inv_transpose hz
  have t1 := hc.tendsto_smul_sub_one hl h0
  have t2 := hc'.tendsto_smul_sub_one hl h0'
  have t3 : Tendsto (fun z ↦ Ψ z * (R z)⁻¹) (cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ) (𝓝 1) :=
    h0 ▸ (hc.mono one_le_two hl).tendsto hl
  have ct : Continuous fun X : Matrix (Fin 4) (Fin 4) ℂ ↦ Xᵀ := continuous_id.matrix_transpose
  have t4 := ((t2.mul_const tacK).mul ((ct.tendsto _).comp t3)).add
    (((ct.tendsto _).comp t1).const_mul tacK)
  have t5 : Tendsto (fun _ : ℂ ↦ (0 : Matrix (Fin 4) (Fin 4) ℂ))
      (cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ) (𝓝 (c' 1 * tacK * 1ᵀ + tacK * (c 1)ᵀ)) := by
    refine t4.congr' ?_
    filter_upwards [key] with z hz
    simp only [Function.comp]
    generalize Ψ z * (R z)⁻¹ = G at hz ⊢
    generalize Ψ' z * (R' z)⁻¹ = G' at hz ⊢
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.sub_mul, Matrix.sub_mul, hz,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    simp
  have t6 := tendsto_nhds_unique tendsto_const_nhds t5
  rw [Matrix.transpose_one, Matrix.mul_one] at t6
  exact eq_neg_of_add_eq_zero_left t6.symm

/-! ### The reflection `ζ ↦ -ζ` -/

/-- The matrix `diag (σ₁, -σ₁)`. -/
def tacSJ : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]

theorem tacSJ_mul_self : tacSJ * tacSJ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tacSJ]

theorem pauli₃_mul_mul (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pauli₃ * (pauli₃ * X * pauli₃) * pauli₃ = X := by
  simp only [Matrix.mul_assoc]
  rw [pauli₃_mul_self, Matrix.mul_one, ← Matrix.mul_assoc, pauli₃_mul_self, Matrix.one_mul]

theorem tacSJ_sandwich (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    tacSJ * tacBlock X Y * tacSJ = tacBlock (pauli₃ * Y * pauli₃) (pauli₃ * X * pauli₃) := by
  have h : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      pauli₃ * X * pauli₃ = !![X 0 0, -X 0 1; -X 1 0, X 1 1] := fun X ↦ by
    rw [Matrix.eta_fin_two X, pauli₃, Matrix.mul_fin_two, Matrix.mul_fin_two]; simp
  rw [h, h]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [tacSJ, tacBlock]

theorem tacRay_neg (k : Fin 10) : (Ray.ofAngle (tacAngle φ₁ φ₂ (k + 5))).dir =
    -(Ray.ofAngle (tacAngle φ₁ φ₂ k)).dir := by
  have h1 : ∀ {x y : ℝ}, y = x + π → exp (y * I) = -exp (x * I) := by
    rintro x y rfl; push_cast; rw [add_mul, exp_add, exp_pi_mul_I, mul_neg_one]
  have h2 : ∀ {x y : ℝ}, y = x - π → exp (y * I) = -exp (x * I) := by
    rintro x y rfl; push_cast; rw [sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one]
  simp only [Ray.dir_ofAngle]
  fin_cases k <;> first
    | (refine h1 ?_; simp [tacAngle]; done)
    | (refine h1 ?_; simp [tacAngle]; ring1)
    | (refine h2 ?_; simp [tacAngle]; done)
    | (refine h2 ?_; simp [tacAngle]; ring1)

theorem tac_neg_mem {z : ℂ} (hz : z ∈ (tacData φ₁ φ₂).contourᶜ) :
    -z ∈ (tacData φ₁ φ₂).contourᶜ := by
  intro h
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  refine hz (mem_iUnion.2 ⟨k + 5, ?_⟩)
  have e : (z - (Ray.ofAngle (tacAngle φ₁ φ₂ (k + 5))).base) *
      conj (Ray.ofAngle (tacAngle φ₁ φ₂ (k + 5))).dir =
      (-z - (Ray.ofAngle (tacAngle φ₁ φ₂ k)).base) *
        conj (Ray.ofAngle (tacAngle φ₁ φ₂ k)).dir := by
    rw [tacRay_neg, map_neg]; simp
  change 0 ≤ ((z - (Ray.ofAngle (tacAngle φ₁ φ₂ (k + 5))).base) *
      conj (Ray.ofAngle (tacAngle φ₁ φ₂ (k + 5))).dir).re ∧
    ((z - (Ray.ofAngle (tacAngle φ₁ φ₂ (k + 5))).base) *
      conj (Ray.ofAngle (tacAngle φ₁ φ₂ (k + 5))).dir).im = 0
  rw [e]
  exact hk

theorem tacGauge_neg (z : ℂ) :
    tacGauge (tacP r₂ fun _ ↦ s₂) (tacP r₁ fun _ ↦ s₁) (fun _ ↦ l) 0 z =
      tacSJ * tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 (-z) * tacSJ := by
  rw [tacGauge, tacGauge, neg_neg, mul_neg, exp_neg, inv_inv]
  generalize sqrtGauge _ _ _ = A
  generalize sqrtGauge _ _ _ = B
  rw [tacSJ_sandwich, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    pauli₃_mul_mul]

/-- **Parity**: `M(-ζ; r₁, r₂, s₁, s₂, l) = S_J M(ζ; r₂, r₁, s₂, s₁, l) S_J`. -/
theorem tac_isSolution_neg (h : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution Ψ) :
    (tacRHP φ₁ φ₂ r₂ r₁ s₂ s₁ l).IsSolution fun z ↦ tacSJ * Ψ (-z) * tacSJ := by
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℂ) = tacSJ * 1 * tacSJ := by
    rw [Matrix.mul_one, tacSJ_mul_self]
  refine h.comp_neg (R' := tacRHP φ₁ φ₂ r₂ r₁ s₂ s₁ l) (fun k ↦ k + 5) (fun k ↦ ⟨k + 5, ?_⟩)
    (fun k ↦ neg_zero.symm) tacRay_neg (fun z ↦ tac_neg_mem) tacSJ_mul_self (fun k _ ↦ ?_)
    (fun _ ↦ h1) (fun z ↦ ?_) (fun _ ↦ h1) rfl ?_
  · fin_cases k <;> rfl
  · change tacJump k = tacSJ * tacJump (k + 5) * tacSJ
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [tacJump, tacSJ, Matrix.mul_apply, Fin.sum_univ_four]
  · simp only [tacRHP]
    exact tacGauge_neg z
  · have ht : Tendsto (fun z : ℂ ↦ -z) (𝓝[(tacData φ₁ φ₂).contourᶜ] 0)
        (𝓝[(tacData φ₁ φ₂).contourᶜ] 0) := by
      refine Tendsto.inf ?_ (tendsto_principal_principal.2 fun z hz ↦ tac_neg_mem hz)
      simpa using continuous_neg.tendsto (0 : ℂ)
    have h2 : Ψ =O[𝓝[(tacData φ₁ φ₂).contourᶜ] 0] fun _ ↦ (1 : ℝ) := h.localBehavior
    exact isBigO_mul_mul tacSJ tacSJ (h2.comp_tendsto ht)

/-! ### Complex conjugation -/

/-- The matrix `diag (1, 1, -1, -1)`. -/
def tacSC : Matrix (Fin 4) (Fin 4) ℂ := tacBlock pauli₃ pauli₃

theorem tacSC_mul_self : tacSC * tacSC = 1 := by
  rw [tacSC, tacBlock_mul, pauli₃_mul_self, tacBlock_one]

/-- The reflection of the rays at the real axis. -/
def tacRefl : Fin 10 → Fin 10 := ![8, 7, 6, 5, 4, 3, 2, 1, 0, 9]

theorem tacAngle_refl {k : Fin 10} (h9 : k ≠ 9) :
    tacAngle φ₁ φ₂ (tacRefl k) = -tacAngle φ₁ φ₂ k := by
  fin_cases k <;> first
    | exact absurd rfl h9
    | (simp [tacAngle, tacRefl]; done)
    | (simp [tacAngle, tacRefl]; ring1)

theorem tacRay_refl (k : Fin 10) : (Ray.ofAngle (tacAngle φ₁ φ₂ (tacRefl k))).dir =
    conj (Ray.ofAngle (tacAngle φ₁ φ₂ k)).dir := by
  have h1 : ∀ x : ℝ, conj (exp (x * I)) = exp ((-x : ℝ) * I) := fun x ↦ by
    rw [← exp_conj]; simp
  rw [Ray.dir_ofAngle, Ray.dir_ofAngle, h1]
  by_cases h9 : k = 9
  · subst h9
    change exp ((π : ℝ) * I) = exp ((-π : ℝ) * I)
    rw [ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I]; norm_num
  · rw [tacAngle_refl h9]

theorem tac_conj_mem (hφ : IsTacAngles φ₁ φ₂) {z : ℂ} (hz : z ∈ (tacData φ₁ φ₂).contourᶜ) :
    conj z ∈ (tacData φ₁ φ₂).contourᶜ := by
  have h := hφ.sector
  rw [h.mem_contour_compl fun _ ↦ rfl] at hz ⊢
  obtain ⟨h0, h1⟩ := hz
  have h2 : arg (conj z) = -arg z := by
    rw [arg_conj, ite_eq_right (show arg z ≠ π from h.last ▸ h1 (Fin.last _))]
  refine ⟨by simpa using h0, fun k ↦ ?_⟩
  rw [h2]
  by_cases h9 : k = 9
  · subst h9
    intro h3
    rw [show tacAngle φ₁ φ₂ 9 = π from rfl] at h3
    linarith [neg_pi_lt_arg z]
  · exact fun h3 ↦ h1 _ ((neg_eq_iff_eq_neg.1 h3).trans (tacAngle_refl h9).symm)

private def reflZ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

private theorem jumpZ_reflZ : ∀ k, reflZ * jumpZ (tacRefl k) * reflZ * jumpZ k = 1 := by decide

theorem tacJump_refl (k : Fin 10) :
    tacSC * (tacJump (tacRefl k)).map conj * tacSC * tacJump k = 1 := by
  have h1 : tacSC = reflZ.map (Int.castRingHom ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tacSC, tacBlock, pauli₃, reflZ]
  have h2 : (tacJump (tacRefl k)).map conj = (jumpZ (tacRefl k)).map (Int.castRingHom ℂ) := by
    rw [tacJump_eq_map]; ext i j; simp
  rw [h1, h2, tacJump_eq_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, jumpZ_reflZ]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem tacBlock_map_conj (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (tacBlock X Y).map conj = tacBlock (X.map conj) (Y.map conj) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tacBlock]

theorem tacGauge_conj (r₁ r₂ s₁ s₂ l : ℝ) {z : ℂ} (h : z ∈ slitPlane) (h' : -z ∈ slitPlane) :
    tacSC * (tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 (conj z)).map conj *
      tacSC = tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 z := by
  have hp : ∀ r s : ℝ, ∀ z : ℂ, conj (tacP r (fun _ ↦ s) 0 (conj z)) = tacP r (fun _ ↦ s) 0 z :=
    fun r s z ↦ by simp [tacP, Complex.conj_ofNat]
  have he : conj (exp (l * conj z)) = exp (l * z) := by rw [← exp_conj]; simp
  have hs : ∀ (a : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ), (a • X).map conj = conj a • X.map conj :=
    fun a X ↦ by ext i j; simp
  have h1 := sqrtGauge_conj (hp r₁ s₁) h'
  have h2 := sqrtGauge_conj (hp r₂ s₂) h
  have hσ : pauli₃.map conj = pauli₃ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli₃]
  rw [map_neg] at h1
  rw [tacGauge, tacGauge, tacBlock_map_conj, hs, hs, map_inv₀, he, map_conj_mul, map_conj_mul, hσ,
    tacSC, tacBlock_mul, tacBlock_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, h1, h2]

/-- **Schwarz reflection** `conj M(conj ζ) = S M(ζ) S` for real parameters. -/
theorem tac_schwarz (hφ : IsTacAngles φ₁ φ₂) {s₁ s₂ l : ℝ}
    (hΨ : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution Ψ) {z : ℂ}
    (hz : z ∈ (tacData φ₁ φ₂).contourᶜ) : tacSC * (Ψ (conj z)).map conj * tacSC = Ψ z := by
  have hpl := (tacData φ₁ φ₂).isPiecewiseLinear hφ.sector.disjoint
  have h1 : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution fun z ↦
      tacSC * (Ψ (conj z)).map conj * tacSC := by
    let R' : ModelRHP (Fin 4) (Fin 10) := { tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l with
      rightFactor := fun z ↦ tacSC * (tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂)
        (fun _ ↦ l) 0 (conj z)).map conj * tacSC }
    have key : R'.IsSolution fun z ↦ tacSC * (Ψ (conj z)).map conj * tacSC := by
      have h1 : 1 = tacSC * (1 : Matrix (Fin 4) (Fin 4) ℂ).map conj * tacSC := by
        rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, tacSC_mul_self]
      refine hΨ.comp_conj (R' := R') tacRefl (fun k ↦ ⟨tacRefl k, by fin_cases k <;> rfl⟩)
        (fun k ↦ (map_zero _).symm) tacRay_refl (fun z ↦ tac_conj_mem hφ)
        hpl.isClosed.isOpen_compl tacSC_mul_self (fun k _ ↦ tacJump_refl k) (fun z ↦ h1)
        (fun z ↦ rfl) (fun z ↦ h1) rfl ?_
      have ht : Tendsto (fun z : ℂ ↦ conj z) (𝓝[(tacData φ₁ φ₂).contourᶜ] 0)
          (𝓝[(tacData φ₁ φ₂).contourᶜ] 0) := by
        refine Tendsto.inf ?_ (tendsto_principal_principal.2 fun z hz ↦ tac_conj_mem hφ hz)
        simpa using continuous_conj.tendsto (0 : ℂ)
      have h2 : Ψ =O[𝓝[(tacData φ₁ φ₂).contourᶜ] 0] fun _ ↦ (1 : ℝ) := hΨ.localBehavior
      refine isBigO_mul_mul tacSC tacSC (isBigO_matrix fun i j ↦ ?_)
      refine (((isBigO_entry (g := fun _ ↦ 1) (h2.comp_tendsto ht) i j).norm_left).congr_left
        fun z ↦ ?_).of_norm_left
      exact (norm_conj _).symm
    refine ⟨key.differentiableOn, key.hasJump, key.localBehavior, key.isBigO.congr' ?_ .rfl⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    obtain ⟨h2, h3⟩ := tac_mem_slitPlane hφ hz
    have e : R'.rightFactor z = (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).rightFactor z :=
      tacGauge_conj r₁ r₂ s₁ s₂ l h2 h3
    rw [e]
  exact ((tac_admissible hφ _ _ _ _ _).unique hΨ h1 z hz).symm

end RiemannHilbert
