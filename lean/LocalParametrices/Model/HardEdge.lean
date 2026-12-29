module

public import LocalParametrices.Model.HardEdgeJump

/-!
# The hard-edge tacnode model problem

A `4 × 4` problem on the ten rays of the tacnode problem, with the same behaviour at infinity. The
jumps contain the factors `exp (± π i ν)`, and the solution has a singularity `ζ ^ (± ν)` at the
origin, possibly with a logarithm.

* `htacLocal`: the local form `diag (ζ^ν, ζ^ν, ζ^(-ν), ζ^(-ν)) (1 + c log ζ (E₁₃ + E₂₄)) A_k`.
* `htacLocal_hasJump`: the local form has the right jumps.
* `htacRHP`: the model problem.
* `htac_admissible`: solutions are unique, with determinant one.
* `htac_isSolution_neg`: `M(-ζ; r₁, r₂, s₁, s₂) = S_J M(ζ; r₂, r₁, s₂, s₁) S_J`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The local form -/

/-- `diag (ζ^ν, ζ^ν, ζ^(-ν), ζ^(-ν)) (1 + c log ζ (E₁₃ + E₂₄))` in terms of `ℓ = log ζ`. -/
noncomputable def htacPow (ν c ℓ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  tacBlock (logPow ν c ℓ) (logPow ν c ℓ)

/-- The local form at the origin. -/
noncomputable def htacLocal (φ₁ φ₂ : ℝ) (ν c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) (z : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  sectorForm (tacAngle φ₁ φ₂) (htacPow ν c) (fun k ↦ A * partialProd (htacJump ν) k) z

variable {φ₁ φ₂ r₁ r₂ : ℝ} {ν c s₁ s₂ l : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ}

theorem det_htacPow (ℓ : ℂ) : (htacPow ν c ℓ).det = 1 := by
  rw [htacPow, det_tacBlock, det_logPow, one_mul]

/-- A turn by the angle `-π`. -/
theorem logPow_sub_half (h : c = 0 ∨ exp (2 * π * ν * I) = -1) (ℓ : ℂ) :
    logPow ν c (ℓ - π * I) = pauli₃ * logPow ν c ℓ * htacHalf ν c := by
  have e1 : exp (ν * (ℓ - π * I)) = exp (ν * ℓ) * exp (-(π * ν * I)) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-(ν * (ℓ - π * I))) = exp (-(ν * ℓ)) * exp (π * ν * I) := by
    rw [← exp_add]; congr 1; ring
  have e3 : c * exp (-(π * ν * I)) = -(c * exp (π * ν * I)) := by
    rcases h with rfl | h
    · simp
    · have e4 : exp (2 * π * ν * I) = exp (π * ν * I) ^ 2 := by
        rw [← exp_natCast_mul]; congr 1; push_cast; ring
      rw [e4] at h
      linear_combination (c * exp (-(π * ν * I))) * h -
        c * exp (π * ν * I) * exp_mul_exp_neg (π * ν * I)
  rw [logPow, e1, e2, logPow, htacHalf, pauli₃, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  match i, j with
  | 0, 0 => simp
  | 0, 1 =>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination exp (ν * ℓ) * ℓ * e3
  | 1, 0 => simp
  | 1, 1 => simp

theorem htacPow_sub_half (h : c = 0 ∨ exp (2 * π * ν * I) = -1) (ℓ : ℂ) :
    htacPow ν c (ℓ - π * I) =
      tacSC * htacPow ν c ℓ * tacBlock (htacHalf ν c) (htacHalf ν c) := by
  rw [htacPow, logPow_sub_half h, htacPow, tacSC, tacBlock_mul, tacBlock_mul]

/-- The jumps of the local form are those of the problem. -/
theorem htacLocal_cut (hA : IsHtacConn ν c A) (ℓ : ℂ) :
    htacPow ν c (ℓ - 2 * π * I) * (A * partialProd (htacJump ν) 0) =
      htacPow ν c ℓ * (A * partialProd (htacJump ν) (Fin.last 9)) * htacJump ν (Fin.last 9) := by
  have h1 := hA.partialProd_add 4
  have h2 := hA.conj'
  have hS := tacSJ_mul_self
  rw [show ℓ - 2 * π * I = ℓ - π * I - π * I by ring, htacPow_sub_half hA.log,
    htacPow_sub_half hA.log]
  change _ * (A * 1) = _ * (A * partialProd (htacJump ν) 9) * htacJump ν 9
  change _ * (A * partialProd (htacJump ν) 4) * tacSJ = A * partialProd (htacJump ν) 9 at h1
  rw [Matrix.mul_one, ← h1, htacJump_add ν 9]
  change _ = _ * (tacSJ * htacJump ν 4 * tacSJ)
  have h3 : A * partialProd (htacJump ν) 5 = A * partialProd (htacJump ν) 4 * htacJump ν 4 := by
    rw [Matrix.mul_assoc]; rfl
  rw [h3] at h2
  generalize tacBlock (htacHalf ν c) (htacHalf ν c) = H at *
  -- the two factors `S` and the normal form
  calc _ = tacSC * (tacSC * htacPow ν c ℓ * H) * (H * A) := by simp only [Matrix.mul_assoc]
    _ = (tacSC * tacSC) * htacPow ν c ℓ * H * (H * A) := by simp only [Matrix.mul_assoc]
    _ = htacPow ν c ℓ * H * (A * partialProd (htacJump ν) 4 * htacJump ν 4 * tacSJ) := by
      rw [tacSC_mul_self, Matrix.one_mul, h2]
    _ = htacPow ν c ℓ * H * (A * partialProd (htacJump ν) 4 * (tacSJ * tacSJ) * htacJump ν 4 *
        tacSJ) := by rw [hS, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-! ### The model problem -/

/-- The rays with their jumps. -/
noncomputable def htacData (φ₁ φ₂ : ℝ) (ν : ℂ) : JumpData (Fin 4) (Fin 10) where
  ray k := Ray.ofAngle (tacAngle φ₁ φ₂ k)
  jump k _ := htacJump ν k

theorem htacData_contour : (htacData φ₁ φ₂ ν).contour = (tacData φ₁ φ₂).contour := by
  simp only [JumpData.contour, htacData, tacData]

/-- The hard-edge tacnode model problem. -/
noncomputable def htacRHP (φ₁ φ₂ r₁ r₂ : ℝ) (ν c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (s₁ s₂ l : ℂ) : ModelRHP (Fin 4) (Fin 10) where
  toJumpData := htacData φ₁ φ₂ ν
  localBehavior Ψ := HasLocalForm (htacLocal φ₁ φ₂ ν c A) Ψ (htacData φ₁ φ₂ ν).contour 0
  leftFactor _ := 1
  rightFactor := tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0
  expansion _ := 1
  decay := 1

theorem det_htacConn (hA : A.det = 1) (k : Fin 10) :
    (A * partialProd (htacJump ν) k).det = 1 := by
  rw [Matrix.det_mul, hA, det_partialProd (det_htacJump ν), one_mul]

theorem det_htacLocal (hA : A.det = 1) (z : ℂ) : (htacLocal φ₁ φ₂ ν c A z).det = 1 :=
  det_sectorForm det_htacPow (det_htacConn hA) z

theorem _root_.Continuous.tacBlock {T : Type*} [TopologicalSpace T]
    {X Y : T → Matrix (Fin 2) (Fin 2) ℂ} (hX : Continuous X) (hY : Continuous Y) :
    Continuous fun t ↦ tacBlock (X t) (Y t) :=
  continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [RiemannHilbert.tacBlock] <;> first
      | exact hX.matrix_elem _ _
      | exact hY.matrix_elem _ _
      | exact continuous_const

theorem continuous_htacPow : Continuous (htacPow ν c) :=
  continuous_logPow.tacBlock continuous_logPow

theorem htac_mem_slitPlane (hφ : IsTacAngles φ₁ φ₂) {z : ℂ}
    (hz : z ∈ (htacData φ₁ φ₂ ν).contourᶜ) : z ∈ slitPlane ∧ -z ∈ slitPlane :=
  tac_mem_slitPlane hφ (htacData_contour (ν := ν) ▸ hz)

theorem htac_neg_mem {z : ℂ} (hz : z ∈ (htacData φ₁ φ₂ ν).contourᶜ) :
    -z ∈ (htacData φ₁ φ₂ ν).contourᶜ := by
  rw [htacData_contour] at hz ⊢
  exact tac_neg_mem hz

/-- **The local form has the jumps of the problem.** -/
theorem htacLocal_hasJump (hφ : IsTacAngles φ₁ φ₂) (hA : IsHtacConn ν c A) :
    (htacData φ₁ φ₂ ν).HasJump (htacLocal φ₁ φ₂ ν c A) :=
  sectorForm_hasJump hφ.sector (fun _ ↦ rfl) (J := htacJump ν) (fun _ _ ↦ rfl) continuous_htacPow
    (fun j ↦ by rw [partialProd_succ, Matrix.mul_assoc]) (htacLocal_cut hA)

/-- **Determinant one and uniqueness.** -/
theorem htac_admissible (hφ : IsTacAngles φ₁ φ₂) (hA : A.det = 1) (r₁ r₂ : ℝ)
    (ν c s₁ s₂ l : ℂ) : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).Admissible := by
  refine .of_localForm hφ.sector.disjoint
    (basePoints_of_angles (θ := tacAngle φ₁ φ₂) fun _ ↦ rfl) (fun k _ ↦ det_htacJump ν k)
    (fun _ ↦ rfl) ?_ (fun _ ↦ rfl) one_pos (fun Ψ hΨ ↦ hΨ) (.of_forall fun z ↦ det_htacLocal hA z)
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  simp only [htacRHP]
  exact det_tacGauge (slitPlane_ne_zero (htac_mem_slitPlane hφ hz).1)

theorem htac_det_eq_one (hφ : IsTacAngles φ₁ φ₂) (hA : A.det = 1)
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (h : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution Ψ) :
    ∀ z ∈ (htacData φ₁ φ₂ ν).contourᶜ, (Ψ z).det = 1 :=
  (htac_admissible hφ hA _ _ _ _ _ _ _).det_eq_one h

theorem htac_unique (hφ : IsTacAngles φ₁ φ₂) (hA : A.det = 1) {Ψ Ψ' : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (h : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution Ψ)
    (h' : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution Ψ') :
    EqOn Ψ Ψ' (htacData φ₁ φ₂ ν).contourᶜ :=
  (htac_admissible hφ hA _ _ _ _ _ _ _).unique h h'

/-! ### The reflection `ζ ↦ -ζ` -/

/-- Opposite sectors. -/
theorem tacAngle_natAdd (φ₁ φ₂ : ℝ) (k : Fin 5) :
    tacAngle φ₁ φ₂ (k.natAdd 5) = tacAngle φ₁ φ₂ (k.castAdd 5) + π ∧
      sectorLo (tacAngle φ₁ φ₂) (k.natAdd 5) = sectorLo (tacAngle φ₁ φ₂) (k.castAdd 5) + π := by
  fin_cases k
  · change φ₁ = -π + φ₁ + π ∧ (0 : ℝ) = -π + π; constructor <;> ring
  · change φ₂ = -π + φ₂ + π ∧ φ₁ = -π + φ₁ + π; constructor <;> ring
  · change π - φ₂ = -φ₂ + π ∧ φ₂ = -π + φ₂ + π; constructor <;> ring
  · change π - φ₁ = -φ₁ + π ∧ π - φ₂ = -φ₂ + π; constructor <;> ring
  · change π = 0 + π ∧ π - φ₁ = -φ₁ + π; constructor <;> ring

/-- The local form at opposite points. -/
theorem htacLocal_neg (hφ : IsTacAngles φ₁ φ₂) (hA : IsHtacConn ν c A) {z : ℂ}
    (hz : z ∈ (htacData φ₁ φ₂ ν).contourᶜ) :
    htacLocal φ₁ φ₂ ν c A (-z) * tacSJ = tacSC * htacLocal φ₁ φ₂ ν c A z := by
  have hs := hφ.sector
  -- the case of the upper half plane
  have key : ∀ z ∈ (htacData φ₁ φ₂ ν).contourᶜ, 0 < z.im →
      htacLocal φ₁ φ₂ ν c A (-z) * tacSJ = tacSC * htacLocal φ₁ φ₂ ν c A z := by
    intro z hz him
    have hz' := htac_neg_mem hz
    obtain ⟨h0, k, hk⟩ := hs.exists_sector (D := htacData φ₁ φ₂ ν) (fun _ ↦ rfl) hz'
    have e1 : arg (-z) = arg z - π := arg_neg_eq_arg_sub_pi_of_im_pos him
    have e2 : log (-z) = log z - π * I := by
      rw [log, log, norm_neg, e1]; push_cast; ring
    have h1 : arg (-z) < 0 := by rw [arg_neg_iff, neg_im]; linarith
    have hk5 : (k : ℕ) < 5 := by
      by_contra h2
      have h3 : tacAngle φ₁ φ₂ 4 ≤ sectorLo (tacAngle φ₁ φ₂) k := hs.le_sectorLo (by
        rw [Fin.lt_def]; exact Nat.not_lt.1 h2)
      rw [tacAngle_four] at h3
      linarith [hk.1]
    have hk' : arg z ∈ Ioo (sectorLo (tacAngle φ₁ φ₂) (Fin.natAdd 5 ⟨k, hk5⟩))
        (tacAngle φ₁ φ₂ (Fin.natAdd 5 ⟨k, hk5⟩)) := by
      have e3 : arg z = arg (-z) + π := by rw [e1]; ring
      obtain ⟨h4, h5⟩ := tacAngle_natAdd φ₁ φ₂ ⟨k, hk5⟩
      rw [e3, h4, h5]
      exact ⟨by linarith [show sectorLo (tacAngle φ₁ φ₂) (Fin.castAdd 5 ⟨k, hk5⟩) < arg (-z) from
        hk.1], by linarith [show arg (-z) < tacAngle φ₁ φ₂ (Fin.castAdd 5 ⟨k, hk5⟩) from hk.2]⟩
    have hz0 : z ≠ 0 := neg_ne_zero.1 h0
    rw [htacLocal, htacLocal, sectorForm_isSectorial hs _ _ k (-z) h0 hk,
      sectorForm_isSectorial hs _ _ _ z hz0 hk']
    beta_reduce
    rw [e2, htacPow_sub_half hA.log, ← hA.partialProd_add]
    change _ * (A * partialProd (htacJump ν) k) * tacSJ =
      _ * (_ * (_ * (A * partialProd (htacJump ν) k) * tacSJ))
    simp only [Matrix.mul_assoc]
  rcases lt_trichotomy z.im 0 with him | him | him
  · have h1 := key (-z) (htac_neg_mem hz) (by rw [neg_im]; linarith)
    rw [neg_neg] at h1
    have h2 := congrArg (fun X ↦ tacSC * X * tacSJ) h1
    beta_reduce at h2
    rw [Matrix.mul_assoc _ _ tacSJ, Matrix.mul_assoc _ tacSJ tacSJ, tacSJ_mul_self, Matrix.mul_one,
      ← Matrix.mul_assoc tacSC tacSC, tacSC_mul_self, Matrix.one_mul] at h2
    exact h2.symm
  · obtain ⟨h1, h2⟩ := htac_mem_slitPlane hφ hz
    rw [mem_slitPlane_iff] at h1 h2
    rw [neg_re, neg_im] at h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · linarith
      · exact absurd (by rw [him, neg_zero]) h2
    · exact absurd him h1
  · exact key z hz him

theorem tendsto_neg_htac : Tendsto (fun z : ℂ ↦ -z) (𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0)
    (𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0) := by
  refine Tendsto.inf ?_ (tendsto_principal_principal.2 fun z hz ↦ htac_neg_mem hz)
  simpa using continuous_neg.tendsto (0 : ℂ)

/-- **Parity**: `M(-ζ; r₁, r₂, s₁, s₂, l) = S_J M(ζ; r₂, r₁, s₂, s₁, l) S_J`. -/
theorem htac_isSolution_neg (hφ : IsTacAngles φ₁ φ₂) (hA : IsHtacConn ν c A)
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (h : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution Ψ) :
    (htacRHP φ₁ φ₂ r₂ r₁ ν c A s₂ s₁ l).IsSolution fun z ↦ tacSJ * Ψ (-z) * tacSJ := by
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℂ) = tacSJ * 1 * tacSJ := by
    rw [Matrix.mul_one, tacSJ_mul_self]
  refine h.comp_neg (R' := htacRHP φ₁ φ₂ r₂ r₁ ν c A s₂ s₁ l) (fun k ↦ k + 5)
    (fun k ↦ ⟨k + 5, by fin_cases k <;> rfl⟩) (fun k ↦ neg_zero.symm) tacRay_neg
    (fun z ↦ htac_neg_mem) tacSJ_mul_self (fun k _ ↦ htacJump_add ν k) (fun _ ↦ h1) (fun z ↦ ?_)
    (fun _ ↦ h1) rfl ?_
  · simp only [htacRHP]
    exact tacGauge_neg z
  · obtain ⟨H, hH, h2⟩ := h.localBehavior
    refine ⟨fun z ↦ tacSJ * H (-z) * tacSC, ?_, ?_⟩
    · have h3 : ∀ᶠ z : ℂ in 𝓝 0, DifferentiableAt ℂ H (-z) :=
        (show Tendsto (fun z : ℂ ↦ -z) (𝓝 0) (𝓝 0) by
          simpa using continuous_neg.tendsto (0 : ℂ)).eventually hH
      filter_upwards [h3] with z hz
      exact ((hz.comp z differentiable_neg.differentiableAt).const_mul _).mul_const _
    · filter_upwards [tendsto_neg_htac.eventually h2, self_mem_nhdsWithin] with z hz hz'
      rw [hz]
      simp only [Matrix.mul_assoc]
      rw [htacLocal_neg hφ hA hz']

end RiemannHilbert
