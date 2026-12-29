module

public import LocalParametrices.Model.HardEdgeSymmetry

/-!
# Schwarz reflection for the hard-edge tacnode problem

* `IsHtacConn.cj`: the conjugate local form belongs to another connection matrix.
* `htac_schwarz`: `conj M(conj ζ) = S M(ζ) S` for real parameters and `ν > -1/2`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

variable {φ₁ φ₂ r₁ r₂ : ℝ} {ν c : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ}
  {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}

/-! ### Complex conjugation -/

/-- `S conj(X) S`. -/
noncomputable def tacCj (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  tacSC * X.map conj * tacSC

theorem tacCj_apply (X : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    tacCj X i j = (![1, 1, -1, -1] : Fin 4 → ℂ) i * conj (X i j) *
      (![1, 1, -1, -1] : Fin 4 → ℂ) j := by
  have h : tacSC = Matrix.diagonal ![1, 1, -1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tacSC, tacBlock, pauli₃]
  rw [tacCj, h, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]

theorem tacCj_mul (X Y : Matrix (Fin 4) (Fin 4) ℂ) : tacCj (X * Y) = tacCj X * tacCj Y := by
  rw [tacCj, tacCj, tacCj, map_conj_mul]
  calc _ = tacSC * X.map conj * 1 * Y.map conj * tacSC := by
        simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← tacSC_mul_self]; simp only [Matrix.mul_assoc]

theorem det_tacCj (h : A.det = 1) : (tacCj A).det = 1 := by
  have h1 := congrArg Matrix.det tacSC_mul_self
  rw [Matrix.det_mul, Matrix.det_one] at h1
  have h2 : (A.map conj).det = 1 := by
    have := (RingHom.map_det (starRingEnd ℂ) A).symm
    rw [h, map_one] at this
    exact this
  rw [tacCj, Matrix.det_mul, Matrix.det_mul, h2, mul_one, h1]

theorem conj_exp_pi (hν : conj ν = ν) : conj (exp (π * ν * I)) = exp (-(π * ν * I)) := by
  rw [← exp_conj]; simp [hν]

theorem conj_exp_neg_pi (hν : conj ν = ν) : conj (exp (-(π * ν * I))) = exp (π * ν * I) := by
  rw [← exp_conj]; simp [hν]

theorem tacCj_htacJump (hν : conj ν = ν) (k : Fin 10) :
    tacCj (htacJump ν (tacRefl k)) * htacJump ν k = 1 := by
  have e1 := conj_exp_pi hν
  have e2 := conj_exp_neg_pi hν
  rw [htacJump]
  set w := exp (π * ν * I)
  set v := exp (-(π * ν * I))
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [htacJumpAux, tacRefl, tacCj_apply, Matrix.mul_apply, Fin.sum_univ_four, e1, e2]

theorem tacCj_partialProd (hν : conj ν = ν) (A : Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 10) :
    tacCj (A * partialProd (htacJump ν) k.rev) =
      tacCj (A * partialProd (htacJump ν) 9) * partialProd (htacJump ν) k := by
  induction k using Fin.induction with
  | zero =>
    change _ = _ * 1
    rw [Matrix.mul_one]; rfl
  | succ j ih =>
    have h1 : partialProd (htacJump ν) j.castSucc.rev = partialProd (htacJump ν) j.succ.rev *
        htacJump ν (tacRefl j.castSucc) := by fin_cases j <;> rfl
    rw [partialProd_succ, ← Matrix.mul_assoc, ← ih, h1, ← Matrix.mul_assoc A,
      tacCj_mul _ (htacJump _ _), Matrix.mul_assoc, tacCj_htacJump hν, Matrix.mul_one]

theorem tacCj_htacPow (hν : conj ν = ν) (ℓ : ℂ) :
    tacCj (htacPow ν c (conj ℓ)) = htacPow ν (-conj c) ℓ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tacCj_apply, htacPow, tacBlock, logPow, ← exp_conj, hν]

set_option linter.flexible false in
theorem IsHtacConn.cj (hν : conj ν = ν) (hA : IsHtacConn ν c A) :
    IsHtacConn ν (-conj c) (tacCj (A * partialProd (htacJump ν) 9)) := by
  have hlog : -conj c = 0 ∨ exp (2 * π * ν * I) = -1 := hA.log.imp_left fun h ↦ by simp [h]
  refine .of_conj' (det_tacCj (det_htacConn hA.det 9)) hlog ?_
  have h1 := tacCj_partialProd hν A 5
  have h2 : A * partialProd (htacJump ν) 9 = tacBlock (htacHalf ν c) (htacHalf ν c) *
      (A * partialProd (htacJump ν) (Fin.rev 5)) * tacSJ := (hA.partialProd_add 4).symm
  have e1 : tacCj tacSJ = tacSJ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tacCj_apply, tacSJ]
  have e2 : tacBlock (htacHalf ν (-conj c)) (htacHalf ν (-conj c)) *
      tacCj (tacBlock (htacHalf ν c) (htacHalf ν c)) = 1 := by
    have e3 := conj_exp_pi hν
    have e4 := conj_exp_neg_pi hν
    have e5 := exp_mul_exp_neg (π * ν * I)
    have e6 : conj c * exp (π * ν * I) ^ 2 = -conj c := by
      rcases hA.log with h | h
      · simp [h]
      · rw [exp_two_pi_mul] at h; rw [h]; ring
    simp only [htacHalf]
    set w := exp (π * ν * I)
    set v := exp (-(π * ν * I))
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tacCj_apply, tacBlock, Matrix.mul_apply, Fin.sum_univ_four, e3, e4] <;> first
      | linear_combination e5
      | linear_combination (-(π * I * v)) * (v * e6 - conj c * w * e5)
  rw [← h1]
  rw [h2]
  rw [tacCj_mul _ tacSJ, tacCj_mul (tacBlock _ _), e1, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, e2, Matrix.one_mul]

/-- Complex conjugation reverses the order of the sectors. -/
theorem tacSector_conj {k : Fin 10} {x : ℝ}
    (hk : x ∈ Ioo (sectorLo (tacAngle φ₁ φ₂) k) (tacAngle φ₁ φ₂ k)) :
    -x ∈ Ioo (sectorLo (tacAngle φ₁ φ₂) k.rev) (tacAngle φ₁ φ₂ k.rev) := by
  have h : sectorLo (tacAngle φ₁ φ₂) k.rev = -tacAngle φ₁ φ₂ k ∧
      tacAngle φ₁ φ₂ k.rev = -sectorLo (tacAngle φ₁ φ₂) k := by
    fin_cases k
    · change π - φ₁ = -(-π + φ₁) ∧ π = - -π; constructor <;> ring
    · change π - φ₂ = -(-π + φ₂) ∧ π - φ₁ = -(-π + φ₁); constructor <;> ring
    · change φ₂ = - -φ₂ ∧ π - φ₂ = -(-π + φ₂); constructor <;> ring
    · change φ₁ = - -φ₁ ∧ φ₂ = - -φ₂; constructor <;> ring
    · change (0 : ℝ) = -0 ∧ φ₁ = - -φ₁; constructor <;> ring
    · change -φ₁ = -φ₁ ∧ (0 : ℝ) = -0; constructor <;> ring
    · change -φ₂ = -φ₂ ∧ -φ₁ = -φ₁; constructor <;> ring
    · change -π + φ₂ = -(π - φ₂) ∧ -φ₂ = -φ₂; constructor <;> ring
    · change -π + φ₁ = -(π - φ₁) ∧ -π + φ₂ = -(π - φ₂); constructor <;> ring
    · change -π = -π ∧ -π + φ₁ = -(π - φ₁); constructor <;> ring
  rw [h.1, h.2]
  exact ⟨neg_lt_neg hk.2, neg_lt_neg hk.1⟩

theorem htac_conj_mem (hφ : IsTacAngles φ₁ φ₂) {z : ℂ} (hz : z ∈ (htacData φ₁ φ₂ ν).contourᶜ) :
    conj z ∈ (htacData φ₁ φ₂ ν).contourᶜ := by
  rw [htacData_contour] at hz ⊢
  exact tac_conj_mem hφ hz

theorem tacCj_htacLocal (hφ : IsTacAngles φ₁ φ₂) (hν : conj ν = ν) {z : ℂ}
    (hz : z ∈ (htacData φ₁ φ₂ ν).contourᶜ) : tacCj (htacLocal φ₁ φ₂ ν c A (conj z)) =
      htacLocal φ₁ φ₂ ν (-conj c) (tacCj (A * partialProd (htacJump ν) 9)) z := by
  have hs := hφ.sector
  obtain ⟨h0, k, hk⟩ := hs.exists_sector (D := htacData φ₁ φ₂ ν) (fun _ ↦ rfl) hz
  have h1 := (mem_slitPlane_iff_arg.1 (htac_mem_slitPlane hφ hz).1).1
  have hk' := tacSector_conj hk
  have harg : arg (conj z) = -arg z := by rw [arg_conj, ite_eq_right h1]
  rw [← harg] at hk'
  rw [htacLocal, htacLocal, sectorForm_isSectorial hs _ _ _ _ (by simpa using h0) hk',
    sectorForm_isSectorial hs _ _ k z h0 hk]
  beta_reduce
  rw [Complex.log_conj _ h1, tacCj_mul, tacCj_htacPow hν, tacCj_partialProd hν]

/-- **Schwarz reflection** `conj M(conj ζ) = S M(ζ) S` for real parameters. -/
theorem htac_schwarz (hφ : IsTacAngles φ₁ φ₂) {ν s₁ s₂ l : ℝ} (hA : IsHtacConn ν c A)
    (hν : -(1 / 2) < ν) (hΨ : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution Ψ) {z : ℂ}
    (hz : z ∈ (htacData φ₁ φ₂ ν).contourᶜ) :
    tacSC * (Ψ (conj z)).map conj * tacSC = Ψ z := by
  have hν' : conj (ν : ℂ) = ν := conj_ofReal ν
  have hpl := (htacData φ₁ φ₂ ν).isPiecewiseLinear hφ.sector.disjoint
  have hA' := hA.cj hν'
  have h1 : (htacRHP φ₁ φ₂ r₁ r₂ ν (-conj c) (tacCj (A * partialProd (htacJump ν) 9))
      s₁ s₂ l).IsSolution fun z ↦ tacSC * (Ψ (conj z)).map conj * tacSC := by
    let R' : ModelRHP (Fin 4) (Fin 10) :=
      { htacRHP φ₁ φ₂ r₁ r₂ ν (-conj c) (tacCj (A * partialProd (htacJump ν) 9)) s₁ s₂ l with
        rightFactor := fun z ↦ tacSC * (tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂)
          (fun _ ↦ l) 0 (conj z)).map conj * tacSC }
    have key : R'.IsSolution fun z ↦ tacSC * (Ψ (conj z)).map conj * tacSC := by
      have h1 : 1 = tacSC * (1 : Matrix (Fin 4) (Fin 4) ℂ).map conj * tacSC := by
        rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, tacSC_mul_self]
      refine hΨ.comp_conj (R' := R') tacRefl (fun k ↦ ⟨tacRefl k, by fin_cases k <;> rfl⟩)
        (fun k ↦ (map_zero _).symm) tacRay_refl (fun z ↦ htac_conj_mem hφ)
        hpl.isClosed.isOpen_compl tacSC_mul_self (fun k _ ↦ tacCj_htacJump hν' k) (fun z ↦ h1)
        (fun z ↦ rfl) (fun z ↦ h1) rfl ?_
      have ht0 : Tendsto (fun z : ℂ ↦ conj z) (𝓝 0) (𝓝 0) := by
        simpa using continuous_conj.tendsto (0 : ℂ)
      have ht : Tendsto (fun z : ℂ ↦ conj z) (𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0)
          (𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0) :=
        ht0.inf (tendsto_principal_principal.2 fun z hz ↦ htac_conj_mem hφ hz)
      obtain ⟨H, hH, h2⟩ := hΨ.localBehavior
      refine ⟨fun z ↦ tacCj (H (conj z)), ?_, ?_⟩
      · filter_upwards [ht0.eventually hH] with z hz
        have h4 : DifferentiableAt ℂ (fun z ↦ (H (conj z)).map conj) z :=
          differentiableWithinAt_univ.1 (ModelRHP.differentiableWithinAt_matrix fun i j ↦ by
            have h5 := ((differentiableAt_pi.1 (differentiableAt_pi.1 hz i) j).hasDerivAt.conj_conj
              ).differentiableAt
            rw [conj_conj] at h5
            exact h5.differentiableWithinAt)
        exact ((differentiableAt_const _).mul h4).mul (differentiableAt_const _)
      · filter_upwards [ht.eventually h2, self_mem_nhdsWithin] with z hz hz'
        rw [← tacCj_htacLocal hφ hν' hz', ← tacCj_mul, ← hz]
        rfl
    refine ⟨key.differentiableOn, key.hasJump, key.localBehavior, key.isBigO.congr' ?_ .rfl⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    obtain ⟨h2, h3⟩ := htac_mem_slitPlane hφ hz
    have e : R'.rightFactor z = (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).rightFactor z :=
      tacGauge_conj r₁ r₂ s₁ s₂ l h2 h3
    rw [e]
    rfl
  have hν1 : -(1 / 2) < (ν : ℂ).re := by simpa using hν
  exact htac_unique hφ hA.det (hA'.isSolution hA hν1 hφ h1) hΨ hz

end RiemannHilbert
