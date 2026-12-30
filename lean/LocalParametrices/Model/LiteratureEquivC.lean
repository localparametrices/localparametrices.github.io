module

public import LocalParametrices.RiemannHilbert.Gauge
public import LocalParametrices.Model.AiryExt
public import LocalParametrices.Model.Bessel
public import LocalParametrices.Model.Hermite
public import LocalParametrices.Model.LiteratureEquivA
public import LocalParametrices.Model.HardEdge
public import LocalParametrices.Model.PainleveII
public import LocalParametrices.Model.PainleveXXXIV
public import LocalParametrices.Model.ParabolicCylinder
public import LocalParametrices.Model.Miller
public import LocalParametrices.Model.Pearcey

/-!
# Primary-paper orientation & gauge equivalences (Part C: Chapters 1, 2, 3, 8, 10, 14, 17, 18, 19)

Exact ray-reversal, constant-gauge, and scaling equivalences completing the primary-literature
return maps across the library:

1. **Chapter 1 (Airy)** — `[DKMVZ1999]`, `[Deift1999]`: inward-ray orientation reversal on
   `Σ₂, Σ₃, Σ₄` with constant left gauge `airyDKMVZLeft`.
2. **Chapter 2 (Bessel)** — `[KMVAV2004]`: inward-ray orientation reversal on all three rays.
3. **Chapter 3 (Birth-of-a-Cut Hermite)** — `[Deift1999]`, `[Claeys2008]`: left-to-right `ℝ`
   orientation reversal for both `hermiteY` and constant-jump `hermitePsi`, plus Gaussian weight
   rescaling `γ^{-k σ₃ / 2} Y_k(√γ ζ)` (`γ > 0`).
4. **Chapter 8 (Hard-Edge Painlevé III)** — `[XuDaiZhao2014]`: inward-ray orientation reversal
   on all three Bessel rays for the rescaled solution `xdzPiii`.
5. **Chapter 10 (Hard-Edge Tacnode)** — `[Delvaux2013]`: constant conjugation
   `N_Delvaux = D⁻¹ P₁₂ M P₁₂ D` transforming the 10-ray jumps.
6. **Chapter 14 (Painlevé II)** — `[ClaeysKuijlaars2006]`: inward-ray reversal on `Σ₃, Σ₄` for
   the 4-ray Hastings–McLeod reduction.
7. **Chapter 17 (Painlevé XXXIV)** — `[IKO2008]`: inward-ray reversal on `Σ₂, Σ₃, Σ₄` together
   with the parameter conversion `α = 2 α_IKO`.
8. **Chapter 18 (Parabolic Cylinder)** — `[Its1981]`, `[Miller2018]`: inward-ray reversal on
   `Σ₂, Σ₃, Σ₄` for `pcFocusingPsi` and for Miller's symmetric `τ_+ = τ_- = τ` specialization.
9. **Chapter 19 (Pearcey)** — `[BleherKuijlaars2007]`: inward-ray reversal on `Σ₂, Σ₃, Σ₄`
   together with the left-factor return map `Φ_BK(ζ; ρ) = -√(2π) e^{ρ²/6} C₀(ρ) Ψ(ζ; ρ)`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate Matrix

namespace RiemannHilbert

/-! ### Shared helper: inward-oriented jump on a geometric ray -/

/-- A matrix function `Ψ` satisfies the **inward-oriented** jump `Ψ_+ = Ψ_- J_in` on the open ray
`γ.carrier` when its boundary values from the inward-left (`γ.right`) and inward-right (`γ.left`)
banks satisfy `lim_{γ.right} Ψ = (lim_{γ.left} Ψ) * J_in`. -/
def HasInwardJumpAt {n : Type*} [Fintype n] [DecidableEq n] (γ : Ray)
    (Ψ : ℂ → Matrix n n ℂ) (z : ℂ) (J_in : Matrix n n ℂ) : Prop :=
  ∃ B : Matrix n n ℂ, HasBoundaryValue Ψ γ.left z B ∧ HasBoundaryValue Ψ γ.right z (B * J_in)

/-- Reversing an outward jump `J` with right inverse `J_in` (`J * J_in = 1`) produces an inward
jump `J_in` on the same geometric ray `γ.carrier`. -/
theorem hasInwardJumpAt_of_outward {n : Type*} [Fintype n] [DecidableEq n] {γ : Ray}
    {Ψ : ℂ → Matrix n n ℂ} {z : ℂ} {J J_in : Matrix n n ℂ} (hinv : J * J_in = 1)
    (h : ∃ A : Matrix n n ℂ, HasBoundaryValue Ψ γ.right z A ∧ HasBoundaryValue Ψ γ.left z (A * J)) :
    HasInwardJumpAt γ Ψ z J_in := by
  have hrev := exists_boundaryValues_reverse hinv h
  rwa [Ray.reverse_right, Ray.reverse_left] at hrev

/-- Left constant multiplication preserves inward jumps. -/
theorem HasInwardJumpAt.const_mul {n : Type*} [Fintype n] [DecidableEq n] {γ : Ray}
    {Ψ : ℂ → Matrix n n ℂ} {z : ℂ} {J_in : Matrix n n ℂ} (L : Matrix n n ℂ)
    (h : HasInwardJumpAt γ Ψ z J_in) :
    HasInwardJumpAt γ (fun w ↦ L * Ψ w) z J_in := by
  obtain ⟨B, hL, hR⟩ := h
  refine ⟨L * B, hL.const_mul L, ?_⟩
  rw [Matrix.mul_assoc]
  exact hR.const_mul L

/-! ### 1. Chapter 1 (Airy): `[DKMVZ1999]`, `[Deift1999]` -/

section AiryDKMVZ

/-- Classical `[DKMVZ1999]` / `[Deift1999]` Airy jump matrices (outward on `Σ₁`, inward on
`Σ₂, Σ₃, Σ₄`). -/
def airyDKMVZJump : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 1; 0, 1], !![1, 0; 1, 1], !![0, 1; -1, 0], !![1, 0; 1, 1]]

theorem airyJump_mul_dkmvz (k : Fin 4) (hk : k ≠ 0) :
    airyJump k * airyDKMVZJump k = 1 := by
  fin_cases k
  · exact absurd rfl hk
  · ext i j; fin_cases i <;> fin_cases j <;> simp [airyJump, airyDKMVZJump]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [airyJump, airyDKMVZJump]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [airyJump, airyDKMVZJump]

/-- **Chapter 1 (`[DKMVZ1999]` / `[Deift1999]`):** On the three reversed rays `Σ₂, Σ₃, Σ₄`
(`k = 1, 2, 3`), `L * airyPsi` (in particular `airyDKMVZLeft * airyPsi`) satisfies the classical
inward-oriented jumps `[[1,0],[1,1]]`, `[[0,1],[-1,0]]`, `[[1,0],[1,1]]`, while on `Σ₁` (`k = 0`)
it retains the outward jump `[[1,1],[0,1]]`. -/
theorem dkmvzAiry_hasJump (L : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ z ∈ (Ray.ofAngle (airyAngle 0)).carrier, z ∉ airyJumpData.basePoints →
      ∃ A, HasBoundaryValue (fun w ↦ L * airyPsi w) (Ray.ofAngle (airyAngle 0)).right z A ∧
        HasBoundaryValue (fun w ↦ L * airyPsi w) (Ray.ofAngle (airyAngle 0)).left z
          (A * airyDKMVZJump 0)) ∧
    (∀ (k : Fin 4), k ≠ 0 → ∀ z ∈ (Ray.ofAngle (airyAngle k)).carrier,
      z ∉ airyJumpData.basePoints →
      HasInwardJumpAt (Ray.ofAngle (airyAngle k)) (fun w ↦ L * airyPsi w) z (airyDKMVZJump k)) := by
  refine ⟨fun z hz hzb ↦ ?_, fun k hk z hz hzb ↦ ?_⟩
  · obtain ⟨A, hR, hL⟩ := airy_hasJump 0 z hz hzb
    refine ⟨L * A, hR.const_mul L, ?_⟩
    rw [Matrix.mul_assoc]
    exact hL.const_mul L
  · exact (hasInwardJumpAt_of_outward (airyJump_mul_dkmvz k hk) (airy_hasJump k z hz hzb)).const_mul L

end AiryDKMVZ

/-! ### 2. Chapter 2 (Bessel): `[KMVAV2004]` -/

section BesselKMVAV

/-- Classical inward-ray Bessel jump matrices of `[KMVAV2004, Section 6]`. -/
noncomputable def kmvavBesselJump (α : ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; exp (π * α * I), 1], !![0, 1; -1, 0], !![1, 0; exp (-(π * α * I)), 1]]

theorem besselJump_mul_kmvav (α : ℝ) (k : Fin 3) :
    besselJump α k * kmvavBesselJump α k = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [besselJump, kmvavBesselJump]

/-- **Chapter 2 (`[KMVAV2004, Section 6]`):** Reversing all three Bessel rays to inward orientation
maps `besselPsi α` directly to the classical KMVAV jump matrices. -/
theorem kmvavBessel_hasJump {α : ℝ} (hα : -1 < α) (k : Fin 3) {z : ℂ}
    (hz : z ∈ (Ray.ofAngle (besselAngle k)).carrier) (hzb : z ∉ (besselJumpData α).basePoints) :
    HasInwardJumpAt (Ray.ofAngle (besselAngle k)) (besselPsi α) z (kmvavBesselJump α k) :=
  hasInwardJumpAt_of_outward (besselJump_mul_kmvav α k) ((besselPsi_isSolution hα).hasJump k z hz hzb)

end BesselKMVAV

/-! ### 3. Chapter 3 (Birth-of-a-Cut Hermite): `[Deift1999]`, `[Claeys2008]` -/

section HermiteLit

/-- **Chapter 3 (`[Deift1999]`):** Reversing `Σ₂ = (-∞, 0)` to left-to-right gives the uniform
classical Fokas–Its–Kitaev Hermite jump `[[1, e^{-ζ²}], [0, 1]]` on both halves of `ℝ \ {0}`. -/
theorem hermite_classical_hasJump (k : ℕ) :
    (∀ z ∈ (realRays 0).carrier, z ∉ hermiteJumpData.basePoints →
      ∃ A, HasBoundaryValue (hermiteY k) (realRays 0).right z A ∧
        HasBoundaryValue (hermiteY k) (realRays 0).left z (A * !![1, exp (-z ^ 2); 0, 1])) ∧
    (∀ z ∈ (realRays 1).carrier, z ∉ hermiteJumpData.basePoints →
      HasInwardJumpAt (realRays 1) (hermiteY k) z !![1, exp (-z ^ 2); 0, 1]) := by
  refine ⟨fun z hz hzb ↦ hermiteY_hasJump k 0 z hz hzb, fun z hz hzb ↦ ?_⟩
  refine hasInwardJumpAt_of_outward ?_ (hermiteY_hasJump k 1 z hz hzb)
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermiteJumpData]

/-- **Chapter 3 (`[Claeys2008]`):** Reversing `Σ₂ = (-∞, 0)` to left-to-right gives the constant
jump `[[1, 1], [0, 1]]` for `Ψ_k(ζ) = Y_k(ζ) e^{-(1/2) ζ² σ₃}` on both halves of `ℝ \ {0}`. -/
theorem hermitePsi_classical_hasJump (k : ℕ) :
    (∀ z ∈ (realRays 0).carrier, z ∉ hermitePsiJumpData.basePoints →
      ∃ A, HasBoundaryValue (hermitePsi k) (realRays 0).right z A ∧
        HasBoundaryValue (hermitePsi k) (realRays 0).left z (A * !![1, 1; 0, 1])) ∧
    (∀ z ∈ (realRays 1).carrier, z ∉ hermitePsiJumpData.basePoints →
      HasInwardJumpAt (realRays 1) (hermitePsi k) z !![1, 1; 0, 1]) := by
  refine ⟨fun z hz hzb ↦ hermitePsi_hasJump k 0 z hz hzb, fun z hz hzb ↦ ?_⟩
  refine hasInwardJumpAt_of_outward ?_ (hermitePsi_hasJump k 1 z hz hzb)
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermitePsiJumpData]

/-- Gaussian weight rescaling: for `γ > 0`, `Y_k^{(γ)}(ζ) := diag(γ^{-k/2}, γ^{k/2}) Y_k(√γ ζ)`
has outward jumps `[[1, ±e^{-γ ζ²}], [0, 1]]` on `Σ₁, Σ₂`. -/
noncomputable def hermiteScaledY (k : ℕ) (γ : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt γ : ℂ) ^ k)⁻¹, 0; 0, (Real.sqrt γ : ℂ) ^ k] * hermiteY k ((Real.sqrt γ : ℂ) * ζ)

noncomputable def hermiteScaledJumpData (γ : ℝ) : JumpData (Fin 2) (Fin 2) where
  ray := realRays
  jump := ![fun ζ ↦ !![1, exp (-(γ : ℂ) * ζ ^ 2); 0, 1],
    fun ζ ↦ !![1, -exp (-(γ : ℂ) * ζ ^ 2); 0, 1]]

theorem hermiteScaledY_hasJump (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (hermiteScaledJumpData γ).HasJump (hermiteScaledY k γ) := by
  have hs : (Real.sqrt γ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hγ).ne'
  have hnorm : ‖(Real.sqrt γ : ℂ)‖ = Real.sqrt γ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg γ)]
  have hdiv : (Real.sqrt γ : ℂ) / (‖(Real.sqrt γ : ℂ)‖ : ℂ) = 1 := by
    rw [hnorm, div_self hs]
  have h0 := (hermiteY_hasJump k).comp_affine (D' := hermiteScaledJumpData γ) (d := 0) hs id
    Function.surjective_id
    (fun j ↦ by fin_cases j <;> simp [hermiteJumpData, hermiteScaledJumpData, realRays])
    (fun j ↦ by
      change (realRays j).dir = (Real.sqrt γ : ℂ) / (‖(Real.sqrt γ : ℂ)‖ : ℂ) * (realRays j).dir
      rw [hdiv, one_mul])
    !![((Real.sqrt γ : ℂ) ^ k)⁻¹, 0; 0, (Real.sqrt γ : ℂ) ^ k] 1 1 (Matrix.mul_one 1)
    (fun j z ↦ by
      fin_cases j <;> simp [hermiteJumpData, hermiteScaledJumpData, mul_pow,
        ← Complex.ofReal_pow, Real.sq_sqrt hγ.le, neg_mul])
  have hfun : (fun z ↦ !![((Real.sqrt γ : ℂ) ^ k)⁻¹, 0; 0, (Real.sqrt γ : ℂ) ^ k] *
      hermiteY k ((Real.sqrt γ : ℂ) * z + 0) * 1) = hermiteScaledY k γ := by
    funext z; simp only [add_zero, Matrix.mul_one, hermiteScaledY]
  rwa [hfun] at h0

end HermiteLit

/-! ### 4. Chapter 8 (Hard-Edge Painlevé III): `[XuDaiZhao2014]` inward rays -/

section HardEdgePIIILit

/-- Classical inward-ray Bessel jumps in the `piiiAngle` ray ordering (`-2π/3, 2π/3, π`). -/
noncomputable def xdzClassicalJump (α : ℂ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; exp (-(I * π * α)), 1], !![1, 0; exp (I * π * α), 1], !![0, 1; -1, 0]]

/-- **Chapter 8 (`[XuDaiZhao2014, Section 2]`):** Reversing all three Bessel rays on the rescaled
solution `z ↦ xdzScaleInv * Ψ (z / 4)` yields the classical inward-oriented jumps of
`[XuDaiZhao2014]`. -/
theorem xdzPiii_classical_hasJump {α β s : ℂ} {E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : (piiiRHP α β E s).IsSolution Ψ)
    (k : Fin 3) {z : ℂ} (hz : z ∈ (Ray.ofAngle (piiiAngle k)).carrier)
    (hzb : z ∉ (xdzPiiiRHP α β E (2 * s)).basePoints) :
    HasInwardJumpAt (Ray.ofAngle (piiiAngle k)) (fun w ↦ xdzScaleInv * Ψ (w / 4)) z
      (xdzClassicalJump α k) := by
  have hsol := xdzPiii_isSolution hΨ
  have hj := hsol.hasJump k z hz hzb
  refine hasInwardJumpAt_of_outward ?_ hj
  change piiiJump α k * xdzClassicalJump α k = 1
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [piiiJump, xdzClassicalJump]

end HardEdgePIIILit

/-! ### 5. Chapter 10 (Hard-Edge Tacnode): `[Delvaux2013]` `N`-matrix gauge -/

section HardEdgeTacnodeLit

/-- The constant conjugation matrix `P₁₂ D` (`D = diag(-i, 1, 1, -i)`, `P₁₂ = diag(σ₁, 1, 1)`)
mapping Delvaux's `M` to `N = D⁻¹ P₁₂ M P₁₂ D`. -/
def delvauxP12D : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0; -I, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, -I]

def delvauxP12DInv : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, I, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, I]

theorem delvauxP12D_mul_inv : delvauxP12D * delvauxP12DInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [delvauxP12D, delvauxP12DInv, Matrix.mul_apply, Fin.sum_univ_four]

theorem delvauxP12DInv_mul : delvauxP12DInv * delvauxP12D = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [delvauxP12D, delvauxP12DInv, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Chapter 10 (`[Delvaux2013]`):** Conjugating any solution `M` of the 10-ray hard-edge tacnode
RHP by `D⁻¹ P₁₂ · P₁₂ D` conjugates all ten outward jump matrices cleanly. -/
theorem delvauxN_hasJump {φ₁ φ₂ : ℝ} {ν : ℂ} {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : (htacData φ₁ φ₂ ν).HasJump M) :
    JumpData.HasJump
      { ray := (htacData φ₁ φ₂ ν).ray
        jump := fun k _ ↦ delvauxP12DInv * htacJump ν k * delvauxP12D }
      (fun z ↦ delvauxP12DInv * M z * delvauxP12D) :=
  hM.const_gauge
    (D' := { ray := (htacData φ₁ φ₂ ν).ray
             jump := fun k _ ↦ delvauxP12DInv * htacJump ν k * delvauxP12D })
    rfl delvauxP12DInv delvauxP12D delvauxP12DInv delvauxP12D_mul_inv (fun _ _ ↦ rfl)

end HardEdgeTacnodeLit

/-! ### 6. Chapter 14 (Painlevé II): `[ClaeysKuijlaars2006]` inward lips -/

section PainleveIICK

/-- **Chapter 14 (`[ClaeysKuijlaars2006]`):** For the Hastings–McLeod Stokes data `(1, 0, -1)`,
reversing rays `Σ₃` (`k = 5`, angle `5π/6`) and `Σ₄` (`k = 0`, angle `-5π/6`) to inward orientation
gives the classical lens-lip jumps `[[1,0],[1,1]]` and `[[1,-1],[0,1]]`. -/
theorem ckPii_classical_hasJump {s : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (piiHomRHP 1 0 (-1) s).IsSolution Ψ) :
    (∀ z ∈ (Ray.ofAngle (piiAngle 5)).carrier, z ∉ (piiHomRHP 1 0 (-1) s).basePoints →
      HasInwardJumpAt (Ray.ofAngle (piiAngle 5)) Ψ z !![1, 0; 1, 1]) ∧
    (∀ z ∈ (Ray.ofAngle (piiAngle 0)).carrier, z ∉ (piiHomRHP 1 0 (-1) s).basePoints →
      HasInwardJumpAt (Ray.ofAngle (piiAngle 0)) Ψ z !![1, -1; 0, 1]) := by
  refine ⟨fun z hz hzb ↦ hasInwardJumpAt_of_outward ?_ (hΨ.hasJump 5 z hz hzb),
    fun z hz hzb ↦ hasInwardJumpAt_of_outward ?_ (hΨ.hasJump 0 z hz hzb)⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [piiHomRHP, piiStokes]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [piiHomRHP, piiStokes]

end PainleveIICK

/-! ### 7. Chapter 17 (Painlevé XXXIV): `[IKO2008]` parameter & orientation map -/

section PainleveXXXIVIKO

/-- Parameter conversion between `[IKO2008]` (`α_IKO`) and Chapter 17 (`α = 2 α_IKO`):
`p34Rho (2 * α_IKO) = exp (2 π i α_IKO)`. -/
theorem iko_rho_eq (α_IKO : ℂ) : p34Rho (2 * α_IKO) = exp (2 * π * α_IKO * I) := by
  rw [p34Rho]; congr 1; ring

/-- Classical `[IKO2008]` inward-ray jumps on `Σ₄, Σ₂, Σ₃` (indices `0, 2, 3`) for `α = 2 α_IKO`. -/
noncomputable def ikoP34Jump (α_IKO b : ℂ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; exp (-(2 * π * α_IKO * I)), 1], !![1, b; 0, 1],
    !![1, 0; exp (2 * π * α_IKO * I), 1], !![0, 1; -1, 0]]

theorem p34Jump_mul_iko (α_IKO b : ℂ) (k : Fin 4) (hk : k ≠ 1) :
    p34Jump (2 * α_IKO) b k * ikoP34Jump α_IKO b k = 1 := by
  have hrho : (p34Rho (2 * α_IKO))⁻¹ = exp (-(2 * π * α_IKO * I)) := by
    rw [iko_rho_eq, exp_neg]
  fin_cases k
  · ext i j; fin_cases i <;> fin_cases j <;> simp [p34Jump, ikoP34Jump, hrho]
  · exact absurd rfl hk
  · ext i j; fin_cases i <;> fin_cases j <;> simp [p34Jump, ikoP34Jump, iko_rho_eq]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [p34Jump, ikoP34Jump]

/-- **Chapter 17 (`[IKO2008]`):** Under `α = 2 α_IKO`, reversing `Σ₄, Σ₂, Σ₃` (`k = 0, 2, 3`)
yields the classical inward-oriented IKO jumps `[[1,0],[e^{-2πiα_IKO},1]]`,
`[[1,0],[e^{2πiα_IKO},1]]`, `[[0,1],[-1,0]]`. -/
theorem ikoP34_classical_hasJump {α_IKO b κ c s : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (p34RHP (2 * α_IKO) b κ c s).IsSolution Ψ) (k : Fin 4) (hk : k ≠ 1) {z : ℂ}
    (hz : z ∈ (Ray.ofAngle (p34Angle k)).carrier)
    (hzb : z ∉ (p34RHP (2 * α_IKO) b κ c s).basePoints) :
    HasInwardJumpAt (Ray.ofAngle (p34Angle k)) Ψ z (ikoP34Jump α_IKO b k) :=
  hasInwardJumpAt_of_outward (p34Jump_mul_iko α_IKO b k hk) (hΨ.hasJump k z hz hzb)

end PainleveXXXIVIKO

/-! ### 8. Chapter 18 (Parabolic Cylinder): `[Its1981]` & `[Miller2018]` inward rays -/

section ParabolicCylinderLit

/-- Classical inward-ray jumps on `Σ₄, Σ₂, Σ₃` (`k = 0, 3, 4`) for `pcJumpData ν a b`. -/
noncomputable def itsPcJump (ν a b : ℂ) : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, a * exp (-(2 * π * ν)); 0, 1], !![1, 0; b, 1], !![1, a; 0, 1],
    !![1, 0; b * exp (-(2 * π * ν)), 1], !![exp (-(2 * π * ν)), 0; 0, exp (2 * π * ν)]]

theorem pcJump_mul_its (ν a b : ℂ) (k : Fin 5) (hk : k = 0 ∨ k = 3 ∨ k = 4) (z : ℂ) :
    (pcJumpData ν a b).jump k z * itsPcJump ν a b k = 1 := by
  have he : exp (2 * π * ν) * exp (-(2 * π * ν)) = 1 := by rw [← exp_add]; simp
  have he' : exp (-(2 * π * ν)) * exp (2 * π * ν) = 1 := by rw [← exp_add]; simp
  rcases hk with rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [pcJumpData, itsPcJump, he, he'])

/-- **Chapter 18 (`[Its1981]`):** Reversing `Σ₄, Σ₂, Σ₃` (`k = 0, 3, 4`) maps any solution of
`pcRHP ν a b β₁₂ β₂₁` to the classical inward-oriented jumps. -/
theorem itsPc_classical_hasJump {ν a b β₁₂ β₂₁ : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (pcRHP ν a b β₁₂ β₂₁).IsSolution Ψ) (k : Fin 5) (hk : k = 0 ∨ k = 3 ∨ k = 4) {z : ℂ}
    (hz : z ∈ (Ray.ofAngle (millerAngle k)).carrier)
    (hzb : z ∉ (pcRHP ν a b β₁₂ β₂₁).basePoints) :
    HasInwardJumpAt (Ray.ofAngle (millerAngle k)) Ψ z (itsPcJump ν a b k) :=
  hasInwardJumpAt_of_outward (pcJump_mul_its ν a b k hk z) (hΨ.hasJump k z hz hzb)

/-- Classical inward-ray jumps on `Σ₄, Σ₂, Σ₃` (`k = 0, 3, 4`) for `[Miller2018, RHP A.1]`
(symmetric `τ_+ = τ_- = τ`). -/
noncomputable def millerSymClassicalJump (p τ : ℂ) : Fin 5 → ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  ![fun ξ ↦ !![1, 0; τ * exp (-(2 * π * p)) * exp (I * ξ ^ 2), 1],
    fun ξ ↦ !![1, τ * exp (-(I * ξ ^ 2)); 0, 1],
    fun ξ ↦ !![1, 0; τ * exp (I * ξ ^ 2), 1],
    fun ξ ↦ !![1, τ * exp (-(2 * π * p)) * exp (-(I * ξ ^ 2)); 0, 1],
    fun _ ↦ !![exp (2 * π * p), 0; 0, exp (-(2 * π * p))]]

theorem millerJump_mul_sym (p τ : ℂ) (k : Fin 5) (hk : k = 0 ∨ k = 3 ∨ k = 4) (ξ : ℂ) :
    (millerJumpData p τ τ).jump k ξ * millerSymClassicalJump p τ k ξ = 1 := by
  have he : exp (2 * π * p) * exp (-(2 * π * p)) = 1 := by rw [← exp_add]; simp
  have he' : exp (-(2 * π * p)) * exp (2 * π * p) = 1 := by rw [← exp_add]; simp
  rcases hk with rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [millerJumpData, millerSymClassicalJump, he, he'])

/-- **Chapter 18 (`[Miller2018, RHP A.1]`):** At symmetric `τ_+ = τ_- = τ`, reversing `Σ₄, Σ₂, Σ₃`
(`k = 0, 3, 4`) gives Miller's inward-oriented jumps. -/
theorem millerSym_classical_hasJump {p τ r s : ℂ} (h : MillerCoeff p τ τ r s)
    (k : Fin 5) (hk : k = 0 ∨ k = 3 ∨ k = 4) {ξ : ℂ}
    (hξ : ξ ∈ (Ray.ofAngle (millerAngle k)).carrier)
    (hξb : ξ ∉ (millerJumpData p τ τ).basePoints) :
    HasInwardJumpAt (Ray.ofAngle (millerAngle k)) (millerP p r s) ξ
      (millerSymClassicalJump p τ k ξ) :=
  hasInwardJumpAt_of_outward (millerJump_mul_sym p τ k hk ξ) (millerP_hasJump h k ξ hξ hξb)

end ParabolicCylinderLit

/-! ### 9. Chapter 19 (Pearcey): `[BleherKuijlaars2007]` return map -/

section PearceyBK

/-- Classical `[BleherKuijlaars2007, Section 8.1]` jump matrices (inward on `Σ₄, Σ₂, Σ₃`, i.e.,
angle indices `0, 4, 5`: `-3π/4, 3π/4, π`). -/
def bkPearceyJump : Fin 6 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![1, 0, 0; 0, 1, 0; 1, -1, 1], !![1, 0, 0; 1, 1, -1; 0, 0, 1], !![0, 1, 0; -1, 0, 0; 0, 0, 1],
    !![1, 0, 0; 1, 1, 1; 0, 0, 1], !![1, 0, 0; 0, 1, 0; 1, 1, 1],
    !![0, 0, 1; 0, 1, 0; -1, 0, 0]]

theorem pearceyJump_mul_bk (k : Fin 6) (hk : k = 0 ∨ k = 4 ∨ k = 5) :
    pearceyJump k * bkPearceyJump k = 1 := by
  rcases hk with rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pearceyJump, bkPearceyJump, Matrix.mul_apply, Fin.sum_univ_three])

/-- Constant left factor `-√(2π) e^{ρ²/6} C₀(ρ)` mapping `pearceyPsi ρ` to `Φ_BK`. -/
noncomputable def bkPearceyLeft (ρ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (-(√(2 * π) : ℂ) * exp (ρ ^ 2 / 6)) • pearceyC0 ρ

/-- Bleher–Kuijlaars's unnormalized Wronskian `Φ_BK(ζ; ρ) = -√(2π) e^{ρ²/6} C₀(ρ) Ψ(ζ; ρ)`. -/
noncomputable def bkPearceyPhi (ρ ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  bkPearceyLeft ρ * pearceyPsi ρ ζ

theorem pearceyJump_eq_bk (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    pearceyJump k = bkPearceyJump k := by
  rcases hk with rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [pearceyJump, bkPearceyJump])

/-- **Chapter 19 (`[BleherKuijlaars2007, Section 8.1]`):** For any constant left factor `L`
(in particular `L = bkPearceyLeft ρ = -√(2π) e^{ρ²/6} C₀(ρ)`), `L * pearceyPsi ρ` satisfies the
classical inward-oriented jumps on `Σ₄, Σ₂, Σ₃` (indices `0, 4, 5`) and outward jumps on
`Σ₅, Σ₀, Σ₁` (indices `1, 2, 3`). -/
theorem bkPearcey_left_hasJump (ρ : ℂ) (L : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ (k : Fin 6), (k = 0 ∨ k = 4 ∨ k = 5) → ∀ z ∈ (Ray.ofAngle (pearceyAngle k)).carrier,
      z ∉ (pearceyRHP ρ).basePoints →
      HasInwardJumpAt (Ray.ofAngle (pearceyAngle k)) (fun w ↦ L * pearceyPsi ρ w) z
        (bkPearceyJump k)) ∧
    (∀ (k : Fin 6), (k = 1 ∨ k = 2 ∨ k = 3) → ∀ z ∈ (Ray.ofAngle (pearceyAngle k)).carrier,
      z ∉ (pearceyRHP ρ).basePoints →
      ∃ A, HasBoundaryValue (fun w ↦ L * pearceyPsi ρ w) (Ray.ofAngle (pearceyAngle k)).right z A ∧
        HasBoundaryValue (fun w ↦ L * pearceyPsi ρ w) (Ray.ofAngle (pearceyAngle k)).left z
          (A * bkPearceyJump k)) := by
  refine ⟨fun k hk z hz hzb ↦ ?_, fun k hk z hz hzb ↦ ?_⟩
  · exact (hasInwardJumpAt_of_outward (pearceyJump_mul_bk k hk)
      (pearceyPsi_hasJump ρ k z hz hzb)).const_mul L
  · obtain ⟨A, hR, hL⟩ := pearceyPsi_hasJump ρ k z hz hzb
    refine ⟨L * A, hR.const_mul L, ?_⟩
    rw [Matrix.mul_assoc, ← pearceyJump_eq_bk k hk]
    exact hL.const_mul L

/-- Specialization of `bkPearcey_left_hasJump` to Bleher–Kuijlaars's Wronskian `bkPearceyPhi ρ`. -/
theorem bkPearcey_classical_hasJump (ρ : ℂ) :
    (∀ (k : Fin 6), (k = 0 ∨ k = 4 ∨ k = 5) → ∀ z ∈ (Ray.ofAngle (pearceyAngle k)).carrier,
      z ∉ (pearceyRHP ρ).basePoints →
      HasInwardJumpAt (Ray.ofAngle (pearceyAngle k)) (bkPearceyPhi ρ) z (bkPearceyJump k)) ∧
    (∀ (k : Fin 6), (k = 1 ∨ k = 2 ∨ k = 3) → ∀ z ∈ (Ray.ofAngle (pearceyAngle k)).carrier,
      z ∉ (pearceyRHP ρ).basePoints →
      ∃ A, HasBoundaryValue (bkPearceyPhi ρ) (Ray.ofAngle (pearceyAngle k)).right z A ∧
        HasBoundaryValue (bkPearceyPhi ρ) (Ray.ofAngle (pearceyAngle k)).left z
          (A * bkPearceyJump k)) :=
  bkPearcey_left_hasJump ρ (bkPearceyLeft ρ)

end PearceyBK

end RiemannHilbert
