module

public import LocalParametrices.Model.HardEdgePearceyDirect
public import LocalParametrices.Model.PearceyExt
public import LocalParametrices.Model.Tacnode
public import LocalParametrices.Model.HardEdge
public import LocalParametrices.Model.LiteratureEquivA
public import LocalParametrices.Model.LiteratureEquivB
public import LocalParametrices.Model.LiteratureEquivC

/-!
# Primary-paper equivalences for higher-rank parametrices (Chapters 6, 8, 9, 17, 18)

Completes the primary-literature determinant, asymptotic, rotation, and orientation equivalences
for all higher-rank (`3 × 3`, `4 × 4`, and `(r+1) × (r+1)`) parametrices:

1. **Chapter 8 (Hard-Edge Pearcey)** — `[KMFW2011, RH problem 1.3]`:
   inward-ray orientation reversal on `Σ₃, Σ₄, Σ₅` (`arg ζ ∈ {±3π/4, π}`) for `kmfwPhi`.
2. **Chapter 17 (Pearcey)** — `[BleherKuijlaars2007, §8.1–8.2]`:
   exact determinant `det Φ(ζ; b) = -(2π)^{3/2} e^{b²/2}`, right-normalized `O(ζ^{-2/3})`
   asymptotics with the corrected `√(2π/3) i e^{b²/6}` prefactor, and left-normalized `O(ζ⁻²)`
   asymptotics for `bkPearceyPhi`.
3. **Chapter 18 (Tacnode)** — `[DuitsGeudens2013, §2.4, Fig. 3]` & `[DKZ2011]`:
   - rotated partner `M̃(ζ) = M(iζ)⁻¹ᵀ C_±` (`± Im ζ > 0`), its determinant, and all 12 outward
     jumps across the rotated 10-ray contour and real axis;
   - classical `[DKZ2011]` RMT-lens inward-ray jumps on the 5 reversed rays `Γ₄, Γ₅, Γ₆, Γ₇, Γ₈`.
4. **Chapter 9 (Hard-Edge Tacnode)** — `[Delvaux2013, Fig. 12]`:
   unit determinant and exact large-`ζ` asymptotics of `N_Delvaux = D⁻¹ P₁₂ M P₁₂ D`.
5. **Chapter 6 (General Meijer-G)** — `[Molag2021, RH problem 5.12]` (general `r ≥ 1`) &
   `[KuijlaarsMolag2019, Def. 2.7]` (`r = 2`):
   exact determinant, left-normalized `O(z⁻²)` asymptotics, and verbatim right-normalized
   `O(z^{-1/(r+1)})` asymptotics for `molagPsi` and `kmPhi`, together with the exact `r = 2`
   identification `kmPhi α ζ = molagPsi 2 α (meijerPsi (π/2) (muttalibBorodin 2 α)) ζ`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate Matrix

namespace RiemannHilbert

/-! ### 1. Chapter 8 (Hard-Edge Pearcey): `[KMFW2011, RH problem 1.3]` inward rays -/

section HardEdgePearceyKMFW

/-- Classical `[KMFW2011, RH problem 1.3]` jump matrices on the exact 6-ray contour
`-3π/4, -π/4, 0, π/4, 3π/4, π` (`Σ₅, Σ₆, Σ₁, Σ₂, Σ₃, Σ₄`), with `Σ₃, Σ₄, Σ₅` (`k = 4, 5, 0`)
oriented inward and `Σ₁, Σ₂, Σ₆` (`k = 2, 3, 1`) oriented outward. -/
noncomputable def kmfwClassicalJump (α : ℝ) : Fin 6 → Matrix (Fin 3) (Fin 3) ℂ :=
  let e := exp (α * π * I)
  let eb := exp (-(α * π * I))
  ![!![1, 0, 0; 0, 1, eb; 0, 0, 1],
    !![1, 0, 0; 1, 1, 0; 0, 0, 1],
    !![0, 1, 0; -1, 0, 0; 0, 0, 1],
    !![1, 0, 0; 1, 1, 0; 0, 0, 1],
    !![1, 0, 0; 0, 1, e; 0, 0, 1],
    !![1, 0, 0; 0, 0, -eb; 0, eb, 0]]

theorem kmfwDirectJump_mul_classical (α : ℝ) (k : Fin 6) (hk : k = 0 ∨ k = 4 ∨ k = 5) :
    kmfwDirectJump α k * kmfwClassicalJump α k = 1 := by
  have he : exp (α * π * I) * exp (-(α * π * I)) = 1 := by rw [← exp_add]; simp
  rcases hk with rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmfwDirectJump, kmfwClassicalJump, Matrix.mul_apply, Fin.sum_univ_three, he])

theorem kmfwDirectJump_eq_classical (α : ℝ) (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    kmfwDirectJump α k = kmfwClassicalJump α k := by
  rcases hk with rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [kmfwDirectJump, kmfwClassicalJump])

/-- **Chapter 8 (`[KMFW2011, RH problem 1.3]`):** Reversing `Σ₅, Σ₃, Σ₄` (`arg ζ ∈ {-3π/4, 3π/4, π}`,
indices `0, 4, 5`) to inward orientation gives the exact classical `[KMFW2011]` jump matrices
`J_k^{cl} = J_k⁻¹` for `kmfwPhi α τ`, while `Σ₆, Σ₁, Σ₂` (`indices 1, 2, 3`) retain their
outward jumps. -/
theorem kmfwPhi_classical_hasJump (α τ : ℝ) :
    (∀ (k : Fin 6), (k = 0 ∨ k = 4 ∨ k = 5) → ∀ z ∈ (Ray.ofAngle (kmfwExactAngle k)).carrier,
      z ∉ (kmfwDirectJumpData α).basePoints →
      HasInwardJumpAt (Ray.ofAngle (kmfwExactAngle k)) (kmfwPhi α τ) z (kmfwClassicalJump α k)) ∧
    (∀ (k : Fin 6), (k = 1 ∨ k = 2 ∨ k = 3) → ∀ z ∈ (Ray.ofAngle (kmfwExactAngle k)).carrier,
      z ∉ (kmfwDirectJumpData α).basePoints →
      ∃ A, HasBoundaryValue (kmfwPhi α τ) (Ray.ofAngle (kmfwExactAngle k)).right z A ∧
        HasBoundaryValue (kmfwPhi α τ) (Ray.ofAngle (kmfwExactAngle k)).left z
          (A * kmfwClassicalJump α k)) := by
  refine ⟨fun k hk z hz hzb ↦ ?_, fun k hk z hz hzb ↦ ?_⟩
  · exact hasInwardJumpAt_of_outward (kmfwDirectJump_mul_classical α k hk)
      (kmfwPhi_hasJump α τ k z hz hzb)
  · rw [← kmfwDirectJump_eq_classical α k hk]
    exact kmfwPhi_hasJump α τ k z hz hzb

end HardEdgePearceyKMFW

/-! ### 2. Chapter 17 (Pearcey): `[BleherKuijlaars2007, §8.1–8.2]` det & asymptotics -/

section PearceyBKAsymp

/-- The unscaled Vandermonde-type matrices `L_+` and `L_-` of `[BleherKuijlaars2007, §8.2]`. -/
noncomputable def bkPearceyLp : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-cubeRoot, cubeRoot ^ 2, 1; -1, 1, 1; -cubeRoot ^ 2, cubeRoot, 1]

noncomputable def bkPearceyLm : Matrix (Fin 3) (Fin 3) ℂ :=
  !![cubeRoot ^ 2, cubeRoot, 1; 1, 1, 1; cubeRoot, cubeRoot ^ 2, 1]

/-- Sectorwise unscaled `L_±` (`L_+` for `Im ζ > 0`, `L_-` for `Im ζ ≤ 0`). -/
noncomputable def bkPearceyLpm (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if 0 < ζ.im then bkPearceyLp else bkPearceyLm

/-- The exact asymptotic scalar prefactor `√(2π/3) i e^{b²/6}` of `[BleherKuijlaars2007, §8.2]`
(correcting the typographical `e^{b²/8}` in Lemma 8.1). -/
noncomputable def bkPearceyScale (ρ : ℂ) : ℂ :=
  (√(2 * π / 3) : ℂ) * I * exp (ρ ^ 2 / 6)

theorem pearceyLpm_eq_smul_bk (ζ : ℂ) :
    pearceyLpm ζ = (I * √3)⁻¹ • bkPearceyLpm ζ := by
  rw [pearceyLpm, bkPearceyLpm]
  split_ifs <;> rfl

theorem bkPearceyScale_smul_Lpm (ρ ζ : ℂ) :
    bkPearceyScale ρ • bkPearceyLpm ζ =
      (-(√(2 * π) : ℂ) * exp (ρ ^ 2 / 6)) • pearceyLpm ζ := by
  have h3 : (√3 : ℂ) ≠ 0 := sqrt_three_ne_zero
  have hdiv : (√(2 * π / 3) : ℂ) = (√(2 * π) : ℂ) / (√3 : ℂ) := by
    rw [Real.sqrt_div (by positivity)]; push_cast; rfl
  have hsc : bkPearceyScale ρ = (-(√(2 * π) : ℂ) * exp (ρ ^ 2 / 6)) * (I * √3)⁻¹ := by
    rw [bkPearceyScale, hdiv]
    field_simp [h3, I_ne_zero]
    exact I_sq
  rw [pearceyLpm_eq_smul_bk, smul_smul, hsc]

theorem pearceyC0_eq_leftGauge (ρ : ℂ) : pearceyC0 ρ = pearceyLeftGauge (pearceyC ρ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pearceyC0, pearceyLeftGauge]

theorem det_pearceyC0 (ρ : ℂ) : (pearceyC0 ρ).det = 1 := by
  simp [pearceyC0, Matrix.det_fin_three]

/-- On every open sector `k`, `bkPearceyPhi ρ ζ` coincides with the raw Wronskian
`pearceyPhi k ρ ζ`. -/
theorem bkPearceyPhi_eq_pearceyPhi (ρ : ℂ) {k : Fin 6} {ζ : ℂ} (h0 : ζ ≠ 0)
    (hk : arg ζ ∈ Ioo (sectorLo pearceyAngle k) (pearceyAngle k)) :
    bkPearceyPhi ρ ζ = pearceyPhi k ρ ζ := by
  have h2pi : (√(2 * π) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have hexp : exp (ρ ^ 2 / 6) * exp (-ρ ^ 2 / 6) = 1 := by
    rw [← exp_add, show ρ ^ 2 / 6 + -ρ ^ 2 / 6 = 0 by ring, exp_zero]
  have hC0 : pearceyC0 ρ * (pearceyC0 ρ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [det_pearceyC0]; exact isUnit_one)
  rw [bkPearceyPhi, bkPearceyLeft, pearceyPsi_isSectorial ρ k ζ h0 hk]
  dsimp only
  rw [pearceyPiece, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hC0,
    Matrix.one_mul]
  have hsc : -(√(2 * π) : ℂ) * exp (ρ ^ 2 / 6) * -(exp (-ρ ^ 2 / 6) / √(2 * π)) = 1 := by
    field_simp [h2pi]; rw [← exp_add, add_neg_cancel, exp_zero]
  rw [hsc, one_smul]

/-- **Chapter 17 (`[BleherKuijlaars2007, §8.2]`):** Exact determinant
`det Φ(ζ; b) = -(2π)^{3/2} e^{b²/2}` off the 6-ray contour. -/
theorem bkPearceyPhi_det (ρ : ℂ) {ζ : ℂ} (hζ : ζ ∈ (pearceyRHP ρ).contourᶜ) :
    (bkPearceyPhi ρ ζ).det = -(√(2 * π) : ℂ) ^ 3 * exp (ρ ^ 2 / 2) := by
  rw [bkPearceyPhi, bkPearceyLeft, Matrix.smul_mul, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_mul, det_pearceyC0, pearcey_det_eq_one ρ ζ hζ, mul_one, mul_one, mul_pow,
    neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, ← exp_natCast_mul]
  congr 1
  · ring
  · congr 1; push_cast; ring

/-- **Chapter 17 (`[BleherKuijlaars2007, §8.2]`):** Right-normalized asymptotic expansion
`Φ(ζ; b) = √(2π/3) i e^{b²/6} P₀(ζ) L_± (I + O(ζ^{-2/3})) D_±(ζ; b)` uniformly at infinity,
with the corrected `e^{b²/6}` prefactor. -/
theorem bkPearceyPhi_asymptotics (ρ : ℂ) :
    (fun ζ ↦ (bkPearceyScale ρ • (pearceyP0 ζ * bkPearceyLpm ζ))⁻¹ * bkPearceyPhi ρ ζ *
      (pearceyDpm ρ ζ)⁻¹ - 1)
      =O[(pearceyRHP ρ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(2 / 3) : ℝ) := by
  have hweak := (pearceyWeakRHP_leftGauge (le_rfl : (2 / 3 : ℝ) ≤ 2 / 3) (pearceyC ρ)
    (pearceyPsi_isSolution_weak ρ le_rfl)).isBigO
  have hsc0 : -(√(2 * π) : ℂ) * exp (ρ ^ 2 / 6) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'))
      (exp_ne_zero _)
  refine hweak.congr' ?_ .rfl
  filter_upwards with ζ
  simp only [pearceyWeakRHP]
  have hL : bkPearceyScale ρ • (pearceyP0 ζ * bkPearceyLpm ζ) =
      (-(√(2 * π) : ℂ) * exp (ρ ^ 2 / 6)) • (pearceyP0 ζ * pearceyLpm ζ) := by
    rw [← Matrix.mul_smul, bkPearceyScale_smul_Lpm, Matrix.mul_smul]
  rw [hL, matrix_inv_smul hsc0, bkPearceyPhi, bkPearceyLeft, pearceyC0_eq_leftGauge]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hsc0, one_smul]

/-- **Chapter 17 (`[BleherKuijlaars2007, §8.2]`):** Strengthened left-normalized `O(ζ⁻²)`
expansion pinning down `bkPearceyPhi ρ` uniquely via `C₀(ρ)`. -/
theorem bkPearceyPhi_asymptotics_strong (ρ : ℂ) :
    (fun ζ ↦ (bkPearceyLeft ρ)⁻¹ * bkPearceyPhi ρ ζ * (pearceyRight ρ ζ)⁻¹ -
      (1 + ζ⁻¹ • pearceyM1 ρ))
      =O[(pearceyRHP ρ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
  have hsc0 : -(√(2 * π) : ℂ) * exp (ρ ^ 2 / 6) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'))
      (exp_ne_zero _)
  have hLdet : IsUnit (bkPearceyLeft ρ).det := by
    rw [bkPearceyLeft, Matrix.det_smul, Fintype.card_fin, det_pearceyC0, mul_one]
    exact (pow_ne_zero 3 hsc0).isUnit
  refine (pearceyPsi_isBigO_atInfinity ρ).congr_left fun ζ ↦ ?_
  rw [bkPearceyPhi, ← Matrix.mul_assoc (bkPearceyLeft ρ)⁻¹, Matrix.nonsing_inv_mul _ hLdet,
    Matrix.one_mul]

end PearceyBKAsymp

/-! ### 3. Chapter 18 (Tacnode): `[DuitsGeudens2013, §2.4, Fig. 3]` & `[DKZ2011]` -/

section TacnodeLiterature

/-- The upper half-plane right factor `C_+` of `[DuitsGeudens2013, §2.4]`. -/
def duitsGeudensCp : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]

/-- The lower half-plane right factor `C_-` of `[DuitsGeudens2013, §2.4]`. -/
def duitsGeudensCm : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

/-- Piecewise-constant right factor `C_±` (`C_+` for `Im ζ > 0`, `C_-` for `Im ζ ≤ 0`). -/
noncomputable def duitsGeudensC (ζ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  if 0 < ζ.im then duitsGeudensCp else duitsGeudensCm

theorem duitsGeudensCp_sq : duitsGeudensCp * duitsGeudensCp = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [duitsGeudensCp, Matrix.mul_apply, Fin.sum_univ_four]

theorem duitsGeudensCm_sq : duitsGeudensCm * duitsGeudensCm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [duitsGeudensCm, Matrix.mul_apply, Fin.sum_univ_four]

theorem det_duitsGeudensCp : duitsGeudensCp.det = 1 := by
  simp [duitsGeudensCp, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem det_duitsGeudensCm : duitsGeudensCm.det = 1 := by
  simp [duitsGeudensCm, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem det_duitsGeudensC (ζ : ℂ) : (duitsGeudensC ζ).det = 1 := by
  rw [duitsGeudensC]; split_ifs
  · exact det_duitsGeudensCp
  · exact det_duitsGeudensCm

/-- The rotated partner `M̃(ζ) = M(iζ)⁻¹ᵀ C_±` (`± Im ζ > 0`) of `[DuitsGeudens2013, §2.4]`. -/
noncomputable def duitsGeudensM (M : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (ζ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (M (I * ζ))⁻¹ᵀ * duitsGeudensC ζ

/-- The 12 outward ray angles of `M̃(ζ)` in strictly increasing order on `(-π, π]`:
the 10 pulled-back tacnode rays `tacAngle - π/2` together with `ℝ_+` (`0`) and `ℝ_-` (`π`). -/
noncomputable def duitsGeudensAngle (φ₁ φ₂ : ℝ) : Fin 12 → ℝ :=
  ![-(π / 2) - φ₂, -(π / 2) - φ₁, -(π / 2), -(π / 2) + φ₁, -(π / 2) + φ₂, 0,
    π / 2 - φ₂, π / 2 - φ₁, π / 2, π / 2 + φ₁, π / 2 + φ₂, π]

theorem duitsGeudensAngle_isSectorAngles {φ₁ φ₂ : ℝ} (h : IsTacAngles φ₁ φ₂) :
    IsSectorAngles (duitsGeudensAngle φ₁ φ₂) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hπ := Real.pi_pos
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_, by simp [duitsGeudensAngle]; linarith, rfl⟩
  fin_cases i <;> simp [duitsGeudensAngle] <;> linarith

/-- The 12 outward jump matrices of `M̃(ζ) = M(iζ)⁻¹ᵀ C_±` across the rotated 10-ray contour and
both halves of `ℝ` (`[DuitsGeudens2013, §2.4, Fig. 3]`). -/
def duitsGeudensJump : Fin 12 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![1, 0, 0, 0; -1, 1, 0, 0; 0, 0, 1, 0; 0, 0, -1, 1],
    !![1, 0, 0, 0; 0, 1, -1, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, -1, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 1, 1],
    !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
    !![1, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 1, 1],
    !![1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; -1, 1, 0, 0; 0, 0, 1, 0; 0, 0, -1, 1],
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]]

/-- The 12-ray outward jump data of `M̃(ζ)` (`[DuitsGeudens2013, §2.4, Fig. 3]`). -/
noncomputable def duitsGeudensJumpData (φ₁ φ₂ : ℝ) : JumpData (Fin 4) (Fin 12) where
  ray k := Ray.ofAngle (duitsGeudensAngle φ₁ φ₂ k)
  jump k _ := duitsGeudensJump k

theorem det_duitsGeudensJump (k : Fin 12) : (duitsGeudensJump k).det = 1 := by
  fin_cases k <;> simp [duitsGeudensJump, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- Cyclic compatibility around `0` for all 12 Duits–Geudens jumps. -/
theorem duitsGeudensJump_cyclic :
    partialProd duitsGeudensJump (Fin.last _) * duitsGeudensJump (Fin.last _) = 1 := by
  change ((((((((((1 * duitsGeudensJump 0) * duitsGeudensJump 1) * duitsGeudensJump 2) *
    duitsGeudensJump 3) * duitsGeudensJump 4) * duitsGeudensJump 5) * duitsGeudensJump 6) *
    duitsGeudensJump 7) * duitsGeudensJump 8) * duitsGeudensJump 9) * duitsGeudensJump 10 *
    duitsGeudensJump 11 = 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [duitsGeudensJump, Matrix.mul_apply, Fin.sum_univ_four]

private theorem duitsGeudens_jump_alg_LHP :
    (tacJump 2)ᵀ * (duitsGeudensCm * duitsGeudensJump 0 * duitsGeudensCm) = 1 ∧
    (tacJump 3)ᵀ * (duitsGeudensCm * duitsGeudensJump 1 * duitsGeudensCm) = 1 ∧
    (tacJump 4)ᵀ * (duitsGeudensCm * duitsGeudensJump 2 * duitsGeudensCm) = 1 ∧
    (tacJump 5)ᵀ * (duitsGeudensCm * duitsGeudensJump 3 * duitsGeudensCm) = 1 ∧
    (tacJump 6)ᵀ * (duitsGeudensCm * duitsGeudensJump 4 * duitsGeudensCm) = 1 ∧
    duitsGeudensCm * duitsGeudensCp = duitsGeudensJump 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [tacJump, duitsGeudensCp, duitsGeudensCm, duitsGeudensJump,
        Matrix.mul_apply, Fin.sum_univ_four])

private theorem duitsGeudens_jump_alg_UHP :
    (tacJump 7)ᵀ * (duitsGeudensCp * duitsGeudensJump 6 * duitsGeudensCp) = 1 ∧
    (tacJump 8)ᵀ * (duitsGeudensCp * duitsGeudensJump 7 * duitsGeudensCp) = 1 ∧
    (tacJump 9)ᵀ * (duitsGeudensCp * duitsGeudensJump 8 * duitsGeudensCp) = 1 ∧
    (tacJump 0)ᵀ * (duitsGeudensCp * duitsGeudensJump 9 * duitsGeudensCp) = 1 ∧
    (tacJump 1)ᵀ * (duitsGeudensCp * duitsGeudensJump 10 * duitsGeudensCp) = 1 ∧
    duitsGeudensCp * duitsGeudensCm = duitsGeudensJump 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [tacJump, duitsGeudensCp, duitsGeudensCm, duitsGeudensJump,
        Matrix.mul_apply, Fin.sum_univ_four])

/-- **Chapter 18 (`[DuitsGeudens2013, §2.4]`):** Unit determinant `det M̃(ζ) = 1` for any solution
`M` of the unit-determinant tacnode RHP `tacRHP`. -/
theorem duitsGeudens_det {φ₁ φ₂ r₁ r₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂) {s₁ s₂ l : ℂ}
    {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hM : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution M)
    {ζ : ℂ} (hζ : I * ζ ∈ (tacData φ₁ φ₂).contourᶜ) :
    (duitsGeudensM M ζ).det = 1 := by
  have h1 := (tac_admissible hφ r₁ r₂ s₁ s₂ l).det_eq_one hM (I * ζ) hζ
  rw [duitsGeudensM, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, h1,
    Ring.inverse_one, det_duitsGeudensC, mul_one]

/-- **Chapter 18 (`[DuitsGeudens2013, §2.4]`):** Exact determinant
`det M̃(ζ) = exp (-2 (r₁² - r₂²) τ i ζ)` for any solution `M` of `tacShiftRHP` (`= 1` when
`r₁ = r₂` or `τ = 0`). -/
theorem duitsGeudens_shift_det {φ₁ φ₂ r₁ r₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂) {s₁ s₂ τ : ℂ}
    {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hM : (tacShiftRHP φ₁ φ₂ r₁ r₂ s₁ s₂ τ).IsSolution M)
    {ζ : ℂ} (hζ : I * ζ ∈ (tacData φ₁ φ₂).contourᶜ) :
    (duitsGeudensM M ζ).det = exp (-(2 * (r₁ ^ 2 - r₂ ^ 2) * τ * (I * ζ))) := by
  have h1 := tacShift_det hφ hM hζ
  rw [duitsGeudensM, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, h1,
    Ring.inverse_eq_inv', ← exp_neg, det_duitsGeudensC, mul_one]

private theorem duitsGeudens_invT_hasJump {φ₁ φ₂ r₁ r₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂)
    {s₁ s₂ l : ℂ} {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution M) :
    (JumpData.mk (tacData φ₁ φ₂).ray (fun k _ ↦ (tacJump k)⁻¹ᵀ)).HasJump
      fun w ↦ (M w)⁻¹ᵀ := by
  have hdet := (tac_admissible hφ r₁ r₂ s₁ s₂ l).det_eq_one hM
  have h0 := hM.hasJump.inv_transpose (D' := JumpData.mk (tacData φ₁ φ₂).ray
    (fun k _ ↦ (tacJump k)⁻¹ᵀ)) hφ.sector.disjoint rfl hdet (fun k _ _ _ ↦ det_tacJump k)
    1 1 1 (Matrix.mul_one 1) (fun k z ↦ by simp [tacRHP, tacData])
  simpa [Matrix.one_mul, Matrix.mul_one] using h0

/-- **Chapter 18 (`[DuitsGeudens2013, §2.4, Fig. 3]`):** For any solution `M` of `tacRHP`,
the rotated partner `M̃(ζ) = M(iζ)⁻¹ᵀ C_±` (`± Im ζ > 0`) satisfies all 12 outward jump relations
across the rotated 10-ray tacnode contour and both halves of the real axis. -/
theorem duitsGeudens_hasJump {φ₁ φ₂ r₁ r₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂) {s₁ s₂ l : ℂ}
    {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hM : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution M) :
    (duitsGeudensJumpData φ₁ φ₂).HasJump (duitsGeudensM M) := by
  have hdet := (tac_admissible hφ r₁ r₂ s₁ s₂ l).det_eq_one hM
  have hinvT := duitsGeudens_invT_hasJump hφ hM
  have h10 : (JumpData.mk (fun k : Fin 10 ↦ Ray.ofAngle (tacAngle φ₁ φ₂ k - π / 2))
      (fun k _ ↦ (tacJump k)⁻¹ᵀ)).HasJump fun z ↦ (M (I * z))⁻¹ᵀ := by
    have haff := hinvT.comp_affine (D' := JumpData.mk
      (fun k : Fin 10 ↦ Ray.ofAngle (tacAngle φ₁ φ₂ k - π / 2)) (fun k _ ↦ (tacJump k)⁻¹ᵀ))
      (c := I) (d := 0) I_ne_zero id Function.surjective_id
      (fun k ↦ by simp [tacData])
      (fun k ↦ by
        simp only [tacData, id_eq, norm_I, ofReal_one, div_one, Ray.dir_ofAngle]
        conv_rhs => lhs; rw [← exp_pi_div_two_mul_I]
        rw [← exp_add]
        congr 1; push_cast; ring)
      1 1 1 (Matrix.mul_one 1) (fun k z ↦ by simp)
    simpa [Matrix.one_mul, Matrix.mul_one] using haff
  have hA12 := duitsGeudensAngle_isSectorAngles hφ
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩ := duitsGeudens_jump_alg_LHP
  obtain ⟨ha6, ha7, ha8, ha9, ha10, ha11⟩ := duitsGeudens_jump_alg_UHP
  have hconj : ∀ {J K C : Matrix (Fin 4) (Fin 4) ℂ}, C * C = 1 → Jᵀ * (C * K * C) = 1 →
      C * J⁻¹ᵀ * C = K := fun {J K C} hCC hJK ↦ by
    have hJinv : J⁻¹ᵀ = C * K * C := by
      rw [Matrix.transpose_nonsing_inv]
      exact Matrix.inv_eq_right_inv hJK
    rw [hJinv]
    simp only [Matrix.mul_assoc, hCC, Matrix.mul_one]
    rw [← Matrix.mul_assoc C C, hCC, Matrix.one_mul]
  have hopen10 : IsOpen (tacData φ₁ φ₂).contourᶜ :=
    ((tacData φ₁ φ₂).isPiecewiseLinear hφ.sector.disjoint).isClosed.isOpen_compl
  have hinv_cont : ∀ {w : ℂ}, w ∈ (tacData φ₁ φ₂).contourᶜ →
      ContinuousAt (fun u ↦ (M u)⁻¹ᵀ) w := fun {w} hw ↦ by
    have hMcont : ContinuousAt M w :=
      (hM.differentiableOn.differentiableAt (hopen10.mem_nhds hw)).continuousAt
    have hdetw : (M w).det ≠ 0 := by rw [hdet w hw]; exact one_ne_zero
    have hd : ContinuousAt (fun X : Matrix (Fin 4) (Fin 4) ℂ ↦ X.det) (M w) :=
      (ModelRHP.differentiable_det (M w)).continuousAt
    have hadj : ContinuousAt (fun X : Matrix (Fin 4) (Fin 4) ℂ ↦ X.adjugate) (M w) :=
      (ModelRHP.differentiable_adjugate (M w)).continuousAt
    have htr : Continuous fun X : Matrix (Fin 4) (Fin 4) ℂ ↦ Xᵀ :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
    have hinv : ContinuousAt (fun X : Matrix (Fin 4) (Fin 4) ℂ ↦ X⁻¹) (M w) :=
      ((hd.inv₀ hdetw).smul hadj).congr (.of_forall fun X ↦ by simp [Matrix.inv_def])
    exact (htr.continuousAt.comp hinv).comp hMcont
  have him_ray : ∀ (θ : ℝ) (z : ℂ), θ ∈ Ioc (-π) π → z ∈ (Ray.ofAngle θ).carrier →
      (Real.sin θ < 0 → z.im < 0) ∧ (0 < Real.sin θ → 0 < z.im) := fun θ z hθ hz ↦ by
    obtain ⟨hz0, harg⟩ := (Ray.mem_carrier_ofAngle hθ).1 hz
    have hnorm : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [← norm_mul_sin_arg z, harg]
    exact ⟨fun hs ↦ mul_neg_of_pos_of_neg hnorm hs, fun hs ↦ mul_pos hnorm hs⟩
  have hstepLHP : ∀ (k : Fin 12) (j : Fin 10) (z : ℂ),
      duitsGeudensAngle φ₁ φ₂ k = tacAngle φ₁ φ₂ j - π / 2 →
      z ∈ (Ray.ofAngle (duitsGeudensAngle φ₁ φ₂ k)).carrier →
      z ∉ (duitsGeudensJumpData φ₁ φ₂).basePoints →
      z.im < 0 →
      (tacJump j)ᵀ * (duitsGeudensCm * duitsGeudensJump k * duitsGeudensCm) = 1 →
      ∃ A, HasBoundaryValue (duitsGeudensM M) (Ray.ofAngle (duitsGeudensAngle φ₁ φ₂ k)).right z A ∧
        HasBoundaryValue (duitsGeudensM M) (Ray.ofAngle (duitsGeudensAngle φ₁ φ₂ k)).left z
          (A * duitsGeudensJump k) := by
    intro k j z heq hz hzb him halg
    have hzb10 : z ∉ (JumpData.mk (fun j : Fin 10 ↦ Ray.ofAngle (tacAngle φ₁ φ₂ j - π / 2))
        (fun j _ ↦ (tacJump j)⁻¹ᵀ)).basePoints := by
      rintro ⟨l, hl⟩; exact hzb ⟨0, by simpa [duitsGeudensJumpData] using hl⟩
    rw [heq] at hz ⊢
    obtain ⟨A, hR, hL⟩ := h10 j z hz hzb10
    have hev : ∀ᶠ w in 𝓝 z, w.im < 0 := (isOpen_lt continuous_im continuous_const).mem_nhds him
    refine ⟨A * duitsGeudensCm, ?_, ?_⟩
    · refine (hR.mul_const duitsGeudensCm).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hev] with w hw
      rw [duitsGeudensM, duitsGeudensC, ite_eq_right (not_lt.2 hw.le)]
    · have hmul : A * duitsGeudensCm * duitsGeudensJump k =
          A * (tacJump j)⁻¹ᵀ * duitsGeudensCm := by
        rw [← hconj duitsGeudensCm_sq halg]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc duitsGeudensCm duitsGeudensCm, duitsGeudensCm_sq, Matrix.one_mul]
      rw [hmul]
      refine (hL.mul_const duitsGeudensCm).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hev] with w hw
      rw [duitsGeudensM, duitsGeudensC, ite_eq_right (not_lt.2 hw.le)]
  have hstepUHP : ∀ (k : Fin 12) (j : Fin 10) (z : ℂ),
      Ray.ofAngle (duitsGeudensAngle φ₁ φ₂ k) = Ray.ofAngle (tacAngle φ₁ φ₂ j - π / 2) →
      z ∈ (Ray.ofAngle (duitsGeudensAngle φ₁ φ₂ k)).carrier →
      z ∉ (duitsGeudensJumpData φ₁ φ₂).basePoints →
      0 < z.im →
      (tacJump j)ᵀ * (duitsGeudensCp * duitsGeudensJump k * duitsGeudensCp) = 1 →
      ∃ A, HasBoundaryValue (duitsGeudensM M) (Ray.ofAngle (duitsGeudensAngle φ₁ φ₂ k)).right z A ∧
        HasBoundaryValue (duitsGeudensM M) (Ray.ofAngle (duitsGeudensAngle φ₁ φ₂ k)).left z
          (A * duitsGeudensJump k) := by
    intro k j z hray hz hzb him halg
    have hzb10 : z ∉ (JumpData.mk (fun j : Fin 10 ↦ Ray.ofAngle (tacAngle φ₁ φ₂ j - π / 2))
        (fun j _ ↦ (tacJump j)⁻¹ᵀ)).basePoints := by
      rintro ⟨l, hl⟩; exact hzb ⟨0, by simpa [duitsGeudensJumpData] using hl⟩
    rw [hray] at hz ⊢
    obtain ⟨A, hR, hL⟩ := h10 j z hz hzb10
    have hev : ∀ᶠ w in 𝓝 z, 0 < w.im := (isOpen_lt continuous_const continuous_im).mem_nhds him
    refine ⟨A * duitsGeudensCp, ?_, ?_⟩
    · refine (hR.mul_const duitsGeudensCp).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hev] with w hw
      rw [duitsGeudensM, duitsGeudensC, ite_eq_left hw]
    · have hmul : A * duitsGeudensCp * duitsGeudensJump k =
          A * (tacJump j)⁻¹ᵀ * duitsGeudensCp := by
        rw [← hconj duitsGeudensCp_sq halg]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc duitsGeudensCp duitsGeudensCp, duitsGeudensCp_sq, Matrix.one_mul]
      rw [hmul]
      refine (hL.mul_const duitsGeudensCp).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hev] with w hw
      rw [duitsGeudensM, duitsGeudensC, ite_eq_left hw]
  have hray_shift : ∀ θ : ℝ, Ray.ofAngle (θ + 2 * π) = Ray.ofAngle θ := fun θ ↦ by
    simp only [Ray.ofAngle]
    congr 1
    rw [ofReal_add, add_mul, exp_add,
      show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I, mul_one]
  have hπ := Real.pi_pos
  have hφ1 := hφ.pos; have hφ2 := hφ.lt; have hφ3 := hφ.lt_pi
  intro k z hz hzb
  have hz0 : z ≠ 0 := fun h0 ↦ hzb ⟨0, h0.symm⟩
  fin_cases k
  · -- k = 0: `-π/2 - φ₂` (from `j = 2`)
    refine hstepLHP 0 2 z (by simp [duitsGeudensAngle, tacAngle]; ring) hz hzb ?_ ha0
    exact (him_ray _ z (hA12.mem 0) hz).1
      (Real.sin_neg_of_neg_of_neg_pi_lt (by simp [duitsGeudensAngle]; linarith)
        (by simp [duitsGeudensAngle]; linarith))
  · -- k = 1: `-π/2 - φ₁` (from `j = 3`)
    refine hstepLHP 1 3 z (by simp [duitsGeudensAngle, tacAngle]; ring) hz hzb ?_ ha1
    exact (him_ray _ z (hA12.mem 1) hz).1
      (Real.sin_neg_of_neg_of_neg_pi_lt (by simp [duitsGeudensAngle]; linarith)
        (by simp [duitsGeudensAngle]; linarith))
  · -- k = 2: `-π/2` (from `j = 4`)
    refine hstepLHP 2 4 z (by simp [duitsGeudensAngle, tacAngle]) hz hzb ?_ ha2
    exact (him_ray _ z (hA12.mem 2) hz).1
      (Real.sin_neg_of_neg_of_neg_pi_lt (by simp [duitsGeudensAngle]; linarith)
        (by simp [duitsGeudensAngle]; linarith))
  · -- k = 3: `-π/2 + φ₁` (from `j = 5`)
    refine hstepLHP 3 5 z (by simp [duitsGeudensAngle, tacAngle]; ring) hz hzb ?_ ha3
    exact (him_ray _ z (hA12.mem 3) hz).1
      (Real.sin_neg_of_neg_of_neg_pi_lt (by simp [duitsGeudensAngle]; linarith)
        (by simp [duitsGeudensAngle]; linarith))
  · -- k = 4: `-π/2 + φ₂` (from `j = 6`)
    refine hstepLHP 4 6 z (by simp [duitsGeudensAngle, tacAngle]; ring) hz hzb ?_ ha4
    exact (him_ray _ z (hA12.mem 4) hz).1
      (Real.sin_neg_of_neg_of_neg_pi_lt (by simp [duitsGeudensAngle]; linarith)
        (by simp [duitsGeudensAngle]; linarith))
  · -- k = 5: `0` (`ℝ_+`), `I * z ∈ iℝ_+` lies strictly inside `tacData` complement
    change z ∈ (Ray.ofAngle 0).carrier at hz
    have hre : 0 < z.re ∧ z.im = 0 := by simpa [Ray.ofAngle] using (Ray.ofAngle 0).mem_carrier_iff.1 hz
    have hIz_arg : arg (I * z) = π / 2 := by
      have h1 : I * z = (z.re : ℂ) * I := by rw [Complex.ext_iff]; simp [hre.2]
      rw [h1, arg_ofReal_mul hre.1, arg_I]
    have hIz_mem : I * z ∈ (tacData φ₁ φ₂).contourᶜ :=
      (hφ.sector.mem_contour_compl (D := tacData φ₁ φ₂) (fun _ ↦ rfl)).2
        ⟨mul_ne_zero I_ne_zero hz0, fun j ↦ by
          rw [hIz_arg]; fin_cases j <;> simp [tacAngle] <;> linarith⟩
    have hcont : ContinuousAt (fun w ↦ (M (I * w))⁻¹ᵀ) z :=
      (hinv_cont hIz_mem).comp (continuousAt_const.mul continuousAt_id)
    have hright : (Ray.ofAngle 0).right = {w : ℂ | w.im < 0} := by
      ext w; simp [Ray.right, Ray.ofAngle]
    have hleft : (Ray.ofAngle 0).left = {w : ℂ | 0 < w.im} := by
      ext w; simp [Ray.left, Ray.ofAngle]
    refine ⟨(M (I * z))⁻¹ᵀ * duitsGeudensCm, ?_, ?_⟩
    · refine ((hcont.tendsto.mono_left nhdsWithin_le_nhds).mul_const _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwn : w.im < 0 := by simpa [duitsGeudensJumpData, duitsGeudensAngle, hright] using hw
      rw [duitsGeudensM, duitsGeudensC, ite_eq_right (not_lt.2 hwn.le)]
    · change HasBoundaryValue (duitsGeudensM M) (Ray.ofAngle 0).left z
        ((M (I * z))⁻¹ᵀ * duitsGeudensCm * duitsGeudensJump 5)
      rw [← ha5, Matrix.mul_assoc _ duitsGeudensCm, ← Matrix.mul_assoc duitsGeudensCm duitsGeudensCm,
        duitsGeudensCm_sq, Matrix.one_mul]
      refine ((hcont.tendsto.mono_left nhdsWithin_le_nhds).mul_const _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwp : 0 < w.im := by simpa [hleft] using hw
      rw [duitsGeudensM, duitsGeudensC, ite_eq_left hwp]
  · -- k = 6: `π/2 - φ₂` (from `j = 7`)
    refine hstepUHP 6 7 z (by simp [duitsGeudensAngle, tacAngle]; congr 1; ring) hz hzb ?_ ha6
    exact (him_ray _ z (hA12.mem 6) hz).2
      (Real.sin_pos_of_pos_of_lt_pi (by simp [duitsGeudensAngle]; linarith)
        (by simp [duitsGeudensAngle]; linarith))
  · -- k = 7: `π/2 - φ₁` (from `j = 8`)
    refine hstepUHP 7 8 z (by simp [duitsGeudensAngle, tacAngle]; congr 1; ring) hz hzb ?_ ha7
    exact (him_ray _ z (hA12.mem 7) hz).2
      (Real.sin_pos_of_pos_of_lt_pi (by simp [duitsGeudensAngle]; linarith)
        (by simp [duitsGeudensAngle]; linarith))
  · -- k = 8: `π/2` (from `j = 9`)
    refine hstepUHP 8 9 z (by simp [duitsGeudensAngle, tacAngle]; congr 1; ring) hz hzb ?_ ha8
    exact (him_ray _ z (hA12.mem 8) hz).2
      (Real.sin_pos_of_pos_of_lt_pi (by simp [duitsGeudensAngle]; linarith)
        (by simp [duitsGeudensAngle]; linarith))
  · -- k = 9: `π/2 + φ₁` (from `j = 0`, shifted by `2π`)
    refine hstepUHP 9 0 z ?_ hz hzb ?_ ha9
    · simp only [duitsGeudensAngle, tacAngle, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]
      rw [show π / 2 + φ₁ = (-π + φ₁ - π / 2) + 2 * π by ring, hray_shift]
    · exact (him_ray _ z (hA12.mem 9) hz).2
        (Real.sin_pos_of_pos_of_lt_pi (by simp [duitsGeudensAngle]; linarith)
          (by simp [duitsGeudensAngle]; linarith))
  · -- k = 10: `π/2 + φ₂` (from `j = 1`, shifted by `2π`)
    refine hstepUHP 10 1 z ?_ hz hzb ?_ ha10
    · simp only [duitsGeudensAngle, tacAngle, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [show π / 2 + φ₂ = (-π + φ₂ - π / 2) + 2 * π by ring, hray_shift]
    · exact (him_ray _ z (hA12.mem 10) hz).2
        (Real.sin_pos_of_pos_of_lt_pi (by simp [duitsGeudensAngle]; linarith)
          (by simp [duitsGeudensAngle]; linarith))
  · -- k = 11: `π` (`ℝ_-`), `I * z ∈ iℝ_-` lies strictly inside `tacData` complement
    change z ∈ (Ray.ofAngle π).carrier at hz
    have hre := Ray.re_neg_of_mem_pi hz
    have hIz_arg : arg (I * z) = -(π / 2) := by
      have h1 : I * z = ((-z.re : ℝ) : ℂ) * (-I) := by rw [Complex.ext_iff]; simp [hre.2]
      rw [h1, arg_ofReal_mul (neg_pos.2 hre.1), arg_neg_I]
    have hIz_mem : I * z ∈ (tacData φ₁ φ₂).contourᶜ :=
      (hφ.sector.mem_contour_compl (D := tacData φ₁ φ₂) (fun _ ↦ rfl)).2
        ⟨mul_ne_zero I_ne_zero hz0, fun j ↦ by
          rw [hIz_arg]; fin_cases j <;> simp [tacAngle] <;> linarith⟩
    have hcont : ContinuousAt (fun w ↦ (M (I * w))⁻¹ᵀ) z :=
      (hinv_cont hIz_mem).comp (continuousAt_const.mul continuousAt_id)
    have hright : (Ray.ofAngle π).right = {w : ℂ | 0 < w.im} := by
      ext w; exact Ray.mem_right_pi
    have hleft : (Ray.ofAngle π).left = {w : ℂ | w.im < 0} := by
      ext w; exact Ray.mem_left_pi
    refine ⟨(M (I * z))⁻¹ᵀ * duitsGeudensCp, ?_, ?_⟩
    · refine ((hcont.tendsto.mono_left nhdsWithin_le_nhds).mul_const _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwp : 0 < w.im := by simpa [duitsGeudensJumpData, duitsGeudensAngle, hright] using hw
      rw [duitsGeudensM, duitsGeudensC, ite_eq_left hwp]
    · change HasBoundaryValue (duitsGeudensM M) (Ray.ofAngle π).left z
        ((M (I * z))⁻¹ᵀ * duitsGeudensCp * duitsGeudensJump 11)
      rw [← ha11, Matrix.mul_assoc _ duitsGeudensCp, ← Matrix.mul_assoc duitsGeudensCp duitsGeudensCp,
        duitsGeudensCp_sq, Matrix.one_mul]
      refine ((hcont.tendsto.mono_left nhdsWithin_le_nhds).mul_const _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwn : w.im < 0 := by simpa [hleft] using hw
      rw [duitsGeudensM, duitsGeudensC, ite_eq_right (not_lt.2 hwn.le)]

/-- **Chapter 18 (`[DuitsGeudens2013, §2.4, Fig. 3]`):** Extension of `duitsGeudens_hasJump` to
any solution `M` of the shifted tacnode problem `tacShiftRHP` (arbitrary `r₁, r₂, τ`). -/
theorem duitsGeudens_shift_hasJump {φ₁ φ₂ r₁ r₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂) {s₁ s₂ τ : ℂ}
    {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hM : (tacShiftRHP φ₁ φ₂ r₁ r₂ s₁ s₂ τ).IsSolution M) :
    (duitsGeudensJumpData φ₁ φ₂).HasJump (duitsGeudensM M) := by
  set Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun w ↦ (tacScalar r₁ r₂ τ w)⁻¹ • M w
  have hΨ : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ ((r₁ ^ 2 + r₂ ^ 2) * τ / 2)).IsSolution Ψ :=
    tacShift_isSolution hM
  have hJ := duitsGeudens_hasJump hφ hΨ
  have heq : ∀ z : ℂ, duitsGeudensM M z = (tacScalar r₁ r₂ τ (I * z))⁻¹ • duitsGeudensM Ψ z := by
    intro z
    have h0 := tacScalar_ne_zero r₁ r₂ τ (I * z)
    rw [duitsGeudensM, duitsGeudensM, ← Matrix.smul_mul]
    congr 1
    simp only [Ψ, matrix_inv_smul (inv_ne_zero h0), inv_inv, Matrix.transpose_smul, smul_smul,
      inv_mul_cancel₀ h0, one_smul]
  intro k z hz hzb
  obtain ⟨A, hR, hL⟩ := hJ k z hz hzb
  have hc : ContinuousAt (fun w ↦ (tacScalar r₁ r₂ τ (I * w))⁻¹) z :=
    (((differentiable_tacScalar r₁ r₂ τ).continuous.comp
      (continuous_const.mul continuous_id)).inv₀
      (fun _ ↦ tacScalar_ne_zero _ _ _ _)).continuousAt
  refine ⟨(tacScalar r₁ r₂ τ (I * z))⁻¹ • A, ?_, ?_⟩
  · refine ((hc.tendsto.mono_left nhdsWithin_le_nhds).smul hR).congr'
      (.of_forall fun w ↦ (heq w).symm)
  · rw [Matrix.smul_mul]
    refine ((hc.tendsto.mono_left nhdsWithin_le_nhds).smul hL).congr'
      (.of_forall fun w ↦ (heq w).symm)

/-- Classical `[DKZ2011]` RMT-lens jump matrices on the 10-ray tacnode contour, obtained by
reversing the 5 rays `Γ₆, Γ₇, Γ₈, Γ₄, Γ₅` (indices `0, 1, 2, 8, 9`) to inward orientation while
keeping `Γ₉, Γ₀, Γ₁, Γ₂, Γ₃` (indices `3, 4, 5, 6, 7`) outward. -/
def dkzTacJump : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 1, 0, 1],
    !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, -1, 1],
    !![1, 0, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1],
    !![0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1],
    !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, -1, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 1, 0, 1],
    !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0]]

theorem tacJump_mul_dkz (k : Fin 10) (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 8 ∨ k = 9) :
    tacJump k * dkzTacJump k = 1 := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [tacJump, dkzTacJump, Matrix.mul_apply, Fin.sum_univ_four])

theorem tacJump_eq_dkz (k : Fin 10) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) :
    tacJump k = dkzTacJump k := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [tacJump, dkzTacJump])

/-- **Chapter 18 (`[DKZ2011]`):** Reversing the five rays `Γ₆, Γ₇, Γ₈, Γ₄, Γ₅` (indices
`0, 1, 2, 8, 9`) of any 10-ray tacnode solution `M` to inward orientation produces the exact
classical RMT-lens jump matrices `dkzTacJump` of `[DKZ2011, Figs. 8–9]`, while `Γ₉, Γ₀, Γ₁, Γ₂, Γ₃`
(indices `3, 4, 5, 6, 7`) retain their outward jumps. -/
theorem dkzTac_classical_hasJump {φ₁ φ₂ : ℝ} {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : (tacData φ₁ φ₂).HasJump M) :
    (∀ (k : Fin 10), (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 8 ∨ k = 9) →
      ∀ z ∈ (Ray.ofAngle (tacAngle φ₁ φ₂ k)).carrier, z ∉ (tacData φ₁ φ₂).basePoints →
      HasInwardJumpAt (Ray.ofAngle (tacAngle φ₁ φ₂ k)) M z (dkzTacJump k)) ∧
    (∀ (k : Fin 10), (k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) →
      ∀ z ∈ (Ray.ofAngle (tacAngle φ₁ φ₂ k)).carrier, z ∉ (tacData φ₁ φ₂).basePoints →
      ∃ A, HasBoundaryValue M (Ray.ofAngle (tacAngle φ₁ φ₂ k)).right z A ∧
        HasBoundaryValue M (Ray.ofAngle (tacAngle φ₁ φ₂ k)).left z (A * dkzTacJump k)) := by
  refine ⟨fun k hk z hz hzb ↦ ?_, fun k hk z hz hzb ↦ ?_⟩
  · exact hasInwardJumpAt_of_outward (tacJump_mul_dkz k hk) (hM k z hz hzb)
  · rw [← tacJump_eq_dkz k hk]
    exact hM k z hz hzb

end TacnodeLiterature

/-! ### 4. Chapter 9 (Hard-Edge Tacnode): `[Delvaux2013, Fig. 12]` det & asymptotics -/

section HardEdgeTacnodeDelvaux

/-- Delvaux's gauge partner `N_Delvaux(ζ) = D⁻¹ P₁₂ M(ζ) P₁₂ D` (`[Delvaux2013, Fig. 12]`). -/
noncomputable def delvauxN (M : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (ζ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  delvauxP12DInv * M ζ * delvauxP12D

/-- The conjugated asymptotic right factor `D⁻¹ P₁₂ B(ζ) A e^{-Θ(ζ)} P₁₂ D` of `N_Delvaux`. -/
noncomputable def delvauxNRight (r₁ r₂ : ℝ) (s₁ s₂ l : ℂ) (ζ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  delvauxP12DInv * tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 ζ *
    delvauxP12D

theorem det_delvauxP12D : delvauxP12D.det = 1 := by
  simp [delvauxP12D, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem det_delvauxP12DInv : delvauxP12DInv.det = 1 := by
  simp [delvauxP12DInv, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- Explicit `B_N(ζ) A_N e^{-Θ_N(ζ)}` form of `delvauxNRight`: conjugating by `D⁻¹ P₁₂ · P₁₂ D`
swaps entries `1 ↔ 2` in `B(ζ)` and `Θ(ζ)` and replaces `A` by `(1/√2) (I + i E₁₄ - i E₂₃ - i E₃₂ + i E₄₁)`. -/
theorem delvauxNRight_eq (r₁ r₂ : ℝ) (s₁ s₂ l ζ : ℂ) :
    delvauxNRight r₁ r₂ s₁ s₂ l ζ =
      Matrix.diagonal ![ζ ^ (-1 / 4 : ℂ), (-ζ) ^ (-1 / 4 : ℂ), (-ζ) ^ (1 / 4 : ℂ), ζ ^ (1 / 4 : ℂ)] *
      ((Real.sqrt 2 : ℂ)⁻¹ • !![1, 0, 0, I; 0, 1, -I, 0; 0, -I, 1, 0; I, 0, 0, 1]) *
      Matrix.diagonal
        ![exp (tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 1 0 ζ),
          exp (tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 0 ζ),
          exp (tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 2 0 ζ),
          exp (tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 3 0 ζ)] := by
  rw [delvauxNRight, tacGauge_diag, tacLeft]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [delvauxP12DInv, delvauxP12D, tacBlock, pauli₃, airyLeft_eq,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    first | ring1 | (ring_nf; simp only [I_sq, I_pow_three]; ring1)

/-- **Chapter 9 (`[Delvaux2013, Fig. 12]`):** Unit determinant `det N_Delvaux(ζ) = 1` off the
10-ray hard-edge tacnode contour. -/
theorem delvauxN_det {φ₁ φ₂ r₁ r₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂) {ν c s₁ s₂ l : ℂ}
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.det = 1) {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution M)
    {ζ : ℂ} (hζ : ζ ∈ (htacData φ₁ φ₂ ν).contourᶜ) :
    (delvauxN M ζ).det = 1 := by
  rw [delvauxN, Matrix.det_mul, Matrix.det_mul, det_delvauxP12DInv, det_delvauxP12D,
    htac_det_eq_one hφ hA hM ζ hζ]
  ring

/-- **Chapter 9 (`[Delvaux2013, Fig. 12]`):** Exact large-`ζ` asymptotics
`N_Delvaux(ζ) * (delvauxNRight r₁ r₂ s₁ s₂ l ζ)⁻¹ = I + O(ζ⁻¹)` uniformly off the contour. -/
theorem delvauxN_asymptotics {φ₁ φ₂ r₁ r₂ : ℝ} {ν c s₁ s₂ l : ℂ}
    {A : Matrix (Fin 4) (Fin 4) ℂ} {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution M) :
    (fun ζ ↦ delvauxN M ζ * (delvauxNRight r₁ r₂ s₁ s₂ l ζ)⁻¹ - 1)
      =O[(htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
  have hinv1 : delvauxP12D⁻¹ = delvauxP12DInv := Matrix.inv_eq_right_inv delvauxP12D_mul_inv
  have hinv2 : delvauxP12DInv⁻¹ = delvauxP12D := Matrix.inv_eq_right_inv delvauxP12DInv_mul
  refine (isBigO_const_mul_right (L := delvauxP12DInv) (R := delvauxP12D) hM.isBigO).congr_left
    fun ζ ↦ ?_
  simp only [htacRHP, inv_one, Matrix.one_mul, delvauxN, delvauxNRight]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv1, hinv2, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, delvauxP12DInv_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc delvauxP12D delvauxP12DInv, delvauxP12D_mul_inv, Matrix.one_mul]

end HardEdgeTacnodeDelvaux

/-! ### 5. Chapter 6 (General Meijer-G): `[Molag2021]` (`r ≥ 1`) & `[KuijlaarsMolag2019]` (`r = 2`) -/

section MeijerGMolagKM

/-- The diagonal factor `diag(1, i⁻¹, …, i⁻ʳ)` in `[Molag2021, RH problem 5.12]`. -/
noncomputable def molagDiagI (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.diagonal fun j : Fin (r + 1) ↦ I ^ (-(j : ℤ))

/-- Explicit inverse `diag(1, i, …, iʳ)` of `molagDiagI r`. -/
noncomputable def molagDiagIInv (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.diagonal fun j : Fin (r + 1) ↦ I ^ (j : ℕ)

theorem molagDiagI_mul_inv (r : ℕ) : molagDiagI r * molagDiagIInv r = 1 := by
  rw [molagDiagI, molagDiagIInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ I_ne_zero)]

theorem molagDiagIInv_mul (r : ℕ) : molagDiagIInv r * molagDiagI r = 1 := by
  rw [molagDiagI, molagDiagIInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j
  rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ I_ne_zero)]

private theorem sum_fin_val (r : ℕ) : ∑ j : Fin (r + 1), (j : ℕ) = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k), Finset.sum_range_id, Nat.add_sub_cancel,
    mul_comm]

theorem det_molagDiagI (r : ℕ) : (molagDiagI r).det = (-I) ^ (r * (r + 1) / 2) := by
  rw [molagDiagI, Matrix.det_diagonal]
  have heq : ∀ j : Fin (r + 1), I ^ (-(j : ℤ)) = (-I) ^ (j : ℕ) := fun j ↦ by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_I]
  simp_rw [heq, Finset.prod_pow_eq_pow_sum, sum_fin_val]

/-- Determinant of the block-diagonal symplectic matrix `molagBlock r` is `1` for every `r`. -/
theorem det_molagBlock (r : ℕ) : (molagBlock r).det = 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 =>
      let : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun x ↦ Fin.ext (by omega)⟩
      rw [Matrix.det_unique]
      simp [molagBlock]
    | 1 =>
      rw [Matrix.det_fin_two]
      simp [molagBlock]
    | n + 2 =>
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hrow0 : molagBlock (n + 2) 0 0 = 0 ∧ molagBlock (n + 2) 0 (Fin.succ 0) = -1 ∧
          ∀ j : Fin (n + 1), molagBlock (n + 2) 0 j.succ.succ = 0 := by
        refine ⟨by simp [molagBlock], by simp [molagBlock], fun j ↦ ?_⟩
        simp [molagBlock]
      rw [hrow0.1, hrow0.2.1]
      simp only [hrow0.2.2, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Fin.val_succ, Fin.val_zero, zero_add, pow_one, neg_mul, one_mul, neg_neg]
      set S : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
        (molagBlock (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))
      have hS0 : S 0 0 = 1 ∧ ∀ j : Fin (n + 1), S 0 j.succ = 0 := by
        refine ⟨?_, fun j ↦ ?_⟩
        · simp [S, molagBlock, Fin.succAbove]
        · have hj : (Fin.succAbove (Fin.succ (0 : Fin (n + 2))) j.succ : Fin (n + 3)) =
              j.succ.succ := by
            rw [Fin.succAbove_of_le_castSucc]
            rw [Fin.le_def]; simp
          simp only [S, Matrix.submatrix_apply, hj, molagBlock, Matrix.of_apply]
          have h1 : ((Fin.succ (0 : Fin (n + 2)) : Fin (n + 3)) : ℕ) = 1 := rfl
          have h2 : ((j.succ.succ : Fin (n + 3)) : ℕ) = (j : ℕ) + 2 := rfl
          rw [h1, h2, ite_eq_right (fun c ↦ by have := c.1; omega),
            ite_eq_right (fun c ↦ by have := c.2; omega),
            ite_eq_right (fun c ↦ by have := c.1; omega)]
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hS0.1]
      simp only [hS0.2, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
        pow_zero, one_mul]
      have hsub : S.submatrix Fin.succ (Fin.succAbove 0) = molagBlock n := by
        ext i j
        have hi : ((i.succ.succ : Fin (n + 3)) : ℕ) = (i : ℕ) + 2 := rfl
        have hj : (Fin.succAbove (Fin.succ (0 : Fin (n + 2))) j.succ : ℕ) = (j : ℕ) + 2 := by
          rw [Fin.succAbove_of_le_castSucc]
          · simp
          · rw [Fin.le_def]; simp
        simp only [S, Matrix.submatrix_apply, Fin.succAbove_zero, molagBlock, Matrix.of_apply, hi, hj]
        have hmod : ((i : ℕ) + 2) % 2 = (i : ℕ) % 2 := by omega
        have hrmod : (n + 2) % 2 = n % 2 := by omega
        simp only [hmod, hrmod, Fin.ext_iff]
        by_cases h1 : (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1
        · rw [ite_eq_left (by omega), ite_eq_left h1]
        · rw [ite_eq_right (by omega), ite_eq_right h1]
          by_cases h2 : (i : ℕ) % 2 = 1 ∧ (j : ℕ) + 1 = (i : ℕ)
          · rw [ite_eq_left (by omega), ite_eq_left h2]
          · rw [ite_eq_right (by omega), ite_eq_right h2]
            by_cases h3 : (i : ℕ) = n ∧ n % 2 = 0 ∧ (j : ℕ) = (i : ℕ)
            · rw [ite_eq_left (by omega), ite_eq_left h3]
            · rw [ite_eq_right (by omega), ite_eq_right h3]
      rw [hsub]
      exact ih n (by omega)

/-- Reversal permutation matrix `(i, j) ↦ 1` iff `i = Fin.rev j`. -/
private def revPermMat (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun i j ↦ if i = Fin.rev j then 1 else 0

private theorem det_revPermMat (r : ℕ) : (revPermMat r).det = (-1 : ℂ) ^ (r * (r + 1) / 2) := by
  induction r with
  | zero =>
    let : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun x ↦ Fin.ext (by omega)⟩
    rw [Matrix.det_unique]
    simp [revPermMat]
  | succ r ih =>
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (Fin.last (r + 1))]
    · have hval : revPermMat (r + 1) (Fin.last (r + 1)) 0 = 1 := by
        simp [revPermMat, Fin.rev_zero]
      rw [hval, mul_one, Fin.val_last]
      have hsub : (revPermMat (r + 1)).submatrix (Fin.last (r + 1)).succAbove Fin.succ =
          revPermMat r := by
        ext i j
        simp only [Matrix.submatrix_apply, revPermMat, Matrix.of_apply, Fin.succAbove_last,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_rev, Fin.val_succ]
        have hi := i.isLt; have hj := j.isLt
        simp only [show r + 1 + 1 - ((j : ℕ) + 1 + 1) = r - (j : ℕ) by omega,
          show r + 1 - ((j : ℕ) + 1) = r - (j : ℕ) by omega]
      rw [hsub, ih, ← pow_add]
      congr 1
      have hmul : (r + 1) * (r + 1 + 1) = 2 * (r + 1) + r * (r + 1) := by ring
      omega
    · intro i _ hi
      have h0 : revPermMat (r + 1) i 0 = 0 := by
        simp [revPermMat, Fin.rev_zero, hi]
      rw [h0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Underlying permutation matrix of `molagRow r`. -/
private def molagPermMat (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun i j ↦ if i = molagRow r j then 1 else 0

private theorem molagRow_succ_eq (r : ℕ) (k : Fin (r + 1)) :
    molagRow (r + 1) k.succ = (Fin.rev (molagRow r k)).castSucc := by
  have hk := k.isLt
  ext
  simp only [molagRow, Fin.val_castSucc, Fin.val_rev, Fin.val_succ]
  by_cases he : (k : ℕ) % 2 = 0
  · rw [ite_eq_right (by omega), ite_eq_left he]; dsimp; omega
  · rw [ite_eq_left (by omega), ite_eq_right he]; dsimp; omega

private theorem det_molagPermMat (r : ℕ) :
    (molagPermMat r).det = (-1 : ℂ) ^ (r * (r * (r + 1) / 2)) := by
  induction r with
  | zero =>
    let : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun x ↦ Fin.ext (by omega)⟩
    rw [Matrix.det_unique]
    simp only [molagPermMat, Matrix.of_apply, zero_mul, pow_zero]
    rw [ite_eq_left (Subsingleton.elim _ _)]
  | succ r ih =>
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (Fin.last (r + 1))]
    · have h0 : molagRow (r + 1) 0 = Fin.last (r + 1) := by ext; simp [molagRow]
      have hval : molagPermMat (r + 1) (Fin.last (r + 1)) 0 = 1 := by
        simp [molagPermMat, h0]
      rw [hval, mul_one, Fin.val_last]
      have hsub : (molagPermMat (r + 1)).submatrix (Fin.last (r + 1)).succAbove Fin.succ =
          revPermMat r * molagPermMat r := by
        ext i j
        simp only [Matrix.submatrix_apply, molagPermMat, Fin.succAbove_last, molagRow_succ_eq,
          Matrix.of_apply, Fin.castSucc_inj]
        rw [Matrix.mul_apply, Finset.sum_eq_single (molagRow r j)]
        · simp only [revPermMat, Matrix.of_apply, ite_true, mul_one]
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsub, Matrix.det_mul, det_revPermMat, ih, ← pow_add, ← pow_add]
      have hpar : (r + 1 + (r * (r + 1) / 2 + r * (r * (r + 1) / 2))) % 2 =
          ((r + 1) * ((r + 1) * (r + 1 + 1) / 2)) % 2 := by
        have htri : (r + 1) * (r + 2) / 2 = r + 1 + r * (r + 1) / 2 := by
          have : (r + 1) * (r + 2) = 2 * (r + 1) + r * (r + 1) := by ring
          omega
        rw [show r + 1 + 1 = r + 2 from rfl, htri]
        set t := r * (r + 1) / 2
        have h1 : r + 1 + (t + r * t) = (r + 1) * (t + 1) := by ring
        have h2 : (r + 1) * (r + 1 + t) = (r + 1) * (t + 1) + r * (r + 1) := by ring
        rw [h1, h2]
        rcases Nat.even_mul_succ_self r with ⟨k, hk⟩
        omega
      have hneg : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := fun a b hab ↦ by
        rcases Nat.even_or_odd a with ha | ha
        · have hb : Even b := Nat.even_iff.2 (by rw [← hab]; exact Nat.even_iff.1 ha)
          rw [ha.neg_one_pow, hb.neg_one_pow]
        · have hb : Odd b := Nat.odd_iff.2 (by rw [← hab]; exact Nat.odd_iff.1 ha)
          rw [ha.neg_one_pow, hb.neg_one_pow]
      exact hneg _ _ hpar
    · intro i _ hi
      have h0 : molagRow (r + 1) 0 = Fin.last (r + 1) := by ext; simp [molagRow]
      have hval : molagPermMat (r + 1) i 0 = 0 := by simp [molagPermMat, h0, hi]
      rw [hval, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Determinant of `molagQPlus r α` is `1` for every `r : ℕ` and `α : ℝ`. -/
theorem det_molagQPlus (r : ℕ) (α : ℝ) : (molagQPlus r α).det = 1 := by
  have hfac : molagQPlus r α = molagPermMat r * Matrix.diagonal (molagQEntry r α) := by
    ext i j
    rw [Matrix.mul_diagonal, molagQPlus, molagPermMat, Matrix.of_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hsumK : ∑ j : Fin (r + 1), (molagK r j : ℂ) = 0 := by
    have hbij : ∑ j : Fin (r + 1), (molagK r j : ℂ) =
        ∑ i : Fin (r + 1), (((i : ℕ) : ℂ) - (r : ℂ) / 2) := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (Equiv.sum_comp (molagPerm r) fun i : Fin (r + 1) ↦ (((i : ℕ) : ℂ) - (r : ℂ) / 2))
      simp [molagK, molagPerm]
    rw [hbij]
    have h2 := sum_two_mul_sub r
    have h3 : ∑ i : Fin (r + 1), (((i : ℕ) : ℂ) - (r : ℂ) / 2) =
        (1 / 2 : ℂ) * ∑ i : Fin (r + 1), (2 * ((i : ℕ) : ℂ) - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h3, h2, mul_zero]
  rw [hfac, Matrix.det_mul, det_molagPermMat, Matrix.det_diagonal]
  simp only [molagQEntry, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
    sum_fin_val, ← exp_sum]
  rw [hsumK, mul_zero, exp_zero, mul_one, ← mul_pow]
  simp

/-- Determinant of `molagQMinus r α` is `1` for every `r : ℕ` and `α : ℝ`. -/
theorem det_molagQMinus (r : ℕ) (α : ℝ) : (molagQMinus r α).det = 1 := by
  rw [molagQMinus, Matrix.det_mul, det_molagQPlus, det_molagBlock, mul_one]

/-- The constant left factor `T_α diag(1, i⁻¹, …, i⁻ʳ) C₀(α)` in `[Molag2021]`. -/
noncomputable def molagLeft (r : ℕ) (α : ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  molagT r α * molagDiagI r * meijerC (muttalibBorodin r α) 0

theorem det_molagLeft (r : ℕ) (α : ℝ) : (molagLeft r α).det = (-I) ^ (r * (r + 1) / 2) := by
  rw [molagLeft, Matrix.det_mul, Matrix.det_mul, det_molagT, det_molagDiagI, det_meijerC_zero,
    one_mul, mul_one]

/-- The scalar prefactor `(2π)^{r/2} z^{-r β / (r+1)}` (`β = α + (r-1)/(2r)`) of `[Molag2021]`. -/
noncomputable def molagScalar (r : ℕ) (α : ℝ) (z : ℂ) : ℂ :=
  (2 * π : ℂ) ^ ((r : ℂ) / 2) *
    z ^ (-(r * ((α + ((r : ℝ) - 1) / (2 * (r : ℝ)) : ℝ) : ℂ)) / (r + 1))

theorem molagScalar_ne_zero (r : ℕ) (α : ℝ) {z : ℂ} (hz : z ≠ 0) :
    molagScalar r α z ≠ 0 := by
  rw [molagScalar]
  refine mul_ne_zero ?_ ?_
  · rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))]
    exact exp_ne_zero _
  · rw [cpow_def_of_ne_zero hz]; exact exp_ne_zero _

/-- The asymptotic right factor `molagScalar r α z • (meijerRight r z * Q_±)` of `[Molag2021]`. -/
noncomputable def molagRight (r : ℕ) (α : ℝ) (z : ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  molagScalar r α z •
    (meijerRight r z * (if 0 < z.im then molagQPlus r α else molagQMinus r α))

/-- **Chapter 6 (`[Molag2021, RH problem 5.12]`):** Exact determinant of `molagPsi r α Ψ z` for
general `r ≥ 1` (`0 < r`) and `α > -1`:
`det Ψ^{Mol}(z) = (-2πi)^{r(r+1)/2} z^{-r(α + (r-1)/(2r))}`. -/
theorem molagPsi_det {r : ℕ} (hr : 0 < r) {α : ℝ} (hα : -1 < α) {μ : Fin (r + 1) → ℕ}
    {Ψ : ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hΨ : (meijerRHP (π / 2) (muttalibBorodin r α) μ).IsSolution Ψ)
    {z : ℂ} (hz : z ∈ (meijerRHP (π / 2) (muttalibBorodin r α) μ).contourᶜ) :
    (molagPsi r α Ψ z).det =
      (-(2 * π * I)) ^ (r * (r + 1) / 2) *
        z ^ (-((r : ℂ) * ((α + ((r : ℝ) - 1) / (2 * (r : ℝ)) : ℝ) : ℂ))) := by
  have hpi : 0 < π / 2 := Real.pi_div_two_pos
  have hpi' : π / 2 < π := half_lt_self Real.pi_pos
  have hz0 : z ≠ 0 := ((meijerAngle_isSectorAngles hpi hpi').mem_contour_compl
    (D := (meijerRHP (π / 2) (muttalibBorodin r α) μ).toJumpData) (fun _ ↦ rfl)).1 hz |>.1
  have hdetΨ : (Ψ z).det = 1 :=
    meijer_det_eq_one hpi hpi' hr (isMeijerParam_muttalibBorodin hα) hΨ z hz
  have hdetQ : (if 0 < z.im then molagQPlus r α else molagQMinus r α).det = 1 := by
    split_ifs
    · exact det_molagQPlus r α
    · exact det_molagQMinus r α
  have h2pi : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  have h2pi_pow : ((2 * π : ℂ) ^ ((r : ℂ) / 2)) ^ (r + 1) = (2 * π : ℂ) ^ (r * (r + 1) / 2) := by
    rw [← cpow_natCast (2 * π : ℂ) (r * (r + 1) / 2), ← cpow_nat_mul]
    congr 1
    have hev : 2 ∣ r * (r + 1) := even_iff_two_dvd.1 (Nat.even_mul_succ_self r)
    have hcast : ((r * (r + 1) / 2 : ℕ) : ℂ) * 2 = ((r * (r + 1) : ℕ) : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hev
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    apply mul_right_cancel₀ h2
    rw [hcast]; push_cast; ring
  have hz_pow : (z ^ (-(r * ((α + ((r : ℝ) - 1) / (2 * (r : ℝ)) : ℝ) : ℂ)) / (r + 1))) ^ (r + 1) =
      z ^ (-((r : ℂ) * ((α + ((r : ℝ) - 1) / (2 * (r : ℝ)) : ℝ) : ℂ))) := by
    have hq : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast r.succ_ne_zero
    rw [cpow_def_of_ne_zero hz0, cpow_def_of_ne_zero hz0, ← exp_natCast_mul]
    congr 1; push_cast; field_simp [hq]
  change (molagScalar r α z •
    (molagLeft r α * Ψ z * (if 0 < z.im then molagQPlus r α else molagQMinus r α))).det = _
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, det_molagLeft, hdetΨ,
    hdetQ, mul_one, mul_one, molagScalar, mul_pow, h2pi_pow, hz_pow]
  have hcomb : (2 * π : ℂ) ^ (r * (r + 1) / 2) * (-I) ^ (r * (r + 1) / 2) =
      (-(2 * π * I)) ^ (r * (r + 1) / 2) := by
    rw [← mul_pow]; congr 1; ring
  rw [mul_right_comm, hcomb]

/-- **Chapter 6 (`[Molag2021, RH problem 5.12]`):** Sharp left-normalized `O(z⁻²)` large-`z`
asymptotics of `molagPsi r α Ψ` for general `r ≥ 1` (`0 < r`). -/
theorem molagPsi_asymptotics {r : ℕ} {α : ℝ} {μ : Fin (r + 1) → ℕ}
    {Ψ : ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hΨ : (meijerRHP (π / 2) (muttalibBorodin r α) μ).IsSolution Ψ) :
    (fun z ↦ (molagLeft r α)⁻¹ * molagPsi r α Ψ z * (molagRight r α z)⁻¹ -
      (1 + z⁻¹ • meijerM1 (muttalibBorodin r α)))
      =O[(meijerRHP (π / 2) (muttalibBorodin r α) μ).atInfinity] fun z ↦ ‖z‖ ^ (-2 : ℝ) := by
  have hLdet : IsUnit (molagLeft r α).det := by
    rw [det_molagLeft]; exact (pow_ne_zero _ (neg_ne_zero.2 I_ne_zero)).isUnit
  refine hΨ.isBigO.congr' ?_ .rfl
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz0
  have hsc0 := molagScalar_ne_zero r α hz0
  have hQdet : IsUnit (if 0 < z.im then molagQPlus r α else molagQMinus r α).det := by
    split_ifs
    · rw [det_molagQPlus]; exact isUnit_one
    · rw [det_molagQMinus]; exact isUnit_one
  change (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)⁻¹ * Ψ z * (meijerRight r z)⁻¹ - _ = _
  rw [inv_one, Matrix.one_mul]
  change _ = (molagLeft r α)⁻¹ *
    (molagScalar r α z •
      (molagLeft r α * Ψ z * (if 0 < z.im then molagQPlus r α else molagQMinus r α))) *
    (molagRight r α z)⁻¹ - _
  rw [molagRight, matrix_inv_smul hsc0]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hsc0,
    one_smul, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (molagLeft r α)⁻¹ (molagLeft r α), Matrix.nonsing_inv_mul _ hLdet,
    Matrix.one_mul, ← Matrix.mul_assoc (if 0 < z.im then molagQPlus r α else molagQMinus r α),
    Matrix.mul_nonsing_inv _ hQdet, Matrix.one_mul]
  rfl

/-- The exponential-times-sector right factor `molagScalar r α z • (D(z) * Q_±)` in
`[Molag2021, RH problem 5.12]`. -/
noncomputable def molagExpRight (r : ℕ) (α : ℝ) (z : ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  molagScalar r α z •
    ((Matrix.diagonal fun k : Fin (r + 1) ↦ exp (meijerPhase r k z)) *
      (if 0 < z.im then molagQPlus r α else molagQMinus r α))

private theorem meijerP0_inv_eq (r : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (meijerP0 r z)⁻¹ =
      Matrix.diagonal fun j : Fin (r + 1) ↦ z ^ (-((2 * (j : ℕ) - r) / (2 * (r + 1)) : ℂ)) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [meijerP0, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j
  rw [← cpow_add _ _ hz, neg_add_cancel, cpow_zero]

private theorem meijerP0_conj_lower_isBigO (r : ℕ) (U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hU : ∀ i j : Fin (r + 1), i < j → U i j = 0) (hdiag : ∀ i, U i i = 1) :
    (fun z ↦ (meijerP0 r z)⁻¹ * U * meijerP0 r z - 1)
      =O[cobounded ℂ] fun z ↦ ‖z‖ ^ (-((1 : ℝ) / (r + 1))) := by
  refine isBigO_matrix fun i j ↦ ?_
  by_cases hij : j < i
  · refine .of_bound ‖U i j‖ ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz1
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hq : (0 : ℝ) < r + 1 := by positivity
    rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hij), sub_zero, meijerP0_inv_eq r hz0,
      meijerP0, Matrix.mul_diagonal, Matrix.diagonal_mul,
      show z ^ (-((2 * (i : ℕ) - r) / (2 * (r + 1)) : ℂ)) * U i j *
          z ^ ((2 * (j : ℕ) - r) / (2 * (r + 1)) : ℂ) =
        U i j * (z ^ (-((2 * (i : ℕ) - r) / (2 * (r + 1)) : ℂ)) *
          z ^ ((2 * (j : ℕ) - r) / (2 * (r + 1)) : ℂ)) by ring,
      ← cpow_add _ _ hz0]
    have hexp : -((2 * (i : ℕ) - r) / (2 * (r + 1)) : ℂ) +
        (2 * (j : ℕ) - r) / (2 * (r + 1)) =
        ((((j : ℕ) : ℝ) - (i : ℕ)) / (r + 1) : ℝ) := by
      have hqc : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast r.succ_ne_zero
      push_cast; field_simp [hqc]; ring
    rw [hexp, norm_mul, norm_cpow_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    gcongr
    rw [show -((1 : ℝ) / (r + 1)) = (-1) / (r + 1) by ring, div_le_div_iff_of_pos_right hq]
    have hij' : (j : ℕ) + 1 ≤ (i : ℕ) := hij
    have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hij'
    linarith
  · refine (isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz0
    rw [Matrix.sub_apply, meijerP0_inv_eq r hz0, meijerP0, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases eq_or_lt_of_le (not_lt.1 hij) with rfl | hlt
    · rw [Matrix.one_apply_eq, hdiag, mul_one, ← cpow_add _ _ hz0, neg_add_cancel, cpow_zero,
        sub_self]
    · rw [Matrix.one_apply_ne (ne_of_lt hlt), hU i j hlt, mul_zero, zero_mul, sub_zero]

private theorem meijerP0_conj_inv_mul_isBigO (r : ℕ) (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    (fun z ↦ (meijerP0 r z)⁻¹ * (z⁻¹ • M) * meijerP0 r z)
      =O[cobounded ℂ] fun z ↦ ‖z‖ ^ (-((1 : ℝ) / (r + 1))) := by
  refine isBigO_matrix fun i j ↦ .of_bound ‖M i j‖ ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz1
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hq : (0 : ℝ) < r + 1 := by positivity
  rw [meijerP0_inv_eq r hz0, meijerP0, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul,
    show z ^ (-((2 * (i : ℕ) - r) / (2 * (r + 1)) : ℂ)) * (z⁻¹ * M i j) *
        z ^ ((2 * (j : ℕ) - r) / (2 * (r + 1)) : ℂ) =
      M i j * (z ^ (-((2 * (i : ℕ) - r) / (2 * (r + 1)) : ℂ)) *
        z ^ ((2 * (j : ℕ) - r) / (2 * (r + 1)) : ℂ) * z ^ (-1 : ℂ)) by
      rw [cpow_neg_one]; ring,
    ← cpow_add _ _ hz0, ← cpow_add _ _ hz0]
  have hexp : -((2 * (i : ℕ) - r) / (2 * (r + 1)) : ℂ) +
      (2 * (j : ℕ) - r) / (2 * (r + 1)) + (-1 : ℂ) =
      ((((j : ℕ) : ℝ) - (i : ℕ) - (r + 1)) / (r + 1) : ℝ) := by
    have hqc : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast r.succ_ne_zero
    push_cast; field_simp [hqc]; ring
  rw [hexp, norm_mul, norm_cpow_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  gcongr
  rw [show -((1 : ℝ) / (r + 1)) = (-1) / (r + 1) by ring, div_le_div_iff_of_pos_right hq]
  have hj : ((j : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  linarith

private theorem meijerP0_conj_err_isBigO (r : ℕ) {l : Filter ℂ} (hl : l ≤ cobounded ℂ)
    {E : ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hE : E =O[l] fun z ↦ ‖z‖ ^ (-2 : ℝ)) :
    (fun z ↦ (meijerP0 r z)⁻¹ * E z * meijerP0 r z) =O[l] fun z ↦ ‖z‖ ^ (-((1 : ℝ) / (r + 1))) := by
  refine isBigO_matrix fun i j ↦ ?_
  obtain ⟨C, hC⟩ := (isBigO_entry hE i j).bound
  refine .of_bound |C| ?_
  filter_upwards [hC, (tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono hl]
    with z hzC hz1
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hq : (0 : ℝ) < r + 1 := by positivity
  rw [meijerP0_inv_eq r hz0, meijerP0, Matrix.mul_diagonal, Matrix.diagonal_mul,
    show z ^ (-((2 * (i : ℕ) - r) / (2 * (r + 1)) : ℂ)) * E z i j *
        z ^ ((2 * (j : ℕ) - r) / (2 * (r + 1)) : ℂ) =
      E z i j * (z ^ (-((2 * (i : ℕ) - r) / (2 * (r + 1)) : ℂ)) *
        z ^ ((2 * (j : ℕ) - r) / (2 * (r + 1)) : ℂ)) by ring,
    ← cpow_add _ _ hz0]
  have hexp : -((2 * (i : ℕ) - r) / (2 * (r + 1)) : ℂ) +
      (2 * (j : ℕ) - r) / (2 * (r + 1)) =
      ((((j : ℕ) : ℝ) - (i : ℕ)) / (r + 1) : ℝ) := by
    have hqc : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast r.succ_ne_zero
    push_cast; field_simp [hqc]; ring
  rw [hexp, norm_mul, norm_cpow_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hzC
  have hpow : ‖z‖ ^ (-2 : ℝ) * ‖z‖ ^ ((((j : ℕ) : ℝ) - (i : ℕ)) / (r + 1)) ≤
      ‖z‖ ^ (-((1 : ℝ) / (r + 1))) := by
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < ‖z‖)]
    refine Real.rpow_le_rpow_of_exponent_le hz1 ?_
    have hj : ((j : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
    have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [show -((1 : ℝ) / (r + 1)) = (-1) / (r + 1) by ring,
      show (-2 : ℝ) + (((j : ℕ) : ℝ) - (i : ℕ)) / (r + 1) =
        (-2 * (r + 1) + ((j : ℕ) : ℝ) - (i : ℕ)) / (r + 1) by field_simp [hq.ne']; ring,
      div_le_div_iff_of_pos_right hq]
    linarith
  calc ‖E z i j‖ * ‖z‖ ^ ((((j : ℕ) : ℝ) - (i : ℕ)) / (r + 1))
      ≤ (|C| * ‖z‖ ^ (-2 : ℝ)) * ‖z‖ ^ ((((j : ℕ) : ℝ) - (i : ℕ)) / (r + 1)) := by
        gcongr; exact hzC.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    _ = |C| * (‖z‖ ^ (-2 : ℝ) * ‖z‖ ^ ((((j : ℕ) : ℝ) - (i : ℕ)) / (r + 1))) := by ring
    _ ≤ |C| * ‖z‖ ^ (-((1 : ℝ) / (r + 1))) := by gcongr

/-- **Chapter 6 (`[Molag2021, RH problem 5.12]`):** Verbatim right-normalized asymptotic
expansion `Ψ^{Mol}(z) = (2π)^{r/2} z^{-rβ/(r+1)} diag(1, i⁻¹, …, i⁻ʳ) P₀(z) L₀ (I + O(z^{-1/(r+1)}))
D(z) Q_±` for general `r ≥ 1`, absorbing `T_α` and `C₀(α)` into `I + O(z^{-1/(r+1)})`. -/
theorem molagPsi_asymptotics_right {r : ℕ} {α : ℝ} {μ : Fin (r + 1) → ℕ}
    {Ψ : ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hΨ : (meijerRHP (π / 2) (muttalibBorodin r α) μ).IsSolution Ψ) :
    (fun z ↦ (molagDiagI r * meijerP0 r z * meijerL0 r)⁻¹ * molagPsi r α Ψ z *
      (molagExpRight r α z)⁻¹ - 1)
      =O[(meijerRHP (π / 2) (muttalibBorodin r α) μ).atInfinity]
      fun z ↦ ‖z‖ ^ (-((1 : ℝ) / (r + 1))) := by
  set b := muttalibBorodin r α
  set l := (meijerRHP (π / 2) b μ).atInfinity
  set U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    molagDiagIInv r * molagT r α * molagDiagI r * meijerC b 0
  have hT_low : ∀ i j : Fin (r + 1), i < j →
      (molagDiagIInv r * molagT r α * molagDiagI r) i j = 0 := fun i j hij ↦ by
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [molagDiagIInv, molagDiagI, Matrix.mul_diagonal, Matrix.diagonal_mul, molagT,
      Matrix.of_apply, ite_eq_right (not_le.2 hlt), mul_zero, zero_mul]
  have hC_low : ∀ i j : Fin (r + 1), i < j → meijerC b 0 i j = 0 := fun i j hij ↦ by
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [meijerC, Matrix.of_apply, mul_zero, add_zero, ite_eq_right (not_le.2 hlt)]
  have hU_low : ∀ i j : Fin (r + 1), i < j → U i j = 0 := fun i j hij ↦ by
    change (molagDiagIInv r * molagT r α * molagDiagI r * meijerC b 0) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge i k with h1 | h1
    · rw [hT_low i k h1, zero_mul]
    · rw [hC_low k j (lt_of_le_of_lt h1 hij), mul_zero]
  have hU_diag : ∀ i, U i i = 1 := by
    intro i
    change (molagDiagIInv r * molagT r α * molagDiagI r * meijerC b 0) i i = 1
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · have h1 : (molagDiagIInv r * molagT r α * molagDiagI r) i i = 1 := by
        simp [molagDiagIInv, molagDiagI, Matrix.mul_diagonal, Matrix.diagonal_mul, molagT,
          zpow_neg, zpow_natCast]
      have h2 : meijerC b 0 i i = 1 := by simp [meijerC, meijerQ]
      rw [h1, h2, mul_one]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · rw [hC_low k i hlt, mul_zero]
      · rw [hT_low i k hgt, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hF1 : (fun z ↦ (meijerP0 r z)⁻¹ * U * meijerP0 r z - 1) =O[l]
      fun z ↦ ‖z‖ ^ (-((1 : ℝ) / (r + 1))) :=
    (meijerP0_conj_lower_isBigO r U hU_low hU_diag).mono inf_le_left
  have hE : (fun z ↦ Ψ z * (meijerRight r z)⁻¹ - (1 + z⁻¹ • meijerM1 b)) =O[l]
      fun z ↦ ‖z‖ ^ (-2 : ℝ) :=
    hΨ.isBigO.congr_left fun z ↦ by simp [meijerRHP]
  have hF2 : (fun z ↦ (meijerP0 r z)⁻¹ * (Ψ z * (meijerRight r z)⁻¹ - 1) * meijerP0 r z) =O[l]
      fun z ↦ ‖z‖ ^ (-((1 : ℝ) / (r + 1))) := by
    have hsum := ((meijerP0_conj_inv_mul_isBigO r (meijerM1 b)).mono inf_le_left).add
      (meijerP0_conj_err_isBigO r inf_le_left hE)
    refine hsum.congr_left fun z ↦ ?_
    rw [← Matrix.add_mul, ← Matrix.mul_add]; congr 2; abel
  have hF1_bdd : (fun z ↦ (meijerP0 r z)⁻¹ * U * meijerP0 r z - 1) =O[l] fun _ ↦ (1 : ℝ) := by
    refine hF1.trans (.of_bound 1 ?_)
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono inf_le_left]
      with z hz1
    have hpos : (0 : ℝ) ≤ 1 / (r + 1) := by positivity
    rw [one_mul, norm_one, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hz1 (by linarith)
  have hprod : (fun z ↦ ((meijerP0 r z)⁻¹ * U * meijerP0 r z - 1) *
      ((meijerP0 r z)⁻¹ * (Ψ z * (meijerRight r z)⁻¹ - 1) * meijerP0 r z)) =O[l]
      fun z ↦ ‖z‖ ^ (-((1 : ℝ) / (r + 1))) := by
    have h1 := hF1_bdd.norm_left.mul hF2.norm_left
    refine (IsBigO.of_bound 1 (.of_forall fun z ↦ ?_)).trans (h1.congr_right fun z ↦ one_mul _)
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact norm_mul_le _ _
  have htot := (hF1.add hF2).add hprod
  refine (isBigO_const_mul_right (L := (meijerL0 r)⁻¹) (R := meijerL0 r) htot).congr' ?_ .rfl
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz0
  have hsc0 := molagScalar_ne_zero r α hz0
  have hdetP0 : IsUnit (meijerP0 r z).det := by rw [det_meijerP0 r hz0]; exact isUnit_one
  have hdetL0 : IsUnit (meijerL0 r).det := by rw [det_meijerL0]; exact isUnit_one
  have hdetD : IsUnit (Matrix.diagonal fun k : Fin (r + 1) ↦ exp (meijerPhase r k z)).det := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 fun k _ ↦ exp_ne_zero _).isUnit
  have hdetQ : IsUnit (if 0 < z.im then molagQPlus r α else molagQMinus r α).det := by
    split_ifs
    · rw [det_molagQPlus]; exact isUnit_one
    · rw [det_molagQMinus]; exact isUnit_one
  have hcomm : molagDiagIInv r * meijerP0 r z = meijerP0 r z * molagDiagIInv r := by
    rw [molagDiagIInv, meijerP0, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext j; exact mul_comm _ _
  have hDI_inv : (molagDiagI r)⁻¹ = molagDiagIInv r := Matrix.inv_eq_right_inv (molagDiagI_mul_inv r)
  have h1 : ((meijerP0 r z)⁻¹ * U * meijerP0 r z - 1) +
      (meijerP0 r z)⁻¹ * (Ψ z * (meijerRight r z)⁻¹ - 1) * meijerP0 r z +
      ((meijerP0 r z)⁻¹ * U * meijerP0 r z - 1) *
        ((meijerP0 r z)⁻¹ * (Ψ z * (meijerRight r z)⁻¹ - 1) * meijerP0 r z) =
      (meijerP0 r z)⁻¹ * (U * (Ψ z * (meijerRight r z)⁻¹)) * meijerP0 r z - 1 := by
    set X := (meijerP0 r z)⁻¹ * U * meijerP0 r z
    set Y := (meijerP0 r z)⁻¹ * (Ψ z * (meijerRight r z)⁻¹) * meijerP0 r z
    have hYsub : (meijerP0 r z)⁻¹ * (Ψ z * (meijerRight r z)⁻¹ - 1) * meijerP0 r z = Y - 1 := by
      simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdetP0]
    have hXY : X * Y = (meijerP0 r z)⁻¹ * (U * (Ψ z * (meijerRight r z)⁻¹)) * meijerP0 r z := by
      simp only [X, Y, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (meijerP0 r z) (meijerP0 r z)⁻¹, Matrix.mul_nonsing_inv _ hdetP0,
        Matrix.one_mul]
    rw [hYsub, ← hXY]
    noncomm_ring
  rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdetL0]
  congr 1
  change (meijerL0 r)⁻¹ * ((meijerP0 r z)⁻¹ * (U * (Ψ z * (meijerRight r z)⁻¹)) * meijerP0 r z) *
      meijerL0 r =
    (molagDiagI r * meijerP0 r z * meijerL0 r)⁻¹ *
      (molagScalar r α z •
        (molagLeft r α * Ψ z * (if 0 < z.im then molagQPlus r α else molagQMinus r α))) *
      (molagExpRight r α z)⁻¹
  rw [molagExpRight, matrix_inv_smul hsc0]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hsc0,
    one_smul, Matrix.mul_inv_rev, hDI_inv, meijerRight, molagLeft, U, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (if 0 < z.im then molagQPlus r α else molagQMinus r α),
    Matrix.mul_nonsing_inv _ hdetQ, Matrix.one_mul,
    ← Matrix.mul_assoc (meijerP0 r z)⁻¹ (meijerP0 r z), Matrix.nonsing_inv_mul _ hdetP0,
    Matrix.one_mul, Matrix.nonsing_inv_mul _ hdetL0, Matrix.mul_one]

/-- Exact `r = 2` identification of `molagQPlus 2 α` and `molagQMinus 2 α` with `kmKInv α`. -/
theorem molagQ_two_eq_kmKInv (α : ℝ) :
    molagQPlus 2 α = kmKInv α 3 ∧ molagQMinus 2 α = kmKInv α 0 := by
  have hgam : meijerShift (muttalibBorodin 2 α) = α / 3 - 1 / 2 := meijerShift_two α
  have h1 : exp (2 * π * I * (((2 : ℝ) - 1) / (2 * (2 : ℝ)) +
      meijerShift (muttalibBorodin 2 α)) * (1 : ℝ)) = -I * exp (2 * π * I * α / 3) := by
    rw [hgam]; push_cast
    rw [show 2 * π * I * ((2 - 1) / (2 * 2) + ((α : ℂ) / 3 - 1 / 2)) * 1 =
        -(π / 2 * I) + 2 * π * I * α / 3 by ring,
      exp_add, exp_neg, exp_pi_div_two_mul_I, inv_I]
  have h2 : exp (2 * π * I * (((2 : ℝ) - 1) / (2 * (2 : ℝ)) +
      meijerShift (muttalibBorodin 2 α)) * (-1 : ℝ)) = I * exp (-(2 * π * I * α / 3)) := by
    rw [hgam]; push_cast
    rw [show 2 * π * I * ((2 - 1) / (2 * 2) + ((α : ℂ) / 3 - 1 / 2)) * (-1) =
        π / 2 * I + -(2 * π * I * α / 3) by ring,
      exp_add, exp_pi_div_two_mul_I]
  have hQp : molagQPlus 2 α = kmKInv α 3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [molagQPlus, molagRow, molagQEntry, molagK, kmKInv]
    · convert h2 using 1; congr 1; push_cast; ring
    · rw [← neg_mul]; convert h1 using 1; congr 1; push_cast; ring
  refine ⟨hQp, ?_⟩
  rw [molagQMinus, hQp]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kmKInv, molagBlock, Matrix.mul_apply, Fin.sum_univ_three]

/-- **Exact `r = 2` identification (`[KuijlaarsMolag2019, Def. 2.7]` = `[Molag2021]` at `r = 2`):**
for every `ζ` with `ζ.im ≠ 0`, `kmPhi α ζ = molagPsi 2 α (meijerPsi (π / 2) (muttalibBorodin 2 α)) ζ`. -/
theorem kmPhi_eq_molagPsi (α : ℝ) {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    kmPhi α ζ = molagPsi 2 α (meijerPsi (π / 2) (muttalibBorodin 2 α)) ζ := by
  have hπ := Real.pi_pos
  have hT : kmUInv α = molagT 2 α := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kmUInv, molagT]
  have hDI : kmDiagInv * mgSign = molagDiagI 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kmDiagInv, mgSign, molagDiagI]
  have hsc : (2 * π : ℂ) * ζ ^ (-(1 / 6 + 2 * (α : ℂ) / 3)) = molagScalar 2 α ζ := by
    rw [molagScalar, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, cpow_one]
    congr 2; push_cast; ring
  obtain ⟨hQp, hQm⟩ := molagQ_two_eq_kmKInv α
  have hC0L : kmUInv α * kmDiagInv * mgC0 α * mgSign = molagLeft 2 α := by
    rw [molagLeft, hT, mgC0_eq, ← hDI]
    simp only [Matrix.mul_assoc]
    rw [mgSign_mul_self, Matrix.mul_one]
  have hC0_cancel : meijerC (muttalibBorodin 2 α) 0 *
      (meijerC (muttalibBorodin 2 α) 0)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det_meijerC_zero _)
  have hL_W : ∀ s : Fin 3,
      kmUInv α * kmDiagInv * mgC0 α * (mgSign * ((meijerC (muttalibBorodin 2 α) 0)⁻¹ *
        meijerW (muttalibBorodin 2 α) s (log ζ))) =
      molagLeft 2 α * ((meijerC (muttalibBorodin 2 α) 0)⁻¹ *
        meijerW (muttalibBorodin 2 α) s (log ζ)) := fun s ↦ by
    rw [← Matrix.mul_assoc _ mgSign, hC0L]
  have hJ3 : meijerJ3 (muttalibBorodin 2 α) = mgJ3 α := congrFun (meijerJump_two α) 0
  have hJ1 : meijerJ1 (muttalibBorodin 2 α) = mgJ1 α := congrFun (meijerJump_two α) 1
  obtain ⟨hj0, _, _, _, hj4, _⟩ := km_jump_matrices α
  have hK1 : mgJ3 α * kmKInv α 1 = molagQMinus 2 α := by
    rw [hQm]
    calc mgJ3 α * kmKInv α 1 = kmKInv α 0 * (kmK α 0 * mgJ3 α * kmKInv α 1) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (kmKInv α 0), kmKInv_mul,
            Matrix.one_mul]
      _ = kmKInv α 0 := by rw [hj0, Matrix.mul_one]
  have hK4 : kmKInv α 4 = mgJ1 α * molagQPlus 2 α := by
    have hK53 : kmKInv α 5 = kmKInv α 3 := rfl
    rw [hQp, ← hK53]
    calc kmKInv α 4 = kmKInv α 4 * (kmK α 4 * mgJ1 α * kmKInv α 5) := by rw [hj4, Matrix.mul_one]
      _ = mgJ1 α * kmKInv α 5 := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (kmKInv α 4), kmKInv_mul, Matrix.one_mul]
  change ((2 * π : ℂ) * ζ ^ (-(1 / 6 + 2 * (α : ℂ) / 3))) • _ =
    molagScalar 2 α ζ • (molagLeft 2 α * meijerPsi (π / 2) (muttalibBorodin 2 α) ζ *
      (if 0 < ζ.im then molagQPlus 2 α else molagQMinus 2 α))
  rw [hsc, mgPsi_eq]
  congr 1
  rw [meijerPsi, meijerPsi, kmSector]
  rcases hζ.lt_or_gt with him | him
  · have harg_neg : arg ζ < 0 := arg_neg_iff.2 him
    rw [ite_eq_right (not_lt.2 him.le)]
    split_ifs <;> try linarith
    · rw [hL_W, hQm]
    · rw [hL_W]
      simp only [molagLeft, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (meijerC _ 0) (meijerC _ 0)⁻¹, hC0_cancel, Matrix.one_mul,
        ← Matrix.mul_assoc (meijerC _ 0) (meijerC _ 0)⁻¹, hC0_cancel, Matrix.one_mul,
        meijerW_J3, Matrix.mul_assoc, hJ3, hK1]
    · rw [hL_W, hQm]; rfl
  · have harg_pos : 0 < arg ζ :=
      lt_of_le_of_ne (arg_nonneg_iff.2 him.le) (fun e ↦ him.ne' (arg_eq_zero_iff.1 e.symm).2)
    rw [ite_eq_left him]
    split_ifs <;> try linarith
    · rw [hL_W, hQp]
    · rw [hL_W]
      simp only [molagLeft, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (meijerC _ 0) (meijerC _ 0)⁻¹, hC0_cancel, Matrix.one_mul,
        ← Matrix.mul_assoc (meijerC _ 0) (meijerC _ 0)⁻¹, hC0_cancel, Matrix.one_mul,
        meijerW_J1, hJ1, hK4, Matrix.mul_assoc]
    · rw [hL_W, hQp]; rfl

private theorem km_contour_compl_props {α : ℝ} {ζ : ℂ} (hζ : ζ ∈ (kmJumpData α).contourᶜ) :
    ζ.im ≠ 0 ∧ ζ ∈ (meijerRHP (π / 2) (muttalibBorodin 2 α) (meijerMult (muttalibBorodin 2 α))).contourᶜ := by
  have hpi : 0 < π / 2 := Real.pi_div_two_pos
  have hpi' : π / 2 < π := half_lt_self Real.pi_pos
  have hA4 : IsSectorAngles ![-(π / 2), 0, π / 2, π] := by
    refine ⟨Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_, by simp; linarith, rfl⟩
    fin_cases j <;> simp <;> linarith
  obtain ⟨h0, hang⟩ := (hA4.mem_contour_compl (D := kmJumpData α) (fun _ ↦ rfl)).1 hζ
  refine ⟨fun him ↦ ?_, ?_⟩
  · rcases lt_trichotomy ζ.re 0 with hlt | heq | hgt
    · exact hang 3 (by rw [arg_eq_pi_iff.2 ⟨hlt, him⟩]; rfl)
    · exact h0 (Complex.ext heq him)
    · exact hang 1 (by rw [arg_eq_zero_iff.2 ⟨hgt.le, him⟩]; rfl)
  · refine (meijerAngle_isSectorAngles hpi hpi').mem_contour_compl
      (D := (meijerRHP (π / 2) (muttalibBorodin 2 α) _).toJumpData) (fun _ ↦ rfl) |>.2
      ⟨h0, fun j ↦ ?_⟩
    fin_cases j
    · exact hang 0
    · exact hang 2
    · exact hang 3

/-- **Chapter 6 (`[KuijlaarsMolag2019, Def. 2.7]`):** Exact determinant
`det Φ_α(ζ) = (2π)³ i ζ^{-(1/2 + 2α)}` on `ℂ \ (ℝ ∪ iℝ)` for all `α > -1`. -/
theorem kmPhi_det {α : ℝ} (hα : -1 < α) {ζ : ℂ} (hζ : ζ ∈ (kmJumpData α).contourᶜ) :
    (kmPhi α ζ).det = (2 * π : ℂ) ^ 3 * I * ζ ^ (-(1 / 2 + 2 * (α : ℂ))) := by
  obtain ⟨him, hmem⟩ := km_contour_compl_props hζ
  have hsol := meijerPsi_isSolution Real.pi_div_two_pos (half_lt_self Real.pi_pos) two_pos
    (isMeijerParam_muttalibBorodin (r := 2) hα) (fun _ ↦ le_rfl)
  rw [kmPhi_eq_molagPsi α him, molagPsi_det two_pos hα hsol hmem]
  have h1 : (-(2 * π * I)) ^ (2 * (2 + 1) / 2) = (2 * π : ℂ) ^ 3 * I := by
    norm_num; linear_combination -8 * (π : ℂ) ^ 3 * I * I_sq
  rw [h1]
  congr 2; push_cast; ring

/-- **Chapter 6 (`[KuijlaarsMolag2019, Def. 2.7]`):** Sharp left-normalized `O(ζ⁻²)` large-`ζ`
asymptotics of `kmPhi α` on `ℂ \ (ℝ ∪ iℝ)` for all `α > -1`. -/
theorem kmPhi_asymptotics {α : ℝ} (hα : -1 < α) :
    (fun ζ ↦ (molagLeft 2 α)⁻¹ * kmPhi α ζ * (molagRight 2 α ζ)⁻¹ -
      (1 + ζ⁻¹ • meijerM1 (muttalibBorodin 2 α)))
      =O[cobounded ℂ ⊓ 𝓟 (kmJumpData α).contourᶜ] fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
  have hsol := meijerPsi_isSolution Real.pi_div_two_pos (half_lt_self Real.pi_pos) two_pos
    (isMeijerParam_muttalibBorodin (r := 2) hα) (fun _ ↦ le_rfl)
  have hle : cobounded ℂ ⊓ 𝓟 (kmJumpData α).contourᶜ ≤
      (meijerRHP (π / 2) (muttalibBorodin 2 α) (meijerMult (muttalibBorodin 2 α))).atInfinity :=
    inf_le_inf_left _ (principal_mono.2 fun ζ hζ ↦ (km_contour_compl_props hζ).2)
  refine ((molagPsi_asymptotics hsol).mono hle).congr' ?_ .rfl
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
  rw [kmPhi_eq_molagPsi α (km_contour_compl_props hζ).1]

/-- **Chapter 6 (`[KuijlaarsMolag2019, Def. 2.7]`):** Verbatim right-normalized `O(ζ^{-1/3})`
large-`ζ` asymptotics `Φ_α(ζ) = 2π ζ^{-(1/6 + 2α/3)} diag(1, -i, -1) P₀(ζ) L₀ (I + O(ζ^{-1/3}))
D(ζ) Q_±` on `ℂ \ (ℝ ∪ iℝ)` for all `α > -1`. -/
theorem kmPhi_asymptotics_right {α : ℝ} (hα : -1 < α) :
    (fun ζ ↦ (molagDiagI 2 * meijerP0 2 ζ * meijerL0 2)⁻¹ * kmPhi α ζ *
      (molagExpRight 2 α ζ)⁻¹ - 1)
      =O[cobounded ℂ ⊓ 𝓟 (kmJumpData α).contourᶜ] fun ζ ↦ ‖ζ‖ ^ (-(1 / 3) : ℝ) := by
  have hsol := meijerPsi_isSolution Real.pi_div_two_pos (half_lt_self Real.pi_pos) two_pos
    (isMeijerParam_muttalibBorodin (r := 2) hα) (fun _ ↦ le_rfl)
  have hle : cobounded ℂ ⊓ 𝓟 (kmJumpData α).contourᶜ ≤
      (meijerRHP (π / 2) (muttalibBorodin 2 α) (meijerMult (muttalibBorodin 2 α))).atInfinity :=
    inf_le_inf_left _ (principal_mono.2 fun ζ hζ ↦ (km_contour_compl_props hζ).2)
  have h := (molagPsi_asymptotics_right hsol).mono hle
  have hexp : (-((1 : ℝ) / ((2 : ℕ) + 1))) = -(1 / 3 : ℝ) := by norm_num
  rw [hexp] at h
  refine h.congr' ?_ .rfl
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
  rw [kmPhi_eq_molagPsi α (km_contour_compl_props hζ).1]

end MeijerGMolagKM

end RiemannHilbert
