module

public import LocalParametrices.RiemannHilbert.Gauge
public import LocalParametrices.Model.HardEdgeMeijerTheorem
public import LocalParametrices.Model.PainleveILax
public import LocalParametrices.Model.PainleveIV
public import LocalParametrices.Model.PainleveV
public import LocalParametrices.Model.PainleveIVThreeLax

/-!
# Primary-paper change-of-variables equivalences (Part B: Chapters 12, 13, 15, 16, 21)

Exact matrix gauge, coordinate-change, and boundary-value equivalences matching the primary
literature normalizations recorded in the chapter remarks:

1. **Chapter 12 (Meijer-G, `θ = 1/2`)** — `[KuijlaarsMolag2019, Definition 2.7]`:
   exact 4-ray jump & asymptotic relation between `mgPsi α` and `Φ_α` on `ℝ ∪ iℝ` via `K(ζ)`
   (cancelling the jumps on `±2π/3` and producing the exact 4 outward jumps on `ℝ ∪ iℝ`).
2. **Chapter 13 (Painlevé I)** — `[Kapaev2004, (2.10)-(2.12)]`,
   `[DuitsKuijlaars2006, (4.25)]`, `[BertolaTovbis2013, Problem 4.1]`:
   exact constant-matrix conjugations relating `piG C s * Ψ(ζ; s)` jumps, Stokes data,
   asymptotics, and the Painlevé I ODE (`y_BT'' = 6 y_BT² - v`).
3. **Chapter 15 (Painlevé IV)** — `[DaiKuijlaars2009, Section 1.2]`:
   exact `π/4`-rotation + branch-cut shift transformation of `pivRHP` jumps to `ℝ ∪ iℝ` with
   rescaled Stokes parameters `s₁^{DK} = s₁`, `s₂^{DK} = s₂`, `s₃^{DK} = e^{-4πiκ} s₄`,
   `s₄^{DK} = e^{4πiκ} s₅`, plus phase and asymptotic transformation.
4. **Chapter 16 (Painlevé V)** — `[ClaeysKrasovsky2015, Section 3.1]`:
   exact `(-i)`-rotation + sectoral diagonal conjugation transforming `pvRHP` jumps to
   Claeys–Krasovsky's RHP on `[-i, i]` with parameters `(α₁, α₂, -β₁, -β₂)`.
5. **Chapter 21 (3×3 Painlevé IV)** — `[WangZhu2025, Remark 21.5]`:
   - exact scaling `ζ = -(2√t / (3√3)) k`, `y = -(√3 x / (2√t))` mapping the good Boussinesq
     phase to `p43Phase`,
   - exact Painlevé IV parameter conversion `(a, b) = (-1/6, -2/3) ↦ (α_IV, β_IV) = (0, -2/9)`
     via `α_IV = 2a - b/2`, `β_IV = -b²/2`,
   - exact `π`-rotation symmetry of `p43RHP` sending `(ζ, y, s₁, s₂, s₃, s₄) ↦ (-ζ, -y, s₄, s₃,
     s₂, s₁)` explaining the Stokes-data relation `(r₂(0), -conj r₂(0), -r₁(0), conj r₁(0))` vs.
     `(conj r₁(0), -r₁(0), -conj r₂(0), r₂(0))`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate Matrix

namespace RiemannHilbert

/-! ### Shared helpers -/

private theorem log_neg_im_pos {w : ℂ} (hw : 0 < w.im) : log (-w) = log w - π * I := by
  rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hw]; push_cast; ring

private theorem log_neg_im_neg {w : ℂ} (hw : w.im < 0) : log (-w) = log w + π * I := by
  rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hw]; push_cast; ring

private theorem sector_ev_right {n : ℕ} {θ : Fin (n + 1) → ℝ} (h : IsSectorAngles θ)
    (k : Fin (n + 1)) {z : ℂ} (hz : z ∈ (Ray.ofAngle (θ k)).carrier) :
    ∀ᶠ w in 𝓝[(Ray.ofAngle (θ k)).right] z,
      w ≠ 0 ∧ arg w ∈ Ioo (sectorLo θ k) (θ k) := by
  induction k using Fin.lastCases with
  | last =>
    rw [h.last] at hz ⊢
    have h1 := h.sectorLo_lt (Fin.last n)
    rw [h.last] at h1
    filter_upwards [Ray.eventually_right_pi (sub_pos.2 h1) hz] with w hw
    exact ⟨hw.1, by simpa using hw.2⟩
  | cast j =>
    have hθ : θ j.castSucc ∈ Ioo (-π) π := ⟨(h.mem _).1, h.lt_pi j⟩
    filter_upwards [Ray.eventually_right_ofAngle hθ (sub_pos.2 (h.sectorLo_lt j.castSucc)) hz]
      with w hw
    exact ⟨hw.1, by simpa using hw.2⟩

private theorem sector_ev_left {n : ℕ} {θ : Fin (n + 1) → ℝ} (h : IsSectorAngles θ)
    (k : Fin (n + 1)) {z : ℂ} (hz : z ∈ (Ray.ofAngle (θ k)).carrier) :
    ∀ᶠ w in 𝓝[(Ray.ofAngle (θ k)).left] z,
      w ≠ 0 ∧ arg w ∈ Ioo (sectorLo θ (k + 1)) (θ (k + 1)) := by
  induction k using Fin.lastCases with
  | last =>
    have hlast : Fin.last n + 1 = 0 := by ext; simp
    rw [h.last] at hz ⊢
    rw [hlast, sectorLo_zero]
    filter_upwards [Ray.eventually_left_pi (sub_pos.2 h.neg_pi_lt) hz] with w hw
    exact ⟨hw.1, by simpa using hw.2⟩
  | cast j =>
    have hsucc : j.castSucc + 1 = j.succ := by ext; simp
    have hθ : θ j.castSucc ∈ Ioo (-π) π := ⟨(h.mem _).1, h.lt_pi j⟩
    rw [hsucc, sectorLo_succ]
    filter_upwards [Ray.eventually_left_ofAngle hθ
      (sub_pos.2 (h.strictMono j.castSucc_lt_succ)) hz] with w hw
    exact ⟨hw.1, by simpa using hw.2⟩

/-! ### 1. Chapter 12 (Meijer-G, `θ = 1/2`): `[KuijlaarsMolag2019, Definition 2.7]` -/

section KuijlaarsMolag2019

/-- The 6-ray refinement angles separating the sectors of `K(ζ)`:
`-2π/3, -π/2, 0, π/2, 2π/3, π`. -/
noncomputable def kmAngle : Fin 6 → ℝ :=
  ![-(2 * π / 3), -(π / 2), 0, π / 2, 2 * π / 3, π]

theorem kmAngle_isSectorAngles : IsSectorAngles kmAngle where
  strictMono := by
    have := Real.pi_pos
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> simp [kmAngle] <;> linarith
  neg_pi_lt := by simp [kmAngle]; linarith [Real.pi_pos]
  last := rfl

/-- Sector index for `kmAngle`. -/
noncomputable def kmSector (ζ : ℂ) : Fin 6 :=
  if arg ζ < -(2 * π / 3) then 0 else if arg ζ < -(π / 2) then 1
  else if arg ζ < 0 then 2 else if arg ζ < π / 2 then 3
  else if arg ζ < 2 * π / 3 then 4 else 5

theorem kmSector_eq (k : Fin 6) {ζ : ℂ} (h : arg ζ ∈ Ioo (sectorLo kmAngle k) (kmAngle k)) :
    kmSector ζ = k := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := h
  match k with
  | 0 => change arg ζ < -(2 * π / 3) at h2; rw [kmSector, ite_eq_left h2]
  | 1 =>
    change -(2 * π / 3) < arg ζ at h1; change arg ζ < -(π / 2) at h2
    rw [kmSector, ite_eq_right (by linarith), ite_eq_left h2]
  | 2 =>
    change -(π / 2) < arg ζ at h1; change arg ζ < 0 at h2
    rw [kmSector, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]
  | 3 =>
    change 0 < arg ζ at h1; change arg ζ < π / 2 at h2
    rw [kmSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left h2]
  | 4 =>
    change π / 2 < arg ζ at h1; change arg ζ < 2 * π / 3 at h2
    rw [kmSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]
  | 5 =>
    change 2 * π / 3 < arg ζ at h1
    rw [kmSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]

/-- The sectorwise right factor `K(ζ)` of Remark `rem:mg-phi-alpha` (`q_± = e^{±2πiα/3}`). -/
noncomputable def kmK (α : ℝ) : Fin 6 → Matrix (Fin 3) (Fin 3) ℂ :=
  let qp := exp (2 * π * I * α / 3)
  let qm := exp (-(2 * π * I * α / 3))
  ![!![-I * qp, 0, 0; 0, 0, -I * qm; 0, 1, 0],
    !![-I * qp, 0, 0; -I * qp, 0, -I * qm; 0, 1, 0],
    !![-I * qp, 0, 0; 0, 0, -I * qm; 0, 1, 0],
    !![0, 0, I * qm; -I * qp, 0, 0; 0, 1, 0],
    !![0, 0, I * qm; -I * qp, 0, -I * qm; 0, 1, 0],
    !![0, 0, I * qm; -I * qp, 0, 0; 0, 1, 0]]

/-- The explicit inverse `K(ζ)⁻¹` on each of the 6 sectors. -/
noncomputable def kmKInv (α : ℝ) : Fin 6 → Matrix (Fin 3) (Fin 3) ℂ :=
  let qp := exp (2 * π * I * α / 3)
  let qm := exp (-(2 * π * I * α / 3))
  ![!![I * qm, 0, 0; 0, 0, 1; 0, I * qp, 0],
    !![I * qm, 0, 0; 0, 0, 1; -I * qp, I * qp, 0],
    !![I * qm, 0, 0; 0, 0, 1; 0, I * qp, 0],
    !![0, I * qm, 0; 0, 0, 1; -I * qp, 0, 0],
    !![I * qm, I * qm, 0; 0, 0, 1; -I * qp, 0, 0],
    !![0, I * qm, 0; 0, 0, 1; -I * qp, 0, 0]]

theorem kmK_mul_inv (α : ℝ) (k : Fin 6) : kmK α k * kmKInv α k = 1 := by
  have hq : exp (2 * π * I * α / 3) * exp (-(2 * π * I * α / 3)) = 1 := by rw [← exp_add]; simp
  have hq' : exp (-(2 * π * I * α / 3)) * exp (2 * π * I * α / 3) = 1 := by rw [← exp_add]; simp
  have h1 : (-I * exp (2 * π * I * α / 3)) * (I * exp (-(2 * π * I * α / 3))) = 1 := by
    linear_combination hq - exp (2 * π * I * α / 3) * exp (-(2 * π * I * α / 3)) * I_sq
  have h2 : (-I * exp (-(2 * π * I * α / 3))) * (I * exp (2 * π * I * α / 3)) = 1 := by
    linear_combination hq' - exp (-(2 * π * I * α / 3)) * exp (2 * π * I * α / 3) * I_sq
  have h3 : (I * exp (-(2 * π * I * α / 3))) * (-I * exp (2 * π * I * α / 3)) = 1 := by
    linear_combination h2
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [kmK, kmKInv, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals first
    | linear_combination h1 | linear_combination h2 | linear_combination h3 | linear_combination

theorem kmKInv_mul (α : ℝ) (k : Fin 6) : kmKInv α k * kmK α k = 1 := by
  have hq' : exp (-(2 * π * I * α / 3)) * exp (2 * π * I * α / 3) = 1 := by rw [← exp_add]; simp
  have h1 : (I * exp (-(2 * π * I * α / 3))) * (-I * exp (2 * π * I * α / 3)) = 1 := by
    linear_combination hq' - exp (-(2 * π * I * α / 3)) * exp (2 * π * I * α / 3) * I_sq
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [kmK, kmKInv, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals linear_combination h1

/-- The lower-triangular matrix `U_α = [[1, 0, 0], [α, 1, 0], [α², 2α, 1]]` of Remark
`rem:mg-phi-alpha`, and its inverse `U_α⁻¹ = [[1, 0, 0], [-α, 1, 0], [α², -2α, 1]]`. -/
def kmU (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; (α : ℂ), 1, 0; (α : ℂ) ^ 2, 2 * (α : ℂ), 1]

def kmUInv (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; -(α : ℂ), 1, 0; (α : ℂ) ^ 2, -(2 * (α : ℂ)), 1]

theorem kmU_mul_inv (α : ℝ) : kmU α * kmUInv α = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kmU, kmUInv, Matrix.mul_apply, Fin.sum_univ_three]
  ring

theorem kmUInv_mul (α : ℝ) : kmUInv α * kmU α = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kmU, kmUInv, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- The diagonal matrix `diag(1, -i, 1)` and its inverse `diag(1, i, 1)`. -/
def kmDiag : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, -I, 1]
def kmDiagInv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, I, 1]

theorem kmDiag_mul_inv : kmDiag * kmDiagInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kmDiag, kmDiagInv]

theorem kmDiagInv_mul : kmDiagInv * kmDiag = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kmDiag, kmDiagInv]

/-- The 4-ray model matrix `Φ_α(ζ)` of `[KuijlaarsMolag2019, Definition 2.7]`, obtained by
inverting Remark `rem:mg-phi-alpha`. -/
noncomputable def kmPhi (α : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((2 * π : ℂ) * ζ ^ (-(1 / 6 + 2 * (α : ℂ) / 3))) •
    (kmUInv α * kmDiagInv * mgC0 α * mgPsi α ζ * kmKInv α (kmSector ζ))

/-- **Chapter 12 (`[KuijlaarsMolag2019, Definition 2.7]`):** Exact inversion identity recovering
`mgPsi α` from `kmPhi α` as stated in Remark `rem:mg-phi-alpha`. -/
theorem mgPsi_eq_kmPhi {α : ℝ} {ζ : ℂ} (hζ : ζ ≠ 0) :
    mgPsi α ζ = (ζ ^ (1 / 6 + 2 * (α : ℂ) / 3) / (2 * π : ℂ)) •
      ((mgC0 α)⁻¹ * kmDiag * kmU α * kmPhi α ζ * kmK α (kmSector ζ)) := by
  have h2pi : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  have hpow : ζ ^ (1 / 6 + 2 * (α : ℂ) / 3) * ζ ^ (-(1 / 6 + 2 * (α : ℂ) / 3)) = 1 := by
    rw [← cpow_add _ _ hζ, add_neg_cancel, cpow_zero]
  have hC0 : (mgC0 α)⁻¹ * mgC0 α = 1 := by
    have hdet : (mgC0 α).det = 1 := by
      rw [mgC0_eq, Matrix.det_mul, Matrix.det_mul, det_meijerC_zero]
      have hs : mgSign.det = 1 := by simp [mgSign, Fin.prod_univ_three]
      rw [hs]; ring
    exact Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one)
  rw [kmPhi, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hsc : ζ ^ (1 / 6 + 2 * (α : ℂ) / 3) / (2 * π : ℂ) *
      ((2 * π : ℂ) * ζ ^ (-(1 / 6 + 2 * (α : ℂ) / 3))) = 1 := by
    rw [div_mul_eq_mul_div, mul_comm (ζ ^ _), mul_assoc,
      mul_comm (ζ ^ (-(1 / 6 + 2 * (α : ℂ) / 3))), hpow, mul_one, div_self h2pi]
  rw [hsc, one_smul]
  calc mgPsi α ζ = 1 * mgPsi α ζ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = ((mgC0 α)⁻¹ * (kmDiag * (kmU α * kmUInv α) * kmDiagInv) * mgC0 α) * mgPsi α ζ *
          (kmKInv α (kmSector ζ) * kmK α (kmSector ζ)) := by
        rw [kmU_mul_inv, Matrix.mul_one kmDiag, kmDiag_mul_inv, Matrix.mul_one (mgC0 α)⁻¹, hC0,
          kmKInv_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The 4 outward jump matrices of `[KuijlaarsMolag2019, Definition 2.7]` on `ℝ ∪ iℝ`
(order `-π/2, 0, π/2, π`). -/
noncomputable def kmJump (α : ℝ) : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![1, 0, 0; 1, 1, 0; 0, 0, 1],
    !![0, 1, 0; -1, 0, 0; 0, 0, 1],
    !![1, 0, 0; 1, 1, 0; 0, 0, 1],
    !![1, 0, 0; 0, 0, I * exp (2 * π * I * α); 0, -(I * exp (2 * π * I * α)), 0]]

/-- Exact algebraic jump cancellation on `±2π/3` and 4-ray jump identities on `ℝ ∪ iℝ`. -/
theorem km_jump_matrices (α : ℝ) :
    kmK α 0 * mgJ3 α * kmKInv α 1 = 1 ∧
    kmK α 1 * kmKInv α 2 = kmJump α 0 ∧
    kmK α 2 * kmKInv α 3 = kmJump α 1 ∧
    kmK α 3 * kmKInv α 4 = kmJump α 2 ∧
    kmK α 4 * mgJ1 α * kmKInv α 5 = 1 ∧
    exp (2 * π * I * (1 / 6 + 2 * (α : ℂ) / 3)) • (kmK α 5 * mgJ2 * kmKInv α 0) = kmJump α 3 := by
  have hq : exp (2 * π * I * α / 3) * exp (-(2 * π * I * α / 3)) = 1 := by rw [← exp_add]; simp
  have hq' : exp (-(2 * π * I * α / 3)) * exp (2 * π * I * α / 3) = 1 := by rw [← exp_add]; simp
  have hq2p : exp (4 * π * I * α / 3) * exp (-(2 * π * I * α / 3)) *
      exp (-(2 * π * I * α / 3)) = 1 := by
    rw [← exp_add, ← exp_add, show 4 * π * I * α / 3 + -(2 * π * I * α / 3) +
      -(2 * π * I * α / 3) = 0 by ring, exp_zero]
  have hq2m' : exp (-(4 * π * I * α / 3)) * exp (2 * π * I * α / 3) =
      exp (-(2 * π * I * α / 3)) := by
    rw [← exp_add]; congr 1; ring
  have hpi1 : exp (2 * π * I * ((6 : ℂ)⁻¹ + 2 * (α : ℂ) / 3)) * mgOmega *
      exp (-(2 * π * I * α / 3)) * exp (-(2 * π * I * α / 3)) = -1 := by
    rw [mgOmega, ← exp_add, ← exp_add, ← exp_add]
    have : 2 * π * I * ((6 : ℂ)⁻¹ + 2 * (α : ℂ) / 3) + 2 * π * I / 3 +
        -(2 * π * I * α / 3) + -(2 * π * I * α / 3) = π * I := by ring
    rw [this, exp_pi_mul_I]
  have hpi2 : exp (2 * π * I * ((6 : ℂ)⁻¹ + 2 * (α : ℂ) / 3)) * mgOmega *
      exp (2 * π * I * α / 3) = -exp (2 * π * I * α) := by
    rw [mgOmega, ← exp_add, ← exp_add, ← exp_add_pi_mul_I]
    congr 1; ring
  have hqI : (-I * exp (2 * π * I * α / 3)) * (I * exp (-(2 * π * I * α / 3))) = 1 := by
    linear_combination hq - exp (2 * π * I * α / 3) * exp (-(2 * π * I * α / 3)) * I_sq
  have hqI' : (-I * exp (-(2 * π * I * α / 3))) * (I * exp (2 * π * I * α / 3)) = 1 := by
    linear_combination hq' - exp (-(2 * π * I * α / 3)) * exp (2 * π * I * α / 3) * I_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmK, kmKInv, mgJ3, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination hqI
    · linear_combination hq2p - hq + (exp (-(2 * π * I * α / 3)) *
        exp (2 * π * I * α / 3) - exp (4 * π * I * α / 3) *
        exp (-(2 * π * I * α / 3)) ^ 2) * I_sq
    · linear_combination hqI'
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmK, kmKInv, kmJump, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination hqI
    · linear_combination hqI
    · linear_combination hqI'
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmK, kmKInv, kmJump, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination hqI
    · linear_combination -hqI'
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmK, kmKInv, kmJump, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination hqI
    · linear_combination hqI'
    · linear_combination hqI'
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmK, kmKInv, mgJ1, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination hqI'
    · linear_combination I * hq2m'
    · linear_combination hqI
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmK, kmKInv, mgJ2, kmJump]
    · linear_combination -hpi1 + exp (2 * π * I * ((6 : ℂ)⁻¹ + 2 * (α : ℂ) / 3)) * mgOmega *
        exp (-(2 * π * I * α / 3)) * exp (-(2 * π * I * α / 3)) * I_sq
    · linear_combination -I * hpi2
    · linear_combination I * hpi2

/-- The 4-ray jump data of `[KuijlaarsMolag2019, Definition 2.7]` on `ℝ ∪ iℝ` (outward). -/
noncomputable def kmJumpData (α : ℝ) : JumpData (Fin 3) (Fin 4) where
  ray k := Ray.ofAngle (![-(π / 2), 0, π / 2, π] k)
  jump k _ := kmJump α k

/-- **Chapter 12 (`[KuijlaarsMolag2019, Definition 2.7]`):** `kmPhi α` satisfies all four outward
jumps `kmJump α` on `ℝ ∪ iℝ` (for `α > -1`). -/
theorem kmPhi_hasJump {α : ℝ} (hα : -1 < α) :
    (kmJumpData α).HasJump (kmPhi α) := by
  have hsol := mgPsi_isSolution hα
  have hA6 := kmAngle_isSectorAngles
  have hA3 := meijerAngle_isSectorAngles mg_angle_pos mg_angle_lt
  obtain ⟨_, hjm1, hjm2, hjm3, _, hjm5⟩ := km_jump_matrices α
  set L : Matrix (Fin 3) (Fin 3) ℂ :=
    (2 * π : ℂ) • (kmUInv α * kmDiagInv * mgC0 α)
  have hPhiEq : ∀ z : ℂ, kmPhi α z =
      z ^ (-(1 / 6 + 2 * (α : ℂ) / 3)) • (L * mgPsi α z * kmKInv α (kmSector z)) := fun z ↦ by
    simp only [kmPhi, L, Matrix.smul_mul, smul_smul, mul_comm]
  have hopen3 : IsOpen (mgJumpData α).contourᶜ :=
    ((mgJumpData α).isPiecewiseLinear hA3.disjoint).isClosed.isOpen_compl
  have hPsiCont : ∀ {z}, z ∈ (mgJumpData α).contourᶜ → ContinuousAt (mgPsi α) z := fun hm ↦
    (hsol.differentiableOn.differentiableAt (hopen3.mem_nhds hm)).continuousAt
  have hcpowCont : ∀ {z}, z ∈ slitPlane →
      ContinuousAt (fun w : ℂ ↦ w ^ (-(1 / 6 + 2 * (α : ℂ) / 3))) z := fun hs ↦
    (differentiableAt_id.cpow_const hs).continuousAt
  intro k z hz hzb
  have hz0 : z ≠ 0 := fun h0 ↦ hzb ⟨0, h0.symm⟩
  have hzb3 : z ∉ (mgJumpData α).basePoints := by rintro ⟨j, hj⟩; exact hz0 hj.symm
  -- Helper for non-cut rays `m ∈ {1, 2, 3}` of `kmAngle`:
  have hTR : ∀ m : Fin 6, z ∈ (Ray.ofAngle (kmAngle m)).carrier →
      HasBoundaryValue (fun w ↦ kmKInv α (kmSector w)) (Ray.ofAngle (kmAngle m)).right z
        (kmKInv α m) := fun m hzm ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [sector_ev_right hA6 m hzm] with w hw
    rw [kmSector_eq m hw.2]
  have hTL : ∀ m : Fin 6, z ∈ (Ray.ofAngle (kmAngle m)).carrier →
      HasBoundaryValue (fun w ↦ kmKInv α (kmSector w)) (Ray.ofAngle (kmAngle m)).left z
        (kmKInv α (m + 1)) := fun m hzm ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [sector_ev_left hA6 m hzm] with w hw
    rw [kmSector_eq (m + 1) hw.2]
  fin_cases k
  · -- k = 0: ray `-π/2` (`kmAngle 1`), no jump in `mgPsi`
    change z ∈ (Ray.ofAngle (kmAngle 1)).carrier at hz
    have harg := ((Ray.mem_carrier_ofAngle (hA6.mem 1)).1 hz).2
    have hsl : z ∈ slitPlane :=
      mem_slitPlane_iff_arg.2 ⟨by rw [harg]; simp [kmAngle]; linarith [Real.pi_pos], hz0⟩
    have hmem : z ∈ (mgJumpData α).contourᶜ :=
      (hA3.mem_contour_compl (fun _ ↦ rfl)).2 ⟨hz0, fun j ↦ by
        rw [harg]; fin_cases j <;> simp [kmAngle, meijerAngle] <;> linarith [Real.pi_pos]⟩
    set sc := z ^ (-(1 / 6 + 2 * (α : ℂ) / 3))
    refine ⟨sc • (L * mgPsi α z * kmKInv α 1), ?_, ?_⟩
    · refine (((hcpowCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hPsiCont hmem).tendsto.mono_left nhdsWithin_le_nhds).const_mul L).mul
          (hTR 1 hz))).congr' (.of_forall fun w ↦ (hPhiEq w).symm)
    · change HasBoundaryValue (kmPhi α) (Ray.ofAngle (kmAngle 1)).left z
        (sc • (L * mgPsi α z * kmKInv α 1) * kmJump α 0)
      have hmul : kmKInv α 1 * kmJump α 0 = kmKInv α 2 := by
        rw [← hjm1, ← Matrix.mul_assoc, kmKInv_mul, Matrix.one_mul]
      rw [Matrix.smul_mul, Matrix.mul_assoc, hmul]
      refine (((hcpowCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hPsiCont hmem).tendsto.mono_left nhdsWithin_le_nhds).const_mul L).mul
          (hTL 1 hz))).congr' (.of_forall fun w ↦ (hPhiEq w).symm)
  · -- k = 1: ray `0` (`kmAngle 2`), no jump in `mgPsi`
    change z ∈ (Ray.ofAngle (kmAngle 2)).carrier at hz
    have harg := ((Ray.mem_carrier_ofAngle (hA6.mem 2)).1 hz).2
    have hsl : z ∈ slitPlane :=
      mem_slitPlane_iff_arg.2 ⟨by rw [harg]; simp [kmAngle]; linarith [Real.pi_pos], hz0⟩
    have hmem : z ∈ (mgJumpData α).contourᶜ :=
      (hA3.mem_contour_compl (fun _ ↦ rfl)).2 ⟨hz0, fun j ↦ by
        rw [harg]; fin_cases j <;> simp [kmAngle, meijerAngle] <;> linarith [Real.pi_pos]⟩
    set sc := z ^ (-(1 / 6 + 2 * (α : ℂ) / 3))
    refine ⟨sc • (L * mgPsi α z * kmKInv α 2), ?_, ?_⟩
    · refine (((hcpowCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hPsiCont hmem).tendsto.mono_left nhdsWithin_le_nhds).const_mul L).mul
          (hTR 2 hz))).congr' (.of_forall fun w ↦ (hPhiEq w).symm)
    · change HasBoundaryValue (kmPhi α) (Ray.ofAngle (kmAngle 2)).left z
        (sc • (L * mgPsi α z * kmKInv α 2) * kmJump α 1)
      have hmul : kmKInv α 2 * kmJump α 1 = kmKInv α 3 := by
        rw [← hjm2, ← Matrix.mul_assoc, kmKInv_mul, Matrix.one_mul]
      rw [Matrix.smul_mul, Matrix.mul_assoc, hmul]
      refine (((hcpowCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hPsiCont hmem).tendsto.mono_left nhdsWithin_le_nhds).const_mul L).mul
          (hTL 2 hz))).congr' (.of_forall fun w ↦ (hPhiEq w).symm)
  · -- k = 2: ray `π/2` (`kmAngle 3`), no jump in `mgPsi`
    change z ∈ (Ray.ofAngle (kmAngle 3)).carrier at hz
    have harg := ((Ray.mem_carrier_ofAngle (hA6.mem 3)).1 hz).2
    have hsl : z ∈ slitPlane :=
      mem_slitPlane_iff_arg.2 ⟨by rw [harg]; simp [kmAngle]; linarith [Real.pi_pos], hz0⟩
    have hmem : z ∈ (mgJumpData α).contourᶜ :=
      (hA3.mem_contour_compl (fun _ ↦ rfl)).2 ⟨hz0, fun j ↦ by
        rw [harg]; fin_cases j <;> simp [kmAngle, meijerAngle] <;> linarith [Real.pi_pos]⟩
    set sc := z ^ (-(1 / 6 + 2 * (α : ℂ) / 3))
    refine ⟨sc • (L * mgPsi α z * kmKInv α 3), ?_, ?_⟩
    · refine (((hcpowCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hPsiCont hmem).tendsto.mono_left nhdsWithin_le_nhds).const_mul L).mul
          (hTR 3 hz))).congr' (.of_forall fun w ↦ (hPhiEq w).symm)
    · change HasBoundaryValue (kmPhi α) (Ray.ofAngle (kmAngle 3)).left z
        (sc • (L * mgPsi α z * kmKInv α 3) * kmJump α 2)
      have hmul : kmKInv α 3 * kmJump α 2 = kmKInv α 4 := by
        rw [← hjm3, ← Matrix.mul_assoc, kmKInv_mul, Matrix.one_mul]
      rw [Matrix.smul_mul, Matrix.mul_assoc, hmul]
      refine (((hcpowCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hPsiCont hmem).tendsto.mono_left nhdsWithin_le_nhds).const_mul L).mul
          (hTL 3 hz))).congr' (.of_forall fun w ↦ (hPhiEq w).symm)
  · -- k = 3: ray `π` (`kmAngle 5`), jump `mgJ2` + branch cut of `ζ^{-(1/6 + 2α/3)}`
    change z ∈ (Ray.ofAngle π).carrier at hz
    have hre := Ray.re_neg_of_mem_pi hz
    have hnz : -z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp [hre.1]))
    obtain ⟨A, hR, hL⟩ := hsol.hasJump 2 z hz hzb3
    have hright : (Ray.ofAngle π).right = {w : ℂ | 0 < w.im} := by ext w; exact Ray.mem_right_pi
    have hleft : (Ray.ofAngle π).left = {w : ℂ | w.im < 0} := by ext w; exact Ray.mem_left_pi
    set s : ℂ := -(1 / 6 + 2 * (α : ℂ) / 3)
    have hcont_neg : ContinuousAt (fun w : ℂ ↦ (-w) ^ s) z :=
      ((differentiableAt_id.neg).cpow_const hnz).continuousAt
    have hRpow : Tendsto (fun w : ℂ ↦ w ^ s) (𝓝[(Ray.ofAngle π).right] z)
        (𝓝 (exp (π * I * s) * (-z) ^ s)) := by
      refine ((hcont_neg.tendsto.mono_left nhdsWithin_le_nhds).const_mul _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwp : 0 < w.im := by simpa [hright] using hw
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hwp
      have hlog : log w = log (-w) + π * I := by rw [log_neg_im_pos hwp]; ring
      rw [cpow_def_of_ne_zero hw0, cpow_def_of_ne_zero (neg_ne_zero.2 hw0), hlog, add_mul,
        exp_add]; ring
    have hLpow : Tendsto (fun w : ℂ ↦ w ^ s) (𝓝[(Ray.ofAngle π).left] z)
        (𝓝 (exp (-(π * I * s)) * (-z) ^ s)) := by
      refine ((hcont_neg.tendsto.mono_left nhdsWithin_le_nhds).const_mul _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwn : w.im < 0 := by simpa [hleft] using hw
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hwn
      have hlog : log w = log (-w) - π * I := by rw [log_neg_im_neg hwn]; ring
      rw [cpow_def_of_ne_zero hw0, cpow_def_of_ne_zero (neg_ne_zero.2 hw0), hlog, sub_mul,
        exp_sub, div_eq_mul_inv, ← exp_neg]; ring
    refine ⟨(exp (π * I * s) * (-z) ^ s) • (L * A * kmKInv α 5), ?_, ?_⟩
    · refine (hRpow.smul ((hR.const_mul L).mul (hTR 5 hz))).congr'
        (.of_forall fun w ↦ (hPhiEq w).symm)
    · change HasBoundaryValue (kmPhi α) (Ray.ofAngle π).left z
        ((exp (π * I * s) * (-z) ^ s) • (L * A * kmKInv α 5) * kmJump α 3)
      have hsc : exp (π * I * s) * (-z) ^ s * exp (2 * π * I * (1 / 6 + 2 * (α : ℂ) / 3)) =
          exp (-(π * I * s)) * (-z) ^ s := by
        rw [mul_right_comm, ← exp_add]; congr 2; simp only [s]; ring
      have hmul : (exp (π * I * s) * (-z) ^ s) • (L * A * kmKInv α 5) * kmJump α 3 =
          (exp (-(π * I * s)) * (-z) ^ s) • (L * (A * mgJ2) * kmKInv α 0) := by
        rw [← hjm5, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (kmKInv α 5), kmKInv_mul, Matrix.one_mul]
      rw [hmul]
      refine (hLpow.smul ((hL.const_mul L).mul (hTL 5 hz))).congr'
        (.of_forall fun w ↦ (hPhiEq w).symm)

end KuijlaarsMolag2019

/-! ### 2. Chapter 13 (Painlevé I): `[Kapaev2004]` & `[BertolaTovbis2013]` -/

section PainleveILit

/-- Left conjugation matrix `L_K = !![0, -1; I, 0]⁻¹ = !![0, -I; -1, 0]` for `[Kapaev2004]`. -/
def kapaevL : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; -1, 0]
def kapaevLInv : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; I, 0]

/-- Right conjugation matrix `R_K = !![0, -I; 1, 0]⁻¹ = !![0, 1; I, 0]` for `[Kapaev2004]`. -/
def kapaevR : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; I, 0]
def kapaevRInv : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; 1, 0]

theorem kapaev_inv_identities :
    kapaevLInv * kapaevL = 1 ∧ kapaevL * kapaevLInv = 1 ∧
    kapaevR * kapaevRInv = 1 ∧ kapaevRInv * kapaevR = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [kapaevL, kapaevLInv, kapaevR, kapaevRInv])

/-- Kapaev's 6-ray jump matrices `R_K⁻¹ * piJump q k * R_K` (order `-4π/5, -2π/5, 0, 2π/5, 4π/5,
π`): upper/lower triangularities swap and entries pick up `±i`. -/
def kapaevJump (q : PIStokes) : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; I * q.t₂, 1], !![1, -I * q.t₁; 0, 1], !![1, 0; I * q.s₀, 1],
    !![1, -I * q.s₁; 0, 1], !![1, 0; I * q.s₂, 1], !![0, -I; -I, 0]]

theorem kapaevJump_eq (q : PIStokes) (k : Fin 6) :
    kapaevRInv * piJump q k * kapaevR = kapaevJump q k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [kapaevRInv, kapaevR, piJump, kapaevJump, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- **Chapter 13 (`[Kapaev2004, (2.10)-(2.12)]`):** If `Ψ` has the jumps of `piRHP q s`, then
`Ψ^K(ζ; s) := kapaevL * G(s) * Ψ(ζ; s) * kapaevR` satisfies Kapaev's 6-ray jump relations (and
recovers `G(s) * Ψ = !![0, -1; I, 0] * Ψ^K * !![0, -I; 1, 0]`). -/
theorem kapaev_hasJump {q : PIStokes} {s : ℂ} {G : Matrix (Fin 2) (Fin 2) ℂ}
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : (piRHP q s).IsSolution Ψ) :
    (rayJumpData piAngle (kapaevJump q)).HasJump
      fun ζ ↦ kapaevL * G * Ψ ζ * kapaevR := by
  intro k z hz hzb
  obtain ⟨A, hR, hL⟩ := h.hasJump k z hz hzb
  refine ⟨kapaevL * G * A * kapaevR, (hR.const_mul (kapaevL * G)).mul_const kapaevR, ?_⟩
  have hmul : kapaevL * G * A * kapaevR * kapaevJump q k =
      kapaevL * G * (A * piJump q k) * kapaevR := by
    rw [← kapaevJump_eq]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kapaevR kapaevRInv, kapaev_inv_identities.2.2.1, Matrix.one_mul]
  change HasBoundaryValue _ _ _ (kapaevL * G * A * kapaevR * kapaevJump q k)
  rw [hmul]
  exact (hL.const_mul (kapaevL * G)).mul_const kapaevR

/-- **Chapter 13 (`[Kapaev2004, (2.10)-(2.12)]`):** Exact asymptotic matching identity connecting
Kapaev's right-normalized expansion `ζ^{σ₃/4} ((σ₃ + σ₁)/√2) Y_K(ζ) e^{θ(ζ) σ₃}` (with
`Y_K = I - H σ₃ ζ^{-1/2} + (H²/2) I ζ^{-1} + (y/2) σ₁ ζ^{-1}`) to our left-normalized model
`G(s) (I + Ψ₁ / ζ) ζ^{-σ₃/4} M e^{-θ(ζ) σ₃}`, matching leading, `ζ^{-1/2}`, and `ζ^{-1}` terms
simultaneously with `G(s) = !![1, 0; I * H, 1]`. -/
theorem kapaev_asymp_eq (H y s : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; I * H, 1]
    let Ψ₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(H ^ 2 - y) / 2, -I * H; I * H * (y - H ^ 2) / 2, (y - H ^ 2) / 2]
    let YK : Matrix (Fin 2) (Fin 2) ℂ :=
      !![1 - H * (ζ ^ (1 / 2 : ℂ))⁻¹ + H ^ 2 / (2 * ζ), y / (2 * ζ);
         y / (2 * ζ), 1 + H * (ζ ^ (1 / 2 : ℂ))⁻¹ + H ^ 2 / (2 * ζ)]
    kapaevLInv * (!![ζ ^ (1 / 4 : ℂ), 0; 0, ζ ^ (-1 / 4 : ℂ)] *
      ((Real.sqrt 2 : ℂ)⁻¹ • !![1, 1; 1, -1]) * YK *
      !![exp (sqrtPhase piPoly s ζ), 0; 0, exp (-sqrtPhase piPoly s ζ)]) * kapaevRInv =
      G * (1 + ζ⁻¹ • Ψ₁) * sqrtGauge piPoly s ζ := by
  set x : ℂ := ζ ^ (1 / 4 : ℂ) with hx_def
  have hx : x ≠ 0 := by rw [hx_def]; simp [cpow_def_of_ne_zero hζ]
  have hxm : ζ ^ (-1 / 4 : ℂ) = x⁻¹ := by rw [hx_def, ← cpow_neg]; norm_num
  have hhalf : ζ ^ (1 / 2 : ℂ) = x ^ 2 := by rw [hx_def, ← cpow_nat_mul]; norm_num
  have hfour : ζ = x ^ 4 := (quarter_pow_four ζ).symm
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  dsimp only
  rw [sqrtGauge_eq, sqrtG, ← hx_def, hxm, hhalf, sqrtPhase_eq, ← hx_def, hfour]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kapaevLInv, kapaevRInv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    (field_simp [hx, hs2]; ring_nf; try simp [I_sq]; try ring)

/-- Exact inversion matching Remark `rem:p1-alt-norm` (i):
`G * Ψ = !![0, -1; I, 0] * (kapaevL * G * Ψ * kapaevR) * !![0, -I; 1, 0]`. -/
theorem kapaev_recover (G Ψ : Matrix (Fin 2) (Fin 2) ℂ) :
    G * Ψ = kapaevLInv * (kapaevL * G * Ψ * kapaevR) * kapaevRInv := by
  obtain ⟨hL1, _, hR1, _⟩ := kapaev_inv_identities
  calc G * Ψ = (kapaevLInv * kapaevL) * (G * Ψ) * (kapaevR * kapaevRInv) := by
        rw [hL1, hR1, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **Chapter 13 (`[DuitsKuijlaars2006, (4.25)]`):** The one-parameter family
`(s₀, s₁, s₂, t₂, t₁) = (0, -α, 1, 1, α - 1)` lies on the Painlevé I Stokes manifold. -/
theorem duitsKuijlaars_isCyclic (α : ℂ) :
    (⟨0, -α, 1, 1, α - 1⟩ : PIStokes).IsCyclic := by
  rw [PIStokes.isCyclic_iff]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Left and right constant matrices for `[BertolaTovbis2013, Problem 4.1]`:
`G(s) Ψ(ζ; s) = !![0, -I; -1, 0] Ψ_BT(ζ; -s) !![0, -1; 1, 0]`. -/
def btL : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; I, 0]
def btLInv : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; -1, 0]
def btR : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
def btRInv : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

theorem bt_inv_identities :
    btLInv * btL = 1 ∧ btL * btLInv = 1 ∧ btR * btRInv = 1 ∧ btRInv * btR = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [btL, btLInv, btR, btRInv])

/-- Bertola–Tovbis's 6-ray jump matrices with `β_k = -s_k`:
`btRInv * piJump q k * btR`. -/
def btJump (q : PIStokes) : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; -q.t₂, 1], !![1, -q.t₁; 0, 1], !![1, 0; -q.s₀, 1],
    !![1, -q.s₁; 0, 1], !![1, 0; -q.s₂, 1], !![0, -1; 1, 0]]

theorem btJump_eq (q : PIStokes) (k : Fin 6) :
    btRInv * piJump q k * btR = btJump q k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [btRInv, btR, piJump, btJump, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Chapter 13 (`[BertolaTovbis2013, Problem 4.1]`):** `Ψ_BT(ζ; v) := btL * G(-v) * Ψ(ζ; -v) *
btR` satisfies Bertola–Tovbis's outward 6-ray jump relations with `β_k = -s_k`. -/
theorem bertolaTovbis_hasJump {q : PIStokes} {v : ℂ} {G : Matrix (Fin 2) (Fin 2) ℂ}
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : (piRHP q (-v)).IsSolution Ψ) :
    (rayJumpData piAngle (btJump q)).HasJump fun ζ ↦ btL * G * Ψ ζ * btR := by
  intro k z hz hzb
  obtain ⟨A, hR, hL⟩ := h.hasJump k z hz hzb
  refine ⟨btL * G * A * btR, (hR.const_mul (btL * G)).mul_const btR, ?_⟩
  have hmul : btL * G * A * btR * btJump q k = btL * G * (A * piJump q k) * btR := by
    rw [← btJump_eq]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc btR btRInv, bt_inv_identities.2.2.1, Matrix.one_mul]
  change HasBoundaryValue _ _ _ (btL * G * A * btR * btJump q k)
  rw [hmul]
  exact (hL.const_mul (btL * G)).mul_const btR

/-- **Chapter 13 (`[BertolaTovbis2013]`):** With `v = -s`, `y_BT(v) := y(-v)` satisfies
Bertola–Tovbis's Painlevé I ODE `y_BT''(v) = 6 y_BT(v)² - v`. -/
theorem bertolaTovbis_equation {q : PIStokes} {U : Set ℂ} {v : ℂ}
    {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hq : q.IsCyclic) (h : IsPIFamily q U Ψ C) (hU : IsOpen U) (hv : -v ∈ U) :
    let yBT : ℂ → ℂ := fun w ↦ piY C (-w)
    deriv (deriv yBT) v = 6 * yBT v ^ 2 - v := by
  intro yBT
  have hev : ∀ᶠ w in 𝓝 v, -w ∈ U := continuous_neg.continuousAt.eventually_mem (hU.mem_nhds hv)
  have h1 : ∀ w, -w ∈ U → HasDerivAt yBT (-deriv (piY C) (-w)) w := fun w hw ↦ by
    have hd := (differentiableAt_piY hq h hU hw).hasDerivAt
    refine (hd.comp w (hasDerivAt_neg w)).congr_deriv ?_; ring
  have h2 : HasDerivAt (deriv yBT) (deriv (deriv (piY C)) (-v)) v := by
    have hd2 := (differentiableAt_deriv_piY hq h hU hv).hasDerivAt
    refine ((hd2.comp v (hasDerivAt_neg v)).neg.congr_of_eventuallyEq
      (hev.mono fun w hw ↦ (h1 w hw).deriv)).congr_deriv ?_
    ring
  rw [h2.deriv, pi_equation hq h hU hv]
  simp only [yBT]; ring

/-- Row `r = 3` tronquée/tritronquée data `(0, -1, 1, 1, 0)` is `duitsKuijlaars` at `α = 1`. -/
theorem bertolaTovbis_tritronquee_isCyclic :
    (⟨0, -1, 1, 1, 0⟩ : PIStokes).IsCyclic := by
  simpa using duitsKuijlaars_isCyclic 1

/-- Row `r = 0` real tritronquée data `(1, -1, 0, 0, -1)` (pole-free for `|arg(-s)| < 4π/5`,
matching Bertola–Tovbis / Dubrovin–Grava–Klein) satisfies the cyclic Stokes constraint. -/
theorem bertolaTovbis_realTritronquee_isCyclic :
    (⟨1, -1, 0, 0, -1⟩ : PIStokes).IsCyclic := by
  simp only [PIStokes.IsCyclic]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end PainleveILit

/-! ### 3. Chapter 15 (Painlevé IV): `[DaiKuijlaars2009, Section 1.2]` -/

section DaiKuijlaars2009

/-- The `π/4` rotation constant `e^{iπ/4}`. -/
noncomputable def dkRot : ℂ := exp ((π / 4 : ℝ) * I)

theorem dkRot_mul_conj : dkRot * conj dkRot = 1 := by
  rw [dkRot, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, ← exp_add, add_neg_cancel, exp_zero]

theorem dkRot_sq : dkRot ^ 2 = I := by
  rw [dkRot, ← exp_natCast_mul]
  have : ((2 : ℕ) : ℂ) * ((π / 4 : ℝ) * I) = (π / 2 : ℝ) * I := by push_cast; ring
  rw [this, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- The phase transformation: `pivPhase (e^{iπ/4} s_DK) (e^{iπ/4} λ) = -(λ²/2 + s_DK λ)`. -/
theorem dk_phase_eq (sDK lam : ℂ) :
    pivPhase (dkRot * sDK) (dkRot * lam) = -(lam ^ 2 / 2 + sDK * lam) := by
  rw [pivPhase]
  have hsq : dkRot ^ 2 = I := dkRot_sq
  have hmul : (dkRot * lam) ^ 2 + 2 * (dkRot * sDK) * (dkRot * lam) =
      dkRot ^ 2 * (lam ^ 2 + 2 * sDK * lam) := by ring
  rw [hmul, hsq]
  linear_combination (1 / 2 * (lam ^ 2 + 2 * sDK * lam)) * I_sq

/-- Dai–Kuijlaars's constant left matrix `e^{(iπ/4) κ σ₃}`. -/
noncomputable def dkLeft (κ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (π * I * κ / 4), 0; 0, exp (-(π * I * κ / 4))]

/-- Dai–Kuijlaars's piecewise-constant right factor in the `ξ`-plane:
`1` for `-π/4 < arg ξ < π` and `e^{-2πiκ σ₃}` for `-π < arg ξ < -π/4`. -/
noncomputable def dkBranch (κ : ℂ) (ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if -(π / 4) < arg ξ ∧ arg ξ < π then 1
  else !![exp (-(2 * π * I * κ)), 0; 0, exp (2 * π * I * κ)]

/-- The Dai–Kuijlaars matrix `Ψ^{DK}(λ)` of Remark `rem:piv-dk`. -/
noncomputable def dkPsi (κ : ℂ) (Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  dkLeft κ * Ψ (dkRot * lam) * dkBranch κ (dkRot * lam)

/-- The four rescaled Dai–Kuijlaars Stokes multipliers:
`s₁^{DK} = s₁`, `s₂^{DK} = s₂`, `s₃^{DK} = e^{-4πiκ} s₄`, `s₄^{DK} = e^{4πiκ} s₅`,
and the four outward jump matrices on `ℝ ∪ iℝ` (order `-π/2, 0, π/2, π`). -/
noncomputable def dkJump (q : PIVParam) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![exp (2 * π * I * q.κ), exp (2 * π * I * q.κ) * q.s₅; 0, exp (-(2 * π * I * q.κ))],
    !![1, 0; q.s₁, 1],
    !![1, q.s₂; 0, 1],
    !![1, 0; exp (-(4 * π * I * q.κ)) * q.s₄, 1]]

/-- Factorization of the `iℝ_-` jump showing `s₄^{DK} = e^{4πiκ} s₅`:
`dkJump q 0 = !![1, e^{4πiκ} s₅; 0, 1] * e^{2πiκ σ₃}`. -/
theorem dkJump_zero_factor (q : PIVParam) :
    dkJump q 0 = !![1, exp (4 * π * I * q.κ) * q.s₅; 0, 1] *
      !![exp (2 * π * I * q.κ), 0; 0, exp (-(2 * π * I * q.κ))] := by
  have he : exp (4 * π * I * q.κ) * exp (-(2 * π * I * q.κ)) = exp (2 * π * I * q.κ) := by
    rw [← exp_add]; congr 1; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dkJump, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -q.s₅ * he

/-- Exact 5-ray jump transformation in the `ξ`-plane under `dkBranch κ`:
* ray `0` (`-3π/4` → `ℝ_-`): `e^{2πiκ σ₃} J₄ e^{-2πiκ σ₃} = !![1, 0; e^{-4πiκ} s₄, 1]`
* ray `1` (`-π/4` → `iℝ_-`): `e^{2πiκ σ₃} J₅ * 1 = dkJump q 0`
* ray `2` (`π/4` → `ℝ_+`): `1 * J₁ * 1 = dkJump q 1`
* ray `3` (`3π/4` → `iℝ_+`): `1 * J₂ * 1 = dkJump q 2`
* ray `4` (`π` → `3π/4`): `1 * J₃ * e^{-2πiκ σ₃} = 1` (jump removed!). -/
theorem dk_jump_matrices (q : PIVParam) :
    let D := !![exp (-(2 * π * I * q.κ)), 0; 0, exp (2 * π * I * q.κ)]
    let D' := !![exp (2 * π * I * q.κ), 0; 0, exp (-(2 * π * I * q.κ))]
    D' * q.jump 0 * D = dkJump q 3 ∧
    D' * q.jump 1 * 1 = dkJump q 0 ∧
    1 * q.jump 2 * 1 = dkJump q 1 ∧
    1 * q.jump 3 * 1 = dkJump q 2 ∧
    1 * q.jump 4 * D = 1 := by
  have he1 : exp (2 * π * I * q.κ) * exp (-(2 * π * I * q.κ)) = 1 := by rw [← exp_add]; simp
  have he2 : exp (-(2 * π * I * q.κ)) * exp (2 * π * I * q.κ) = 1 := by rw [← exp_add]; simp
  have he4 : exp (-(2 * π * I * q.κ)) * exp (-(2 * π * I * q.κ)) = exp (-(4 * π * I * q.κ)) := by
    rw [← exp_add]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [PIVParam.jump, dkJump, Matrix.mul_apply, Fin.sum_univ_two, he1, he2]
    linear_combination q.s₄ * he4
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [PIVParam.jump, dkJump, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [PIVParam.jump, dkJump]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [PIVParam.jump, dkJump]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [PIVParam.jump, PIVParam.J₃, Matrix.mul_apply, Fin.sum_univ_two, he1, he2]

/-- The 4-ray Dai–Kuijlaars jump data on `ℝ ∪ iℝ` (angles `-π/2, 0, π/2, π`, outward). -/
noncomputable def dkJumpData (q : PIVParam) : JumpData (Fin 2) (Fin 4) where
  ray k := Ray.ofAngle (![-(π / 2), 0, π / 2, π] k)
  jump k _ := dkJump q k

/-- **Chapter 15 (`[DaiKuijlaars2009, Section 1.2]`):** If `Ψ` solves `pivRHP q (e^{iπ/4} s_DK)`,
then `dkPsi q.κ Ψ` satisfies all four outward jumps on `ℝ ∪ iℝ` with the rescaled Stokes
multipliers `s₁, s₂, e^{-4πiκ} s₄, e^{4πiκ} s₅`, and has trivial jump across `arg λ = 3π/4`. -/
theorem dkPsi_hasJump {q : PIVParam} {sDK : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (pivRHP q (dkRot * sDK)).IsSolution Ψ) :
    (dkJumpData q).HasJump (dkPsi q.κ Ψ) := by
  have h5 : (JumpData.mk (fun k : Fin 5 ↦ Ray.ofAngle (millerAngle k))
      (fun k _ ↦ (![dkJump q 3, dkJump q 0, dkJump q 1, dkJump q 2, 1] : Fin 5 → _) k)).HasJump
      fun ξ ↦ dkLeft q.κ * Ψ ξ * dkBranch q.κ ξ := by
    have hL : (pivJumpData q).HasJump fun ξ ↦ dkLeft q.κ * Ψ ξ := by
      have h0 := h.hasJump.const_gauge (D' := pivJumpData q) rfl (dkLeft q.κ) 1 1
        (Matrix.mul_one 1) (fun k z ↦ by simp [pivRHP])
      simpa [Matrix.mul_one] using h0
    obtain ⟨hj0, hj1, hj2, hj3, hj4⟩ := dk_jump_matrices q
    set D : Matrix (Fin 2) (Fin 2) ℂ := !![exp (-(2 * π * I * q.κ)), 0; 0, exp (2 * π * I * q.κ)]
    set D' : Matrix (Fin 2) (Fin 2) ℂ := !![exp (2 * π * I * q.κ), 0; 0, exp (-(2 * π * I * q.κ))]
    have hDD' : D * D' = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, D', ← exp_add]
    refine hL.mul_right_holo rfl fun k z hz _ ↦ ?_
    have hA := millerAngle_isSectorAngles
    have hR := sector_ev_right hA k hz
    have hL' := sector_ev_left hA k hz
    have hπ := Real.pi_pos
    fin_cases k
    · -- k = 0 (`-3π/4`): both sides in `(-π, -π/4)` → `D`, `D`
      refine ⟨D, D', D, hDD', tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_, hj0.symm⟩
      · filter_upwards [hR] with w hw
        have h2 : -π < arg w ∧ arg w < -(3 * π / 4) := hw.2
        rw [dkBranch, ite_eq_right (fun hc ↦ by linarith)]
      · filter_upwards [hL'] with w hw
        have h2 : -(3 * π / 4) < arg w ∧ arg w < -(π / 4) := hw.2
        rw [dkBranch, ite_eq_right (fun hc ↦ by linarith)]
    · -- k = 1 (`-π/4`): right `D`, left `1`
      refine ⟨D, D', 1, hDD', tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_, hj1.symm⟩
      · filter_upwards [hR] with w hw
        have h2 : -(3 * π / 4) < arg w ∧ arg w < -(π / 4) := hw.2
        rw [dkBranch, ite_eq_right (fun hc ↦ by linarith)]
      · filter_upwards [hL'] with w hw
        have h2 : -(π / 4) < arg w ∧ arg w < π / 4 := hw.2
        rw [dkBranch, ite_eq_left ⟨h2.1, by linarith⟩]
    · -- k = 2 (`π/4`): right `1`, left `1`
      refine ⟨1, 1, 1, Matrix.mul_one 1, tendsto_const_nhds.congr' ?_,
        tendsto_const_nhds.congr' ?_, hj2.symm⟩
      · filter_upwards [hR] with w hw
        have h2 : -(π / 4) < arg w ∧ arg w < π / 4 := hw.2
        rw [dkBranch, ite_eq_left ⟨by linarith, by linarith⟩]
      · filter_upwards [hL'] with w hw
        have h2 : π / 4 < arg w ∧ arg w < 3 * π / 4 := hw.2
        rw [dkBranch, ite_eq_left ⟨by linarith, by linarith⟩]
    · -- k = 3 (`3π/4`): right `1`, left `1`
      refine ⟨1, 1, 1, Matrix.mul_one 1, tendsto_const_nhds.congr' ?_,
        tendsto_const_nhds.congr' ?_, hj3.symm⟩
      · filter_upwards [hR] with w hw
        have h2 : π / 4 < arg w ∧ arg w < 3 * π / 4 := hw.2
        rw [dkBranch, ite_eq_left ⟨by linarith, by linarith⟩]
      · filter_upwards [hL'] with w hw
        have h2 : 3 * π / 4 < arg w ∧ arg w < π := hw.2
        rw [dkBranch, ite_eq_left ⟨by linarith, h2.2⟩]
    · -- k = 4 (`π`): right `1`, left `D` → jump `1`!
      refine ⟨1, 1, D, Matrix.mul_one 1, tendsto_const_nhds.congr' ?_,
        tendsto_const_nhds.congr' ?_, hj4.symm⟩
      · filter_upwards [hR] with w hw
        have h2 : 3 * π / 4 < arg w ∧ arg w < π := hw.2
        rw [dkBranch, ite_eq_left ⟨by linarith, h2.2⟩]
      · filter_upwards [hL'] with w hw
        have h2 : -π < arg w ∧ arg w < -(3 * π / 4) := hw.2
        rw [dkBranch, ite_eq_right (fun hc ↦ by linarith)]
  -- Pull back by `ξ = dkRot * λ`, mapping Fin 4 `(-π/2, 0, π/2, π)` → Fin 5 `(1, 2, 3, 0)`:
  let e : Fin 4 → Fin 5 := ![1, 2, 3, 0]
  have hrot := h5.comp_rot (D' := dkJumpData q) dkRot_mul_conj e
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun k ↦ by
      fin_cases k
      · simp only [dkJumpData, e, millerAngle, Ray.dir_ofAngle, dkRot, ← exp_add]
        congr 1; push_cast; ring
      · simp only [dkJumpData, e, millerAngle, Ray.dir_ofAngle, dkRot, ← exp_add]
        congr 1; push_cast; ring
      · simp only [dkJumpData, e, millerAngle, Ray.dir_ofAngle, dkRot, ← exp_add]
        congr 1; push_cast; ring
      · simp only [dkJumpData, e, millerAngle, Ray.dir_ofAngle, dkRot, ← exp_add,
          Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue, Fin.reduceFinMk]
        rw [show ((-(3 * π / 4) : ℝ) : ℂ) * I = ((π / 4 : ℝ) * I + (π : ℝ) * I) - 2 * π * I by
          push_cast; ring, exp_sub, exp_two_pi_mul_I, div_one])
    (A := 1) (A' := 1) (Matrix.mul_one 1)
    (fun k z ↦ by fin_cases k <;> simp [dkJumpData, e])
  have heq : (fun z ↦ 1 * (dkLeft q.κ * Ψ (dkRot * z) * dkBranch q.κ (dkRot * z)) * 1) =
      dkPsi q.κ Ψ := by
    ext z i j; simp [dkPsi]
  rwa [heq] at hrot

/-- Logarithm with branch cut along `iℝ_-` (`arg ∈ (-π/2, 3π/2)`), matching `[DaiKuijlaars2009]`. -/
noncomputable def logDK (lam : ℂ) : ℂ :=
  if -(π / 2) < arg lam then log lam else log lam + 2 * π * I

/-- **Chapter 15 (`[DaiKuijlaars2009, (1.13)]`):** Exact asymptotic right-factor matching
`dkLeft κ * pivRight κ (dkRot * sDK) (dkRot * λ) * dkBranch κ (dkRot * λ) =
  exp ((λ²/2 + sDK λ) σ₃) * λ^{-κ σ₃}` (cut along `iℝ_-`, with `Θ_∞ = +κ`), leaving zero residual
constant or phase factor at `∞`. -/
theorem dkPsi_rightFactor_eq (κ sDK : ℂ) {lam : ℂ} (hlam : lam ≠ 0)
    (h1 : arg lam ≠ -(π / 2)) (h2 : arg lam ≠ 3 * π / 4) :
    dkLeft κ * pivRight κ (dkRot * sDK) (dkRot * lam) * dkBranch κ (dkRot * lam) =
      Matrix.diagonal ![exp ((lam ^ 2 / 2 + sDK * lam) - κ * logDK lam),
        exp (-(lam ^ 2 / 2 + sDK * lam) + κ * logDK lam)] := by
  have hπ := Real.pi_pos
  have hrot0 : dkRot ≠ 0 := exp_ne_zero _
  have hmul0 : dkRot * lam ≠ 0 := mul_ne_zero hrot0 hlam
  have hnorm : ‖dkRot * lam‖ = ‖lam‖ := by
    rw [norm_mul, dkRot, Complex.norm_exp_ofReal_mul_I, one_mul]
  have harg_le : arg lam ≤ π := arg_le_pi lam
  have harg_gt : -π < arg lam := neg_pi_lt_arg lam
  have hphase := dk_phase_eq sDK lam
  by_cases hlt : arg lam < 3 * π / 4
  · -- Case 1: `-π < arg lam < 3π/4`: `arg (dkRot * lam) = arg lam + π/4 ∈ (-3π/4, π)`
    have harg : arg (dkRot * lam) = arg lam + π / 4 := by
      have ha : arg lam + π / 4 ∈ Ioc (-π) π := ⟨by linarith, by linarith⟩
      have hre : dkRot * lam = (‖lam‖ : ℂ) * exp (((arg lam + π / 4 : ℝ) : ℂ) * I) := by
        rw [dkRot, show ((arg lam + π / 4 : ℝ) : ℂ) * I =
          ((π / 4 : ℝ) : ℂ) * I + (arg lam : ℂ) * I by push_cast; ring, exp_add]
        calc exp ((π / 4 : ℝ) * I) * lam
            = exp ((π / 4 : ℝ) * I) * ((‖lam‖ : ℂ) * exp (arg lam * I)) := by
              rw [norm_mul_exp_arg_mul_I]
          _ = _ := by ring
      rw [hre, arg_ofReal_mul (norm_pos_iff.2 hlam), arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith, by linarith⟩
    have hlog : log (dkRot * lam) = log lam + (π / 4 : ℝ) * I := by
      rw [log, log, hnorm, harg]; push_cast; ring
    by_cases hcut : -(π / 2) < arg lam
    · -- Subcase 1a: `-π/2 < arg lam < 3π/4` ⇒ `-π/4 < arg ξ < π`, `dkBranch = 1`, `logDK = log`
      have hbr : dkBranch κ (dkRot * lam) = 1 := by
        rw [dkBranch, ite_eq_left ⟨by linarith, by linarith⟩]
      have hldk : logDK lam = log lam := ite_eq_left hcut
      rw [hbr, Matrix.mul_one, hldk]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [dkLeft, pivRight, expRight, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, ← exp_add, hlog, hphase] <;>
        (congr 1; ring)
    · -- Subcase 1b: `-π < arg lam < -π/2` ⇒ `-3π/4 < arg ξ < -π/4`, `dkBranch = D`, `logDK = log + 2πi`
      have hcut' : arg lam < -(π / 2) := lt_of_le_of_ne (le_of_not_gt hcut) h1
      have hbr : dkBranch κ (dkRot * lam) =
          !![exp (-(2 * π * I * κ)), 0; 0, exp (2 * π * I * κ)] := by
        rw [dkBranch, ite_eq_right (fun hc ↦ by linarith)]
      have hldk : logDK lam = log lam + 2 * π * I := ite_eq_right hcut
      rw [hbr, hldk]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [dkLeft, pivRight, expRight, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, ← exp_add, hlog, hphase] <;>
        (congr 1; ring)
  · -- Case 2: `3π/4 < arg lam ≤ π` ⇒ `arg ξ = arg lam - 7π/4 ∈ (-π, -3π/4]`, `dkBranch = D`, `logDK = log`
    have hgt : 3 * π / 4 < arg lam := lt_of_le_of_ne (le_of_not_gt hlt) h2.symm
    have harg : arg (dkRot * lam) = arg lam - 7 * π / 4 := by
      have hre : dkRot * lam = (‖lam‖ : ℂ) * exp (((arg lam - 7 * π / 4 : ℝ) : ℂ) * I) := by
        rw [dkRot, show ((arg lam - 7 * π / 4 : ℝ) : ℂ) * I =
          ((π / 4 : ℝ) : ℂ) * I + (arg lam : ℂ) * I - 2 * π * I by push_cast; ring,
          exp_sub, exp_two_pi_mul_I, div_one, exp_add]
        calc exp ((π / 4 : ℝ) * I) * lam
            = exp ((π / 4 : ℝ) * I) * ((‖lam‖ : ℂ) * exp (arg lam * I)) := by
              rw [norm_mul_exp_arg_mul_I]
          _ = _ := by ring
      rw [hre, arg_ofReal_mul (norm_pos_iff.2 hlam), arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith, by linarith⟩
    have hlog : log (dkRot * lam) = log lam - (7 * π / 4 : ℝ) * I := by
      rw [log, log, hnorm, harg]; push_cast; ring
    have hbr : dkBranch κ (dkRot * lam) =
        !![exp (-(2 * π * I * κ)), 0; 0, exp (2 * π * I * κ)] := by
      rw [dkBranch, ite_eq_right (fun hc ↦ by linarith)]
    have hldk : logDK lam = log lam := ite_eq_left (by linarith)
    rw [hbr, hldk]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dkLeft, pivRight, expRight, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, ← exp_add, hlog, hphase] <;>
      (congr 1; ring)

end DaiKuijlaars2009

/-! ### 4. Chapter 16 (Painlevé V): `[ClaeysKrasovsky2015, Section 3.1]` -/

section ClaeysKrasovsky2015

/-- The diagonal matrix `e^{(iπ/2) d σ₃}` of Remark `rem:pv-ck`. -/
noncomputable def ckDiag (d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (π * I * d / 2), 0; 0, exp (-(π * I * d / 2))]

theorem ckDiag_mul_neg (d : ℂ) : ckDiag d * ckDiag (-d) = 1 := by
  have hexp0 : ∀ x : ℂ, x = 0 → exp x = 1 := fun x hx ↦ by rw [hx, exp_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ckDiag, ← exp_add] <;> exact hexp0 _ (by ring)

theorem ckDiag_neg_mul (d : ℂ) : ckDiag (-d) * ckDiag d = 1 := by
  have hexp0 : ∀ x : ℂ, x = 0 → exp x = 1 := fun x hx ↦ by rw [hx, exp_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ckDiag, ← exp_add] <;> exact hexp0 _ (by ring)

/-- The three sector values `δ_L, δ_M, δ_E` of Remark `rem:pv-ck`:
* `δ_L = α₁ - α₂ + 4 β₁ + 2 β₂` in `Ω_L^+` and `Ω_+ ∩ {Re ζ < -1}`
* `δ_M = α₁ - α₂ + 2 β₂` in `Ω_+ ∩ {|Re ζ| < 1}`
* `δ_E = α₁ - α₂ - 2 β₂` elsewhere. -/
def ckDeltaL (q : PVParam) : ℂ := q.α₁ - q.α₂ + 4 * q.β₁ + 2 * q.β₂
def ckDeltaM (q : PVParam) : ℂ := q.α₁ - q.α₂ + 2 * q.β₂
def ckDeltaE (q : PVParam) : ℂ := q.α₁ - q.α₂ - 2 * q.β₂

/-- The piecewise-constant `δ(ζ)` of Remark `rem:pv-ck` on the `ζ`-plane:
* `Im ζ > 0 ∧ Re ζ < -1` → `δ_L`
* `Im ζ > 0 ∧ -1 < Re ζ ∧ Re ζ < 1` → `δ_M`
* elsewhere → `δ_E`. -/
noncomputable def ckDelta (q : PVParam) (ζ : ℂ) : ℂ :=
  if 0 < ζ.im ∧ ζ.re < -1 then ckDeltaL q
  else if 0 < ζ.im ∧ -1 < ζ.re ∧ ζ.re < 1 then ckDeltaM q
  else ckDeltaE q

/-- The Claeys–Krasovsky left diagonal factor
`e^{(iπ/2)(α₁ - α₂ + 3β₁ + β₂) σ₃} * diag(s^β, s^{-β})`. -/
noncomputable def ckLeft (q : PVParam) (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ckDiag (q.α₁ - q.α₂ + 3 * q.β₁ + q.β₂) * !![s ^ q.β, 0; 0, s ^ (-q.β)]

/-- The Claeys–Krasovsky matrix `Ψ_CK(w; t)` in the rotated variable `w = -i ζ` (`ζ = i w`),
inverting Remark `rem:pv-ck`. -/
noncomputable def ckPsi (q : PVParam) (s : ℂ) (Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ckLeft q s * Ψ (I * w) * ckDiag (-ckDelta q (I * w))

/-- Exact inversion identity matching Remark `rem:pv-ck` verbatim:
`Ψ(ζ; s) = s^{-β σ₃} e^{-(iπ/2)(α₁ - α₂ + 3β₁ + β₂) σ₃} Ψ_CK(-iζ; -2is) e^{(iπ/2) δ(ζ) σ₃}`. -/
theorem pvPsi_eq_ckPsi (q : PVParam) {s : ℂ} (hs : s ≠ 0) (Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (ζ : ℂ) :
    Ψ ζ = !![s ^ (-q.β), 0; 0, s ^ q.β] * ckDiag (-(q.α₁ - q.α₂ + 3 * q.β₁ + q.β₂)) *
      ckPsi q s Ψ (-I * ζ) * ckDiag (ckDelta q ζ) := by
  have hi : I * (-I * ζ) = ζ := by linear_combination -ζ * I_sq
  have hsp : s ^ (-q.β) * s ^ q.β = 1 := by rw [← cpow_add _ _ hs, neg_add_cancel, cpow_zero]
  have hsp' : s ^ q.β * s ^ (-q.β) = 1 := by rw [← cpow_add _ _ hs, add_neg_cancel, cpow_zero]
  have hS : (!![s ^ (-q.β), 0; 0, s ^ q.β] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![s ^ q.β, 0; 0, s ^ (-q.β)] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hsp, hsp']
  rw [ckPsi, hi, ckLeft]
  calc Ψ ζ = !![s ^ (-q.β), 0; 0, s ^ q.β] *
          (ckDiag (-(q.α₁ - q.α₂ + 3 * q.β₁ + q.β₂)) * ckDiag (q.α₁ - q.α₂ + 3 * q.β₁ + q.β₂)) *
          !![s ^ q.β, 0; 0, s ^ (-q.β)] * Ψ ζ *
          (ckDiag (-ckDelta q ζ) * ckDiag (ckDelta q ζ)) := by
        rw [ckDiag_neg_mul, Matrix.mul_one, hS, Matrix.one_mul, ckDiag_neg_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Exact algebraic jump transformation of all 6 Painlevé V jump matrices `q.J 0, …, q.J 5` AND
the two vertical branch cuts `-1 + iℝ_+`, `+1 + iℝ_+` under `ckDiag (-ckDelta q ζ)`, reproducing
`[ClaeysKrasovsky2015, Section 3.1]` with parameters `(α₁, α₂, -β₁, -β₂)`:
* `Γ₀`: `!![1, -1; 1, 0]`
* `Γ₁`: `!![1, -e^{-2πi(α₂ + β₂)}; 0, 1]`
* `Γ₂`: `!![1, e^{2πi(α₁ + β₁)}; 0, 1]`
* `Γ₃`: `1` (removed!)
* `Γ₄`: `!![1, 0; -e^{-2πi(α₁ + β₁)}, 1]`
* `Γ₅`: `!![1, 0; e^{2πi(α₂ + β₂)}, 1]`
* `-1 + iℝ_+`: `diag(e^{-2πi β₁}, e^{2πi β₁})`
* `+1 + iℝ_+`: `diag(e^{-2πi β₂}, e^{2πi β₂})`. -/
theorem ck_jump_matrices (q : PVParam) :
    ckDiag (ckDeltaE q) * q.J 0 * ckDiag (-ckDeltaM q) = !![1, -1; 1, 0] ∧
    ckDiag (ckDeltaE q) * q.J 1 * ckDiag (-ckDeltaE q) =
      !![1, -exp (-(2 * π * I * (q.α₂ + q.β₂))); 0, 1] ∧
    ckDiag (ckDeltaL q) * q.J 2 * ckDiag (-ckDeltaL q) =
      !![1, exp (2 * π * I * (q.α₁ + q.β₁)); 0, 1] ∧
    ckDiag (ckDeltaL q) * q.J 3 * ckDiag (-ckDeltaE q) = 1 ∧
    ckDiag (ckDeltaE q) * q.J 4 * ckDiag (-ckDeltaE q) =
      !![1, 0; -exp (-(2 * π * I * (q.α₁ + q.β₁))), 1] ∧
    ckDiag (ckDeltaE q) * q.J 5 * ckDiag (-ckDeltaE q) =
      !![1, 0; exp (2 * π * I * (q.α₂ + q.β₂)), 1] ∧
    ckDiag (ckDeltaM q) * ckDiag (-ckDeltaL q) =
      !![exp (-(2 * π * I * q.β₁)), 0; 0, exp (2 * π * I * q.β₁)] ∧
    ckDiag (ckDeltaE q) * ckDiag (-ckDeltaM q) =
      !![exp (-(2 * π * I * q.β₂)), 0; 0, exp (2 * π * I * q.β₂)] := by
  have hexp0 : ∀ x : ℂ, x = 0 → exp x = 1 := fun x hx ↦ by rw [hx, exp_zero]
  have hneg : ∀ a b c : ℂ, exp a * -exp b * exp c = -exp (a + b + c) := fun a b c ↦ by
    rw [mul_neg, neg_mul, ← exp_add, ← exp_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp only [ckDiag, ckDeltaL, ckDeltaM, ckDeltaE, PVParam.J, PVParam.α, PVParam.β,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add, mul_one, hneg, ← exp_add] <;>
      first
        | exact hexp0 _ (by ring)
        | (apply congrArg Neg.neg; exact hexp0 _ (by ring))
        | (apply congrArg exp; ring)
        | (apply congrArg (fun x : ℂ ↦ -exp x); ring))

/-- **Chapter 16 (`[ClaeysKrasovsky2015, Section 3.1]`):** Phase transformation under `w = -i ζ`
(`ζ = i w`) and `t = -2 i s` (`s = i t / 2`): `i s ζ / 2 = -(i t w) / 4`. -/
theorem ck_phase_eq (s ζ : ℂ) :
    let w := -I * ζ
    let t := -2 * I * s
    I * s * ζ / 2 = -(I * t * w / 4) := by
  dsimp only
  linear_combination (1 / 2 * I * s * ζ) * I_sq

/-- **Chapter 16 (`[ClaeysKrasovsky2015, Section 3.1]`):** Under `w = -i ζ`, the points `-1, +1`
map to `+i, -i`, and `ckPsi` satisfies the transformed jump on the segment `[i, -i]` (oriented
`i → -i`, right side `Re w < 0`, left side `Re w > 0`): `Ψ_CK_+ = Ψ_CK_- !![1, -1; 1, 0]`. -/
theorem ckPsi_jump_segment {q : PVParam} {s : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (pvRHP q s).IsSolution Ψ) {y : ℝ} (hy1 : -1 < y) (hy2 : y < 1) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
      HasBoundaryValue (ckPsi q s Ψ) {w : ℂ | w.re < 0} (-(y : ℂ) * I) B ∧
      HasBoundaryValue (ckPsi q s Ψ) {w : ℂ | 0 < w.re} (-(y : ℂ) * I)
        (B * !![1, -1; 1, 0]) := by
  have hz_mem : (y : ℂ) ∈ (pvRay 0).carrier := by
    rw [pvRay, Ray.mem_carrier_iff]; simp [pvBase, pvAngle, Ray.ofAngleAt]; linarith
  have hz_base : (y : ℂ) ∉ (pvJumpData q).basePoints := by
    rintro ⟨k, hk⟩
    have hre := congrArg Complex.re hk
    fin_cases k <;> simp [pvJumpData, pvRay, pvBase, Ray.ofAngleAt] at hre <;> linarith
  have hJ := h.hasJump 0 (y : ℂ) hz_mem hz_base
  have hre_not : ¬ (1 ≤ (y : ℂ).re) := by simpa using not_le.2 hy2
  change ∃ A, HasBoundaryValue Ψ (pvRay 0).right (y : ℂ) A ∧
    HasBoundaryValue Ψ (pvRay 0).left (y : ℂ)
      (A * if (0 : Fin 6) = 0 ∧ 1 ≤ (y : ℂ).re then 1 else q.J 0) at hJ
  rw [ite_eq_right (fun hc ↦ hre_not hc.2)] at hJ
  have hright : (pvRay 0).right = {ζ : ℂ | ζ.im < 0} := by
    ext ζ; simp [pvRay, pvBase, pvAngle, Ray.ofAngleAt, Ray.right]
  have hleft : (pvRay 0).left = {ζ : ℂ | 0 < ζ.im} := by
    ext ζ; simp [pvRay, pvBase, pvAngle, Ray.ofAngleAt, Ray.left]
  rw [hright, hleft] at hJ
  obtain ⟨A, hR, hL⟩ := hJ
  have hI_val : I * (-(y : ℂ) * I) = (y : ℂ) := by linear_combination -(y : ℂ) * I_sq
  have hmapR : Tendsto (fun w : ℂ ↦ I * w) (𝓝[{w : ℂ | w.re < 0}] (-(y : ℂ) * I))
      (𝓝[{ζ : ℂ | ζ.im < 0}] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc := (continuous_const_mul I).tendsto (-(y : ℂ) * I)
      rw [hI_val] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa using (show w.re < 0 from hw)
  have hmapL : Tendsto (fun w : ℂ ↦ I * w) (𝓝[{w : ℂ | 0 < w.re}] (-(y : ℂ) * I))
      (𝓝[{ζ : ℂ | 0 < ζ.im}] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc := (continuous_const_mul I).tendsto (-(y : ℂ) * I)
      rw [hI_val] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa using (show 0 < w.re from hw)
  have hbox : ∀ᶠ w in 𝓝 (-(y : ℂ) * I), -1 < (I * w).re ∧ (I * w).re < 1 := by
    have hcont : ContinuousAt (fun w : ℂ ↦ (I * w).re) (-(y : ℂ) * I) := by fun_prop
    have hval : (I * (-(y : ℂ) * I)).re = y := by rw [hI_val]; simp
    exact hcont.eventually (Ioo_mem_nhds (by dsimp only; rw [hval]; exact hy1)
      (by dsimp only; rw [hval]; exact hy2))
  refine ⟨ckLeft q s * A * ckDiag (-ckDeltaE q), ?_, ?_⟩
  · refine (((hR.comp hmapR).const_mul (ckLeft q s)).mul_const (ckDiag (-ckDeltaE q))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have him : ¬ (0 < (I * w).im) := by
      have : w.re < 0 := hw
      simpa using not_lt.2 this.le
    simp only [ckPsi, ckDelta, Function.comp_apply, him, false_and, ite_false]
  · have hmul : ckLeft q s * A * ckDiag (-ckDeltaE q) * !![1, -1; 1, 0] =
        ckLeft q s * (A * q.J 0) * ckDiag (-ckDeltaM q) := by
      rw [← (ck_jump_matrices q).1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ckDiag (-ckDeltaE q)) (ckDiag (ckDeltaE q)), ckDiag_neg_mul,
        Matrix.one_mul]
    rw [hmul]
    refine (((hL.comp hmapL).const_mul (ckLeft q s)).mul_const (ckDiag (-ckDeltaM q))).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hbox, self_mem_nhdsWithin] with w hwbox hw
    have him : 0 < (I * w).im := by simpa using (show 0 < w.re from hw)
    have hnot : ¬ ((I * w).re < -1) := not_lt.2 hwbox.1.le
    simp only [ckPsi, ckDelta, Function.comp_apply, him, hnot, and_false, ite_false,
      hwbox.1, hwbox.2, and_self, ite_true]

/-- Logarithm with branch cut along `ℝ_+` (`arg ∈ (0, 2π)`), matching `[ClaeysKrasovsky2015, (3.12)]`. -/
noncomputable def logCK (w : ℂ) : ℂ :=
  if 0 < arg w then log w else log w + 2 * π * I

/-- **Chapter 16 (`[ClaeysKrasovsky2015, (3.11)–(3.12)]`):** Exact asymptotic right-factor matching
for `|Im w| > 1` (or `Re w < 0`): with `t = -2 i s` (so `i t / 2 = s`) and `β_j^{CK} = -β_j`,
`ckLeft q s * pvRight q.β s (I * w) * ckDiag (-ckDelta q (I * w))` equals
`(i t / 2)^{β σ₃} w_{cut ℝ_+}^{β σ₃} exp (-(i t w / 4) σ₃)` with **zero** residual phase or constant
factor in every outer region. -/
theorem ckPsi_rightFactor_eq (q : PVParam) (s : ℂ) {w : ℂ} (hw : w ≠ 0)
    (hout : w.re < 0 ∨ 1 < |w.im|) (hcut : arg w ≠ 0) (him : arg w ≠ π / 2) :
    let t := -2 * I * s
    ckLeft q s * pvRight q.β s (I * w) * ckDiag (-ckDelta q (I * w)) =
      Matrix.diagonal ![s ^ q.β * exp (q.β * logCK w - I * t * w / 4),
        s ^ (-q.β) * exp (-(q.β * logCK w) + I * t * w / 4)] := by
  have hπ := Real.pi_pos
  have hnorm : ‖I * w‖ = ‖w‖ := by rw [norm_mul, norm_I, one_mul]
  have harg_le : arg w ≤ π := arg_le_pi w
  have harg_gt : -π < arg w := neg_pi_lt_arg w
  have hph : I * s * (I * w) / 2 = -(I * (-2 * I * s) * w / 4) := by ring
  have hI_exp : I = exp ((π / 2 : ℝ) * I) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  by_cases hlt : arg w < π / 2
  · -- Case 1: `-π < arg w < π/2` ⇒ `arg (I * w) = arg w + π/2 ∈ (-π/2, π)`
    have harg : arg (I * w) = arg w + π / 2 := by
      have hre : I * w = (‖w‖ : ℂ) * exp (((arg w + π / 2 : ℝ) : ℂ) * I) := by
        calc I * w = exp ((π / 2 : ℝ) * I) * ((‖w‖ : ℂ) * exp (arg w * I)) :=
              congr_arg₂ (· * ·) hI_exp (norm_mul_exp_arg_mul_I w).symm
          _ = (‖w‖ : ℂ) * (exp ((π / 2 : ℝ) * I) * exp (arg w * I)) := by ring
          _ = (‖w‖ : ℂ) * exp (((arg w + π / 2 : ℝ) : ℂ) * I) := by
              rw [← exp_add]; congr 2; push_cast; ring
      rw [hre, arg_ofReal_mul (norm_pos_iff.2 hw), arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith, by linarith⟩
    have hlog : log (I * w) = log w + (π / 2 : ℝ) * I := by
      rw [log, log, hnorm, harg]; push_cast; ring
    by_cases hpos : 0 < arg w
    · -- Subcase 1a: `0 < arg w < π/2` ⇒ `Re w > 0, Im w > 0`, so `1 < Im w` by `hout`
      have hre_pos : 0 < w.re := by
        rw [← norm_mul_cos_arg w]
        exact mul_pos (norm_pos_iff.2 hw) (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩)
      have him_pos : 0 < w.im := by
        rw [← norm_mul_sin_arg w]
        exact mul_pos (norm_pos_iff.2 hw) (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith))
      have him1 : 1 < w.im := by
        rcases hout with hbad | h1
        · linarith
        · rwa [abs_of_pos him_pos] at h1
      have hdel : ckDelta q (I * w) = ckDeltaL q := by
        rw [ckDelta, ite_eq_left ⟨by simpa using hre_pos, by simpa using neg_lt_neg him1⟩]
      have hlck : logCK w = log w := ite_eq_left hpos
      rw [hdel, hlck]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ckLeft, ckDiag, ckDeltaL, pvRight, expRight, PVParam.β,
          Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hlog, hph]
      · rw [mul_comm (exp _), mul_assoc (s ^ _), mul_assoc (s ^ _), ← exp_add, ← exp_add]
        congr 2; ring
      · rw [mul_comm (exp _), mul_assoc (s ^ _), mul_assoc (s ^ _), ← exp_add, ← exp_add]
        congr 2; ring
    · -- Subcase 1b: `-π < arg w < 0` ⇒ `Im w < 0`, so either `Re w < 0` or `w.im < -1`
      have hneg : arg w < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hcut
      have him_neg : w.im < 0 := by
        rw [← norm_mul_sin_arg w]
        exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hw)
          (Real.sin_neg_of_neg_of_neg_pi_lt hneg harg_gt)
      have hdel : ckDelta q (I * w) = ckDeltaE q := by
        rw [ckDelta]
        rcases hout with hre_neg | h1
        · have himI : ¬ (0 < (I * w).im) := by simpa using not_lt.2 hre_neg.le
          rw [ite_eq_right (fun hc ↦ himI hc.1), ite_eq_right (fun hc ↦ himI hc.1)]
        · have him1 : 1 < -w.im := by rwa [abs_of_neg him_neg] at h1
          have hreI : 1 < (I * w).re := by simpa using him1
          rw [ite_eq_right (fun hc ↦ by linarith), ite_eq_right (fun hc ↦ by linarith)]
      have hlck : logCK w = log w + 2 * π * I := ite_eq_right hpos
      rw [hdel, hlck]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ckLeft, ckDiag, ckDeltaE, pvRight, expRight, PVParam.β,
          Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hlog, hph]
      · rw [mul_comm (exp _), mul_assoc (s ^ _), mul_assoc (s ^ _), ← exp_add, ← exp_add]
        congr 2; ring
      · rw [mul_comm (exp _), mul_assoc (s ^ _), mul_assoc (s ^ _), ← exp_add, ← exp_add]
        congr 2; ring
  · -- Case 2: `π/2 < arg w ≤ π` ⇒ `Re w < 0`, `arg (I * w) = arg w - 3π/2 ∈ (-π, -π/2]`, `δ = δ_E`
    have hgt : π / 2 < arg w := lt_of_le_of_ne (le_of_not_gt hlt) him.symm
    have hre_neg : w.re < 0 := by
      rw [← norm_mul_cos_arg w]
      exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hw)
        (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith))
    have harg : arg (I * w) = arg w - 3 * π / 2 := by
      have hre : I * w = (‖w‖ : ℂ) * exp (((arg w - 3 * π / 2 : ℝ) : ℂ) * I) := by
        calc I * w = exp ((π / 2 : ℝ) * I) * ((‖w‖ : ℂ) * exp (arg w * I)) :=
              congr_arg₂ (· * ·) hI_exp (norm_mul_exp_arg_mul_I w).symm
          _ = (‖w‖ : ℂ) * (exp ((π / 2 : ℝ) * I) * exp (arg w * I)) := by ring
          _ = (‖w‖ : ℂ) * exp (((arg w - 3 * π / 2 : ℝ) : ℂ) * I) := by
              rw [← exp_add, show ((arg w - 3 * π / 2 : ℝ) : ℂ) * I =
                ((π / 2 : ℝ) : ℂ) * I + (arg w : ℂ) * I - 2 * π * I by push_cast; ring,
                exp_sub, exp_two_pi_mul_I, div_one]
      rw [hre, arg_ofReal_mul (norm_pos_iff.2 hw), arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith, by linarith⟩
    have hlog : log (I * w) = log w - (3 * π / 2 : ℝ) * I := by
      rw [log, log, hnorm, harg]; push_cast; ring
    have hdel : ckDelta q (I * w) = ckDeltaE q := by
      have himI : ¬ (0 < (I * w).im) := by simpa using not_lt.2 hre_neg.le
      rw [ckDelta, ite_eq_right (fun hc ↦ himI hc.1), ite_eq_right (fun hc ↦ himI hc.1)]
    have hlck : logCK w = log w := ite_eq_left (by linarith)
    rw [hdel, hlck]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ckLeft, ckDiag, ckDeltaE, pvRight, expRight, PVParam.β,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hlog, hph]
    · rw [mul_comm (exp _), mul_assoc (s ^ _), mul_assoc (s ^ _), ← exp_add, ← exp_add]
      congr 2; ring
    · rw [mul_comm (exp _), mul_assoc (s ^ _), mul_assoc (s ^ _), ← exp_add, ← exp_add]
      congr 2; ring

end ClaeysKrasovsky2015

/-! ### 5. Chapter 21 (3×3 Painlevé IV): `[WangZhu2025]` (Remark 21.5) -/

section WangZhu2025

/-- **Chapter 21 (`[WangZhu2025, Remark 21.5]` — Part 1, Exact scaling):**
For `t > 0`, `ζ = -(2 √t / (3 √3)) k` and `y = -(√3 x / (2 √t))` satisfy
`3 y ζ = k x`, `(27/4) ζ² = t k²`, and map the good Boussinesq phase to `p43Phase`. -/
theorem wangZhu_scaling {t : ℝ} (ht : 0 < t) (x k : ℂ) :
    let ζ : ℂ := -(2 * (Real.sqrt t : ℂ) / (3 * (Real.sqrt 3 : ℂ))) * k
    let y : ℂ := -((Real.sqrt 3 : ℂ) * x / (2 * (Real.sqrt t : ℂ)))
    3 * y * ζ = k * x ∧
    (27 / 4 : ℂ) * ζ ^ 2 = (t : ℂ) * k ^ 2 ∧
    ∀ i : Fin 3, p43Phase i y ζ = k * x * p43Lam i + (t : ℂ) * k ^ 2 * p43Lam i ^ 2 := by
  have hst : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hst2 : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt ht.le]
  have hs32 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := sqrt_three_sq
  have h1 : 3 * (-((Real.sqrt 3 : ℂ) * x / (2 * (Real.sqrt t : ℂ)))) *
      (-(2 * (Real.sqrt t : ℂ) / (3 * (Real.sqrt 3 : ℂ))) * k) = k * x := by
    field_simp [hst, hs3]
  have h2 : (27 / 4 : ℂ) *
      (-(2 * (Real.sqrt t : ℂ) / (3 * (Real.sqrt 3 : ℂ))) * k) ^ 2 = (t : ℂ) * k ^ 2 := by
    have hsq : (-(2 * (Real.sqrt t : ℂ) / (3 * (Real.sqrt 3 : ℂ))) * k) ^ 2 =
        4 * (Real.sqrt t : ℂ) ^ 2 / (9 * (Real.sqrt 3 : ℂ) ^ 2) * k ^ 2 := by ring
    rw [hsq, hst2, hs32]; ring
  exact ⟨h1, h2, fun i ↦ by dsimp only [p43Phase]; rw [h1, h2]⟩

/-- **Chapter 21 (`[WangZhu2025, Remark 21.5]` — Part 2, Parameter conversion):**
Wang–Zhu's Painlevé IV parameters `(a, b)` convert to canonical `(α_IV, β_IV)` via
`α_IV = 2a - b/2`, `β_IV = -b²/2`. At `(a, b) = (-1/6, -2/3)` this yields `(0, -2/9)`,
and Wang–Zhu's ODE `(1.8)` is identically equivalent to canonical `P_IV(α_IV, β_IV)`. -/
theorem wangZhu_param_conversion :
    let αIV : ℂ → ℂ → ℂ := fun a b ↦ 2 * a - b / 2
    let βIV : ℂ → ℂ := fun b ↦ -(b ^ 2 / 2)
    αIV (-(1 / 6)) (-(2 / 3)) = 0 ∧ βIV (-(2 / 3)) = -(2 / 9) ∧
    ∀ (a b y P P' P'' : ℂ), P ≠ 0 →
      (P'' = P' ^ 2 / (2 * P) + 3 / 2 * P ^ 3 + 4 * y * P ^ 2 +
          2 * (y ^ 2 - αIV a b) * P + βIV b / P ↔
       P'' = P' ^ 2 / (2 * P) + 3 / 2 * P ^ 3 + 4 * y * P ^ 2 +
          (2 * y ^ 2 - 4 * a + b) * P - b ^ 2 / (2 * P)) := by
  refine ⟨by norm_num, by norm_num, fun a b y P P' P'' hP ↦ ?_⟩
  have h1 : 2 * (y ^ 2 - (2 * a - b / 2)) * P + -(b ^ 2 / 2) / P =
      (2 * y ^ 2 - 4 * a + b) * P - b ^ 2 / (2 * P) := by
    field_simp [hP]; ring
  constructor <;> intro h <;> rw [h] <;> linear_combination h1

/-- Direct corollary: any `IsP43Family` yields a solution `P = p43P` of Wang–Zhu's `(1.8)` with
`(a, b) = (-1/6, -2/3)`. -/
theorem wangZhu_painleveIV {s₁ s₂ s₃ s₄ y : ℂ} {U : Set ℂ} {N : ℕ}
    {Ψ : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ} {C : ℕ → ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : IsP43Family s₁ s₂ s₃ s₄ U (N + 2) Ψ C) (hy : y ∈ U) {P : ℂ → ℂ}
    (hP : P = p43P (fun y ↦ C 1 y 2 0) fun y ↦ C 1 y 2 1) (h0 : P y ≠ 0) :
    let a : ℂ := -(1 / 6)
    let b : ℂ := -(2 / 3)
    deriv (deriv P) y = deriv P y ^ 2 / (2 * P y) + 3 / 2 * P y ^ 3 + 4 * y * P y ^ 2 +
      (2 * y ^ 2 - 4 * a + b) * P y - b ^ 2 / (2 * P y) := by
  have hp := h.painleveIV hy hP h0
  dsimp only
  rw [hp]
  field_simp [h0]
  ring

/-- Helper: `π`-rotation shifts the six rays of `piiAngle` by `3 (mod 6)`. -/
theorem p43_dir_pi_rot (k : Fin 6) :
    (Ray.ofAngle (piiAngle (k + 3))).dir = (-1 : ℂ) * (Ray.ofAngle (piiAngle k)).dir := by
  have key : ∀ a b : ℝ, (b = a + π ∨ b = a - π) →
      (Ray.ofAngle b).dir = (-1 : ℂ) * (Ray.ofAngle a).dir := by
    intro a b h
    rw [Ray.dir_ofAngle, Ray.dir_ofAngle]
    rcases h with rfl | rfl
    · rw [show ((a + π : ℝ) : ℂ) * I = a * I + π * I by push_cast; ring, exp_add, exp_pi_mul_I]
      ring
    · rw [show ((a - π : ℝ) : ℂ) * I = a * I - π * I by push_cast; ring, exp_sub, exp_pi_mul_I]
      ring
  refine key _ _ ?_
  fin_cases k
  · left; change π / 6 = -(5 * π / 6) + π; ring
  · left; change π / 2 = -(π / 2) + π; ring
  · left; change 5 * π / 6 = -(π / 6) + π; ring
  · right; change -(5 * π / 6) = π / 6 - π; ring
  · right; change -(π / 2) = π / 2 - π; ring
  · right; change -(π / 6) = 5 * π / 6 - π; ring

theorem p43_pi_rot_mem {ζ : ℂ} (hζ : ζ ∈ offRays piiAngle 0) : -ζ ∈ offRays piiAngle 0 := by
  rw [← p43Data_contour (s₁ := 0) (s₂ := 0) (s₃ := 0) (s₄ := 0)] at hζ ⊢
  intro h
  refine hζ ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  refine mem_iUnion.2 ⟨k + 3, ?_⟩
  have h1 := p43_dir_pi_rot (k + 3)
  rw [show k + 3 + 3 = k by omega] at h1
  have e : (ζ - (Ray.ofAngle (piiAngle (k + 3))).base) * conj (Ray.ofAngle (piiAngle (k + 3))).dir =
      (-ζ - (Ray.ofAngle (piiAngle k)).base) * conj (Ray.ofAngle (piiAngle k)).dir := by
    rw [h1, map_mul, map_neg, map_one, Ray.base_ofAngle, Ray.base_ofAngle]; ring
  change 0 ≤ ((ζ - (Ray.ofAngle (piiAngle (k + 3))).base) *
    conj (Ray.ofAngle (piiAngle (k + 3))).dir).re ∧
    ((ζ - (Ray.ofAngle (piiAngle (k + 3))).base) *
      conj (Ray.ofAngle (piiAngle (k + 3))).dir).im = 0
  rw [e]; exact hk

/-- Jump permutation under `π`-rotation: shifting `k ↦ k + 3 (mod 6)` swaps
`(s₁, s₂, s₃, s₄) ↦ (s₄, s₃, s₂, s₁)`. -/
theorem p43Jump_pi_rot (s₁ s₂ s₃ s₄ : ℂ) (k : Fin 6) :
    p43Jump s₄ s₃ s₂ s₁ k = p43Jump s₁ s₂ s₃ s₄ (k + 3) := by
  fin_cases k <;> rfl

/-- Phase invariance under `(ζ, y) ↦ (-ζ, -y)`: `p43Phase i (-y) (-ζ) = p43Phase i y ζ`. -/
theorem p43Phase_neg (i : Fin 3) (y ζ : ℂ) : p43Phase i (-y) (-ζ) = p43Phase i y ζ := by
  simp only [p43Phase]; ring

/-- **Chapter 21 (`[WangZhu2025, Remark 21.5]` — Part 3, Exact `π`-rotation symmetry):**
If `Ψ` solves `p43RHP s₁ s₂ s₃ s₄ (-y)`, then `ζ ↦ Ψ (-ζ)` solves `p43RHP s₄ s₃ s₂ s₁ y`.
Hence by uniqueness, `Ψ(-ζ; -y; s₁, s₂, s₃, s₄) = Ψ(ζ; y; s₄, s₃, s₂, s₁)`! -/
theorem wangZhu_pi_rotation {s₁ s₂ s₃ s₄ y : ℂ} {Ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (p43RHP s₁ s₂ s₃ s₄ (-y)).IsSolution Ψ) :
    (p43RHP s₄ s₃ s₂ s₁ y).IsSolution fun ζ ↦ Ψ (-ζ) := by
  have hc : (-1 : ℂ) * conj (-1 : ℂ) = 1 := by simp
  have hrot := h.comp_rot (R' := p43RHP s₄ s₃ s₂ s₁ y) hc (fun k ↦ k + 3)
    (fun _ ↦ rfl) (fun _ ↦ rfl) p43_dir_pi_rot
    (fun z hz ↦ by
      rw [p43RHP, p43Data_contour] at hz ⊢
      simpa using p43_pi_rot_mem hz)
    (A := 1) (A' := 1) (Matrix.mul_one 1)
    (fun k _ ↦ by
      change p43Jump s₄ s₃ s₂ s₁ k = 1 * p43Jump s₁ s₂ s₃ s₄ (k + 3) * 1
      rw [Matrix.one_mul, Matrix.mul_one, p43Jump_pi_rot])
    (fun _ ↦ by simp [p43RHP])
    (fun z ↦ by
      simp only [p43RHP, Matrix.one_mul, Matrix.mul_one, neg_one_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [p43Gauge, p43Phase_neg])
    (fun _ ↦ by simp [p43RHP]) rfl
    (by
      have ht : Tendsto (fun z : ℂ ↦ -z) (𝓝[offRays piiAngle 0] 0) (𝓝[offRays piiAngle 0] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨by
          simpa using (continuous_neg.continuousAt (x := (0 : ℂ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := offRays piiAngle 0)), by
          filter_upwards [self_mem_nhdsWithin] with w hw using p43_pi_rot_mem hw⟩
      have hloc := h.localBehavior.comp_tendsto ht
      change (fun z ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) * Ψ (-1 * z) * 1) =O[𝓝[offRays piiAngle 0] 0]
        fun _ ↦ (1 : ℝ)
      refine hloc.congr_left fun z ↦ ?_
      simp [Function.comp_apply])
  have heq : (fun z ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) * Ψ (-1 * z) * 1) = fun ζ ↦ Ψ (-ζ) := by
    ext ζ i j; simp
  rwa [heq] at hrot

/-- **Chapter 21 (`[WangZhu2025, Remark 21.5]`):** Uniqueness form of the `π`-rotation symmetry
and Stokes-data map `(r₂(0), -conj r₂(0), -r₁(0), conj r₁(0)) ↦ (conj r₁(0), -r₁(0), -conj r₂(0),
r₂(0))` explaining the difference between the chapter's `(s₁, s₃) = (r₂(0), -r₁(0))` and
Wang–Zhu's `(conj r₁(0), -conj r₂(0))`. -/
theorem wangZhu_stokes_pi_rotation {r₁ r₂ y : ℂ}
    {Ψ₁ Ψ₂ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h₁ : (p43RHP r₂ (-conj r₂) (-r₁) (conj r₁) (-y)).IsSolution Ψ₁)
    (h₂ : (p43RHP (conj r₁) (-r₁) (-conj r₂) r₂ y).IsSolution Ψ₂)
    {ζ : ℂ} (hζ : ζ ∈ offRays piiAngle 0) :
    Ψ₁ (-ζ) = Ψ₂ ζ :=
  p43_unique (wangZhu_pi_rotation h₁) h₂ hζ

end WangZhu2025

end RiemannHilbert
