module

public import LocalParametrices.RiemannHilbert.Gauge
public import LocalParametrices.Model.Bessel
public import LocalParametrices.Model.ConfluentCHSolution
public import LocalParametrices.Model.Hypergeometric
public import LocalParametrices.Model.GeneralMeijerMuttalibBorodin
public import LocalParametrices.Model.PainleveIIIEquation
public import LocalParametrices.Model.HardEdgePearceyTheorem

/-!
# Primary-paper change-of-variables equivalences (Part A: Chapters 2, 4, 6, 7, 8, 9)

Exact matrix gauge, coordinate-change, and boundary-value equivalences matching the primary
literature normalizations recorded in the chapter remarks:

1. **Chapter 2 (Bessel)** — `[Vanlessen2007, Section 3.7, (3.80)-(3.82)]`:
   `Ψ_Vanlessen(ζ; α) = σ₃ Ψ(ζ; α) σ₃` solves the outward 3-ray Vanlessen RHP with unit
   determinant and uniqueness.
2. **Chapter 4 (Confluent Hypergeometric)** — `[DIK2011, Section 4.2]`,
   `[ItsKrasovsky2008, Section 4.3]`, `[FMS2011, Section 2.6]`:
   exact jump, determinant, and asymptotic transformation under `ζ_DIK = i ζ` with the
   sectorwise diagonal factor `e^{∓iπα σ₃}`, plus the `α = 0` specializations.
3. **Chapter 6 (Gauss Hypergeometric)** — `[ItsLisovyyProkhorov2018, Lemma 3.16]`:
   exact parameter map `σ = -θ_∞`, `θ_t = θ₁`, `r_i`, branch-cut transfer from `(-∞, 1]` to
   `[0, ∞)`, jumps, monodromy, and large-`ζ` normalization `(-ζ)^{σ σ₃}`.
4. **Chapter 7 (General Meijer-G)** — `[Molag2021, RH problem 5.12]`:
   exact 4-ray jump transformation on `ℝ ∪ iℝ` via `T_α` and `Q_±` for the Muttalib–Borodin
   specialization `ν = (α, 0, 1/r, …, (r-1)/r)` at `φ = π/2`.
5. **Chapter 8 (Hard-Edge Painlevé III)** — `[XuDaiZhao2014, Section 2]`:
   exact scaling `Ψ(ζ; s) = 2^{(1/2) σ₃} Ψ_XDZ(4ζ; 2s)`, coefficient relation
   `Ψ₁(s) = (1/4) 2^{(1/2) σ₃} C₁(2s) 2^{-(1/2) σ₃}`, `y(s) = r'(2s)`, and the rescaled
   Painlevé III ODE.
6. **Chapter 9 (Hard-Edge Pearcey)** — `[KMFW2011, RH problem 1.3]`:
   exact 6-sector inverse-transpose adjoint jump equivalence relating `Φ_{α+1}(ζ; -σ)^{-T}` to
   the 3-ray hard-edge Pearcey model `hpRHP`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate Matrix

namespace RiemannHilbert

/-! ### Shared helpers -/

/-- The Pauli matrix `σ₃ = diag(1, -1)`. -/
def litSigma3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem litSigma3_mul_self : litSigma3 * litSigma3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [litSigma3]

theorem det_litSigma3 : litSigma3.det = -1 := by
  simp [litSigma3, Matrix.det_fin_two]

private theorem litSigma3_conj_entries (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (litSigma3 * A * litSigma3) 0 0 = A 0 0 ∧
    (litSigma3 * A * litSigma3) 1 0 = -A 1 0 ∧
    (litSigma3 * A * litSigma3) 0 1 = -A 0 1 ∧
    (litSigma3 * A * litSigma3) 1 1 = A 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [litSigma3, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem sector_eventually_right {n : ℕ} {θ : Fin (n + 1) → ℝ} (h : IsSectorAngles θ)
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

private theorem sector_eventually_left {n : ℕ} {θ : Fin (n + 1) → ℝ} (h : IsSectorAngles θ)
    (k : Fin (n + 1)) {z : ℂ} (hz : z ∈ (Ray.ofAngle (θ k)).carrier) :
    ∀ᶠ w in 𝓝[(Ray.ofAngle (θ k)).left] z,
      w ≠ 0 ∧ arg w ∈ Ioo (sectorLo θ (k + 1)) (θ (k + 1)) := by
  induction k using Fin.lastCases with
  | last =>
    have hlast : Fin.last n + 1 = 0 := by
      ext; simp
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

private theorem log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) : log (-w) = log w - π * I := by
  rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hw]
  push_cast; ring

private theorem log_neg_of_im_neg {w : ℂ} (hw : w.im < 0) : log (-w) = log w + π * I := by
  rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hw]
  push_cast; ring

/-! ### 1. Chapter 2 (Bessel): `[Vanlessen2007]` -/

section Vanlessen2007

/-- Vanlessen's outward 3-ray Bessel jump matrices `σ₃ J_k σ₃`. -/
noncomputable def vanlessenBesselJump (α : ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; exp (π * α * I), 1], !![0, 1; -1, 0], !![1, 0; exp (-(π * α * I)), 1]]

/-- Conjugation by `σ₃` maps `besselJump α` to `vanlessenBesselJump α`. -/
theorem litSigma3_conj_besselJump (α : ℝ) (k : Fin 3) :
    litSigma3 * besselJump α k * litSigma3 = vanlessenBesselJump α k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [litSigma3, besselJump, vanlessenBesselJump]

/-- Vanlessen's left factor `σ₃ (2π ζ^{1/2})^{-σ₃/2} M₀ σ₃ = (2π ζ^{1/2})^{-σ₃/2} (σ₃ M₀ σ₃)`. -/
noncomputable def vanlessenBesselLeft (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  litSigma3 * besselLeft ζ * litSigma3

/-- Explicit form of `vanlessenBesselLeft ζ`: `M₀` is replaced by `(1/√2) !![1, -I; -I, 1]`. -/
theorem vanlessenBesselLeft_eq (ζ : ℂ) : vanlessenBesselLeft ζ =
    !![(2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ), 0;
      0, (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)] *
    ((Real.sqrt 2 : ℂ)⁻¹ • !![1, -I; -I, 1]) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [vanlessenBesselLeft, litSigma3, besselLeft, Matrix.mul_apply]

/-- Vanlessen's `ζ^{-1/2}` expansion coefficient `σ₃ Ψ₁(α) σ₃`. -/
noncomputable def vanlessenBesselPsiOne (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 16 : ℂ) • !![-(4 * (α : ℂ) ^ 2 + 1), 2 * I; 2 * I, 4 * (α : ℂ) ^ 2 + 1]

theorem litSigma3_conj_besselPsiOne (α : ℝ) :
    litSigma3 * besselPsiOne α * litSigma3 = vanlessenBesselPsiOne α := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [litSigma3, besselPsiOne, vanlessenBesselPsiOne]

/-- Vanlessen's outward 3-ray Bessel model RHP `[Vanlessen2007, (3.80)-(3.82)]`. -/
noncomputable def vanlessenBesselRHP (α : ℝ) : ModelRHP (Fin 2) (Fin 3) where
  ray k := Ray.ofAngle (besselAngle k)
  jump k _ := vanlessenBesselJump α k
  localBehavior := besselLocal α
  leftFactor := vanlessenBesselLeft
  rightFactor := besselRight
  expansion ζ := 1 + ζ ^ (-1 / 2 : ℂ) • vanlessenBesselPsiOne α
  decay := 1

/-- Vanlessen's Bessel parametrix `Ψ_Vanlessen(ζ; α) := σ₃ Ψ(ζ; α) σ₃`. -/
noncomputable def vanlessenBesselPsi (α : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  litSigma3 * besselPsi α ζ * litSigma3

private theorem besselLocal_conj_litSigma3 {α : ℝ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : besselLocal α Ψ) : besselLocal α fun ζ ↦ litSigma3 * Ψ ζ * litSigma3 := by
  refine ⟨fun hneg ↦ isBigO_const_mul_right (h.1 hneg),
    fun hzero ↦ isBigO_const_mul_right (h.2.1 hzero), fun hpos ↦ ?_⟩
  obtain ⟨hc0, hc1, hout⟩ := h.2.2 hpos
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, isBigO_const_mul_right hout⟩
  · fin_cases i
    · exact (hc0 0).congr_left fun ζ ↦ (litSigma3_conj_entries (Ψ ζ)).1.symm
    · exact (hc0 1).neg_left.congr_left fun ζ ↦ (litSigma3_conj_entries (Ψ ζ)).2.1.symm
  · fin_cases i
    · exact (hc1 0).neg_left.congr_left fun ζ ↦ (litSigma3_conj_entries (Ψ ζ)).2.2.1.symm
    · exact (hc1 1).congr_left fun ζ ↦ (litSigma3_conj_entries (Ψ ζ)).2.2.2.symm

/-- **Chapter 2 (`[Vanlessen2007]`):** `Ψ_Vanlessen = σ₃ Ψ σ₃` solves Vanlessen's outward 3-ray
Bessel model RHP. -/
theorem vanlessenBesselPsi_isSolution {α : ℝ} (hα : -1 < α) :
    (vanlessenBesselRHP α).IsSolution (vanlessenBesselPsi α) := by
  refine (besselPsi_isSolution hα).const_conj (M' := vanlessenBesselRHP α) rfl
    litSigma3 litSigma3 litSigma3_mul_self litSigma3_mul_self
    (fun k _ ↦ (litSigma3_conj_besselJump α k).symm)
    (fun _ ↦ rfl) (fun ζ ↦ ?_) (fun ζ ↦ ?_) rfl
    (besselLocal_conj_litSigma3 (besselPsi_isSolution hα).localBehavior)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [vanlessenBesselRHP, besselRHP, litSigma3, besselRight, Matrix.mul_apply]
  · simp only [vanlessenBesselRHP, besselRHP, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      litSigma3_mul_self, Matrix.mul_smul, Matrix.smul_mul, litSigma3_conj_besselPsiOne]

/-- **Chapter 2 (`[Vanlessen2007]`):** `det Ψ_Vanlessen(ζ; α) = 1` off the contour. -/
theorem vanlessenBesselPsi_det {α : ℝ} (hα : -1 < α) {ζ : ℂ}
    (hζ : ζ ∈ (vanlessenBesselRHP α).contourᶜ) : (vanlessenBesselPsi α ζ).det = 1 := by
  have h1 := (bessel_existsUnique hα).2.1 ζ hζ
  rw [vanlessenBesselPsi, Matrix.det_mul, Matrix.det_mul, det_litSigma3, h1]
  ring

/-- **Chapter 2 (`[Vanlessen2007]`):** `vanlessenBesselPsi α` is the unique solution of
`vanlessenBesselRHP α`. -/
theorem vanlessenBessel_unique {α : ℝ} (hα : -1 < α) {Φ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : (vanlessenBesselRHP α).IsSolution Φ) {ζ : ℂ}
    (hζ : ζ ∈ (vanlessenBesselRHP α).contourᶜ) : Φ ζ = vanlessenBesselPsi α ζ := by
  have hsol : (besselRHP α).IsSolution fun z ↦ litSigma3 * Φ z * litSigma3 := by
    refine hΦ.const_conj (M' := besselRHP α) rfl litSigma3 litSigma3 litSigma3_mul_self
      litSigma3_mul_self (fun k _ ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) rfl
      (besselLocal_conj_litSigma3 hΦ.localBehavior)
    · simp only [vanlessenBesselRHP, besselRHP, besselJumpData, ← litSigma3_conj_besselJump]
      simp only [Matrix.mul_assoc, litSigma3_mul_self, Matrix.mul_one]
      rw [← Matrix.mul_assoc litSigma3 litSigma3, litSigma3_mul_self, Matrix.one_mul]
    · simp only [vanlessenBesselRHP, besselRHP, vanlessenBesselLeft, Matrix.mul_assoc,
        litSigma3_mul_self, Matrix.mul_one]
      rw [← Matrix.mul_assoc litSigma3 litSigma3, litSigma3_mul_self, Matrix.one_mul]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [vanlessenBesselRHP, besselRHP, litSigma3, besselRight]
    · simp only [vanlessenBesselRHP, besselRHP, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        litSigma3_mul_self, Matrix.mul_smul, Matrix.smul_mul, ← litSigma3_conj_besselPsiOne]
      simp only [Matrix.mul_assoc, litSigma3_mul_self, Matrix.mul_one]
      rw [← Matrix.mul_assoc litSigma3 litSigma3, litSigma3_mul_self, Matrix.one_mul]
  have heq := (bessel_existsUnique hα).2.2 _ hsol ζ hζ
  calc Φ ζ = litSigma3 * (litSigma3 * Φ ζ * litSigma3) * litSigma3 := by
        simp only [Matrix.mul_assoc, litSigma3_mul_self, Matrix.mul_one]
        rw [← Matrix.mul_assoc litSigma3 litSigma3, litSigma3_mul_self, Matrix.one_mul]
    _ = vanlessenBesselPsi α ζ := by rw [heq]; rfl

end Vanlessen2007

/-! ### 2. Chapter 4 (Confluent Hypergeometric): `[DIK2011]`, `[ItsKrasovsky2008]`, `[FMS2011]` -/

section DIK2011

/-- The constant left diagonal matrix of `[DIK2011, Section 4.2]`:
`diag(e^{iπ(β + 3α/2)}, e^{-5πiα/2})`. -/
noncomputable def dikLeft (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (π * I * (β + 3 * α / 2)), 0; 0, exp (-(5 * π * I * α / 2))]

theorem det_dikLeft (α β : ℂ) : (dikLeft α β).det = exp (-(π * I * (α - β))) := by
  rw [dikLeft, Matrix.det_fin_two_of, mul_zero, sub_zero, ← exp_add]
  congr 1; ring

/-- The sectorwise right diagonal matrix `e^{∓iπα σ₃}` of Remark `rem:ch-alt-norm`:
`-` in `Ω₁, Ω₂, Ω₅, Ω₆` (`chSector ∈ {0, 1, 4, 5}`) and `+` in `Ω₃, Ω₄, Ω₇, Ω₈`
(`chSector ∈ {2, 3, 6, 7}`). -/
noncomputable def dikDiag (α : ℂ) (s : Fin 8) : Matrix (Fin 2) (Fin 2) ℂ :=
  if s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5 then
    !![exp (-(π * I * α)), 0; 0, exp (π * I * α)]
  else
    !![exp (π * I * α), 0; 0, exp (-(π * I * α))]

/-- The piecewise-constant right factor `H(ζ) = e^{∓iπα σ₃}`. -/
noncomputable def dikRightFactor (α : ℂ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dikDiag α (chSector ζ)

theorem det_dikDiag (α : ℂ) (s : Fin 8) : (dikDiag α s).det = 1 := by
  unfold dikDiag
  split_ifs <;> (rw [Matrix.det_fin_two_of, ← exp_add]; simp)

theorem dikDiag_mul_inv (α : ℂ) (s : Fin 8) :
    dikDiag α s * (dikDiag α s)⁻¹ = 1 := by
  rw [Matrix.mul_nonsing_inv]
  rw [det_dikDiag]; exact isUnit_one

/-- The `[DIK2011]` solution in the rotated spectral variable `w = i ζ` (so `ζ = -i w`):
`Ψ_DIK(i ζ) = dikLeft α β * chPsi α β ζ * dikRightFactor α ζ`. -/
noncomputable def dikPsi (α β w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dikLeft α β * chPsi α β (-I * w) * dikRightFactor α (-I * w)

theorem dikPsi_eval_I_mul (α β ζ : ℂ) :
    dikPsi α β (I * ζ) = dikLeft α β * chPsi α β ζ * dikRightFactor α ζ := by
  have h : -I * (I * ζ) = ζ := by linear_combination -ζ * I_sq
  rw [dikPsi, h]

/-- The 8 outward jump matrices in the `ζ`-plane after multiplying `chPsi` on the right by
`dikRightFactor α ζ` (order `Σ₅, Σ₆, Σ₇, Σ₈, Σ₁, Σ₂, Σ₃, Σ₄`). -/
noncomputable def dikOutwardJump (α β : ℂ) : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![chL (-exp (-(π * I * (2 * α + β)))), !![exp (π * I * α), 0; 0, exp (-(π * I * α))],
    chL (exp (π * I * (2 * α + β))), !![0, exp (-(π * I * β)); -exp (π * I * β), 0],
    chL (exp (π * I * (β - 2 * α))), !![exp (π * I * α), 0; 0, exp (-(π * I * α))],
    chL (-exp (π * I * (2 * α - β))), !![0, -exp (π * I * β); exp (-(π * I * β)), 0]]

/-- The 8 rotated rays `i Σ_k` in the `w = i ζ` plane, all oriented outward. -/
noncomputable def dikOutwardJumpData (α β : ℂ) : JumpData (Fin 2) (Fin 8) where
  ray k := ⟨0, I * (Ray.ofAngle (chAngle k)).dir, by simp [(Ray.ofAngle _).norm_dir]⟩
  jump k _ := dikOutwardJump α β k

/-- Algebraic conjugation identity on all 8 rays: `H_r⁻¹ J_k H_l = dikOutwardJump α β k`. -/
theorem dik_jump_matrix_eq (α β : ℂ) (k : Fin 8) :
    (dikDiag α k)⁻¹ * chJump α β k * dikDiag α (k + 1) = dikOutwardJump α β k := by
  have hinv : ∀ c : ℂ, (!![exp c, 0; 0, exp (-c)] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      !![exp (-c), 0; 0, exp c] := fun c ↦ by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [← exp_add]
  have hinv' : ∀ c : ℂ, (!![exp (-c), 0; 0, exp c] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      !![exp c, 0; 0, exp (-c)] := fun c ↦ by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [← exp_add]
  have hexp0 : ∀ x : ℂ, x = 0 → exp x = 1 := fun x hx ↦ by rw [hx, exp_zero]
  have hnegprod : ∀ a b c : ℂ, exp a * -exp b * exp c = -exp (a + b + c) := fun a b c ↦ by
    rw [mul_neg, neg_mul, ← exp_add, ← exp_add]
  fin_cases k <;>
    simp only [dikDiag, chJump, dikOutwardJump, chL, Fin.reduceFinMk, Fin.reduceEq,
      Fin.reduceAdd, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      or_true, or_false, ite_true, ite_false, hinv, hinv'] <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, hnegprod, ← exp_add] <;>
      first
        | exact hexp0 _ (by ring)
        | (apply congrArg exp; ring)
        | (apply congrArg (fun x : ℂ ↦ -exp x); ring))

/-- The intermediate `ζ`-plane jump data with outward jumps `dikOutwardJump`. -/
noncomputable def dikZetaJumpData (α β : ℂ) : JumpData (Fin 2) (Fin 8) where
  ray k := Ray.ofAngle (chAngle k)
  jump k _ := dikOutwardJump α β k

theorem dikZeta_hasJump {α β : ℂ} (h : CHParam α β) :
    (dikZetaJumpData α β).HasJump fun ζ ↦ dikLeft α β * chPsi α β ζ * dikRightFactor α ζ := by
  have h1 : (chJumpData α β).HasJump fun ζ ↦ dikLeft α β * chPsi α β ζ := by
    have h0 := (chPsi_isSolution h).hasJump.const_gauge (D' := chJumpData α β) rfl
      (dikLeft α β) 1 1 (Matrix.mul_one 1) (fun k z ↦ by simp [chRHP])
    simpa [Matrix.mul_one] using h0
  refine h1.mul_right_holo (D' := dikZetaJumpData α β) rfl fun k z hz _ ↦ ?_
  have hR : HasBoundaryValue (dikRightFactor α) (Ray.ofAngle (chAngle k)).right z
      (dikDiag α k) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [sector_eventually_right chAngle_isSectorAngles k hz] with w hw
    rw [dikRightFactor, chSector_eq k hw.2]
  have hL : HasBoundaryValue (dikRightFactor α) (Ray.ofAngle (chAngle k)).left z
      (dikDiag α (k + 1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [sector_eventually_left chAngle_isSectorAngles k hz] with w hw
    rw [dikRightFactor, chSector_eq (k + 1) hw.2]
  exact ⟨dikDiag α k, (dikDiag α k)⁻¹, dikDiag α (k + 1), dikDiag_mul_inv α k,
    hR, hL, (dik_jump_matrix_eq α β k).symm⟩

/-- **Chapter 4 (`[DIK2011]`):** `dikPsi α β` satisfies all 8 outward jump relations on `i Σ_k`. -/
theorem dikPsi_hasJump_outward {α β : ℂ} (h : CHParam α β) :
    (dikOutwardJumpData α β).HasJump (dikPsi α β) := by
  have hc : (-I : ℂ) ≠ 0 := neg_ne_zero.2 I_ne_zero
  have hnorm : ‖(-I : ℂ)‖ = 1 := by simp
  have haff := (dikZeta_hasJump h).comp_affine (D' := dikOutwardJumpData α β) (c := -I) (d := 0)
    hc id Function.surjective_id
    (fun k ↦ by simp [dikZetaJumpData, dikOutwardJumpData])
    (fun k ↦ by
      simp only [dikZetaJumpData, dikOutwardJumpData, id_eq, hnorm, ofReal_one, div_one]
      rw [← mul_assoc]
      have : -I * I = (1 : ℂ) := by linear_combination -I_sq
      rw [this, one_mul])
    1 1 1 (Matrix.mul_one 1) (fun k z ↦ by simp [dikZetaJumpData, dikOutwardJumpData])
  have heq : (fun z ↦ 1 * (dikLeft α β * chPsi α β (-I * z + 0) *
      dikRightFactor α (-I * z + 0)) * 1) = dikPsi α β := by
    ext z i j; simp [dikPsi]
  rwa [heq] at haff

/-- Reversing the three rays `Σ₃` (`k = 6`), `Σ₄` (`k = 7`), `Σ₅` (`k = 0`) as in `[DIK2011]`
inverts those three jump matrices to `L(e^{iπ(2α-β)})`, `!![0, e^{iπβ}; -e^{-iπβ}, 0]`,
and `L(e^{-iπ(2α+β)})`. -/
theorem dik_reversed_jumps (α β : ℂ) :
    dikOutwardJump α β 6 * chL (exp (π * I * (2 * α - β))) = 1 ∧
    dikOutwardJump α β 7 * !![0, exp (π * I * β); -exp (-(π * I * β)), 0] = 1 ∧
    dikOutwardJump α β 0 * chL (exp (-(π * I * (2 * α + β)))) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [dikOutwardJump, chL, ← exp_add])

/-- **Chapter 4 (`[DIK2011]`):** Exact determinant `det Ψ_DIK(w) = e^{-iπ(α - β)}`. -/
theorem dikPsi_det {α β : ℂ} (h : CHParam α β) {w : ℂ}
    (hw : -I * w ∈ (chRHP α β).contourᶜ) :
    (dikPsi α β w).det = exp (-(π * I * (α - β))) := by
  rw [dikPsi, Matrix.det_mul, Matrix.det_mul, det_dikLeft,
    ch_det_eq_one h.re_pos (chPsi_isSolution h) _ hw,
    dikRightFactor, det_dikDiag, mul_one, mul_one]

/-- **Chapter 4 (`[DIK2011]`):** Exact large-`ζ` asymptotic relation at `w = i ζ`. -/
theorem dikPsi_asymptotics {α β : ℂ} (h : CHParam α β) :
    (fun ζ ↦ (dikLeft α β)⁻¹ * dikPsi α β (I * ζ) *
      (chRight α β ζ * dikRightFactor α ζ)⁻¹ - 1)
      =O[(chRHP α β).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
  have hdetL : IsUnit (dikLeft α β).det := by rw [det_dikLeft]; exact (exp_ne_zero _).isUnit
  have hbig := (chPsi_isSolution h).isBigO
  refine hbig.congr_left fun ζ ↦ ?_
  have hdetR : IsUnit (dikRightFactor α ζ).det := by
    rw [dikRightFactor, det_dikDiag]; exact isUnit_one
  change (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * chPsi α β ζ * (chRight α β ζ)⁻¹ - 1 = _
  rw [inv_one, Matrix.one_mul, dikPsi_eval_I_mul, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (dikLeft α β)⁻¹ (dikLeft α β), Matrix.nonsing_inv_mul _ hdetL,
    Matrix.one_mul, ← Matrix.mul_assoc (dikRightFactor α ζ), Matrix.mul_nonsing_inv _ hdetR,
    Matrix.one_mul]

/-- **Chapter 4 (`[ItsKrasovsky2008, Section 4.3]`):** At `α = 0`, `dikRightFactor 0 ζ = 1` and
`dikLeft 0 β = diag(e^{iπβ}, 1)`, so `Ψ_DIK(i ζ; 0, β) = diag(e^{iπβ}, 1) Ψ(ζ; 0, β)`. -/
theorem dikPsi_itsKrasovsky (β ζ : ℂ) :
    dikPsi 0 β (I * ζ) = !![exp (π * I * β), 0; 0, 1] * chPsi 0 β ζ := by
  rw [dikPsi_eval_I_mul]
  have hR : dikRightFactor 0 ζ = 1 := by
    rw [dikRightFactor, dikDiag]
    split_ifs <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hL : dikLeft 0 β = !![exp (π * I * β), 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dikLeft]
  rw [hR, hL, Matrix.mul_one]

/-- **Chapter 4 (`[FMS2011, Section 2.6]`):** At `α = 0` with `c = e^{-iπβ}`, the pure-jump
parametrix `Ψ_FMS(w) = chPsi 0 β (-I * w)` has trivial jumps on `Σ₂` and `Σ₆` and jump matrices
expressed solely in terms of `c = e^{-iπβ}`. -/
theorem chJump_fms (β : ℂ) :
    let c := exp (-(π * I * β))
    chJump 0 β 1 = 1 ∧ chJump 0 β 5 = 1 ∧
    chJump 0 β 0 = chL (-c) ∧ chJump 0 β 2 = chL c⁻¹ ∧
    chJump 0 β 3 = !![0, c; -c⁻¹, 0] ∧ chJump 0 β 4 = chL c⁻¹ ∧
    chJump 0 β 6 = chL (-c) ∧ chJump 0 β 7 = !![0, -c⁻¹; c, 0] := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, rfl, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [chJump]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [chJump]
  · simp [chJump, exp_neg]
  · simp [chJump, exp_neg]
  · simp [chJump, exp_neg]
  · simp [chJump, exp_neg]

end DIK2011

/-! ### 3. Chapter 6 (Gauss Hypergeometric): `[ItsLisovyyProkhorov2018, Lemma 3.16]` -/

section ItsLisovyyProkhorov2018

namespace HGParam

variable (Q : HGParam)

/-- The sectorwise branch-cut transfer matrix `e^{±iπ θ_∞ σ₃}` (`+` for `Im ζ > 0`, `-` for
`Im ζ < 0`) turning `Ψ` into the interior parametrix `Φ^i` of `[ItsLisovyyProkhorov2018]`. -/
noncomputable def ilpShift (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if 0 < ζ.im then expDiag Q.θ (π * I) else expDiag Q.θ (-(π * I))

/-- The interior parametrix `Φ^i(ζ) = Ψ(ζ) e^{±iπ θ_∞ σ₃}` (`± Im ζ > 0`) of
`[ItsLisovyyProkhorov2018, Lemma 3.16]`. -/
noncomputable def ilpPhi (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Q.toData.hgSol ζ * Q.ilpShift ζ

/-- Exact inverse formula from Remark `rem:gh-ilp`:
`Ψ(ζ) = Φ^i(ζ) e^{∓iπ θ_∞ σ₃}` (`± Im ζ > 0`). -/
theorem hgSol_eq_ilpPhi_mul {ζ : ℂ} :
    Q.toData.hgSol ζ = Q.ilpPhi ζ *
      if 0 < ζ.im then expDiag Q.θ (-(π * I)) else expDiag Q.θ (π * I) := by
  rw [ilpPhi, ilpShift, Matrix.mul_assoc]
  split_ifs
  · rw [expDiag_mul_neg, Matrix.mul_one]
  · rw [← expDiag_add, neg_add_cancel, expDiag_zero, Matrix.mul_one]

/-- The ILP connection constant `r_i = 2 θ_∞ (2 θ_∞ - 1) / ((θ₁ + θ_∞)² - θ₀²) * p₁₂`. -/
noncomputable def ilpRi : ℂ :=
  (2 * Q.θ * (2 * Q.θ - 1)) / ((Q.θ₁ + Q.θ) ^ 2 - Q.θ₀ ^ 2) * pCoeff Q.θ₀ Q.θ₁ Q.θ

/-- **Chapter 6 (`[ItsLisovyyProkhorov2018, Lemma 3.16]`):** Under `σ = -θ_∞`, `θ_t = θ₁`,
`r_i` simplifies to the exact Gamma-ratio formula in `(σ, θ_t, θ₀)`. -/
theorem ilpRi_eq_gamma :
    let σ := -Q.θ
    let θ_t := Q.θ₁
    Q.ilpRi = Gamma (-2 * σ) / Gamma (2 * σ) *
      (Gamma (σ - θ_t - Q.θ₀) * Gamma (σ - θ_t + Q.θ₀) /
        (Gamma (-σ - θ_t - Q.θ₀) * Gamma (-σ - θ_t + Q.θ₀))) := by
  obtain ⟨n1, n2, n3, n4⟩ := Q.ne_int
  have z : ∀ {w : ℂ}, (∀ k : ℤ, w ≠ k) → w ≠ 0 := fun h ↦ by simpa using h 0
  have t1 : Q.θ ≠ 0 := fun h ↦ Q.two_θ 0 (by simp [h])
  have t2 : 1 - 2 * Q.θ ≠ 0 := fun h ↦ Q.two_θ 1 (by push_cast; linear_combination -h)
  have hden : (Q.θ₁ + Q.θ) ^ 2 - Q.θ₀ ^ 2 ≠ 0 := by
    have h1 : Q.θ + Q.θ₁ + Q.θ₀ ≠ 0 := z n1
    have h2 : Q.θ + Q.θ₁ - Q.θ₀ ≠ 0 := z n2
    intro h0
    apply h1
    have : (Q.θ + Q.θ₁ + Q.θ₀) * (Q.θ + Q.θ₁ - Q.θ₀) = 0 := by linear_combination h0
    exact (mul_eq_zero.1 this).resolve_right h2
  have g1 : Gamma (2 - 2 * Q.θ) = 2 * Q.θ * (2 * Q.θ - 1) * Gamma (-(2 * Q.θ)) := by
    rw [show 2 - 2 * Q.θ = (1 - 2 * Q.θ) + 1 by ring, Gamma_add_one _ t2,
      show 1 - 2 * Q.θ = -(2 * Q.θ) + 1 by ring, Gamma_add_one _ (z (neg_ne_int Q.two_θ))]
    ring
  have g2 : Gamma (1 - Q.θ - Q.θ₁ - Q.θ₀) =
      -(Q.θ + Q.θ₁ + Q.θ₀) * Gamma (-(Q.θ + Q.θ₁ + Q.θ₀)) := by
    rw [show 1 - Q.θ - Q.θ₁ - Q.θ₀ = -(Q.θ + Q.θ₁ + Q.θ₀) + 1 by ring,
      Gamma_add_one _ (z (neg_ne_int n1))]
  have g3 : Gamma (1 - Q.θ - Q.θ₁ + Q.θ₀) =
      -(Q.θ + Q.θ₁ - Q.θ₀) * Gamma (-(Q.θ + Q.θ₁ - Q.θ₀)) := by
    rw [show 1 - Q.θ - Q.θ₁ + Q.θ₀ = -(Q.θ + Q.θ₁ - Q.θ₀) + 1 by ring,
      Gamma_add_one _ (z (neg_ne_int n2))]
  have t2' : 2 * Q.θ - 1 ≠ 0 := fun h ↦ t2 (by linear_combination -h)
  have hgn1 := Gamma_ne_zero_of_int (neg_ne_int Q.two_θ)
  have hgn3 := Gamma_ne_zero_of_int n3
  have hgn4 := Gamma_ne_zero_of_int n4
  dsimp only
  rw [ilpRi, pCoeff, g1, g2, g3]
  have e1 : -2 * -Q.θ = 2 * Q.θ := by ring
  have e2 : 2 * -Q.θ = -(2 * Q.θ) := by ring
  have e3 : -Q.θ - Q.θ₁ - Q.θ₀ = -(Q.θ + Q.θ₁ + Q.θ₀) := by ring
  have e4 : -Q.θ - Q.θ₁ + Q.θ₀ = -(Q.θ + Q.θ₁ - Q.θ₀) := by ring
  have e5 : - -Q.θ - Q.θ₁ - Q.θ₀ = Q.θ - Q.θ₁ - Q.θ₀ := by ring
  have e6 : - -Q.θ - Q.θ₁ + Q.θ₀ = Q.θ - Q.θ₁ + Q.θ₀ := by ring
  rw [e1, e2, e3, e4, e5, e6]
  field_simp [t1, t2', hden, hgn1, hgn3, hgn4]
  ring

/-- The jump matrix of `Φ^i` on `(0, 1)` (oriented `0 → 1`, `+` = upper, `-` = lower):
`M_1^{ILP} = e^{iπ θ_∞ σ₃} M₁ e^{iπ θ_∞ σ₃}`. -/
noncomputable def ilpM1 : Matrix (Fin 2) (Fin 2) ℂ :=
  expDiag Q.θ (π * I) * Q.M₁ * expDiag Q.θ (π * I)

/-- The cyclic monodromy relation for the transformed ILP jump matrices:
`M_1^{ILP} * (e^{-iπ θ_∞ σ₃} M₀ e^{iπ θ_∞ σ₃}) = 1` (i.e. `M_1^{ILP}` is conjugate to `M₀⁻¹`). -/
theorem ilp_monodromy_relation :
    Q.ilpM1 * (expDiag Q.θ (-(π * I)) * Q.M₀ * expDiag Q.θ (π * I)) = 1 := by
  have h2 : expDiag Q.θ (π * I) * expDiag Q.θ (-(π * I)) = 1 := expDiag_mul_neg Q.θ (π * I)
  have h3 : Q.M₁ * Q.M₀ = Q.MInf⁻¹ := by
    have hm := Q.MInf_mul_M₁_mul_M₀
    have hinv : Q.MInf⁻¹ * Q.MInf = 1 := by
      rw [MInf, expDiag_inv, ← expDiag_add]; simp [expDiag_zero]
    calc Q.M₁ * Q.M₀ = Q.MInf⁻¹ * (Q.MInf * Q.M₁ * Q.M₀) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q.MInf⁻¹ Q.MInf, hinv,
            Matrix.one_mul]
      _ = Q.MInf⁻¹ := by rw [hm, Matrix.mul_one]
  calc Q.ilpM1 * (expDiag Q.θ (-(π * I)) * Q.M₀ * expDiag Q.θ (π * I))
      = expDiag Q.θ (π * I) * (Q.M₁ * Q.M₀) * expDiag Q.θ (π * I) := by
        rw [ilpM1]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (expDiag Q.θ (π * I)) (expDiag Q.θ (-(π * I))), h2, Matrix.one_mul]
    _ = expDiag Q.θ (π * I) * Q.MInf⁻¹ * expDiag Q.θ (π * I) := by rw [h3]
    _ = 1 := by
        rw [MInf, expDiag_inv, ← expDiag_add, ← expDiag_add]
        have : π * I + -(2 * π * I) + π * I = 0 := by ring
        rw [this, expDiag_zero]

/-- **Chapter 6 (`[ItsLisovyyProkhorov2018, Lemma 3.16]`):** `Φ^i` has trivial jump across
`(-∞, 0)` (removing the negative-real branch cut). -/
theorem ilpPhi_no_jump_neg {x : ℝ} (hx : x < 0) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      HasBoundaryValue Q.ilpPhi {z | 0 < z.im} (x : ℂ) A ∧
      HasBoundaryValue Q.ilpPhi {z | z.im < 0} (x : ℂ) A := by
  have hjump := Q.hgSol_isSolution.hasJump 1 (x : ℂ)
    (by rw [hgRHP]; exact mem_leftRay.2 ⟨by simpa using hx, by simp⟩)
    (by rw [hgRHP_basePoints]; simp [hx.ne, (hx.trans one_pos).ne])
  change ∃ A, HasBoundaryValue Q.toData.hgSol (leftRay 0).right (x : ℂ) A ∧
    HasBoundaryValue Q.toData.hgSol (leftRay 0).left (x : ℂ) (A * Q.MInf) at hjump
  rw [leftRay_right, leftRay_left] at hjump
  obtain ⟨A, hU, hL⟩ := hjump
  refine ⟨A * expDiag Q.θ (π * I), ?_, ?_⟩
  · refine (hU.mul_const (expDiag Q.θ (π * I))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [ilpPhi, ilpShift, hw]
  · have hmul : A * Q.MInf * expDiag Q.θ (-(π * I)) = A * expDiag Q.θ (π * I) := by
      rw [Matrix.mul_assoc, MInf, ← expDiag_add]; congr 2; ring
    rw [← hmul]
    refine (hL.mul_const (expDiag Q.θ (-(π * I)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hnot : ¬ (0 < w.im) := not_lt.2 (le_of_lt hw)
    simp [ilpPhi, ilpShift, hnot]

/-- **Chapter 6 (`[ItsLisovyyProkhorov2018, Lemma 3.16]`):** On `(0, 1)` (oriented `0 → 1`,
`+` = upper, `-` = lower), `Φ^i_+ = Φ^i_- (e^{iπ θ_∞ σ₃} M₁ e^{iπ θ_∞ σ₃})`. -/
theorem ilpPhi_jump_segment {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
      HasBoundaryValue Q.ilpPhi {z | z.im < 0} (x : ℂ) B ∧
      HasBoundaryValue Q.ilpPhi {z | 0 < z.im} (x : ℂ) (B * Q.ilpM1) := by
  have hjump := Q.hgSol_isSolution.hasJump 0 (x : ℂ)
    (by rw [hgRHP]; exact mem_leftRay.2 ⟨by simpa using h1, by simp⟩)
    (by rw [hgRHP_basePoints]; simp [h0.ne', h1.ne])
  change ∃ A, HasBoundaryValue Q.toData.hgSol (leftRay 1).right (x : ℂ) A ∧
    HasBoundaryValue Q.toData.hgSol (leftRay 1).left (x : ℂ)
      (A * if (0 : Fin 2) = 0 ∧ 0 < (x : ℂ).re then Q.M₁⁻¹ else Q.MInf) at hjump
  rw [leftRay_right, leftRay_left, ofReal_re, ite_eq_left ⟨rfl, h0⟩] at hjump
  obtain ⟨A, hU, hL⟩ := hjump
  have hM1u : IsUnit Q.M₁.det := by rw [Q.det_M₁]; exact isUnit_one
  refine ⟨A * Q.M₁⁻¹ * expDiag Q.θ (-(π * I)), ?_, ?_⟩
  · refine (hL.mul_const (expDiag Q.θ (-(π * I)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hnot : ¬ (0 < w.im) := not_lt.2 (le_of_lt hw)
    simp [ilpPhi, ilpShift, hnot]
  · have hmul : A * Q.M₁⁻¹ * expDiag Q.θ (-(π * I)) * Q.ilpM1 = A * expDiag Q.θ (π * I) := by
      rw [ilpM1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (expDiag Q.θ (-(π * I))), ← expDiag_add, neg_add_cancel, expDiag_zero,
        Matrix.one_mul, ← Matrix.mul_assoc Q.M₁⁻¹, Matrix.nonsing_inv_mul _ hM1u, Matrix.one_mul]
    rw [hmul]
    refine (hU.mul_const (expDiag Q.θ (π * I))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [ilpPhi, ilpShift, hw]

/-- **Chapter 6 (`[ItsLisovyyProkhorov2018, Lemma 3.16]`):** On `(1, +∞)` (oriented `1 → +∞`,
`+` = upper, `-` = lower), `Φ^i_+ = Φ^i_- M_∞`. -/
theorem ilpPhi_jump_pos {x : ℝ} (hx : 1 < x) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
      HasBoundaryValue Q.ilpPhi {z | z.im < 0} (x : ℂ) B ∧
      HasBoundaryValue Q.ilpPhi {z | 0 < z.im} (x : ℂ) (B * Q.MInf) := by
  have hmem : (x : ℂ) ∈ hgDomain := mem_hgDomain.2 (Or.inl (by simpa using hx))
  have hcont : ContinuousAt Q.toData.hgSol (x : ℂ) :=
    (Q.toData.hasDerivAt_hgSol hmem).differentiableAt.continuousAt
  refine ⟨Q.toData.hgSol x * expDiag Q.θ (-(π * I)), ?_, ?_⟩
  · refine ((hcont.tendsto.mono_left nhdsWithin_le_nhds).mul_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hnot : ¬ (0 < w.im) := not_lt.2 (le_of_lt hw)
    simp [ilpPhi, ilpShift, hnot]
  · have hmul : Q.toData.hgSol x * expDiag Q.θ (-(π * I)) * Q.MInf =
        Q.toData.hgSol x * expDiag Q.θ (π * I) := by
      rw [Matrix.mul_assoc, MInf, ← expDiag_add]; congr 2; ring
    rw [hmul]
    refine ((hcont.tendsto.mono_left nhdsWithin_le_nhds).mul_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [ilpPhi, ilpShift, hw]

/-- Exact asymptotic factor identity: `(-ζ)^{σ σ₃} = ζ^{-θ_∞ σ₃} e^{±iπ θ_∞ σ₃}` for `± Im ζ > 0`
(with `σ = -θ_∞`). -/
theorem expDiag_neg_log_eq_ilp {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    expDiag (-Q.θ) (log (-ζ)) = expDiag Q.θ (-log ζ) * Q.ilpShift ζ := by
  rw [ilpShift]
  rcases hζ.lt_or_gt with hi | hi
  · rw [ite_eq_right (not_lt.2 hi.le), ← expDiag_add, log_neg_of_im_neg hi, expDiag, expDiag]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> (congr 1; ring)
  · rw [ite_eq_left hi, ← expDiag_add, log_neg_of_im_pos hi, expDiag, expDiag]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> (congr 1; ring)

/-- **Chapter 6 (`[ItsLisovyyProkhorov2018, Lemma 3.16]`):** `Φ^i(ζ) (-ζ)^{-σ σ₃} =
1 + ζ⁻¹ Ψ₁ + O(ζ⁻²)` off `ℝ` as `ζ → ∞` (with `σ = -θ_∞`). -/
theorem ilpPhi_asymptotics :
    (fun ζ ↦ Q.ilpPhi ζ * (expDiag (-Q.θ) (log (-ζ)))⁻¹ - (1 + ζ⁻¹ • Q.coeffOne))
      =O[cobounded ℂ ⊓ 𝓟 {ζ : ℂ | ζ.im ≠ 0}] fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
  have hle : cobounded ℂ ⊓ 𝓟 {ζ : ℂ | ζ.im ≠ 0} ≤ Q.hgRHP.atInfinity := by
    refine inf_le_inf_left _ (principal_mono.2 fun ζ hζ ↦ ?_)
    rw [hgRHP_contour, compl_compl]
    exact hgDomain_of_im hζ
  refine (Q.hgSol_isSolution.isBigO.mono hle).congr' ?_ .rfl
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
  simp only [hgRHP, inv_one, Matrix.one_mul]
  rw [ilpPhi, Q.expDiag_neg_log_eq_ilp hζ, Matrix.mul_inv_rev, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Q.ilpShift ζ)]
  have hdet : IsUnit (Q.ilpShift ζ).det := by
    rw [ilpShift]; split_ifs <;> (rw [det_expDiag]; exact isUnit_one)
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

end HGParam

end ItsLisovyyProkhorov2018

/-! ### 4. Chapter 7 (General Meijer-G): `[Molag2021, RH problem 5.12]` -/

section Molag2021

variable (r : ℕ)

/-- The lower-triangular binomial matrix `(T_α)_{jl} = C(j, l) (-α)^{j - l}` (`l ≤ j`). -/
noncomputable def molagT (α : ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun j l ↦ if (l : ℕ) ≤ (j : ℕ) then (Nat.choose j l : ℂ) * (-(α : ℂ)) ^ ((j : ℕ) - l)
    else 0

theorem det_molagT (α : ℝ) : (molagT r α).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun j _ ↦ ?_
    simp [molagT]
  · intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [molagT, Matrix.of_apply, ite_eq_right (not_le.2 hlt)]

/-- The row index `row_r(j) = k_{j+1} + r/2 ∈ {0, …, r}` in `[Molag2021, Remark rem:gmg-molag]`:
even `j = 2m` maps to `r - m`, odd `j = 2m + 1` maps to `m`. -/
def molagRow (j : Fin (r + 1)) : Fin (r + 1) :=
  if (j : ℕ) % 2 = 0 then ⟨r - (j : ℕ) / 2, by omega⟩
  else ⟨(j : ℕ) / 2, by omega⟩

/-- The inverse of `molagRow r`: maps `i` back to `2 * (r - i)` or `2 * i + 1`. -/
def molagRowInv (i : Fin (r + 1)) : Fin (r + 1) :=
  if h : 2 * (i : ℕ) < r then ⟨2 * (i : ℕ) + 1, by omega⟩
  else ⟨2 * (r - (i : ℕ)), by have := i.isLt; omega⟩

theorem molagRow_leftInv (j : Fin (r + 1)) : molagRowInv r (molagRow r j) = j := by
  have hj := j.isLt
  unfold molagRow
  by_cases he : (j : ℕ) % 2 = 0
  · rw [ite_eq_left he]; unfold molagRowInv; rw [dite_eq_right (by dsimp; omega)]
    ext; dsimp; omega
  · rw [ite_eq_right he]; unfold molagRowInv; rw [dite_eq_left (by dsimp; omega)]
    ext; dsimp; omega

theorem molagRow_rightInv (i : Fin (r + 1)) : molagRow r (molagRowInv r i) = i := by
  have hi := i.isLt
  unfold molagRowInv
  by_cases hlt : 2 * (i : ℕ) < r
  · rw [dite_eq_left hlt]; unfold molagRow; rw [ite_eq_right (by dsimp; omega)]
    ext; dsimp; omega
  · rw [dite_eq_right hlt]; unfold molagRow; rw [ite_eq_left (by dsimp; omega)]
    ext; dsimp; omega

/-- `molagRow r` as an equivalence on `Fin (r + 1)`. -/
def molagPerm : Equiv.Perm (Fin (r + 1)) where
  toFun := molagRow r
  invFun := molagRowInv r
  left_inv := molagRow_leftInv r
  right_inv := molagRow_rightInv r

/-- The half-integer shift `k_{j+1} = (-1)^j (r/2 - ⌊j/2⌋) = row_r(j) - r/2`. -/
noncomputable def molagK (j : Fin (r + 1)) : ℝ :=
  ((molagRow r j : ℕ) : ℝ) - (r : ℝ) / 2

theorem molagK_eq (j : Fin (r + 1)) :
    molagK r j = (-1 : ℝ) ^ (j : ℕ) * ((r : ℝ) / 2 - ((j : ℕ) / 2 : ℕ)) := by
  unfold molagK molagRow
  by_cases he : (j : ℕ) % 2 = 0
  · rw [ite_eq_left he, Even.neg_one_pow (Nat.even_iff.2 he), one_mul]
    have hle : (j : ℕ) / 2 ≤ r := by omega
    rw [Nat.cast_sub hle]; ring
  · rw [ite_eq_right he, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
    ring

/-- The diagonal entry of `Q_+` in column `j`:
`(-1)^{r j} exp(2πi ((r - 1)/(2r) + γ) k_{j+1})` with `γ = meijerShift (muttalibBorodin r α)`. -/
noncomputable def molagQEntry (α : ℝ) (j : Fin (r + 1)) : ℂ :=
  (-1 : ℂ) ^ (r * (j : ℕ)) *
    exp (2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) + meijerShift (muttalibBorodin r α)) *
      molagK r j)

theorem molagQEntry_ne_zero (α : ℝ) (j : Fin (r + 1)) : molagQEntry r α j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (exp_ne_zero _)

/-- The monomial matrix `Q_+` of Remark `rem:gmg-molag`. -/
noncomputable def molagQPlus (α : ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun i j ↦ if i = molagRow r j then molagQEntry r α j else 0

/-- The explicit inverse of `Q_+`. -/
noncomputable def molagQPlusInv (α : ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun j i ↦ if i = molagRow r j then (molagQEntry r α j)⁻¹ else 0

theorem molagQPlus_mul_inv (α : ℝ) : molagQPlus r α * molagQPlusInv r α = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [molagQPlus, molagQPlusInv, Matrix.of_apply]
  rw [Finset.sum_eq_single (molagRowInv r i)]
  · rw [molagRow_rightInv, ite_eq_left rfl]
    by_cases h : i = k
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, mul_inv_cancel₀ (molagQEntry_ne_zero r α _)]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  · intro j _ hj
    have hne : i ≠ molagRow r j := fun he ↦ hj (by rw [he, molagRow_leftInv])
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem molagQPlusInv_mul (α : ℝ) : molagQPlusInv r α * molagQPlus r α = 1 := by
  ext j l
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [molagQPlus, molagQPlusInv, Matrix.of_apply]
  rw [Finset.sum_eq_single (molagRow r j)]
  · rw [ite_eq_left rfl]
    by_cases h : j = l
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ (molagQEntry_ne_zero r α _)]
    · have hne : molagRow r j ≠ molagRow r l := fun he ↦
        h ((molagPerm r).injective he)
      rw [ite_eq_right hne, ite_eq_right h, mul_zero]
  · intro i _ hi
    rw [ite_eq_right hi, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The block-diagonal symplectic matrix `B = ⊕ [[0, -1], [1, 0]]` (with last `1×1` block `1` if
`r` is even) relating `Q_- = Q_+ B`. -/
def molagBlock : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun i j ↦
    if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then -1
    else if (i : ℕ) % 2 = 1 ∧ (j : ℕ) + 1 = (i : ℕ) then 1
    else if (i : ℕ) = r ∧ r % 2 = 0 ∧ j = i then 1
    else 0

/-- The inverse `B⁻¹ = ⊕ [[0, 1], [-1, 0]]` (with last `1×1` block `1` if `r` is even). -/
def molagBlockInv : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun i j ↦
    if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then 1
    else if (i : ℕ) % 2 = 1 ∧ (j : ℕ) + 1 = (i : ℕ) then -1
    else if (i : ℕ) = r ∧ r % 2 = 0 ∧ j = i then 1
    else 0

private theorem molagBlock_eval (i j : Fin (r + 1)) :
    ((i : ℕ) % 2 = 0 → (i : ℕ) = r → molagBlock r i j = if j = i then 1 else 0) ∧
    ((i : ℕ) % 2 = 0 → (i : ℕ) ≠ r →
      molagBlock r i j = if (j : ℕ) = (i : ℕ) + 1 then -1 else 0) ∧
    ((i : ℕ) % 2 = 1 → molagBlock r i j = if (j : ℕ) + 1 = (i : ℕ) then 1 else 0) := by
  have hj := j.isLt
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
  · simp only [molagBlock, Matrix.of_apply]; split_ifs <;> first | rfl | omega
  · simp only [molagBlock, Matrix.of_apply]; split_ifs <;> first | rfl | omega
  · simp only [molagBlock, Matrix.of_apply]; split_ifs <;> first | rfl | omega

private theorem molagBlockInv_eval (i j : Fin (r + 1)) :
    ((i : ℕ) % 2 = 0 → (i : ℕ) = r → molagBlockInv r i j = if j = i then 1 else 0) ∧
    ((i : ℕ) % 2 = 0 → (i : ℕ) ≠ r →
      molagBlockInv r i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) ∧
    ((i : ℕ) % 2 = 1 → molagBlockInv r i j = if (j : ℕ) + 1 = (i : ℕ) then -1 else 0) := by
  have hj := j.isLt
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
  · simp only [molagBlockInv, Matrix.of_apply]; split_ifs <;> first | rfl | omega
  · simp only [molagBlockInv, Matrix.of_apply]; split_ifs <;> first | rfl | omega
  · simp only [molagBlockInv, Matrix.of_apply]; split_ifs <;> first | rfl | omega

theorem molagBlock_mul_inv : molagBlock r * molagBlockInv r = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi0 : (i : ℕ) % 2 = 0
  · by_cases hir : (i : ℕ) = r
    · simp_rw [(molagBlock_eval r i _).1 hi0 hir]
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl, (molagBlockInv_eval r i k).1 hi0 hir, one_mul]
        by_cases h : i = k <;> simp [h, eq_comm]
      · intro j _ hj; rw [ite_eq_right hj, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hi1 : (i : ℕ) + 1 < r + 1 := by have := i.isLt; omega
      let j₀ : Fin (r + 1) := ⟨(i : ℕ) + 1, hi1⟩
      simp_rw [(molagBlock_eval r i _).2.1 hi0 hir]
      rw [Finset.sum_eq_single j₀]
      · have hj1 : (j₀ : ℕ) % 2 = 1 := by simp [j₀]; omega
        rw [ite_eq_left (rfl : (j₀ : ℕ) = (i : ℕ) + 1), (molagBlockInv_eval r j₀ k).2.2 hj1]
        by_cases h : i = k
        · subst h; simp [j₀]
        · have hne : (k : ℕ) + 1 ≠ (j₀ : ℕ) := fun e ↦ h (Fin.ext (by simp [j₀] at e; omega))
          simp [h, hne]
      · intro j _ hj
        have hne : (j : ℕ) ≠ (i : ℕ) + 1 := fun e ↦ hj (Fin.ext e)
        rw [ite_eq_right hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  · have hi1 : (i : ℕ) % 2 = 1 := by omega
    let j₀ : Fin (r + 1) := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
    simp_rw [(molagBlock_eval r i _).2.2 hi1]
    rw [Finset.sum_eq_single j₀]
    · have hj0 : (j₀ : ℕ) % 2 = 0 := by simp [j₀]; omega
      have hjr : (j₀ : ℕ) ≠ r := by have := i.isLt; simp [j₀]; omega
      have hj : (j₀ : ℕ) + 1 = (i : ℕ) := by simp [j₀]; omega
      rw [ite_eq_left hj, (molagBlockInv_eval r j₀ k).2.1 hj0 hjr]
      by_cases h : i = k
      · subst h; simp [hj]
      · have hne : (k : ℕ) ≠ (j₀ : ℕ) + 1 := fun e ↦ h (Fin.ext (by omega))
        simp [h, hne]
    · intro j _ hj
      have hne : (j : ℕ) + 1 ≠ (i : ℕ) := fun e ↦ hj (Fin.ext (by simp [j₀]; omega))
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem molagBlockInv_mul : molagBlockInv r * molagBlock r = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi0 : (i : ℕ) % 2 = 0
  · by_cases hir : (i : ℕ) = r
    · simp_rw [(molagBlockInv_eval r i _).1 hi0 hir]
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl, (molagBlock_eval r i k).1 hi0 hir, one_mul]
        by_cases h : i = k <;> simp [h, eq_comm]
      · intro j _ hj; rw [ite_eq_right hj, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hi1 : (i : ℕ) + 1 < r + 1 := by have := i.isLt; omega
      let j₀ : Fin (r + 1) := ⟨(i : ℕ) + 1, hi1⟩
      simp_rw [(molagBlockInv_eval r i _).2.1 hi0 hir]
      rw [Finset.sum_eq_single j₀]
      · have hj1 : (j₀ : ℕ) % 2 = 1 := by simp [j₀]; omega
        rw [ite_eq_left (rfl : (j₀ : ℕ) = (i : ℕ) + 1), (molagBlock_eval r j₀ k).2.2 hj1]
        by_cases h : i = k
        · subst h; simp [j₀]
        · have hne : (k : ℕ) + 1 ≠ (j₀ : ℕ) := fun e ↦ h (Fin.ext (by simp [j₀] at e; omega))
          simp [h, hne]
      · intro j _ hj
        have hne : (j : ℕ) ≠ (i : ℕ) + 1 := fun e ↦ hj (Fin.ext e)
        rw [ite_eq_right hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  · have hi1 : (i : ℕ) % 2 = 1 := by omega
    let j₀ : Fin (r + 1) := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
    simp_rw [(molagBlockInv_eval r i _).2.2 hi1]
    rw [Finset.sum_eq_single j₀]
    · have hj0 : (j₀ : ℕ) % 2 = 0 := by simp [j₀]; omega
      have hjr : (j₀ : ℕ) ≠ r := by have := i.isLt; simp [j₀]; omega
      have hj : (j₀ : ℕ) + 1 = (i : ℕ) := by simp [j₀]; omega
      rw [ite_eq_left hj, (molagBlock_eval r j₀ k).2.1 hj0 hjr]
      by_cases h : i = k
      · subst h; simp [hj]
      · have hne : (k : ℕ) ≠ (j₀ : ℕ) + 1 := fun e ↦ h (Fin.ext (by omega))
        simp [h, hne]
    · intro j _ hj
      have hne : (j : ℕ) + 1 ≠ (i : ℕ) := fun e ↦ hj (Fin.ext (by simp [j₀]; omega))
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The lower-half-plane right factor `Q_- = Q_+ B`. -/
noncomputable def molagQMinus (α : ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  molagQPlus r α * molagBlock r

/-- The explicit inverse `Q_-⁻¹ = B⁻¹ Q_+⁻¹`. -/
noncomputable def molagQMinusInv (α : ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  molagBlockInv r * molagQPlusInv r α

theorem molagQMinus_mul_inv (α : ℝ) : molagQMinus r α * molagQMinusInv r α = 1 := by
  rw [molagQMinus, molagQMinusInv, Matrix.mul_assoc, ← Matrix.mul_assoc (molagBlock r),
    molagBlock_mul_inv, Matrix.one_mul, molagQPlus_mul_inv]

/-- The Molag jump matrix on `iℝ_+` and `iℝ_-` (outward): `I + E_{1, 0}`. -/
def molagJumpImag (hr : 0 < r) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  1 + Matrix.single ⟨1, by omega⟩ 0 1

/-- The Molag jump matrix on `ℝ_-` (outward): `1 ⊕ (e^{2πi β} • ⊕ [[0, 1], [-1, 0]])`
(with last `1×1` block `e^{2πi β}` if `r` is odd), where `β = α + (r - 1) / (2r)`. -/
noncomputable def molagJumpNeg (α : ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  let eβ := exp (2 * π * I * (α + ((r : ℝ) - 1) / (2 * (r : ℝ))))
  .of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if (i : ℕ) % 2 = 1 ∧ (j : ℕ) = (i : ℕ) + 1 then eβ
    else if 0 < (i : ℕ) ∧ (i : ℕ) % 2 = 0 ∧ (j : ℕ) + 1 = (i : ℕ) then -eβ
    else if (i : ℕ) = r ∧ r % 2 = 1 ∧ j = i then eβ
    else 0

private theorem molagK_zero : molagK r 0 = (r : ℝ) / 2 := by
  rw [molagK_eq]; simp

private theorem molagK_one (hr : 0 < r) : molagK r ⟨1, by omega⟩ = -((r : ℝ) / 2) := by
  rw [molagK_eq]; norm_num

/-- **Chapter 7 (`[Molag2021, RH problem 5.12]`):** On `iℝ_+`, `Q_+⁻¹ J₁ Q_+ = I + E_{1,0}`. -/
theorem molag_jump_iPos (hr : 0 < r) (α : ℝ) :
    molagQPlusInv r α * meijerJ1 (muttalibBorodin r α) * molagQPlus r α =
      molagJumpImag r hr := by
  have h0 : molagRow r 0 = Fin.last r := by ext; simp [molagRow]
  have h1 : molagRow r ⟨1, by omega⟩ = 0 := by ext; simp [molagRow]
  rw [meijerJ1_muttalibBorodin hr α, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    molagQPlusInv_mul, molagJumpImag]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Matrix.single_apply]
  have hcol : ∀ k : Fin (r + 1),
      (molagQPlusInv r α * (Matrix.single 0 (Fin.last r)
        (exp (I * π * (3 - 2 * r * α) / (r + 1))) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)) i k =
      if k = Fin.last r then
        molagQPlusInv r α i 0 * exp (I * π * (3 - 2 * r * α) / (r + 1))
      else 0 := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp [Matrix.single_apply, eq_comm]
    · intro l _ hl; simp [hl.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcol]
  rw [Finset.sum_eq_single (Fin.last r)]
  · rw [ite_eq_left rfl]
    by_cases hi : i = ⟨1, by omega⟩
    · subst hi
      by_cases hj : j = 0
      · subst hj
        rw [ite_eq_left ⟨rfl, rfl⟩]
        simp only [molagQPlusInv, molagQPlus, Matrix.of_apply, h1, h0, ite_true]
        rw [molagQEntry, molagQEntry, molagK_one r hr, molagK_zero r]
        simp only [Fin.val_zero, mul_zero, pow_zero, one_mul, mul_one]
        have hq : ((r : ℂ) + 1) ≠ 0 := natCast_add_one_ne_zero' r
        have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        have hpow : ((-1 : ℂ) ^ r)⁻¹ = exp (-(π * I * r)) := by
          rw [← exp_pi_mul_I, ← exp_natCast_mul, ← exp_neg]
          congr 1; ring
        rw [mul_inv, hpow, ← exp_neg, meijerShift_muttalibBorodin hr α]
        have hmul : exp (-(π * I * r)) *
            exp (-(2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
              (α - r + 1 / 2) / (r + 1)) * -((r : ℝ) / 2))) *
            exp (I * π * (3 - 2 * r * α) / (r + 1)) *
            exp (2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
              (α - r + 1 / 2) / (r + 1)) * ((r : ℝ) / 2)) =
            exp ((((1 : ℤ) - (r : ℤ)) : ℂ) * (2 * π * I)) := by
          rw [← exp_add, ← exp_add, ← exp_add]
          congr 1; push_cast; field_simp [hq, hr0]; ring
        calc _ = exp (-(π * I * r)) *
              exp (-(2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
                (α - r + 1 / 2) / (r + 1)) * -((r : ℝ) / 2))) *
              exp (I * π * (3 - 2 * r * α) / (r + 1)) *
              exp (2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
                (α - r + 1 / 2) / (r + 1)) * ((r : ℝ) / 2)) := by push_cast; ring
          _ = exp ((((1 : ℤ) - (r : ℤ)) : ℂ) * (2 * π * I)) := hmul
          _ = 1 := by
            rw [show (((1 : ℤ) - (r : ℤ)) : ℂ) = (((1 - (r : ℤ)) : ℤ) : ℂ) by push_cast; rfl,
              exp_int_mul_two_pi_mul_I]
      · have hne : Fin.last r ≠ molagRow r j := fun he ↦
          hj ((molagPerm r).injective (h0.trans he)).symm
        have hne' : ¬ ((⟨1, by omega⟩ : Fin (r + 1)) = ⟨1, by omega⟩ ∧ (0 : Fin (r + 1)) = j) :=
          fun h ↦ hj h.2.symm
        rw [ite_eq_right hne']
        simp [molagQPlus, hne]
    · have hne : (0 : Fin (r + 1)) ≠ molagRow r i := fun he ↦
        hi ((molagPerm r).injective (h1.trans he)).symm
      have hne' : ¬ ((⟨1, by omega⟩ : Fin (r + 1)) = i ∧ (0 : Fin (r + 1)) = j) :=
        fun h ↦ hi h.1.symm
      rw [ite_eq_right hne']
      simp [molagQPlusInv, hne]
  · intro k _ hk; rw [ite_eq_right hk, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Chapter 7 (`[Molag2021, RH problem 5.12]`):** On `iℝ_-`, `Q_-⁻¹ J₃ Q_- = I + E_{1,0}`. -/
theorem molag_jump_iNeg (hr : 0 < r) (α : ℝ) :
    molagQMinusInv r α * meijerJ3 (muttalibBorodin r α) * molagQMinus r α =
      molagJumpImag r hr := by
  let i1 : Fin (r + 1) := ⟨1, by omega⟩
  have h0 : molagRow r 0 = Fin.last r := by ext; simp [molagRow]
  have h1 : molagRow r i1 = 0 := by ext; simp [molagRow, i1]
  have hmid : molagQPlusInv r α * meijerJ3 (muttalibBorodin r α) * molagQPlus r α =
      1 - Matrix.single 0 i1 1 := by
    rw [meijerJ3_muttalibBorodin hr α, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      molagQPlusInv_mul]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Matrix.single_apply]
    have hcol : ∀ k : Fin (r + 1),
        (molagQPlusInv r α * (Matrix.single (Fin.last r) 0
          (exp (-(I * π * (3 - 2 * r * α) / (r + 1)))) :
            Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)) i k =
        if k = 0 then
          molagQPlusInv r α i (Fin.last r) * exp (-(I * π * (3 - 2 * r * α) / (r + 1)))
        else 0 := by
      intro k
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last r)]
      · simp [Matrix.single_apply, eq_comm]
      · intro l _ hl; simp [hl.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcol]
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · rw [ite_eq_left rfl]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = i1
        · subst hj
          rw [ite_eq_left ⟨rfl, rfl⟩]
          simp only [molagQPlusInv, molagQPlus, Matrix.of_apply, h0, h1, ite_true]
          rw [molagQEntry, molagQEntry, molagK_zero r, molagK_one r hr]
          simp only [Fin.val_zero, mul_zero, pow_zero, one_mul, mul_one, i1]
          have hq : ((r : ℂ) + 1) ≠ 0 := natCast_add_one_ne_zero' r
          have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
          have hpow : (-1 : ℂ) ^ r = exp (π * I * r) := by
            rw [← exp_pi_mul_I, ← exp_natCast_mul]; congr 1; ring
          rw [hpow, ← exp_neg, meijerShift_muttalibBorodin hr α]
          have hmul : exp (-(2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
                (α - r + 1 / 2) / (r + 1)) * ((r : ℝ) / 2))) *
              exp (-(I * π * (3 - 2 * r * α) / (r + 1))) *
              exp (π * I * r) *
              exp (2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
                (α - r + 1 / 2) / (r + 1)) * -((r : ℝ) / 2)) =
              exp ((((r : ℤ) - 1) : ℂ) * (2 * π * I)) := by
            rw [← exp_add, ← exp_add, ← exp_add]
            congr 1; push_cast; field_simp [hq, hr0]; ring
          calc _ = exp (-(2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
                (α - r + 1 / 2) / (r + 1)) * ((r : ℝ) / 2))) *
              exp (-(I * π * (3 - 2 * r * α) / (r + 1))) *
              exp (π * I * r) *
              exp (2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
                (α - r + 1 / 2) / (r + 1)) * -((r : ℝ) / 2)) := by
                push_cast; ring
            _ = exp ((((r : ℤ) - 1) : ℂ) * (2 * π * I)) := hmul
            _ = 1 := by
              rw [show (((r : ℤ) - 1) : ℂ) = ((((r : ℤ) - 1) : ℤ) : ℂ) by push_cast; rfl,
                exp_int_mul_two_pi_mul_I]
        · have hne : (0 : Fin (r + 1)) ≠ molagRow r j := fun he ↦
            hj ((molagPerm r).injective (h1.trans he)).symm
          have hne' : ¬ ((0 : Fin (r + 1)) = 0 ∧ i1 = j) := fun h ↦ hj h.2.symm
          rw [ite_eq_right hne']
          simp [molagQPlus, hne]
      · have hne : Fin.last r ≠ molagRow r i := fun he ↦
          hi ((molagPerm r).injective (h0.trans he)).symm
        have hne' : ¬ ((0 : Fin (r + 1)) = i ∧ i1 = j) := fun h ↦ hi h.1.symm
        rw [ite_eq_right hne']
        simp [molagQPlusInv, hne]
    · intro k _ hk; rw [ite_eq_right hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc molagQMinusInv r α * meijerJ3 (muttalibBorodin r α) * molagQMinus r α
      = molagBlockInv r * (molagQPlusInv r α * meijerJ3 (muttalibBorodin r α) *
          molagQPlus r α) * molagBlock r := by
        simp only [molagQMinusInv, molagQMinus, Matrix.mul_assoc]
    _ = molagBlockInv r * (1 - Matrix.single 0 i1 1) * molagBlock r := by rw [hmid]
    _ = 1 - molagBlockInv r * Matrix.single 0 i1 1 * molagBlock r := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, molagBlockInv_mul]
    _ = molagJumpImag r hr := by
        rw [molagJumpImag]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
        have hsing : (molagBlockInv r * (Matrix.single 0 i1 1 :
              Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) * molagBlock r) i j =
            molagBlockInv r i 0 * molagBlock r i1 j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single i1]
          · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (r + 1))]
            · simp
            · intro l _ hl; simp [hl.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hk
            rw [Matrix.mul_apply, Finset.sum_eq_zero]
            · exact zero_mul _
            · intro l _; simp [hk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing]
        have hi0 : molagBlockInv r i 0 = if i = i1 then -1 else 0 := by
          by_cases hi : i = i1
          · subst hi; rw [ite_eq_left rfl, (molagBlockInv_eval r i1 0).2.2 rfl]; simp [i1]
          · rw [ite_eq_right hi]
            by_cases he : (i : ℕ) % 2 = 0
            · by_cases hir : (i : ℕ) = r
              · rw [(molagBlockInv_eval r i 0).1 he hir]
                have hne : (0 : Fin (r + 1)) ≠ i := fun e ↦ by
                  have := congrArg Fin.val e; simp at this; omega
                rw [ite_eq_right hne]
              · rw [(molagBlockInv_eval r i 0).2.1 he hir]; simp
            · rw [(molagBlockInv_eval r i 0).2.2 (by omega)]
              have hne : ((0 : Fin (r + 1)) : ℕ) + 1 ≠ (i : ℕ) := by
                simp only [Fin.val_zero, zero_add]
                intro e; exact hi (Fin.ext e.symm)
              rw [ite_eq_right hne]
        have hj1 : molagBlock r i1 j = if j = 0 then 1 else 0 := by
          rw [(molagBlock_eval r i1 j).2.2 rfl]
          by_cases hj : j = 0
          · subst hj; simp [i1]
          · have hne : (j : ℕ) + 1 ≠ (i1 : ℕ) := by
              intro e; exact hj (Fin.ext (by
                simp only [Fin.val_zero]; have : (j : ℕ) + 1 = 1 := e; omega))
            rw [ite_eq_right hne, ite_eq_right hj]
        rw [hi0, hj1]
        by_cases hi : i = i1 <;> by_cases hj : j = 0 <;> simp [hi, hj, i1, eq_comm]

/-- **Chapter 7 (`[Molag2021, RH problem 5.12]`):** On `ℝ_+`, `Q_-⁻¹ Q_+ = B⁻¹`. -/
theorem molag_jump_pos (α : ℝ) :
    molagQMinusInv r α * molagQPlus r α = molagBlockInv r := by
  rw [molagQMinusInv, Matrix.mul_assoc, molagQPlusInv_mul, Matrix.mul_one]

/-- Helper giving the unique `k` with `molagRow r k = molagRow r i + 1` for `i ≠ 0`. -/
private theorem molagRowInv_succ_val (i : Fin (r + 1)) (hi0 : i ≠ 0) :
    let k := molagRowInv r (molagRow r i + 1)
    ((i : ℕ) % 2 = 1 → (i : ℕ) = r → (k : ℕ) = r - 1) ∧
    ((i : ℕ) % 2 = 1 → (i : ℕ) + 1 = r → (k : ℕ) = r) ∧
    ((i : ℕ) % 2 = 1 → (i : ℕ) + 2 ≤ r → (k : ℕ) = (i : ℕ) + 2) ∧
    ((i : ℕ) % 2 = 0 → (k : ℕ) = (i : ℕ) - 2) := by
  have hi := i.isLt
  have hpos : 0 < (i : ℕ) := Fin.pos_iff_ne_zero.2 hi0
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
  · have hrow : molagRow r i = ⟨(i : ℕ) / 2, by omega⟩ := by
      unfold molagRow; rw [ite_eq_right (by omega)]
    have hadd : molagRow r i + 1 = ⟨(i : ℕ) / 2 + 1, by omega⟩ := by
      rw [hrow]; ext
      exact Fin.val_add_one_of_lt (i := (⟨(i : ℕ) / 2, by omega⟩ : Fin (r + 1)))
        (by simp only [Fin.lt_def, Fin.val_last]; omega)
    change (molagRowInv r (molagRow r i + 1) : ℕ) = r - 1
    rw [hadd]; unfold molagRowInv; rw [dite_eq_right (by dsimp; omega)]; dsimp; omega
  · have hrow : molagRow r i = ⟨(i : ℕ) / 2, by omega⟩ := by
      unfold molagRow; rw [ite_eq_right (by omega)]
    have hadd : molagRow r i + 1 = ⟨(i : ℕ) / 2 + 1, by omega⟩ := by
      rw [hrow]; ext
      exact Fin.val_add_one_of_lt (i := (⟨(i : ℕ) / 2, by omega⟩ : Fin (r + 1)))
        (by simp only [Fin.lt_def, Fin.val_last]; omega)
    change (molagRowInv r (molagRow r i + 1) : ℕ) = r
    rw [hadd]; unfold molagRowInv; rw [dite_eq_right (by dsimp; omega)]; dsimp; omega
  · have hrow : molagRow r i = ⟨(i : ℕ) / 2, by omega⟩ := by
      unfold molagRow; rw [ite_eq_right (by omega)]
    have hadd : molagRow r i + 1 = ⟨(i : ℕ) / 2 + 1, by omega⟩ := by
      rw [hrow]; ext
      exact Fin.val_add_one_of_lt (i := (⟨(i : ℕ) / 2, by omega⟩ : Fin (r + 1)))
        (by simp only [Fin.lt_def, Fin.val_last]; omega)
    change (molagRowInv r (molagRow r i + 1) : ℕ) = (i : ℕ) + 2
    rw [hadd]; unfold molagRowInv; rw [dite_eq_left (by dsimp; omega)]; dsimp; omega
  · have hrow : molagRow r i = ⟨r - (i : ℕ) / 2, by omega⟩ := by
      unfold molagRow; rw [ite_eq_left h1]
    have hadd : molagRow r i + 1 = ⟨r - (i : ℕ) / 2 + 1, by omega⟩ := by
      rw [hrow]; ext
      exact Fin.val_add_one_of_lt (i := (⟨r - (i : ℕ) / 2, by omega⟩ : Fin (r + 1)))
        (by simp only [Fin.lt_def, Fin.val_last]; omega)
    change (molagRowInv r (molagRow r i + 1) : ℕ) = (i : ℕ) - 2
    rw [hadd]; unfold molagRowInv; rw [dite_eq_right (by dsimp; omega)]; dsimp; omega

/-- **Chapter 7 (`[Molag2021, RH problem 5.12]`):** On `ℝ_-`,
`e^{2πi r β / (r+1)} Q_+⁻¹ J₂ Q_- = molagJumpNeg r α`. -/
theorem molag_jump_neg (hr : 0 < r) (α : ℝ) :
    exp (2 * π * I * (r : ℂ) * (α + ((r : ℝ) - 1) / (2 * (r : ℝ))) / (r + 1)) •
      (molagQPlusInv r α * meijerJ2 r * molagQMinus r α) = molagJumpNeg r α := by
  have hq : ((r : ℂ) + 1) ≠ 0 := natCast_add_one_ne_zero' r
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcore : ∀ i k : Fin (r + 1),
      (molagQPlusInv r α * meijerJ2 r * molagQPlus r α) i k =
        if molagRow r i + 1 = molagRow r k then
          exp (I * π * r / (r + 1)) * (molagQEntry r α i)⁻¹ * molagQEntry r α k
        else 0 := by
    intro i k
    rw [Matrix.mul_apply, Finset.sum_eq_single (molagRow r k)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (molagRow r i)]
      · simp only [molagQPlusInv, molagQPlus, meijerJ2, Matrix.of_apply, Matrix.smul_apply,
          smul_eq_mul, ite_true]
        split_ifs <;> ring
      · intro l _ hl; simp [molagQPlusInv, hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl; simp [molagQPlus, hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hstep : ∀ i k : Fin (r + 1),
      (molagRow r k : ℕ) = (molagRow r i : ℕ) + 1 →
      exp (2 * π * I * (r : ℂ) * (α + ((r : ℝ) - 1) / (2 * (r : ℝ))) / (r + 1)) *
        (exp (I * π * r / (r + 1)) * (molagQEntry r α i)⁻¹ * molagQEntry r α k) =
      (-1 : ℂ) ^ (r * ((i : ℕ) + (k : ℕ))) *
        exp (2 * π * I * (α + ((r : ℝ) - 1) / (2 * (r : ℝ)))) := by
    intro i k hinc
    have hkdiff : molagK r k - molagK r i = 1 := by
      rw [molagK, molagK, hinc]; push_cast; ring
    have hpow : ((-1 : ℂ) ^ (r * (i : ℕ)))⁻¹ * (-1 : ℂ) ^ (r * (k : ℕ)) =
        (-1 : ℂ) ^ (r * ((i : ℕ) + (k : ℕ))) := by
      have hsq : ((-1 : ℂ) ^ (r * (i : ℕ))) * ((-1 : ℂ) ^ (r * (i : ℕ))) = 1 := by
        rw [← mul_pow]; simp
      rw [inv_eq_of_mul_eq_one_right hsq, ← pow_add, ← mul_add]
    rw [molagQEntry, molagQEntry, mul_inv, ← exp_neg]
    have hexp : exp (2 * π * I * (r : ℂ) * (α + ((r : ℝ) - 1) / (2 * (r : ℝ))) / (r + 1)) *
        exp (I * π * r / (r + 1)) *
        exp (-(2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
          meijerShift (muttalibBorodin r α)) * molagK r i)) *
        exp (2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
          meijerShift (muttalibBorodin r α)) * molagK r k) =
        exp (2 * π * I * (α + ((r : ℝ) - 1) / (2 * (r : ℝ)))) := by
      rw [← exp_add, ← exp_add, ← exp_add, meijerShift_muttalibBorodin hr α]
      have h1 : (molagK r k : ℂ) - (molagK r i : ℂ) = 1 := by exact_mod_cast hkdiff
      congr 1
      set c : ℂ := ((r : ℝ) - 1 : ℂ) / (2 * (r : ℂ)) +
        (((α - (r : ℝ) + 1 / 2) / ((r : ℝ) + 1) : ℝ) : ℂ)
      have hc : c = ((r : ℂ) - 1) / (2 * (r : ℂ)) +
          ((α : ℂ) - (r : ℂ) + 1 / 2) / ((r : ℂ) + 1) := by
        simp only [c]; push_cast; rfl
      have h3 : -(2 * π * I * c * (molagK r i : ℂ)) + 2 * π * I * c * (molagK r k : ℂ) =
          2 * π * I * c := by linear_combination 2 * π * I * c * h1
      change 2 * π * I * (r : ℂ) * (α + ((r : ℝ) - 1) / (2 * (r : ℝ))) / (r + 1) +
          I * π * r / (r + 1) +
          -(2 * π * I * c * (molagK r i : ℂ)) + 2 * π * I * c * (molagK r k : ℂ) = _
      rw [add_assoc, h3, hc]
      push_cast; field_simp [hq, hr0]; ring
    calc _ = (((-1 : ℂ) ^ (r * (i : ℕ)))⁻¹ * (-1 : ℂ) ^ (r * (k : ℕ))) *
          (exp (2 * π * I * (r : ℂ) * (α + ((r : ℝ) - 1) / (2 * (r : ℝ))) / (r + 1)) *
          exp (I * π * r / (r + 1)) *
          exp (-(2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
            meijerShift (muttalibBorodin r α)) * molagK r i)) *
          exp (2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
            meijerShift (muttalibBorodin r α)) * molagK r k)) := by ring
      _ = _ := by rw [hpow, hexp]
  have hwrap : exp (2 * π * I * (r : ℂ) * (α + ((r : ℝ) - 1) / (2 * (r : ℝ))) / (r + 1)) *
      (exp (I * π * r / (r + 1)) * (molagQEntry r α 0)⁻¹ * molagQEntry r α ⟨1, by omega⟩) = 1 := by
    rw [molagQEntry, molagQEntry, molagK_zero r, molagK_one r hr]
    simp only [Fin.val_zero, mul_zero, pow_zero, one_mul, mul_one, ← exp_neg]
    rw [meijerShift_muttalibBorodin hr α]
    have hrpow : (-1 : ℂ) ^ r = exp (π * I * r) := by
      rw [← exp_pi_mul_I, ← exp_natCast_mul]; congr 1; ring
    have hexp : exp (2 * π * I * (r : ℂ) * (α + ((r : ℝ) - 1) / (2 * (r : ℝ))) / (r + 1)) *
        exp (I * π * r / (r + 1)) *
        exp (-(2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
          (α - r + 1 / 2) / (r + 1)) * ((r : ℝ) / 2))) *
        exp (π * I * r) *
        exp (2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
          (α - r + 1 / 2) / (r + 1)) * -((r : ℝ) / 2)) = 1 := by
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]
      have harg : 2 * π * I * (r : ℂ) * (α + ((r : ℝ) - 1) / (2 * (r : ℝ))) / (r + 1) +
          I * π * r / (r + 1) +
          -(2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
            (α - r + 1 / 2) / (r + 1)) * ((r : ℝ) / 2)) +
          π * I * r +
          2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
            (α - r + 1 / 2) / (r + 1)) * -((r : ℝ) / 2) =
          (r : ℕ) * (2 * π * I) := by
        push_cast; field_simp [hq, hr0]; ring
      rw [harg, exp_natCast_mul, exp_two_pi_mul_I, one_pow]
    calc _ = exp (2 * π * I * (r : ℂ) * (α + ((r : ℝ) - 1) / (2 * (r : ℝ))) / (r + 1)) *
          exp (I * π * r / (r + 1)) *
          exp (-(2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
            (α - r + 1 / 2) / (r + 1)) * ((r : ℝ) / 2))) *
          exp (π * I * r) *
          exp (2 * π * I * (((r : ℝ) - 1) / (2 * (r : ℝ)) +
            (α - r + 1 / 2) / (r + 1)) * -((r : ℝ) / 2)) := by
          rw [← hrpow]; push_cast; ring
      _ = 1 := hexp
  ext i j
  rw [molagQMinus, ← Matrix.mul_assoc (molagQPlusInv r α * meijerJ2 r),
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, molagJumpNeg, Matrix.of_apply]
  simp_rw [hcore]
  let k₀ : Fin (r + 1) := molagRowInv r (molagRow r i + 1)
  rw [Finset.sum_eq_single k₀]
  · rw [molagRow_rightInv, ite_eq_left rfl]
    by_cases hi0 : i = 0
    · subst hi0
      have hk1 : k₀ = ⟨1, by omega⟩ := by
        apply (molagPerm r).injective
        change molagRow r (molagRowInv r (molagRow r 0 + 1)) = molagRow r ⟨1, by omega⟩
        rw [molagRow_rightInv]
        ext; simp [molagRow, Fin.val_add]
      rw [hk1, (molagBlock_eval r ⟨1, by omega⟩ j).2.2 rfl]
      by_cases hj : j = 0
      · subst hj
        simp only [Fin.val_zero, zero_add, ite_true, and_self, mul_one]
        exact hwrap
      · simp [hj]
    · have hri_lt : (molagRow r i : ℕ) < r := by
        unfold molagRow
        split_ifs with he
        · have : 0 < (i : ℕ) := Fin.pos_iff_ne_zero.2 hi0
          dsimp; omega
        · have := i.isLt; dsimp; omega
      have hinc : (molagRow r k₀ : ℕ) = (molagRow r i : ℕ) + 1 := by
        change (molagRow r (molagRowInv r (molagRow r i + 1)) : ℕ) = _
        rw [molagRow_rightInv, Fin.val_add_one_of_lt hri_lt]
      rw [← mul_assoc, hstep i k₀ hinc]
      obtain ⟨hkA, hkB, hkC, hkD⟩ := molagRowInv_succ_val r i hi0
      by_cases hi_odd : (i : ℕ) % 2 = 1
      · by_cases hir : (i : ℕ) = r
        · have hk0 : (k₀ : ℕ) = r - 1 := hkA hi_odd hir
          have hsign : (-1 : ℂ) ^ (r * ((i : ℕ) + (k₀ : ℕ))) = -1 := by
            rw [hir, hk0]
            exact Odd.neg_one_pow
              ((Nat.odd_iff.2 (by omega)).mul (Nat.odd_iff.2 (by omega)))
          have hB : molagBlock r k₀ j = if j = i then -1 else 0 := by
            have hk_even : (k₀ : ℕ) % 2 = 0 := by omega
            have hk_ne_r : (k₀ : ℕ) ≠ r := by omega
            rw [(molagBlock_eval r k₀ j).2.1 hk_even hk_ne_r]
            by_cases hj : j = i
            · subst hj
              have heq : (j : ℕ) = (k₀ : ℕ) + 1 := by omega
              rw [ite_eq_left heq, ite_eq_left rfl]
            · have hne : (j : ℕ) ≠ (k₀ : ℕ) + 1 := fun e ↦ hj (Fin.ext (by omega))
              rw [ite_eq_right hne, ite_eq_right hj]
          rw [hsign, hB]
          have hr_odd : r % 2 = 1 := by omega
          by_cases hj : j = i
          · subst hj
            simp [hi0, hir, hr_odd]
          · have hne1 : ¬ ((j : ℕ) = r + 1) := by have := j.isLt; omega
            simp [hi0, hir, hr_odd, hj, hne1]
        · have hlt_r : (i : ℕ) < r := by have := i.isLt; omega
          by_cases hi1r : (i : ℕ) + 1 = r
          · have hk0 : (k₀ : ℕ) = r := hkB hi_odd hi1r
            have hsign : (-1 : ℂ) ^ (r * ((i : ℕ) + (k₀ : ℕ))) = 1 :=
              Even.neg_one_pow ((Nat.even_iff.2 (by omega)).mul_right _)
            have hB : molagBlock r k₀ j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
              have hk_even : (k₀ : ℕ) % 2 = 0 := by omega
              rw [(molagBlock_eval r k₀ j).1 hk_even hk0]
              by_cases hj : (j : ℕ) = (i : ℕ) + 1
              · have heq : j = k₀ := Fin.ext (by omega)
                rw [ite_eq_left heq, ite_eq_left hj]
              · have hne : j ≠ k₀ := fun e ↦ hj (by rw [e, hk0, hi1r])
                rw [ite_eq_right hne, ite_eq_right hj]
            rw [hsign, hB]
            by_cases hj : (j : ℕ) = (i : ℕ) + 1
            · simp [hi0, hi_odd, hj]
            · simp [hi0, hi_odd, hj, hir]
          · have hk0 : (k₀ : ℕ) = (i : ℕ) + 2 := hkC hi_odd (by omega)
            have hsign : (-1 : ℂ) ^ (r * ((i : ℕ) + (k₀ : ℕ))) = 1 :=
              Even.neg_one_pow ((Nat.even_iff.2 (by omega)).mul_left r)
            have hB : molagBlock r k₀ j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
              have hk_odd : (k₀ : ℕ) % 2 = 1 := by omega
              rw [(molagBlock_eval r k₀ j).2.2 hk_odd]
              by_cases hj : (j : ℕ) = (i : ℕ) + 1
              · have heq : (j : ℕ) + 1 = (k₀ : ℕ) := by omega
                rw [ite_eq_left heq, ite_eq_left hj]
              · have hne : (j : ℕ) + 1 ≠ (k₀ : ℕ) := by omega
                rw [ite_eq_right hne, ite_eq_right hj]
            rw [hsign, hB]
            by_cases hj : (j : ℕ) = (i : ℕ) + 1
            · simp [hi0, hi_odd, hj]
            · simp [hi0, hi_odd, hj, hir]
      · have hi_even : (i : ℕ) % 2 = 0 := by omega
        have hi_pos : 0 < (i : ℕ) := Fin.pos_iff_ne_zero.2 hi0
        have hk0 : (k₀ : ℕ) = (i : ℕ) - 2 := hkD hi_even
        have hsign : (-1 : ℂ) ^ (r * ((i : ℕ) + (k₀ : ℕ))) = 1 :=
          Even.neg_one_pow ((Nat.even_iff.2 (by omega)).mul_left r)
        have hB : molagBlock r k₀ j = if (j : ℕ) + 1 = (i : ℕ) then -1 else 0 := by
          have hk_even : (k₀ : ℕ) % 2 = 0 := by omega
          have hklt : (k₀ : ℕ) ≠ r := by have := i.isLt; omega
          rw [(molagBlock_eval r k₀ j).2.1 hk_even hklt]
          by_cases hj : (j : ℕ) + 1 = (i : ℕ)
          · have heq : (j : ℕ) = (k₀ : ℕ) + 1 := by omega
            rw [ite_eq_left heq, ite_eq_left hj]
          · have hne : (j : ℕ) ≠ (k₀ : ℕ) + 1 := by omega
            rw [ite_eq_right hne, ite_eq_right hj]
        rw [hsign, hB]
        by_cases hj : (j : ℕ) + 1 = (i : ℕ)
        · simp [hi0, hi_even, hi_pos, hj]
        · have hne_r : ¬ ((i : ℕ) = r ∧ r % 2 = 1 ∧ j = i) := fun h ↦ by omega
          simp [hi0, hi_even, hi_pos, hj, hne_r]
  · intro k _ hk
    have hne : molagRow r i + 1 ≠ molagRow r k := fun he ↦
      hk (by rw [← molagRow_leftInv r k, ← he])
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Molag's 4-ray jump data on `ℝ ∪ iℝ` (angles `-π/2, 0, π/2, π`, all oriented outward). -/
noncomputable def molagJumpData (hr : 0 < r) (α : ℝ) : JumpData (Fin (r + 1)) (Fin 4) where
  ray k := Ray.ofAngle (![-(π / 2), 0, π / 2, π] k)
  jump k _ := (![molagJumpImag r hr, molagBlockInv r, molagJumpImag r hr, molagJumpNeg r α] k)

/-- Molag's full solution `Ψ^{Mol}(z)` from Remark `rem:gmg-molag`. -/
noncomputable def molagPsi (α : ℝ) (Ψ : ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (z : ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  let β : ℝ := α + ((r : ℝ) - 1) / (2 * (r : ℝ))
  ((2 * π : ℂ) ^ ((r : ℂ) / 2) * z ^ (-(r * (β : ℂ)) / (r + 1))) •
    (molagT r α * Matrix.diagonal (fun j : Fin (r + 1) ↦ I ^ (-(j : ℤ))) *
      meijerC (muttalibBorodin r α) 0 * Ψ z *
      (if 0 < z.im then molagQPlus r α else molagQMinus r α))

/-- **Chapter 7 (`[Molag2021, RH problem 5.12]`):** If `Ψ` has the 3-ray `meijerJumpData (π/2)`
jumps for `muttalibBorodin r α` (and is holomorphic on `ℝ_+`), then `molagPsi r α Ψ` satisfies
all four outward jumps on `ℝ ∪ iℝ` (`-π/2, 0, π/2, π`). -/
theorem molagPsi_hasJump (hr : 0 < r) (α : ℝ)
    {Ψ : ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hJ : (meijerJumpData (π / 2) (muttalibBorodin r α)).HasJump Ψ)
    (hH : DifferentiableOn ℂ Ψ (meijerJumpData (π / 2) (muttalibBorodin r α)).contourᶜ) :
    (molagJumpData r hr α).HasJump (molagPsi r α Ψ) := by
  set b := muttalibBorodin r α
  set β : ℝ := α + ((r : ℝ) - 1) / (2 * (r : ℝ))
  set L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    ((2 * π : ℂ) ^ ((r : ℂ) / 2)) •
      (molagT r α * Matrix.diagonal (fun j : Fin (r + 1) ↦ I ^ (-(j : ℤ))) * meijerC b 0)
  have hΨeq : ∀ z : ℂ, molagPsi r α Ψ z =
      z ^ (-(r * (β : ℂ)) / (r + 1)) •
        (L * Ψ z * (if 0 < z.im then molagQPlus r α else molagQMinus r α)) := fun z ↦ by
    simp only [molagPsi, L, β, b, Matrix.smul_mul, smul_smul, mul_comm]
  have hpi : 0 < π / 2 := Real.pi_div_two_pos
  have hpi' : π / 2 < π := half_lt_self Real.pi_pos
  intro k z hz hzb
  have hz0 : z ≠ 0 := fun h0 ↦ hzb ⟨0, h0.symm⟩
  have hzb3 : z ∉ (meijerJumpData (π / 2) b).basePoints := by
    rintro ⟨j, hj⟩; exact hz0 hj.symm
  have hcpow_cont : z ∈ slitPlane →
      ContinuousAt (fun w : ℂ ↦ w ^ (-(r * (β : ℂ)) / (r + 1))) z := fun hs ↦
    (differentiableAt_id.cpow_const hs).continuousAt
  fin_cases k
  · -- k = 0: ray `-π/2` (`iℝ_-`)
    change z ∈ (Ray.ofAngle (-(π / 2))).carrier at hz
    have hmem_pi : -(π / 2) ∈ Ioc (-π) π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have him : z.im < 0 := by
      have h1 := (Ray.mem_carrier_ofAngle hmem_pi).1 hz
      rw [← norm_mul_sin_arg z, h1.2, Real.sin_neg, Real.sin_pi_div_two]
      have : 0 < ‖z‖ := norm_pos_iff.2 hz0
      linarith
    have hsl : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr him.ne)
    obtain ⟨A, hR, hL⟩ := hJ 0 z hz hzb3
    have hev : ∀ᶠ w in 𝓝 z, w.im < 0 := (isOpen_lt continuous_im continuous_const).mem_nhds him
    refine ⟨z ^ (-(r * (β : ℂ)) / (r + 1)) • (L * A * molagQMinus r α), ?_, ?_⟩
    · refine (((hcpow_cont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((hR.const_mul L).mul_const (molagQMinus r α))).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hev] with w hw
      rw [hΨeq, ite_eq_right (not_lt.2 hw.le)]
    · change HasBoundaryValue (molagPsi r α Ψ) (Ray.ofAngle (-(π / 2))).left z
        (z ^ (-(r * (β : ℂ)) / (r + 1)) • (L * A * molagQMinus r α) * molagJumpImag r hr)
      have hmul : z ^ (-(r * (β : ℂ)) / (r + 1)) • (L * A * molagQMinus r α) *
          molagJumpImag r hr =
          z ^ (-(r * (β : ℂ)) / (r + 1)) • (L * (A * meijerJ3 b) * molagQMinus r α) := by
        rw [← molag_jump_iNeg r hr α, Matrix.smul_mul]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (molagQMinus r α), molagQMinus_mul_inv, Matrix.one_mul]
      rw [hmul]
      refine (((hcpow_cont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((hL.const_mul L).mul_const (molagQMinus r α))).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hev] with w hw
      rw [hΨeq, ite_eq_right (not_lt.2 hw.le)]
  · -- k = 1: ray `0` (`ℝ_+`)
    change z ∈ (Ray.ofAngle 0).carrier at hz
    have hre : 0 < z.re ∧ z.im = 0 := by
      have h1 := (Ray.ofAngle 0).mem_carrier_iff.1 hz
      simpa [Ray.ofAngle] using h1
    have hsl : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl hre.1)
    have hmem : z ∈ (meijerJumpData (π / 2) b).contourᶜ := by
      refine (meijerAngle_isSectorAngles hpi hpi').mem_contour_compl (fun _ ↦ rfl) |>.2
        ⟨hz0, fun j ↦ ?_⟩
      have harg : arg z = 0 := by
        have hx : z = (z.re : ℂ) := Complex.ext rfl hre.2
        rw [hx, arg_ofReal_of_nonneg hre.1.le]
      fin_cases j
      · simp [meijerAngle, harg, hpi.ne']
      · simp [meijerAngle, harg, hpi.ne]
      · simp [meijerAngle, harg, Real.pi_pos.ne]
    have hopen : IsOpen (meijerJumpData (π / 2) b).contourᶜ :=
      ((meijerJumpData (π / 2) b).isPiecewiseLinear
        (meijerAngle_isSectorAngles hpi hpi').disjoint).isClosed.isOpen_compl
    have hcont : ContinuousAt Ψ z := (hH.differentiableAt (hopen.mem_nhds hmem)).continuousAt
    have hright : (Ray.ofAngle 0).right = {w : ℂ | w.im < 0} := by
      ext w; simp [Ray.right, Ray.ofAngle]
    have hleft : (Ray.ofAngle 0).left = {w : ℂ | 0 < w.im} := by
      ext w; simp [Ray.left, Ray.ofAngle]
    refine ⟨z ^ (-(r * (β : ℂ)) / (r + 1)) • (L * Ψ z * molagQMinus r α), ?_, ?_⟩
    · refine (((hcpow_cont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        (((hcont.tendsto.mono_left nhdsWithin_le_nhds).const_mul L).mul_const
          (molagQMinus r α))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwn : w.im < 0 := by simpa [molagJumpData, hright] using hw
      rw [hΨeq, ite_eq_right (not_lt.2 hwn.le)]
    · change HasBoundaryValue (molagPsi r α Ψ) (Ray.ofAngle 0).left z
        (z ^ (-(r * (β : ℂ)) / (r + 1)) • (L * Ψ z * molagQMinus r α) * molagBlockInv r)
      have hmul : z ^ (-(r * (β : ℂ)) / (r + 1)) • (L * Ψ z * molagQMinus r α) *
          molagBlockInv r =
          z ^ (-(r * (β : ℂ)) / (r + 1)) • (L * Ψ z * molagQPlus r α) := by
        rw [Matrix.smul_mul]
        congr 1
        simp only [molagQMinus, Matrix.mul_assoc, molagBlock_mul_inv, Matrix.mul_one]
      rw [hmul]
      refine (((hcpow_cont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        (((hcont.tendsto.mono_left nhdsWithin_le_nhds).const_mul L).mul_const
          (molagQPlus r α))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwp : 0 < w.im := by simpa [hleft] using hw
      rw [hΨeq, ite_eq_left hwp]
  · -- k = 2: ray `π/2` (`iℝ_+`)
    change z ∈ (Ray.ofAngle (π / 2)).carrier at hz
    have hmem_pi : π / 2 ∈ Ioc (-π) π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have him : 0 < z.im := by
      have h1 := (Ray.mem_carrier_ofAngle hmem_pi).1 hz
      rw [← norm_mul_sin_arg z, h1.2, Real.sin_pi_div_two, mul_one]
      exact norm_pos_iff.2 hz0
    have hsl : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr him.ne')
    obtain ⟨A, hR, hL⟩ := hJ 1 z hz hzb3
    have hev : ∀ᶠ w in 𝓝 z, 0 < w.im := (isOpen_lt continuous_const continuous_im).mem_nhds him
    refine ⟨z ^ (-(r * (β : ℂ)) / (r + 1)) • (L * A * molagQPlus r α), ?_, ?_⟩
    · refine (((hcpow_cont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((hR.const_mul L).mul_const (molagQPlus r α))).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hev] with w hw
      rw [hΨeq, ite_eq_left hw]
    · change HasBoundaryValue (molagPsi r α Ψ) (Ray.ofAngle (π / 2)).left z
        (z ^ (-(r * (β : ℂ)) / (r + 1)) • (L * A * molagQPlus r α) * molagJumpImag r hr)
      have hmul : z ^ (-(r * (β : ℂ)) / (r + 1)) • (L * A * molagQPlus r α) *
          molagJumpImag r hr =
          z ^ (-(r * (β : ℂ)) / (r + 1)) • (L * (A * meijerJ1 b) * molagQPlus r α) := by
        rw [← molag_jump_iPos r hr α, Matrix.smul_mul]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (molagQPlus r α), molagQPlus_mul_inv, Matrix.one_mul]
      rw [hmul]
      refine (((hcpow_cont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((hL.const_mul L).mul_const (molagQPlus r α))).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hev] with w hw
      rw [hΨeq, ite_eq_left hw]
  · -- k = 3: ray `π` (`ℝ_-`)
    change z ∈ (Ray.ofAngle π).carrier at hz
    have hre := Ray.re_neg_of_mem_pi hz
    have hnz : -z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp [hre.1]))
    obtain ⟨A, hR, hL⟩ := hJ 2 z hz hzb3
    have hright : (Ray.ofAngle π).right = {w : ℂ | 0 < w.im} := by
      ext w; exact Ray.mem_right_pi
    have hleft : (Ray.ofAngle π).left = {w : ℂ | w.im < 0} := by
      ext w; exact Ray.mem_left_pi
    set s : ℂ := -(r * (β : ℂ)) / (r + 1)
    have hcont_neg : ContinuousAt (fun w : ℂ ↦ (-w) ^ s) z :=
      ((differentiableAt_id.neg).cpow_const hnz).continuousAt
    have hRpow : Tendsto (fun w : ℂ ↦ w ^ s) (𝓝[(Ray.ofAngle π).right] z)
        (𝓝 (exp (π * I * s) * (-z) ^ s)) := by
      refine ((hcont_neg.tendsto.mono_left nhdsWithin_le_nhds).const_mul _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwp : 0 < w.im := by simpa [hright] using hw
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hwp
      have hlog : log w = log (-w) + π * I := by rw [log_neg_of_im_pos hwp]; ring
      rw [cpow_def_of_ne_zero hw0, cpow_def_of_ne_zero (neg_ne_zero.2 hw0), hlog, add_mul,
        exp_add, mul_comm]
    have hLpow : Tendsto (fun w : ℂ ↦ w ^ s) (𝓝[(Ray.ofAngle π).left] z)
        (𝓝 (exp (-(π * I * s)) * (-z) ^ s)) := by
      refine ((hcont_neg.tendsto.mono_left nhdsWithin_le_nhds).const_mul _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwn : w.im < 0 := by simpa [hleft] using hw
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hwn
      have hlog : log w = log (-w) - π * I := by rw [log_neg_of_im_neg hwn]; ring
      rw [cpow_def_of_ne_zero hw0, cpow_def_of_ne_zero (neg_ne_zero.2 hw0), hlog, sub_mul,
        exp_sub, div_eq_mul_inv, ← exp_neg, mul_comm]
    refine ⟨(exp (π * I * s) * (-z) ^ s) • (L * A * molagQPlus r α), ?_, ?_⟩
    · refine (hRpow.smul ((hR.const_mul L).mul_const (molagQPlus r α))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwp : 0 < w.im := by simpa [molagJumpData, hright] using hw
      rw [hΨeq, ite_eq_left hwp]
    · change HasBoundaryValue (molagPsi r α Ψ) (Ray.ofAngle π).left z
        ((exp (π * I * s) * (-z) ^ s) • (L * A * molagQPlus r α) * molagJumpNeg r α)
      have hmul : (exp (π * I * s) * (-z) ^ s) • (L * A * molagQPlus r α) * molagJumpNeg r α =
          (exp (-(π * I * s)) * (-z) ^ s) • (L * (A * meijerJ2 r) * molagQMinus r α) := by
        rw [← molag_jump_neg r hr α, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hsc : exp (π * I * s) * (-z) ^ s *
            exp (2 * π * I * (r : ℂ) * (α + ((r : ℝ) - 1) / (2 * (r : ℝ))) / (r + 1)) =
            exp (-(π * I * s)) * (-z) ^ s := by
          rw [mul_right_comm, ← exp_add]
          congr 2; simp only [s, β]; push_cast; ring
        rw [hsc]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (molagQPlus r α), molagQPlus_mul_inv, Matrix.one_mul]
      rw [hmul]
      refine (hLpow.smul ((hL.const_mul L).mul_const (molagQMinus r α))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwn : w.im < 0 := by simpa [hleft] using hw
      rw [hΨeq, ite_eq_right (not_lt.2 hwn.le)]

end Molag2021

/-! ### 5. Chapter 8 (Hard-Edge Painlevé III): `[XuDaiZhao2014, Section 2]` -/

section XuDaiZhao2014

/-- The diagonal scaling matrix `2^{(1/2) σ₃} = diag(√2, 1/√2)`. -/
noncomputable def xdzScale : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt 2 : ℂ), 0; 0, (Real.sqrt 2 : ℂ)⁻¹]

/-- The inverse scaling matrix `2^{-(1/2) σ₃} = diag(1/√2, √2)`. -/
noncomputable def xdzScaleInv : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt 2 : ℂ)⁻¹, 0; 0, (Real.sqrt 2 : ℂ)]

theorem xdzScale_mul_inv : xdzScale * xdzScaleInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xdzScale, xdzScaleInv]

theorem xdzScaleInv_mul : xdzScaleInv * xdzScale = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xdzScale, xdzScaleInv]

theorem det_xdzScale : xdzScale.det = 1 := by
  simp [xdzScale, Matrix.det_fin_two]

/-- The local origin model of `[XuDaiZhao2014, Section 2]`, with exponent `t / z` (i.e., `s = 2t`
vs `s / (2ζ)` in `piiiForm`). -/
noncomputable def xdzForm (β : ℂ) (E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  essForm piiiAngle E ![β / 2, -(β / 2)] ![-t, t]

/-- The hard-edge Painlevé III model RHP in `[XuDaiZhao2014, Section 2]` normalization
(outward rays; exponents `z^{1/2}` at `∞` and `t / z` at `0`). -/
noncomputable def xdzPiiiRHP (α β : ℂ) (E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    ModelRHP (Fin 2) (Fin 3) where
  toJumpData := piiiJumpData α
  localBehavior Φ := ∃ Q : Matrix (Fin 2) (Fin 2) ℂ, Q.det = 1 ∧
    (fun z ↦ Φ z * (xdzForm β E t z)⁻¹ - Q) =O[𝓝[(piiiJumpData α).contourᶜ] 0] fun z ↦ ‖z‖
  leftFactor _ := 1
  rightFactor := sqrtGauge (fun _ _ ↦ -1) 0
  expansion _ := 1
  decay := 1

/-- Exact identity of right factors at `∞`:
`sqrtGauge (-2) (z / 4) = 2^{(1/2) σ₃} * sqrtGauge (-1) z`. -/
theorem sqrtGauge_div_four {z : ℂ} :
    sqrtGauge (fun _ _ ↦ -2) 0 (z / 4) = xdzScale * sqrtGauge (fun _ _ ↦ -1) 0 z := by
  have hdiv : z / 4 = ((1 / 4 : ℝ) : ℂ) * z := by push_cast; ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h14_half : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, hsqrt4]
  have h14_qtr : (1 / 4 : ℝ) ^ (1 / 4 : ℝ) = (Real.sqrt 2)⁻¹ := by
    have hsq : ((1 / 4 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), inv_pow,
        Real.sq_sqrt (by norm_num)]
      rw [show (1 / 4 : ℝ) * (2 : ℕ) = (1 / 2 : ℝ) by norm_num, h14_half]
      norm_num
    have hpos1 : 0 ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hpos2 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
    nlinarith
  have hhalf : (z / 4) ^ (1 / 2 : ℂ) = (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) := by
    rw [hdiv, ofReal_mul_cpow (by norm_num),
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (by norm_num), h14_half]
  have hqtr : (z / 4) ^ (1 / 4 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ * z ^ (1 / 4 : ℂ) := by
    rw [hdiv, ofReal_mul_cpow (by norm_num),
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (by norm_num), h14_qtr]
    push_cast; rfl
  have hmqtr : (z / 4) ^ (-1 / 4 : ℂ) = (Real.sqrt 2 : ℂ) * z ^ (-1 / 4 : ℂ) := by
    rw [show (-1 / 4 : ℂ) = -(1 / 4) by ring, cpow_neg, cpow_neg, hqtr, mul_inv, inv_inv]
  have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne')
  rw [sqrtGauge, sqrtGauge, sqrtPhase, sqrtPhase, hhalf, airyLeft_eq, airyLeft_eq, hqtr, hmqtr]
  have hp : -(1 / 2 * z ^ (1 / 2 : ℂ) * -2) = -(z ^ (1 / 2 : ℂ) * -1) := by ring
  have hp' : 1 / 2 * z ^ (1 / 2 : ℂ) * -2 = z ^ (1 / 2 : ℂ) * -1 := by ring
  rw [hp, hp']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [xdzScale, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -z ^ (-1 / 4 : ℂ) * exp (z ^ (2⁻¹ : ℂ)) * hs2
  · linear_combination -z ^ (-1 / 4 : ℂ) * I * exp (-(z ^ (2⁻¹ : ℂ))) * hs2
  · ring
  · ring

/-- Exact identity of origin models:
`piiiForm β E s (z / 4) = diag(4^{-β/2}, 4^{β/2}) * xdzForm β E (2s) z`. -/
theorem piiiForm_div_four (β s : ℂ) (E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) {z : ℂ} (hz : z ≠ 0) :
    piiiForm β E s (z / 4) =
      Matrix.diagonal ![(4 : ℂ) ^ (-(β / 2)), (4 : ℂ) ^ (β / 2)] * xdzForm β E (2 * s) z := by
  have hdiv : z / 4 = ((1 / 4 : ℝ) : ℂ) * z := by push_cast; ring
  have harg : arg (z / 4) = arg z := by
    rw [hdiv, arg_ofReal_mul (by norm_num)]
  have hlog : log (z / 4) = log z - log (4 : ℂ) := by
    rw [log, log, norm_div, norm_ofNat, harg, Real.log_div (norm_ne_zero_iff.2 hz) (by norm_num),
      show log (4 : ℂ) = (Real.log 4 : ℂ) by rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        ofReal_log (by norm_num)]]
    push_cast; ring
  have hexp : ∀ a : ℂ, exp (a * log (z / 4)) = (4 : ℂ) ^ (-a) * exp (a * log z) := fun a ↦ by
    rw [hlog, mul_sub, exp_sub, cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0),
      div_eq_inv_mul, ← exp_neg]
    congr 2; ring
  rw [piiiForm, xdzForm, essForm, essForm, ← Matrix.mul_assoc]
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [essGauge, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        ite_true, ite_false, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add]
    · rw [exp_add, hexp, exp_add, mul_assoc]
      congr 2; field_simp [hz]; ring
    · rw [exp_add, hexp, neg_neg, exp_add, mul_assoc]
      congr 2; field_simp [hz]; ring
  · simp [sectorMat, harg]

/-- **Chapter 8 (`[XuDaiZhao2014, Section 2]`):** If `Ψ(·; s)` solves `piiiRHP α β E s`, then
`Ψ_XDZ(z; 2s) := 2^{-(1/2) σ₃} Ψ(z / 4; s)` solves `xdzPiiiRHP α β E (2s)`. -/
theorem xdzPiii_isSolution {α β s : ℂ} {E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : (piiiRHP α β E s).IsSolution Ψ) :
    (xdzPiiiRHP α β E (2 * s)).IsSolution fun z ↦ xdzScaleInv * Ψ (z / 4) := by
  have hc : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hnorm : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have hcont : ∀ z ∈ (xdzPiiiRHP α β E (2 * s)).contourᶜ,
      (1 / 4 : ℂ) * z + 0 ∈ (piiiRHP α β E s).contourᶜ := by
    intro z hz
    have h1 := (piiiAngle_sector.mem_contour_compl (fun _ ↦ rfl)).1 hz
    refine (piiiAngle_sector.mem_contour_compl (fun _ ↦ rfl)).2 ?_
    have heq : (1 / 4 : ℂ) * z + 0 = ((1 / 4 : ℝ) : ℂ) * z := by push_cast; ring
    rw [heq]
    exact ⟨mul_ne_zero (by norm_num) h1.1,
      fun k ↦ by rw [arg_ofReal_mul (by norm_num)]; exact h1.2 k⟩
  have haff_eq : (fun z : ℂ ↦ xdzScaleInv * Ψ (z / 4)) =
      fun z : ℂ ↦ xdzScaleInv * Ψ ((1 / 4 : ℂ) * z + 0) * 1 := by
    ext z i j; simp [div_eq_mul_inv, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : Differentiable ℂ fun z : ℂ ↦ z / 4 := differentiable_id.div_const 4
    refine (h.differentiableOn.comp hd.differentiableOn fun z hz ↦ ?_).const_mul xdzScaleInv
    have := hcont z hz
    rwa [add_zero, show (1 / 4 : ℂ) * z = z / 4 by ring] at this
  · rw [haff_eq]
    have hdir1 : (1 / 4 : ℂ) / ‖(1 / 4 : ℂ)‖ = 1 := by rw [hnorm]; norm_num
    exact h.hasJump.comp_affine hc id Function.surjective_id
      (fun k ↦ by simp [piiiRHP, xdzPiiiRHP, rayJumpData])
      (fun k ↦ by simp [piiiRHP, xdzPiiiRHP, rayJumpData])
      xdzScaleInv 1 1 (Matrix.mul_one 1)
      (fun k z ↦ by simp [piiiRHP, xdzPiiiRHP, piiiJumpData, rayJumpData])
  · obtain ⟨Q, hQdet, hQ⟩ := h.localBehavior
    set D : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![(4 : ℂ) ^ (-(β / 2)), (4 : ℂ) ^ (β / 2)]
    have hDdet : D.det = 1 := by
      simp only [D, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← cpow_add _ _ (by norm_num : (4 : ℂ) ≠ 0)]
      simp
    refine ⟨xdzScaleInv * Q * D, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, hQdet, hDdet]
      have hdetInv : xdzScaleInv.det = 1 := by simp [xdzScaleInv, Matrix.det_fin_two]
      rw [hdetInv]; ring
    · have htend : Tendsto (fun z : ℂ ↦ z / 4) (𝓝[(piiiJumpData α).contourᶜ] 0)
          (𝓝[(piiiJumpData α).contourᶜ] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h0 : ContinuousAt (fun z : ℂ ↦ z / 4) 0 := (continuous_id.div_const 4).continuousAt
          simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          have := hcont z hz
          rwa [add_zero, show (1 / 4 : ℂ) * z = z / 4 by ring] at this
      have h1 := isBigO_const_mul_right (L := xdzScaleInv) (R := D) (hQ.comp_tendsto htend)
      have h2 : (fun z : ℂ ↦ ‖z / 4‖) =O[𝓝[(piiiJumpData α).contourᶜ] 0] fun z ↦ ‖z‖ := by
        refine IsBigO.of_bound (1 / 4) (.of_forall fun z ↦ ?_)
        rw [norm_div, norm_ofNat]; simp [div_eq_inv_mul]
      refine (h1.trans h2).congr' ?_ .rfl
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := slitPlane_ne_zero (piii_mem_slitPlane hz)
      have hDinv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul _ (by rw [hDdet]; exact isUnit_one)
      rw [Function.comp_apply, piiiForm_div_four β s E hz0, Matrix.mul_inv_rev]
      change xdzScaleInv * (Ψ (z / 4) * ((xdzForm β E (2 * s) z)⁻¹ * D⁻¹) - Q) * D = _
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      calc xdzScaleInv * (Ψ (z / 4) * ((xdzForm β E (2 * s) z)⁻¹ * D⁻¹)) * D
          = xdzScaleInv * Ψ (z / 4) * (xdzForm β E (2 * s) z)⁻¹ * (D⁻¹ * D) := by
            simp only [Matrix.mul_assoc]
        _ = xdzScaleInv * Ψ (z / 4) * (xdzForm β E (2 * s) z)⁻¹ := by rw [hDinv, Matrix.mul_one]
  · have htend : Tendsto (fun z : ℂ ↦ z / 4) (xdzPiiiRHP α β E (2 * s)).atInfinity
        (piiiRHP α β E s).atInfinity := by
      have h1 : Tendsto (fun z : ℂ ↦ (1 / 4 : ℂ) * z + 0) (cobounded ℂ) (cobounded ℂ) :=
        tendsto_affine_cobounded hc
      refine (h1.congr fun z ↦ by ring).inf (tendsto_principal_principal.2 fun z hz ↦ ?_)
      have := hcont z hz
      rwa [add_zero, show (1 / 4 : ℂ) * z = z / 4 by ring] at this
    have h1 := isBigO_const_mul_right (L := xdzScaleInv) (R := xdzScale)
      (h.isBigO.comp_tendsto htend)
    have h2 : (fun z : ℂ ↦ ‖z / 4‖ ^ (-1 : ℝ)) =O[(xdzPiiiRHP α β E (2 * s)).atInfinity]
        fun z ↦ ‖z‖ ^ (-1 : ℝ) := by
      refine IsBigO.of_bound 4 (.of_forall fun z ↦ ?_)
      rw [norm_div, norm_ofNat, Real.rpow_neg_one, Real.rpow_neg_one,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), inv_div]
      ring_nf; exact le_rfl
    refine (h1.trans h2).congr' ?_ .rfl
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z _
    have hinv : xdzScale⁻¹ = xdzScaleInv := Matrix.inv_eq_right_inv xdzScale_mul_inv
    simp only [xdzPiiiRHP, piiiRHP, Function.comp_apply, inv_one, Matrix.one_mul]
    rw [sqrtGauge_div_four, Matrix.mul_inv_rev, hinv, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, xdzScaleInv_mul]
    congr 1
    calc xdzScaleInv * (Ψ (z / 4) * ((sqrtGauge (fun _ _ ↦ -1) 0 z)⁻¹ * xdzScaleInv)) * xdzScale
        = xdzScaleInv * Ψ (z / 4) * (sqrtGauge (fun _ _ ↦ -1) 0 z)⁻¹ *
            (xdzScaleInv * xdzScale) := by simp only [Matrix.mul_assoc]
      _ = xdzScaleInv * Ψ (z / 4) * (sqrtGauge (fun _ _ ↦ -1) 0 z)⁻¹ := by
          rw [xdzScaleInv_mul, Matrix.mul_one]

/-- **Chapter 8 (`[XuDaiZhao2014, Section 2]`):** Exact coefficient relation
`Ψ₁(s) = (1/4) 2^{(1/2) σ₃} C₁(2s) 2^{-(1/2) σ₃}` and `(Ψ₁(s))₁₂ = (1/2) (C₁(2s))₁₂`. -/
theorem xdz_coeff_relation (C1_xdz : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    let Ψ1 := (1 / 4 : ℂ) • (xdzScale * C1_xdz (2 * s) * xdzScaleInv)
    I * Ψ1 0 1 = (1 / 2 : ℂ) * (I * C1_xdz (2 * s) 0 1) := by
  dsimp only
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, xdzScale, xdzScaleInv,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    mul_zero, zero_mul, add_zero, zero_add]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  linear_combination (1 / 4 : ℂ) * I * C1_xdz (2 * s) 0 1 * hsq

/-- **Chapter 8 (`[XuDaiZhao2014, Section 2]`):** With `r(t) = i (C₁(t))₁₂` and
`Ψ₁(s) = (1/4) 2^{(1/2) σ₃} C₁(2s) 2^{-(1/2) σ₃}`, we obtain `y(s) = r'(2s)`. -/
theorem xdz_y_eq_deriv_r {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {C1_xdz : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {s : ℂ}
    (hrel : ∀ᶠ w in 𝓝 s, C 1 w = (1 / 4 : ℂ) • (xdzScale * C1_xdz (2 * w) * xdzScaleInv))
    (hd : DifferentiableAt ℂ C1_xdz (2 * s)) :
    piiiY C s = deriv (fun t ↦ I * C1_xdz t 0 1) (2 * s) := by
  set r : ℂ → ℂ := fun t ↦ I * C1_xdz t 0 1
  have hdr : DifferentiableAt ℂ r (2 * s) :=
    ((hasDerivAt_entry hd.hasDerivAt 0 1).const_mul I).differentiableAt
  have hr : HasDerivAt (fun w ↦ (1 / 2 : ℂ) * r (2 * w)) (deriv r (2 * s)) s := by
    have h1 := hdr.hasDerivAt.comp s ((hasDerivAt_id s).const_mul (2 : ℂ))
    refine (h1.const_mul (1 / 2 : ℂ)).congr_deriv ?_
    ring
  have hΨ : HasDerivAt (fun w ↦ I * C 1 w 0 1) (deriv r (2 * s)) s := by
    refine hr.congr_of_eventuallyEq ?_
    filter_upwards [hrel] with w hw
    rw [hw]; exact xdz_coeff_relation C1_xdz w
  have hdC : DifferentiableAt ℂ (C 1) s := by
    have hcomp : DifferentiableAt ℂ
        (fun w ↦ (1 / 4 : ℂ) • (xdzScale * C1_xdz (2 * w) * xdzScaleInv)) s :=
      (((hd.comp s ((differentiableAt_id).const_mul (2 : ℂ))).const_mul xdzScale).mul_const
        xdzScaleInv).const_smul (1 / 4 : ℂ)
    exact hcomp.congr_of_eventuallyEq hrel
  have h_entry : HasDerivAt (fun w ↦ I * C 1 w 0 1) (I * deriv (C 1) s 0 1) s :=
    (hasDerivAt_entry hdC.hasDerivAt 0 1).const_mul I
  rw [piiiY, ← h_entry.deriv, hΨ.deriv]

/-- **Chapter 8 (`[XuDaiZhao2014, Section 2]`):** Rescaled Painlevé III ODE for `u(t) = r'(t)`
(where `y(s) = u(2s)` solves `IsPIIIFamily.painleveIII`):
`u'' = u'² / u - u' / t + u² / t - β / t² - 1 / (t² u)`. -/
theorem xdz_painleveIII_ode {α β t : ℂ} {E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Set ℂ} {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {Q : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsPIIIFamily α β E U (N + 1) Ψ C Q) (ht : t / 2 ∈ U) (hy : piiiY C (t / 2) ≠ 0) :
    let u : ℂ → ℂ := fun w ↦ piiiY C (w / 2)
    HasDerivAt (deriv u)
      (deriv u t ^ 2 / u t - deriv u t / t + u t ^ 2 / t - β / t ^ 2 - 1 / (t ^ 2 * u t)) t := by
  intro u
  have ht0 : t ≠ 0 := fun e ↦ h.ne_zero _ ht (by rw [e, zero_div])
  have hhalf : ∀ w : ℂ, HasDerivAt (fun x : ℂ ↦ x / 2) (1 / 2) w := fun w ↦ by
    simpa [one_div] using (hasDerivAt_id w).div_const (2 : ℂ)
  have hev : ∀ᶠ w in 𝓝 t, w / 2 ∈ U :=
    (hhalf t).continuousAt.eventually_mem (h.isOpen.mem_nhds ht)
  have hdu : ∀ w, w / 2 ∈ U → HasDerivAt u ((1 / 2 : ℂ) * deriv (piiiY C) (w / 2)) w := by
    intro w hw
    have h1 := (h.hasDerivAt_y hw).differentiableAt.hasDerivAt
    refine (h1.comp w (hhalf w)).congr_deriv ?_
    ring
  have h2 := ((h.painleveIII ht hy).comp t (hhalf t)).const_mul (1 / 2 : ℂ)
  refine (h2.congr_of_eventuallyEq (hev.mono fun w hw ↦ (hdu w hw).deriv)).congr_deriv ?_
  rw [(hdu t ht).deriv]
  simp only [u]
  field_simp [ht0, hy]

end XuDaiZhao2014

/-! ### 6. Chapter 9 (Hard-Edge Pearcey): `[KMFW2011, RH problem 1.3]` -/

section KMFW2011

/-- The six ray angles of `[KMFW2011, RH problem 1.3]` (with `±π/4` deformed to `±π/3`), in
strictly increasing order: `-3π/4, -π/3, 0, π/3, 3π/4, π`. -/
noncomputable def kmfwAngle : Fin 6 → ℝ :=
  ![-(3 * π / 4), -(π / 3), 0, π / 3, 3 * π / 4, π]

theorem kmfwAngle_isSectorAngles : IsSectorAngles kmfwAngle where
  strictMono := by
    have := Real.pi_pos
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> simp [kmfwAngle] <;> linarith
  neg_pi_lt := by simp [kmfwAngle]; linarith [Real.pi_pos]
  last := rfl

/-- The six sector matrices `T_k` of Remark `rem:hp-kmfw`, indexed by `k : Fin 6` in increasing
angle order:
* `0`: `(-π, -3π/4)`
* `1`: `(-3π/4, -π/3)`
* `2`: `(-π/3, 0)`
* `3`: `(0, π/3)`
* `4`: `(π/3, 3π/4)`
* `5`: `(3π/4, π)` -/
noncomputable def kmfwT (α : ℝ) : Fin 6 → Matrix (Fin 3) (Fin 3) ℂ :=
  let e := exp (I * π * α)
  let eb := exp (-(I * π * α))
  ![!![0, 0, 1; 0, eb, 0; -e, -e, 0],
    !![0, -eb, 1; 0, eb, 0; -e, -e, 0],
    !![e, -eb, 1; 0, eb, 0; -e, 0, 0],
    !![eb, e, 1; -eb, 0, 0; 0, -e, 0],
    !![0, e, 1; -eb, eb, 0; 0, -e, 0],
    !![0, 0, 1; -eb, eb, 0; 0, -e, 0]]

/-- Sector index for `kmfwAngle`. -/
noncomputable def kmfwSector (ζ : ℂ) : Fin 6 :=
  if arg ζ < -(3 * π / 4) then 0 else if arg ζ < -(π / 3) then 1
  else if arg ζ < 0 then 2 else if arg ζ < π / 3 then 3
  else if arg ζ < 3 * π / 4 then 4 else 5

theorem kmfwSector_eq (k : Fin 6) {ζ : ℂ} (h : arg ζ ∈ Ioo (sectorLo kmfwAngle k) (kmfwAngle k)) :
    kmfwSector ζ = k := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := h
  match k with
  | 0 => change arg ζ < -(3 * π / 4) at h2; rw [kmfwSector, ite_eq_left h2]
  | 1 =>
    change -(3 * π / 4) < arg ζ at h1; change arg ζ < -(π / 3) at h2
    rw [kmfwSector, ite_eq_right (by linarith), ite_eq_left h2]
  | 2 =>
    change -(π / 3) < arg ζ at h1; change arg ζ < 0 at h2
    rw [kmfwSector, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]
  | 3 =>
    change 0 < arg ζ at h1; change arg ζ < π / 3 at h2
    rw [kmfwSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left h2]
  | 4 =>
    change π / 3 < arg ζ at h1; change arg ζ < 3 * π / 4 at h2
    rw [kmfwSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]
  | 5 =>
    change 3 * π / 4 < arg ζ at h1
    rw [kmfwSector, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]

theorem det_kmfwT (α : ℝ) (k : Fin 6) : (kmfwT α k).det = 1 := by
  have he : exp (I * π * α) * exp (-(I * π * α)) = 1 := by rw [← exp_add]; simp
  fin_cases k <;> simp [kmfwT, Matrix.det_fin_three, he] <;> linear_combination he

/-- The outward 6-ray jump matrices of `Φ_{α+1}(ζ; -σ)^{-T}`
(order `-3π/4, -π/3, 0, π/3, 3π/4, π`). -/
noncomputable def kmfwAdjJump (α : ℝ) : Fin 6 → Matrix (Fin 3) (Fin 3) ℂ :=
  let e := exp (I * π * α)
  let eb := exp (-(I * π * α))
  ![!![1, 0, 0; 0, 1, 0; 0, -eb, 1],
    !![1, -1, 0; 0, 1, 0; 0, 0, 1],
    !![0, 1, 0; -1, 0, 0; 0, 0, 1],
    !![1, -1, 0; 0, 1, 0; 0, 0, 1],
    !![1, 0, 0; 0, 1, 0; 0, -e, 1],
    !![1, 0, 0; 0, 0, -eb; 0, eb, 0]]

/-- The outward 6-ray jump matrices of `Φ_{α+1}(ζ; -σ)` (`J^{-T}` of `kmfwAdjJump`). -/
noncomputable def kmfwJumpOutward (α : ℝ) : Fin 6 → Matrix (Fin 3) (Fin 3) ℂ :=
  let e := exp (I * π * α)
  let eb := exp (-(I * π * α))
  ![!![1, 0, 0; 0, 1, eb; 0, 0, 1],
    !![1, 0, 0; 1, 1, 0; 0, 0, 1],
    !![0, 1, 0; -1, 0, 0; 0, 0, 1],
    !![1, 0, 0; 1, 1, 0; 0, 0, 1],
    !![1, 0, 0; 0, 1, e; 0, 0, 1],
    !![1, 0, 0; 0, 0, -e; 0, e, 0]]

/-- Check that `kmfwAdjJump α k` is the inverse-transpose of `kmfwJumpOutward α k` (note
`det = 1` for all `k = 0..4`, and `det = e^{-2πi α}` on `k = 5`). -/
theorem kmfwAdjJump_inv_transpose (α : ℝ) (k : Fin 6) :
    (kmfwAdjJump α k) * (kmfwJumpOutward α k)ᵀ = 1 := by
  have he' : exp (-(I * π * α)) * exp (I * π * α) = 1 := by rw [← exp_add]; simp
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [kmfwAdjJump, kmfwJumpOutward, Matrix.mul_apply, Fin.sum_univ_three, he']

/-- Exact algebraic jump relations on all 6 rays for `kmfwT`:
* rays `-3π/4, 0, 3π/4`: `T_k⁻¹ * T_{k+1} = kmfwAdjJump`
* ray `-π/3`: `T₁⁻¹ * hpJ3 * T₂ = kmfwAdjJump 1`
* ray `π/3`: `T₃⁻¹ * hpJ1 * T₄ = kmfwAdjJump 3`
* ray `π`: `η⁻¹ • (T₅⁻¹ * hpJ2 α * T₀) = kmfwAdjJump 5`. -/
theorem kmfw_jump_matrices (α : ℝ) :
    kmfwT α 0 * kmfwAdjJump α 0 = kmfwT α 1 ∧
    kmfwT α 1 * kmfwAdjJump α 1 = hpJ3 * kmfwT α 2 ∧
    kmfwT α 2 * kmfwAdjJump α 2 = kmfwT α 3 ∧
    kmfwT α 3 * kmfwAdjJump α 3 = hpJ1 * kmfwT α 4 ∧
    kmfwT α 4 * kmfwAdjJump α 4 = kmfwT α 5 ∧
    hpEta α • (kmfwT α 5 * kmfwAdjJump α 5) = hpJ2 α * kmfwT α 0 := by
  have he : exp (I * π * α) * exp (-(I * π * α)) = 1 := by rw [← exp_add]; simp
  have he2 : exp (-(I * π * α)) * exp (-(I * π * α)) = exp (-(2 * π * I * α)) := by
    rw [← exp_add]; congr 1; ring
  have he3 : exp (-(2 * π * I * α)) * exp (I * π * α) = exp (-(I * π * α)) := by
    rw [← exp_add]; congr 1; ring
  have he4 : exp (-(I * π * α * 2)) * exp (I * π * α) = exp (-(I * π * α)) := by
    rw [← exp_add]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmfwT, kmfwAdjJump, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmfwT, kmfwAdjJump, hpJ3, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmfwT, kmfwAdjJump, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmfwT, kmfwAdjJump, hpJ1, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmfwT, kmfwAdjJump, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [kmfwT, kmfwAdjJump, hpJ2, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [mul_assoc (hpEta α), ← exp_add]; congr 2; ring
    · rw [mul_assoc (hpEta α), ← exp_add,
        show -(2 * π * I * α) + I * π * α = -(I * π * α) by ring, add_neg_cancel]
    · exact Or.inl he2
    · rw [← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- The left polynomial gauge matrix of Remark `rem:hp-kmfw`. -/
noncomputable def kmfwLeftMat (α σ : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(σ : ℂ), (1 - (α : ℂ)), ζ; (α : ℂ), -ζ, 0; ζ, 0, 0]

/-- The 6-ray adjoint matrix `Φ_{α+1}(ζ; -σ)^{-T}` from Remark `rem:hp-kmfw`. -/
noncomputable def kmfwPhiInvT (α σ : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (exp (-(2 * π * I / 3)) * ζ ^ (((α : ℂ) - 2) / 3)) •
    (kmfwLeftMat α σ ζ * hpC0 α σ * hpPsi α σ ζ * kmfwT α (kmfwSector ζ))

/-- The 6-ray jump data of `Φ_{α+1}(ζ; -σ)^{-T}` (outward orientation on all 6 rays). -/
noncomputable def kmfwAdjJumpData (α : ℝ) : JumpData (Fin 3) (Fin 6) where
  ray k := Ray.ofAngle (kmfwAngle k)
  jump k _ := kmfwAdjJump α k

/-- **Chapter 9 (`[KMFW2011, RH problem 1.3]`):** `Φ_{α+1}(ζ; -σ)^{-T}` satisfies the exact
6-ray outward jumps `kmfwAdjJump α` on `arg ζ ∈ {-3π/4, -π/3, 0, π/3, 3π/4, π}`. -/
theorem kmfwPhiInvT_hasJump (α σ : ℝ) :
    (kmfwAdjJumpData α).HasJump (kmfwPhiInvT α σ) := by
  have hsol := hpPsi_isSolution α σ
  have hA6 := kmfwAngle_isSectorAngles
  have hA3 := hp_isSectorAngles
  obtain ⟨hjm0, hjm1, hjm2, hjm3, hjm4, hjm5⟩ := kmfw_jump_matrices α
  have hLcont : ∀ z : ℂ, ContinuousAt (fun w ↦ kmfwLeftMat α σ w * hpC0 α σ) z := fun z ↦ by
    refine Continuous.continuousAt ?_
    refine Continuous.mul ?_ continuous_const
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [kmfwLeftMat] <;> fun_prop
  intro k z hz hzb
  have hz0 : z ≠ 0 := fun h0 ↦ hzb ⟨0, h0.symm⟩
  have harg : arg z = kmfwAngle k := (Ray.mem_carrier_ofAngle (hA6.mem k)).1 hz |>.2
  have hzb3 : z ∉ (hpJumpData α).basePoints := by rintro ⟨j, hj⟩; exact hz0 hj.symm
  have hTR : HasBoundaryValue (fun w ↦ kmfwT α (kmfwSector w)) (Ray.ofAngle (kmfwAngle k)).right z
      (kmfwT α k) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [sector_eventually_right hA6 k hz] with w hw
    rw [kmfwSector_eq k hw.2]
  have hTL : HasBoundaryValue (fun w ↦ kmfwT α (kmfwSector w)) (Ray.ofAngle (kmfwAngle k)).left z
      (kmfwT α (k + 1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [sector_eventually_left hA6 k hz] with w hw
    rw [kmfwSector_eq (k + 1) hw.2]
  have hopen3 : IsOpen (hpJumpData α).contourᶜ :=
    ((hpJumpData α).isPiecewiseLinear hA3.disjoint).isClosed.isOpen_compl
  have hPsiCont : z ∈ (hpJumpData α).contourᶜ → ContinuousAt (hpPsi α σ) z := fun hm ↦
    (hsol.differentiableOn.differentiableAt (hopen3.mem_nhds hm)).continuousAt
  have hscCont : z ∈ slitPlane → ContinuousAt
      (fun w : ℂ ↦ exp (-(2 * π * I / 3)) * w ^ (((α : ℂ) - 2) / 3)) z := fun hs ↦
    continuousAt_const.mul (differentiableAt_id.cpow_const hs).continuousAt
  fin_cases k
  · -- k = 0: ray `-3π/4`
    have hsl : z ∈ slitPlane :=
      mem_slitPlane_iff_arg.2 ⟨by rw [harg]; simp [kmfwAngle]; linarith [Real.pi_pos], hz0⟩
    have hmem : z ∈ (hpJumpData α).contourᶜ :=
      (hA3.mem_contour_compl (fun _ ↦ rfl)).2 ⟨hz0, fun j ↦ by
        rw [harg]; fin_cases j <;> simp [kmfwAngle, meijerAngle] <;> linarith [Real.pi_pos]⟩
    set sc := exp (-(2 * π * I / 3)) * z ^ (((α : ℂ) - 2) / 3)
    refine ⟨sc • (kmfwLeftMat α σ z * hpC0 α σ * hpPsi α σ z * kmfwT α 0), ?_, ?_⟩
    · exact (((hscCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hLcont z).tendsto.mono_left nhdsWithin_le_nhds).mul
          ((hPsiCont hmem).tendsto.mono_left nhdsWithin_le_nhds)).mul hTR))
    · change HasBoundaryValue (kmfwPhiInvT α σ) (Ray.ofAngle (kmfwAngle 0)).left z
        (sc • (kmfwLeftMat α σ z * hpC0 α σ * hpPsi α σ z * kmfwT α 0) * kmfwAdjJump α 0)
      rw [Matrix.smul_mul, Matrix.mul_assoc, hjm0]
      exact (((hscCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hLcont z).tendsto.mono_left nhdsWithin_le_nhds).mul
          ((hPsiCont hmem).tendsto.mono_left nhdsWithin_le_nhds)).mul hTL))
  · -- k = 1: ray `-π/3`
    have hsl : z ∈ slitPlane :=
      mem_slitPlane_iff_arg.2 ⟨by rw [harg]; simp [kmfwAngle]; linarith [Real.pi_pos], hz0⟩
    obtain ⟨A, hR, hL⟩ := hsol.hasJump 0 z hz hzb3
    set sc := exp (-(2 * π * I / 3)) * z ^ (((α : ℂ) - 2) / 3)
    refine ⟨sc • (kmfwLeftMat α σ z * hpC0 α σ * A * kmfwT α 1), ?_, ?_⟩
    · exact (((hscCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hLcont z).tendsto.mono_left nhdsWithin_le_nhds).mul hR).mul hTR))
    · change HasBoundaryValue (kmfwPhiInvT α σ) (Ray.ofAngle (kmfwAngle 1)).left z
        (sc • (kmfwLeftMat α σ z * hpC0 α σ * A * kmfwT α 1) * kmfwAdjJump α 1)
      have hmul : sc • (kmfwLeftMat α σ z * hpC0 α σ * A * kmfwT α 1) * kmfwAdjJump α 1 =
          sc • (kmfwLeftMat α σ z * hpC0 α σ * (A * hpJ3) * kmfwT α 2) := by
        rw [Matrix.smul_mul]; congr 1
        simp only [Matrix.mul_assoc, hjm1]
      rw [hmul]
      exact (((hscCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hLcont z).tendsto.mono_left nhdsWithin_le_nhds).mul hL).mul hTL))
  · -- k = 2: ray `0`
    have hsl : z ∈ slitPlane :=
      mem_slitPlane_iff_arg.2 ⟨by rw [harg]; simp [kmfwAngle]; linarith [Real.pi_pos], hz0⟩
    have hmem : z ∈ (hpJumpData α).contourᶜ :=
      (hA3.mem_contour_compl (fun _ ↦ rfl)).2 ⟨hz0, fun j ↦ by
        rw [harg]; fin_cases j <;> simp [kmfwAngle, meijerAngle] <;> linarith [Real.pi_pos]⟩
    set sc := exp (-(2 * π * I / 3)) * z ^ (((α : ℂ) - 2) / 3)
    refine ⟨sc • (kmfwLeftMat α σ z * hpC0 α σ * hpPsi α σ z * kmfwT α 2), ?_, ?_⟩
    · exact (((hscCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hLcont z).tendsto.mono_left nhdsWithin_le_nhds).mul
          ((hPsiCont hmem).tendsto.mono_left nhdsWithin_le_nhds)).mul hTR))
    · change HasBoundaryValue (kmfwPhiInvT α σ) (Ray.ofAngle (kmfwAngle 2)).left z
        (sc • (kmfwLeftMat α σ z * hpC0 α σ * hpPsi α σ z * kmfwT α 2) * kmfwAdjJump α 2)
      rw [Matrix.smul_mul, Matrix.mul_assoc, hjm2]
      exact (((hscCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hLcont z).tendsto.mono_left nhdsWithin_le_nhds).mul
          ((hPsiCont hmem).tendsto.mono_left nhdsWithin_le_nhds)).mul hTL))
  · -- k = 3: ray `π/3`
    have hsl : z ∈ slitPlane :=
      mem_slitPlane_iff_arg.2 ⟨by rw [harg]; simp [kmfwAngle]; linarith [Real.pi_pos], hz0⟩
    obtain ⟨A, hR, hL⟩ := hsol.hasJump 1 z hz hzb3
    set sc := exp (-(2 * π * I / 3)) * z ^ (((α : ℂ) - 2) / 3)
    refine ⟨sc • (kmfwLeftMat α σ z * hpC0 α σ * A * kmfwT α 3), ?_, ?_⟩
    · exact (((hscCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hLcont z).tendsto.mono_left nhdsWithin_le_nhds).mul hR).mul hTR))
    · change HasBoundaryValue (kmfwPhiInvT α σ) (Ray.ofAngle (kmfwAngle 3)).left z
        (sc • (kmfwLeftMat α σ z * hpC0 α σ * A * kmfwT α 3) * kmfwAdjJump α 3)
      have hmul : sc • (kmfwLeftMat α σ z * hpC0 α σ * A * kmfwT α 3) * kmfwAdjJump α 3 =
          sc • (kmfwLeftMat α σ z * hpC0 α σ * (A * hpJ1) * kmfwT α 4) := by
        rw [Matrix.smul_mul]; congr 1
        simp only [Matrix.mul_assoc, hjm3]
      rw [hmul]
      exact (((hscCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hLcont z).tendsto.mono_left nhdsWithin_le_nhds).mul hL).mul hTL))
  · -- k = 4: ray `3π/4`
    have hsl : z ∈ slitPlane :=
      mem_slitPlane_iff_arg.2 ⟨by rw [harg]; simp [kmfwAngle]; linarith [Real.pi_pos], hz0⟩
    have hmem : z ∈ (hpJumpData α).contourᶜ :=
      (hA3.mem_contour_compl (fun _ ↦ rfl)).2 ⟨hz0, fun j ↦ by
        rw [harg]; fin_cases j <;> simp [kmfwAngle, meijerAngle] <;> linarith [Real.pi_pos]⟩
    set sc := exp (-(2 * π * I / 3)) * z ^ (((α : ℂ) - 2) / 3)
    refine ⟨sc • (kmfwLeftMat α σ z * hpC0 α σ * hpPsi α σ z * kmfwT α 4), ?_, ?_⟩
    · exact (((hscCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hLcont z).tendsto.mono_left nhdsWithin_le_nhds).mul
          ((hPsiCont hmem).tendsto.mono_left nhdsWithin_le_nhds)).mul hTR))
    · change HasBoundaryValue (kmfwPhiInvT α σ) (Ray.ofAngle (kmfwAngle 4)).left z
        (sc • (kmfwLeftMat α σ z * hpC0 α σ * hpPsi α σ z * kmfwT α 4) * kmfwAdjJump α 4)
      rw [Matrix.smul_mul, Matrix.mul_assoc, hjm4]
      exact (((hscCont hsl).tendsto.mono_left nhdsWithin_le_nhds).smul
        ((((hLcont z).tendsto.mono_left nhdsWithin_le_nhds).mul
          ((hPsiCont hmem).tendsto.mono_left nhdsWithin_le_nhds)).mul hTL))
  · -- k = 5: ray `π`
    change z ∈ (Ray.ofAngle π).carrier at hz
    have hre := Ray.re_neg_of_mem_pi hz
    have hnz : -z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp [hre.1]))
    obtain ⟨A, hR, hL⟩ := hsol.hasJump 2 z hz hzb3
    have hright : (Ray.ofAngle π).right = {w : ℂ | 0 < w.im} := by
      ext w; exact Ray.mem_right_pi
    have hleft : (Ray.ofAngle π).left = {w : ℂ | w.im < 0} := by
      ext w; exact Ray.mem_left_pi
    set e : ℂ := ((α : ℂ) - 2) / 3
    have hcont_neg : ContinuousAt (fun w : ℂ ↦ (-w) ^ e) z :=
      ((differentiableAt_id.neg).cpow_const hnz).continuousAt
    have hRpow : Tendsto (fun w : ℂ ↦ exp (-(2 * π * I / 3)) * w ^ e)
        (𝓝[(Ray.ofAngle π).right] z)
        (𝓝 (exp (-(2 * π * I / 3)) * (exp (π * I * e) * (-z) ^ e))) := by
      refine (tendsto_const_nhds.mul
        ((hcont_neg.tendsto.mono_left nhdsWithin_le_nhds).const_mul _)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwp : 0 < w.im := by simpa [hright] using hw
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hwp
      have hlog : log w = log (-w) + π * I := by rw [log_neg_of_im_pos hwp]; ring
      rw [cpow_def_of_ne_zero hw0, cpow_def_of_ne_zero (neg_ne_zero.2 hw0), hlog, add_mul,
        exp_add]; ring
    have hLpow : Tendsto (fun w : ℂ ↦ exp (-(2 * π * I / 3)) * w ^ e)
        (𝓝[(Ray.ofAngle π).left] z)
        (𝓝 (exp (-(2 * π * I / 3)) * (exp (-(π * I * e)) * (-z) ^ e))) := by
      refine (tendsto_const_nhds.mul
        ((hcont_neg.tendsto.mono_left nhdsWithin_le_nhds).const_mul _)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwn : w.im < 0 := by simpa [hleft] using hw
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hwn
      have hlog : log w = log (-w) - π * I := by rw [log_neg_of_im_neg hwn]; ring
      rw [cpow_def_of_ne_zero hw0, cpow_def_of_ne_zero (neg_ne_zero.2 hw0), hlog, sub_mul,
        sub_eq_add_neg, exp_add]; ring
    refine ⟨(exp (-(2 * π * I / 3)) * (exp (π * I * e) * (-z) ^ e)) •
        (kmfwLeftMat α σ z * hpC0 α σ * A * kmfwT α 5), ?_, ?_⟩
    · exact hRpow.smul ((((hLcont z).tendsto.mono_left nhdsWithin_le_nhds).mul hR).mul hTR)
    · change HasBoundaryValue (kmfwPhiInvT α σ) (Ray.ofAngle π).left z
        ((exp (-(2 * π * I / 3)) * (exp (π * I * e) * (-z) ^ e)) •
          (kmfwLeftMat α σ z * hpC0 α σ * A * kmfwT α 5) * kmfwAdjJump α 5)
      have hsc : exp (π * I * e) = exp (-(π * I * e)) * hpEta α := by
        rw [hpEta, ← exp_add]; congr 1; simp only [e]; ring
      have hmul : (exp (-(2 * π * I / 3)) * (exp (π * I * e) * (-z) ^ e)) •
            (kmfwLeftMat α σ z * hpC0 α σ * A * kmfwT α 5) * kmfwAdjJump α 5 =
          (exp (-(2 * π * I / 3)) * (exp (-(π * I * e)) * (-z) ^ e)) •
            (kmfwLeftMat α σ z * hpC0 α σ * (A * hpJ2 α) * kmfwT α 0) := by
        rw [hsc, Matrix.smul_mul]
        calc _ = (exp (-(2 * π * I / 3)) * (exp (-(π * I * e)) * (-z) ^ e)) •
              (kmfwLeftMat α σ z * hpC0 α σ * A * (hpEta α • (kmfwT α 5 * kmfwAdjJump α 5))) := by
              rw [Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]; congr 1; ring
          _ = _ := by rw [hjm5]; simp only [Matrix.mul_assoc]
      rw [hmul]
      exact hLpow.smul ((((hLcont z).tendsto.mono_left nhdsWithin_le_nhds).mul hL).mul hTL)

/-- **Chapter 9 (`[KMFW2011, RH problem 1.3]`):** Taking inverse-transpose recovers
`Φ_{α+1}(ζ; -σ) := (kmfwPhiInvT α σ ζ)⁻¹ᵀ`, whose jump matrices on all 6 outward rays are
`kmfwJumpOutward α` (and reversing the left-pointing rays `3π/4, π, -3π/4` gives the exact
left-to-right jumps of `[KMFW2011, RH problem 1.3]`). -/
theorem kmfwPhi_hasJump_of_adj (α σ : ℝ) :
    ∀ k : Fin 6, ∀ z ∈ (Ray.ofAngle (kmfwAngle k)).carrier,
      z ∉ (kmfwAdjJumpData α).basePoints →
      ∃ B : Matrix (Fin 3) (Fin 3) ℂ,
        HasBoundaryValue (fun w ↦ (kmfwPhiInvT α σ w)⁻¹ᵀ) (Ray.ofAngle (kmfwAngle k)).right z B ∧
        HasBoundaryValue (fun w ↦ (kmfwPhiInvT α σ w)⁻¹ᵀ) (Ray.ofAngle (kmfwAngle k)).left z
          (B * kmfwJumpOutward α k) := by
  have hdetL : ∀ z : ℂ, (kmfwLeftMat α σ z).det = z ^ 3 := fun z ↦ by
    simp [kmfwLeftMat, Matrix.det_fin_three]; ring
  have hdetC0 : (hpC0 α σ).det = 1 := by simp [hpC0, Matrix.det_fin_three]
  have hinv_cont : ∀ {M : Matrix (Fin 3) (Fin 3) ℂ}, M.det ≠ 0 →
      ContinuousAt (fun X : Matrix (Fin 3) (Fin 3) ℂ ↦ X⁻¹ᵀ) M := fun {M} hM ↦ by
    have hd : ContinuousAt (fun X : Matrix (Fin 3) (Fin 3) ℂ ↦ X.det) M :=
      (ModelRHP.differentiable_det M).continuousAt
    have hadj : ContinuousAt (fun X : Matrix (Fin 3) (Fin 3) ℂ ↦ X.adjugate) M :=
      (ModelRHP.differentiable_adjugate M).continuousAt
    have htr : Continuous fun X : Matrix (Fin 3) (Fin 3) ℂ ↦ Xᵀ :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
    have hinv : ContinuousAt (fun X : Matrix (Fin 3) (Fin 3) ℂ ↦ X⁻¹) M := by
      have hring : ContinuousAt (fun X : Matrix (Fin 3) (Fin 3) ℂ ↦ (X.det)⁻¹ • X.adjugate) M :=
        (hd.inv₀ hM).smul hadj
      refine hring.congr ?_
      filter_upwards with X
      simp [Matrix.inv_def]
    exact (htr.continuousAt.comp hinv)
  intro k z hz hzb
  have hz0 : z ≠ 0 := fun h0 ↦ hzb ⟨0, h0.symm⟩
  obtain ⟨A, hR, hL⟩ := kmfwPhiInvT_hasJump α σ k z hz hzb
  have hA_det : A.det ≠ 0 := by
    have hA6 := kmfwAngle_isSectorAngles
    have hdet_eq : ∀ᶠ w in 𝓝[(Ray.ofAngle (kmfwAngle k)).right] z,
        (kmfwPhiInvT α σ w).det =
          (exp (-(2 * π * I / 3)) * w ^ (((α : ℂ) - 2) / 3)) ^ 3 * w ^ 3 := by
      filter_upwards [sector_eventually_right hA6 k hz] with w hw
      have hwc : w ∈ (hpRHP α σ).contourᶜ := by
        refine (hp_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).2 ⟨hw.1, fun j ↦ ?_⟩
        set θ : ℝ := arg w
        have hlo : ∀ m : Fin 6, sectorLo kmfwAngle m =
            ![-π, -(3 * π / 4), -(π / 3), 0, π / 3, 3 * π / 4] m := fun m ↦ by
          fin_cases m <;> rfl
        have hw2 : ![-π, -(3 * π / 4), -(π / 3), 0, π / 3, 3 * π / 4] k < θ ∧
            θ < kmfwAngle k := by
          have := hw.2; rw [hlo] at this; exact this
        have hpi := Real.pi_pos
        fin_cases k <;> fin_cases j <;>
          (simp [kmfwAngle, meijerAngle] at hw2 ⊢; linarith)
      rw [kmfwPhiInvT, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_mul, hdetL, hdetC0, hpPsi_det α σ w hwc, det_kmfwT, mul_one, mul_one, mul_one]
    have hlim : Tendsto (fun w ↦ (kmfwPhiInvT α σ w).det)
        (𝓝[(Ray.ofAngle (kmfwAngle k)).right] z) (𝓝 A.det) :=
      (ModelRHP.differentiable_det A).continuousAt.tendsto.comp hR
    have hnorm_lim : Tendsto (fun w ↦ ‖(kmfwPhiInvT α σ w).det‖)
        (𝓝[(Ray.ofAngle (kmfwAngle k)).right] z) (𝓝 ‖A.det‖) := hlim.norm
    have hnorm_eq : ∀ᶠ w in 𝓝[(Ray.ofAngle (kmfwAngle k)).right] z,
        ‖(kmfwPhiInvT α σ w).det‖ = ‖w‖ ^ (α - 2) * ‖w‖ ^ 3 := by
      filter_upwards [hdet_eq] with w hw
      rw [hw, norm_mul, norm_pow, norm_mul, norm_pow]
      have hexp1 : ‖exp (-(2 * π * I / 3))‖ = 1 := by
        rw [norm_exp]; simp [show (-(2 * π * I / 3)).re = 0 by simp]
      rw [hexp1, one_mul, show (((α : ℂ) - 2) / 3) = (((α - 2) / 3 : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_real, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
      congr 2; push_cast; ring
    have hlim2 : Tendsto (fun w : ℂ ↦ ‖w‖ ^ (α - 2) * ‖w‖ ^ 3)
        (𝓝[(Ray.ofAngle (kmfwAngle k)).right] z) (𝓝 (‖z‖ ^ (α - 2) * ‖z‖ ^ 3)) := by
      have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
      have hc1 : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ (α - 2)) z :=
        (Real.continuousAt_rpow_const _ _ (Or.inl hnz)).comp continuous_norm.continuousAt
      have hc2 : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ 3) z :=
        (continuous_norm.pow 3).continuousAt
      exact (hc1.mul hc2).tendsto.mono_left nhdsWithin_le_nhds
    have hneBot : (𝓝[(Ray.ofAngle (kmfwAngle k)).right] z).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      set d := (Ray.ofAngle (kmfwAngle k)).dir
      have htend : Tendsto (fun t : ℝ ↦ z - I * (t : ℂ) * d) (𝓝[>] 0) (𝓝 z) := by
        have h0 : ContinuousAt (fun t : ℝ ↦ z - I * (t : ℂ) * d) 0 := by fun_prop
        simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      have hz_im : ((z - (Ray.ofAngle (kmfwAngle k)).base) * conj d).im = 0 :=
        ((Ray.ofAngle (kmfwAngle k)).mem_carrier_iff.1 hz).2
      have hdd : d * conj d = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (Ray.ofAngle _).norm_dir]; simp
      change ((z - I * (t : ℂ) * d - (Ray.ofAngle (kmfwAngle k)).base) * conj d).im < 0
      have hsub : (z - I * (t : ℂ) * d - (Ray.ofAngle (kmfwAngle k)).base) * conj d =
          (z - (Ray.ofAngle (kmfwAngle k)).base) * conj d - I * (t : ℂ) * (d * conj d) := by ring
      rw [hsub, hdd, mul_one, sub_im, hz_im, zero_sub, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      linarith
    have heq := tendsto_nhds_unique (hnorm_lim.congr' hnorm_eq) hlim2
    intro h0
    rw [h0, norm_zero] at heq
    have hpos : 0 < ‖z‖ ^ (α - 2) * ‖z‖ ^ 3 := by
      have := norm_pos_iff.2 hz0; positivity
    linarith
  have hJdet : (kmfwAdjJump α k).det ≠ 0 := by
    have h := congrArg Matrix.det (kmfwAdjJump_inv_transpose α k)
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hAJ_det : (A * kmfwAdjJump α k).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero hA_det hJdet
  refine ⟨A⁻¹ᵀ, (hinv_cont hA_det).tendsto.comp hR, ?_⟩
  have hinv_eq : (A * kmfwAdjJump α k)⁻¹ᵀ = A⁻¹ᵀ * kmfwJumpOutward α k := by
    have hJinv : (kmfwAdjJump α k)⁻¹ᵀ = kmfwJumpOutward α k := by
      have h2 := Matrix.inv_eq_right_inv (kmfwAdjJump_inv_transpose α k)
      rw [h2, Matrix.transpose_transpose]
    rw [Matrix.mul_inv_rev, Matrix.transpose_mul, hJinv]
  rw [← hinv_eq]
  exact (hinv_cont hAJ_det).tendsto.comp hL

end KMFW2011

end RiemannHilbert
