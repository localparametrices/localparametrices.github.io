module

public import LocalParametrices.Model.Hypergeometric
public import LocalParametrices.RiemannHilbert.Gauge

/-!
# Chapter 6 extensions: monodromy traces, diagonal/Jimbo gauge, cut move, and sign symmetries

Additional structural results for the Gauss hypergeometric parametrix (Chapter 6):

* `HGParam.trace_MInf`, `HGParam.trace_M₁`, `HGParam.trace_M₀`: traces of the three monodromy
  matrices `Tr M_k = 2 cos(2π θ_k)`.
* `HGData.diagGauge`, `HGData.diagGauge_hgSol`, `HGParam.hgSol_diagGauge_isSolution`,
  `HGParam.jimbo_gauge_eq`, `HGParam.jimbo_gauge_exists`: diagonal gauge family and Jimbo's
  purely rational residue gauge (Remark 6.3).
* `HGParam.altPsi`, `HGParam.altPsi_hasJump`, `HGParam.altPsi_analytic_neg`: equivalent branch
  cut on `[0, 1] ∪ (1, +∞)` with holomorphic continuation across `(-∞, 0)` (Remark 6.4).
* `HGParam.hgSol_negθ₀`, `HGParam.hgSol_negθ`, `HGParam.hgSol_negθ₁`: exact Weyl-type sign
  symmetries under `θ₀ ↦ -θ₀`, `θ_∞ ↦ -θ_∞`, and `θ₁ ↦ -θ₁` (Remark 6.6).
-/

@[expose] public section

open Complex Filter Topology Set Metric Bornology Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-- The constant diagonal gauge matrix `s^{σ₃} = diag(s, s⁻¹)`. -/
noncomputable def hgDiag (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![s, 0; 0, s⁻¹]

/-- The Pauli matrix `σ₁`. -/
def hgSigma1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem hgSigma1_sq : hgSigma1 * hgSigma1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hgSigma1]

theorem det_hgSigma1 : hgSigma1.det = -1 := by simp [hgSigma1]

theorem det_hgDiag {s : ℂ} (hs : s ≠ 0) : (hgDiag s).det = 1 := by
  simp [hgDiag, hs]

theorem hgDiag_mul_inv {s : ℂ} (hs : s ≠ 0) : hgDiag s * hgDiag s⁻¹ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hgDiag, hs]

theorem hgDiag_inv_mul {s : ℂ} (hs : s ≠ 0) : hgDiag s⁻¹ * hgDiag s = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hgDiag, hs]

theorem hgDiag_inv {s : ℂ} (hs : s ≠ 0) : (hgDiag s)⁻¹ = hgDiag s⁻¹ :=
  Matrix.inv_eq_right_inv (hgDiag_mul_inv hs)

theorem hgDiag_conj_expDiag {s : ℂ} (hs : s ≠ 0) (x L : ℂ) :
    hgDiag s * expDiag x L * hgDiag s⁻¹ = expDiag x L := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hgDiag, expDiag, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hs]
  · field_simp [hs]

theorem hgSigma1_conj_expDiag (x L : ℂ) :
    hgSigma1 * expDiag x L * hgSigma1 = expDiag (-x) L := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hgSigma1, expDiag, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Monodromy traces and determinants -/

namespace HGParam

variable (Q : HGParam)

theorem det_MInf : Q.MInf.det = 1 := det_expDiag _ _

theorem det_M₀ : Q.M₀.det = 1 := by
  rw [M₀, Matrix.det_mul, Q.det_M₁_inv, MInf, expDiag_inv, det_expDiag, one_mul]

/-- `Tr M_∞ = 2 cos(2π θ_∞)`. -/
theorem trace_MInf : Q.MInf.trace = 2 * cos (2 * π * Q.θ) := by
  rw [MInf, expDiag, Matrix.trace_fin_two_of, two_cos]
  congr 2 <;> ring

/-- `Tr M₁ = 2 cos(2π θ₁)`. -/
theorem trace_M₁ : Q.M₁.trace = 2 * cos (2 * π * Q.θ₁) := by
  have hs := Q.sin_ne_zero
  have hIs : I * sin (2 * π * Q.θ) ≠ 0 := mul_ne_zero I_ne_zero hs
  have he : exp (2 * π * I * Q.θ) - exp (-(2 * π * I * Q.θ)) = 2 * I * sin (2 * π * Q.θ) := by
    rw [sin, show 2 * π * Q.θ * I = 2 * π * I * Q.θ by ring,
      show -(2 * π * Q.θ) * I = -(2 * π * I * Q.θ) by ring]
    linear_combination -((exp (-(2 * π * I * Q.θ)) - exp (2 * π * I * Q.θ)) * I_sq)
  rw [M₁, Matrix.trace_smul, Matrix.trace_fin_two_of, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hIs]
  linear_combination cos (2 * π * Q.θ₁) * he

/-- `Tr M₀ = 2 cos(2π θ₀)`. -/
theorem trace_M₀ : Q.M₀.trace = 2 * cos (2 * π * Q.θ₀) := by
  have hs := Q.sin_ne_zero
  have hIs : I * sin (2 * π * Q.θ) ≠ 0 := mul_ne_zero I_ne_zero hs
  have he1 : exp (2 * π * I * Q.θ) * exp (-(2 * π * I * Q.θ)) = 1 := by
    rw [← exp_add]; simp
  have he2 : exp (2 * π * I * Q.θ) - exp (-(2 * π * I * Q.θ)) = 2 * I * sin (2 * π * Q.θ) := by
    rw [sin, show 2 * π * Q.θ * I = 2 * π * I * Q.θ by ring,
      show -(2 * π * Q.θ) * I = -(2 * π * I * Q.θ) by ring]
    linear_combination -((exp (-(2 * π * I * Q.θ)) - exp (2 * π * I * Q.θ)) * I_sq)
  have htr : Q.M₀.trace = Q.M₁ 1 1 * exp (-(2 * π * I * Q.θ)) +
      Q.M₁ 0 0 * exp (2 * π * I * Q.θ) := by
    rw [M₀, Q.M₁_inv, MInf, expDiag_inv]
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      expDiag, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      add_zero, zero_add]
    congr 2 <;> congr 1 <;> ring
  rw [htr]
  simp only [M₁, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [mul_assoc (I * sin (2 * π * Q.θ))⁻¹, mul_assoc (I * sin (2 * π * Q.θ))⁻¹, ← mul_add,
    inv_mul_eq_iff_eq_mul₀ hIs]
  linear_combination cos (2 * π * Q.θ₀) * he2 + cos (2 * π * Q.θ₁) * he1 -
    cos (2 * π * Q.θ₁) * he1

end HGParam

/-! ### Diagonal gauge family and Jimbo's rational gauge (Remark 6.3) -/

namespace HGData

variable (P : HGData)

/-- Diagonal gauge action on `HGData`: `(p₁₂, p₂₁) ↦ (s² p₁₂, s⁻² p₂₁)`. -/
noncomputable def diagGauge {s : ℂ} (hs : s ≠ 0) : HGData where
  θ₀ := P.θ₀
  θ₁ := P.θ₁
  θ := P.θ
  p := s ^ 2 * P.p
  q := (s ^ 2)⁻¹ * P.q
  two_θ := P.two_θ
  prod_eq := by
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    have : s ^ 2 * P.p * ((s ^ 2)⁻¹ * P.q) = P.p * P.q := by field_simp [hs2]
    rw [this]; exact P.prod_eq

theorem diagGauge_A₁ {s : ℂ} (hs : s ≠ 0) :
    (P.diagGauge hs).A₁ = hgDiag s * P.A₁ * hgDiag s⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagGauge, A₁, a₁, hgDiag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hs]

theorem diagGauge_A₀ {s : ℂ} (hs : s ≠ 0) :
    (P.diagGauge hs).A₀ = hgDiag s * P.A₀ * hgDiag s⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagGauge, A₀, a₁, hgDiag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hs]

theorem diagGauge_coef {s : ℂ} (hs : s ≠ 0) (ζ : ℂ) :
    (P.diagGauge hs).coef ζ = hgDiag s * P.coef ζ * hgDiag s⁻¹ := by
  rw [coef, coef, P.diagGauge_A₁ hs, P.diagGauge_A₀ hs, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem diagGauge_hgMat {s : ℂ} (hs : s ≠ 0) (w : ℂ) :
    (P.diagGauge hs).hgMat w = hgDiag s * P.hgMat w * hgDiag s⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagGauge, hgMat, diagFun, offFun, swap, hgDiag, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    field_simp [hs]

theorem diagGauge_hgExplicit {s : ℂ} (hs : s ≠ 0) (ζ : ℂ) :
    (P.diagGauge hs).hgExplicit ζ = hgDiag s * P.hgExplicit ζ * hgDiag s⁻¹ := by
  rw [hgExplicit, hgExplicit, P.diagGauge_hgMat hs]
  change hgDiag s * P.hgMat ζ⁻¹ * hgDiag s⁻¹ * expDiag P.θ (-log ζ) = _
  have hcomm : hgDiag s⁻¹ * expDiag P.θ (-log ζ) = expDiag P.θ (-log ζ) * hgDiag s⁻¹ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hgDiag, expDiag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  simp only [Matrix.mul_assoc, hcomm]

/-- On all of `ℂ \ (-∞, 1]`, the diagonally gauged solution is `s^{σ₃} Ψ(ζ) s^{-σ₃}`. -/
theorem diagGauge_hgSol {s : ℂ} (hs : s ≠ 0) {ζ : ℂ} (hζ : ζ ∈ hgDomain) :
    (P.diagGauge hs).hgSol ζ = hgDiag s * P.hgSol ζ * hgDiag s⁻¹ := by
  have hst : StarConvex ℝ (2 : ℂ) hgDomain := by
    exact_mod_cast starConvex_hgDomain (c := 2) one_lt_two
  have h2 : (2 : ℂ) ∈ hgDomain := mem_hgDomain.2 (Or.inl (by norm_num))
  have hY : ∀ z ∈ hgDomain, HasDerivAt (fun w ↦ hgDiag s * P.hgSol w * hgDiag s⁻¹)
      ((P.diagGauge hs).coef z * (hgDiag s * P.hgSol z * hgDiag s⁻¹)) z := fun z hz ↦ by
    refine (((P.hasDerivAt_hgSol hz).const_mul (hgDiag s)).mul_const (hgDiag s⁻¹)).congr_deriv ?_
    rw [P.diagGauge_coef hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (hgDiag s⁻¹) (hgDiag s), hgDiag_inv_mul hs, Matrix.one_mul]
  have hdet : ∀ z ∈ hgDomain, (hgDiag s * P.hgSol z * hgDiag s⁻¹).det ≠ 0 := fun z hz ↦ by
    rw [Matrix.det_mul, Matrix.det_mul, det_hgDiag hs, det_hgDiag (inv_ne_zero hs), P.det_hgSol hz]
    simp
  obtain ⟨C, hC⟩ := exists_eq_mul_const isOpen_hgDomain
    (hst.isPathConnected h2).isConnected.2 hY hdet fun z hz ↦ (P.diagGauge hs).hasDerivAt_hgSol hz
  have h2out : (2 : ℂ) ∈ hgOuter := ⟨mem_slitPlane_iff.2 (Or.inl (by norm_num)), by norm_num⟩
  have hC1 : C = 1 := by
    have h2eq := hC 2 h2
    rw [(P.diagGauge hs).hgSol_eq h2out.1 h2out.2, P.hgSol_eq h2out.1 h2out.2,
      P.diagGauge_hgExplicit hs] at h2eq
    exact mul_cancel_det (hdet 2 h2) (by
      rw [P.hgSol_eq h2out.1 h2out.2, Matrix.mul_one]
      exact h2eq.symm)
  rw [hC ζ hζ, hC1, Matrix.mul_one]

end HGData

namespace HGParam

variable (Q : HGParam)

/-- The diagonally conjugated local Frobenius condition for `Ψ^{(s)} = s^{σ₃} Ψ s^{-σ₃}`. -/
structure IsLocalGauge (s : ℂ) (Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  one : ∃ (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
    (∀ᶠ ζ in 𝓝 1, DifferentiableAt ℂ G ζ ∧ (G ζ).det ≠ 0) ∧ C.det ≠ 0 ∧
    C * (hgDiag s * Q.M₁ * hgDiag s⁻¹) = expDiag Q.θ₁ (2 * π * I) * C ∧
    ∀ᶠ ζ in 𝓝 1, ζ ∈ hgDomain → Ψ ζ = G ζ * expDiag Q.θ₁ (log (ζ - 1)) * C
  zero : ∃ (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
    (∀ᶠ ζ in 𝓝 0, DifferentiableAt ℂ G ζ ∧ (G ζ).det ≠ 0) ∧ C.det ≠ 0 ∧
    C * (hgDiag s * Q.M₀ * hgDiag s⁻¹) = expDiag Q.θ₀ (2 * π * I) * C ∧
    ∀ᶠ ζ in 𝓝 0, (0 < ζ.im → Ψ ζ = G ζ * expDiag Q.θ₀ (log ζ) * C) ∧
      (ζ.im < 0 → Ψ ζ = G ζ * expDiag Q.θ₀ (log ζ) * (C * (hgDiag s * Q.M₁⁻¹ * hgDiag s⁻¹)))

/-- The diagonally gauged model RHP (Remark 6.3): `M_∞` is preserved, while `M₁` and `Ψ₁`
are conjugated by `s^{σ₃}`, scaling `(p₁₂, p₂₁) ↦ (s² p₁₂, s⁻² p₂₁)`. -/
noncomputable def hgRHP_diagGauge (s : ℂ) : ModelRHP (Fin 2) (Fin 2) where
  ray := ![leftRay 1, leftRay 0]
  jump k ζ := if k = 0 ∧ 0 < ζ.re then hgDiag s * Q.M₁⁻¹ * hgDiag s⁻¹ else Q.MInf
  localBehavior := Q.IsLocalGauge s
  leftFactor _ := 1
  rightFactor ζ := expDiag Q.θ (-log ζ)
  expansion ζ := 1 + ζ⁻¹ • (hgDiag s * Q.coeffOne * hgDiag s⁻¹)
  decay := 2

theorem diagGauge_coeffOne {s : ℂ} (hs : s ≠ 0) :
    hgDiag s * Q.coeffOne * hgDiag s⁻¹ =
      !![-Q.toData.a₁, s ^ 2 * pCoeff Q.θ₀ Q.θ₁ Q.θ;
        (s ^ 2)⁻¹ * pCoeff Q.θ₀ Q.θ₁ (-Q.θ), Q.toData.a₁] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hgDiag, coeffOne, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hs]

/-- **Diagonal gauge invariance of the model RHP** (Remark 6.3): `Ψ^{(s)} = s^{σ₃} Ψ s^{-σ₃}`
solves the conjugated RHP `Q.hgRHP_diagGauge s`. -/
theorem hgSol_diagGauge_isSolution {s : ℂ} (hs : s ≠ 0) :
    (Q.hgRHP_diagGauge s).IsSolution fun ζ ↦ hgDiag s * Q.toData.hgSol ζ * hgDiag s⁻¹ := by
  refine Q.hgSol_isSolution.const_conj (M' := Q.hgRHP_diagGauge s) rfl (hgDiag s) (hgDiag s⁻¹)
    (hgDiag_mul_inv hs) (hgDiag_inv_mul hs) (fun k z ↦ ?_) (fun _ ↦ ?_) (fun z ↦ ?_)
    (fun z ↦ ?_) rfl ?_
  · change (if k = 0 ∧ 0 < z.re then hgDiag s * Q.M₁⁻¹ * hgDiag s⁻¹ else Q.MInf) =
      hgDiag s * (if k = 0 ∧ 0 < z.re then Q.M₁⁻¹ else Q.MInf) * hgDiag s⁻¹
    split_ifs
    · rfl
    · exact (hgDiag_conj_expDiag hs Q.θ (2 * π * I)).symm
  · change (1 : Matrix (Fin 2) (Fin 2) ℂ) = hgDiag s * 1 * hgDiag s⁻¹
    rw [Matrix.mul_one, hgDiag_mul_inv hs]
  · exact (hgDiag_conj_expDiag hs Q.θ (-log z)).symm
  · change 1 + z⁻¹ • (hgDiag s * Q.coeffOne * hgDiag s⁻¹) =
      hgDiag s * (1 + z⁻¹ • Q.coeffOne) * hgDiag s⁻¹
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hgDiag_mul_inv hs,
      Matrix.mul_smul, Matrix.smul_mul]
  · obtain ⟨⟨G₁, C₁, hG₁, hC₁, hCM₁, hf₁⟩, ⟨G₀, C₀, hG₀, hC₀, hCM₀, hf₀⟩⟩ := Q.hgSol_isLocal
    refine ⟨⟨fun ζ ↦ hgDiag s * G₁ ζ, C₁ * hgDiag s⁻¹, ?_, ?_, ?_, ?_⟩,
      ⟨fun ζ ↦ hgDiag s * G₀ ζ, C₀ * hgDiag s⁻¹, ?_, ?_, ?_, ?_⟩⟩
    · filter_upwards [hG₁] with ζ hζ
      exact ⟨hζ.1.const_mul _, by rw [Matrix.det_mul, det_hgDiag hs, one_mul]; exact hζ.2⟩
    · rw [Matrix.det_mul, det_hgDiag (inv_ne_zero hs), mul_one]; exact hC₁
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hgDiag s⁻¹) (hgDiag s), hgDiag_inv_mul hs, Matrix.one_mul,
        ← Matrix.mul_assoc C₁ Q.M₁, hCM₁, Matrix.mul_assoc]
    · filter_upwards [hf₁] with ζ hζ hd
      rw [hζ hd]; simp only [Matrix.mul_assoc]
    · filter_upwards [hG₀] with ζ hζ
      exact ⟨hζ.1.const_mul _, by rw [Matrix.det_mul, det_hgDiag hs, one_mul]; exact hζ.2⟩
    · rw [Matrix.det_mul, det_hgDiag (inv_ne_zero hs), mul_one]; exact hC₀
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hgDiag s⁻¹) (hgDiag s), hgDiag_inv_mul hs, Matrix.one_mul,
        ← Matrix.mul_assoc C₀ Q.M₀, hCM₀, Matrix.mul_assoc]
    · filter_upwards [hf₀] with ζ hζ
      refine ⟨fun hi ↦ by rw [hζ.1 hi]; simp only [Matrix.mul_assoc], fun hi ↦ ?_⟩
      rw [hζ.2 hi]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hgDiag s⁻¹) (hgDiag s), hgDiag_inv_mul hs, Matrix.one_mul]

/-- Jimbo's purely rational residue matrix `A₁^rat` (Remark 6.3, `(6.2.15)`). -/
noncomputable def jimboA₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 * Q.θ)⁻¹ • !![Q.θ₀ ^ 2 - Q.θ₁ ^ 2 - Q.θ ^ 2, Q.θ₀ ^ 2 - (Q.θ - Q.θ₁) ^ 2;
    (Q.θ + Q.θ₁) ^ 2 - Q.θ₀ ^ 2, Q.θ ^ 2 + Q.θ₁ ^ 2 - Q.θ₀ ^ 2]

/-- Jimbo's purely rational residue matrix `A₀^rat = -θ_∞ σ₃ - A₁^rat` (Remark 6.3). -/
noncomputable def jimboA₀ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Q.θ, 0; 0, Q.θ] - Q.jimboA₁

/-- **Jimbo's rational gauge** (Remark 6.3): choosing
`s² = -((θ_∞ - θ₁)² - θ₀²) / (2 θ_∞ (2 θ_∞ - 1) p₁₂)` removes all Gamma ratios from `A₁, A₀`. -/
theorem jimbo_gauge_eq {s : ℂ}
    (hs2 : s ^ 2 = -((Q.θ - Q.θ₁) ^ 2 - Q.θ₀ ^ 2) /
      (2 * Q.θ * (2 * Q.θ - 1) * pCoeff Q.θ₀ Q.θ₁ Q.θ)) :
    s ≠ 0 ∧ hgDiag s * Q.toData.A₁ * hgDiag s⁻¹ = Q.jimboA₁ ∧
      hgDiag s * Q.toData.A₀ * hgDiag s⁻¹ = Q.jimboA₀ := by
  obtain ⟨n1, n2, n3, n4⟩ := Q.ne_int
  have hθ : Q.θ ≠ 0 := Q.toData.θ_ne_zero
  have h2θ1 : 2 * Q.θ - 1 ≠ 0 := fun h ↦ Q.two_θ 1 (by push_cast; linear_combination h)
  have hp : pCoeff Q.θ₀ Q.θ₁ Q.θ ≠ 0 := Q.pCoeff_ne_zero
  have hnum : (Q.θ - Q.θ₁) ^ 2 - Q.θ₀ ^ 2 ≠ 0 := by
    have hfac : (Q.θ - Q.θ₁) ^ 2 - Q.θ₀ ^ 2 = (Q.θ - Q.θ₁ - Q.θ₀) * (Q.θ - Q.θ₁ + Q.θ₀) := by ring
    rw [hfac]
    exact mul_ne_zero (by simpa using n3 0) (by simpa using n4 0)
  have hs2_ne : s ^ 2 ≠ 0 := by
    rw [hs2]
    exact div_ne_zero (neg_ne_zero.2 hnum) (mul_ne_zero (mul_ne_zero (by simp [hθ]) h2θ1) hp)
  have hs : s ≠ 0 := fun h ↦ hs2_ne (by simp [h])
  have hA1 : hgDiag s * Q.toData.A₁ * hgDiag s⁻¹ = Q.jimboA₁ := by
    have hmul := Q.pCoeff_mul
    ext i j
    fin_cases i <;> fin_cases j
    · simp [hgDiag, HGData.A₁, HGData.a₁, toData, jimboA₁, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hs, hθ]
    · simp [hgDiag, HGData.A₁, toData, jimboA₁, Matrix.mul_apply, Fin.sum_univ_two]
      have h1 : s * ((2 * Q.θ - 1) * pCoeff Q.θ₀ Q.θ₁ Q.θ) * s =
          s ^ 2 * ((2 * Q.θ - 1) * pCoeff Q.θ₀ Q.θ₁ Q.θ) := by ring
      rw [h1, hs2]
      field_simp [hθ, h2θ1, hp]
      rw [mul_div_cancel_right₀ _ (fun h ↦ h2θ1 (by linear_combination h) : Q.θ * 2 - 1 ≠ 0)]
      ring
    · simp [hgDiag, HGData.A₁, toData, jimboA₁, Matrix.mul_apply, Fin.sum_univ_two]
      have h1 : s⁻¹ * ((2 * Q.θ + 1) * pCoeff Q.θ₀ Q.θ₁ (-Q.θ)) * s⁻¹ =
          (s ^ 2)⁻¹ * ((2 * Q.θ + 1) * pCoeff Q.θ₀ Q.θ₁ (-Q.θ)) := by
        rw [sq, mul_inv]; ring
      rw [h1, hs2]
      field_simp [hθ, h2θ1, hp, hnum]
      linear_combination hmul
    · simp [hgDiag, HGData.A₁, HGData.a₁, toData, jimboA₁, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hs, hθ]; ring
  have hA0 : hgDiag s * Q.toData.A₀ * hgDiag s⁻¹ = Q.jimboA₀ := by
    have hsum : Q.toData.A₀ = !![-Q.θ, 0; 0, Q.θ] - Q.toData.A₁ := by
      have := Q.toData.A₀_add_A₁
      exact eq_sub_of_add_eq this
    have hdiag : hgDiag s * !![-Q.θ, 0; 0, Q.θ] * hgDiag s⁻¹ = !![-Q.θ, 0; 0, Q.θ] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hgDiag, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hs]
    rw [hsum, Matrix.mul_sub, Matrix.sub_mul, hdiag, hA1, jimboA₀]
  exact ⟨hs, hA1, hA0⟩

/-- Existence of a Jimbo rational gauge factor `s ∈ ℂ*`. -/
theorem jimbo_gauge_exists :
    ∃ s : ℂ, s ≠ 0 ∧ hgDiag s * Q.toData.A₁ * hgDiag s⁻¹ = Q.jimboA₁ ∧
      hgDiag s * Q.toData.A₀ * hgDiag s⁻¹ = Q.jimboA₀ := by
  set w : ℂ := -((Q.θ - Q.θ₁) ^ 2 - Q.θ₀ ^ 2) /
    (2 * Q.θ * (2 * Q.θ - 1) * pCoeff Q.θ₀ Q.θ₁ Q.θ)
  obtain ⟨n1, n2, n3, n4⟩ := Q.ne_int
  have hθ : Q.θ ≠ 0 := Q.toData.θ_ne_zero
  have h2θ1 : 2 * Q.θ - 1 ≠ 0 := fun h ↦ Q.two_θ 1 (by push_cast; linear_combination h)
  have hp : pCoeff Q.θ₀ Q.θ₁ Q.θ ≠ 0 := Q.pCoeff_ne_zero
  have hnum : (Q.θ - Q.θ₁) ^ 2 - Q.θ₀ ^ 2 ≠ 0 := by
    have hfac : (Q.θ - Q.θ₁) ^ 2 - Q.θ₀ ^ 2 = (Q.θ - Q.θ₁ - Q.θ₀) * (Q.θ - Q.θ₁ + Q.θ₀) := by ring
    rw [hfac]
    exact mul_ne_zero (by simpa using n3 0) (by simpa using n4 0)
  have hw : w ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 hnum) (mul_ne_zero (mul_ne_zero (by simp [hθ]) h2θ1) hp)
  refine ⟨exp (log w / 2), Q.jimbo_gauge_eq ?_⟩
  rw [sq, ← exp_add, add_halves, exp_log hw]

end HGParam

/-! ### Equivalent cut on `[0, 1] ∪ (1, +∞)` (Remark 6.4) -/

/-- The ray from the real point `a` to `+∞`. -/
def rightRay (a : ℝ) : Ray := ⟨a, 1, by simp⟩

theorem mem_rightRay {a : ℝ} {z : ℂ} : z ∈ (rightRay a).carrier ↔ a < z.re ∧ z.im = 0 := by
  rw [Ray.mem_carrier_iff]; simp [rightRay]

theorem rightRay_left (a : ℝ) : (rightRay a).left = {z | 0 < z.im} := by
  ext z; simp [Ray.left, rightRay]

theorem rightRay_right (a : ℝ) : (rightRay a).right = {z | z.im < 0} := by
  ext z; simp [Ray.right, rightRay]

namespace HGParam

variable (Q : HGParam)

/-- The transformed solution `Ψ̃` of Remark 6.4 with branch cut on `[0, 1] ∪ (1, +∞)`. -/
noncomputable def altPsi (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if ζ.im < 0 then Q.toData.hgSol ζ * Q.MInf⁻¹ else Q.toData.hgSol ζ

/-- Jump data on `[0, 1] ∪ (1, +∞)` oriented left-to-right (outward `1 → +∞`):
`M₀⁻¹` on `(0, 1)` and `M_∞` on `(1, +∞)`. -/
noncomputable def altJumpData : JumpData (Fin 2) (Fin 2) where
  ray := ![rightRay 0, rightRay 1]
  jump k ζ := if k = 0 ∧ ζ.re < 1 then Q.M₀⁻¹ else Q.MInf

theorem altJumpData_basePoints : Q.altJumpData.basePoints = {0, 1} := by
  ext z
  simp only [JumpData.basePoints, mem_range, Fin.exists_fin_two, altJumpData,
    Matrix.cons_val_zero, Matrix.cons_val_one, rightRay, ofReal_zero, ofReal_one,
    mem_insert_iff, mem_singleton_iff]
  rw [eq_comm, eq_comm (a := (1 : ℂ))]

theorem M₀_inv_eq : Q.M₀⁻¹ = Q.MInf * Q.M₁ := by
  refine Matrix.inv_eq_right_inv ?_
  have h1 := Q.MInf_mul_M₁_mul_M₀
  have h2 : Q.M₀ * (Q.MInf * Q.M₁) = 1 := by
    have hM₀ : IsUnit Q.M₀.det := by rw [Q.det_M₀]; exact isUnit_one
    have hMInf : IsUnit Q.MInf.det := by rw [Q.det_MInf]; exact isUnit_one
    have hM₁ : IsUnit Q.M₁.det := by rw [Q.det_M₁]; exact isUnit_one
    rw [M₀, Matrix.mul_assoc, ← Matrix.mul_assoc Q.MInf⁻¹, Matrix.nonsing_inv_mul _ hMInf,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ hM₁]
  exact h2

/-- **Jump relations on `[0, 1] ∪ (1, +∞)`** (Remark 6.4):
`Ψ̃₊ = Ψ̃₋ M₀⁻¹` on `(0, 1)` (`0 → 1`) and `Ψ̃₊ = Ψ̃₋ M_∞` on `(1, +∞)` (`1 → +∞`). -/
theorem altPsi_hasJump : Q.altJumpData.HasJump Q.altPsi := by
  intro k z hz hb
  obtain ⟨G₁, G₀, C, C₁, C₂, h⟩ := Q.toData.exists_connection Q.two_θ₀ Q.two_θ₁
  rw [altJumpData_basePoints] at hb
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hb
  have hz' : 0 < z.re ∧ z.im = 0 ∧ (k = 1 → 1 < z.re) := by
    fin_cases k
    · exact ⟨(mem_rightRay.1 hz).1, (mem_rightRay.1 hz).2, by simp⟩
    · exact ⟨zero_lt_one.trans (mem_rightRay.1 hz).1, (mem_rightRay.1 hz).2,
        fun _ ↦ (mem_rightRay.1 hz).1⟩
  have hx : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz'.2.1])
  have hl : (Q.altJumpData.ray k).left = {w | 0 < w.im} := by
    fin_cases k <;> exact rightRay_left _
  have hr : (Q.altJumpData.ray k).right = {w | w.im < 0} := by
    fin_cases k <;> exact rightRay_right _
  rw [hl, hr]
  change ∃ A, HasBoundaryValue Q.altPsi {w | w.im < 0} z A ∧
    HasBoundaryValue Q.altPsi {w | 0 < w.im} z (A * if k = 0 ∧ z.re < 1 then Q.M₀⁻¹ else Q.MInf)
  have hMInf_mul : Q.MInf⁻¹ * Q.MInf = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [Q.det_MInf]; exact isUnit_one)
  have hM₁_mul : Q.M₁⁻¹ * Q.M₁ = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [Q.det_M₁]; exact isUnit_one)
  rcases lt_or_gt_of_ne (show z.re ≠ 1 from fun h1 ↦ hb.2 (by rw [hx, h1, ofReal_one]))
    with hlt | hgt
  · have hk : k = 0 := by
      fin_cases k
      · rfl
      · exact absurd (hz'.2.2 rfl) hlt.not_gt
    rw [ite_eq_left ⟨hk, hlt⟩]
    obtain ⟨A, hApos, hAneg⟩ := h.segment z.re hz'.1 hlt
    change Tendsto Q.toData.hgSol (𝓝[{z | z.im < 0}] (z.re : ℂ))
      (𝓝 (A * (C⁻¹ * expDiag Q.θ₁ (-(2 * π * I)) * C))) at hAneg
    rw [← hx] at hApos hAneg
    rw [h.monodromy_eq, ← Q.M₁_inv] at hAneg
    refine ⟨A * Q.M₁⁻¹ * Q.MInf⁻¹, ?_, ?_⟩
    · refine (hAneg.mul_const Q.MInf⁻¹).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [altPsi, ite_eq_left hw]
    · have hprod : A * Q.M₁⁻¹ * Q.MInf⁻¹ * Q.M₀⁻¹ = A := by
        rw [Q.M₀_inv_eq]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q.MInf⁻¹ Q.MInf, hMInf_mul, Matrix.one_mul, hM₁_mul, Matrix.mul_one]
      rw [hprod]
      refine hApos.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [altPsi, ite_eq_right (not_lt.2 (le_of_lt hw))]
  · rw [ite_eq_right fun h1 ↦ absurd h1.2 hgt.not_gt]
    have hzd : z ∈ hgDomain := mem_hgDomain.2 (Or.inl hgt)
    have hcont : ContinuousAt Q.toData.hgSol z := (Q.toData.hasDerivAt_hgSol hzd).continuousAt
    refine ⟨Q.toData.hgSol z * Q.MInf⁻¹, ?_, ?_⟩
    · refine ((hcont.tendsto.mono_left nhdsWithin_le_nhds).mul_const Q.MInf⁻¹).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [altPsi, ite_eq_left hw]
    · rw [Matrix.mul_assoc, hMInf_mul, Matrix.mul_one]
      refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [altPsi, ite_eq_right (not_lt.2 (le_of_lt hw))]

/-- **Holomorphic continuation across `(-∞, 0)`** (Remark 6.4): `Ψ̃` agrees on `{Im ζ ≠ 0}`
with a function holomorphic on `{ζ | -ζ ∈ slitPlane}` (which contains `(-∞, 0)`). -/
theorem altPsi_analytic_neg : ∃ Φ : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ ζ, -ζ ∈ slitPlane → DifferentiableAt ℂ Φ ζ) ∧
    ∀ ζ : ℂ, ζ.im ≠ 0 → Q.altPsi ζ = Φ ζ := by
  obtain ⟨Φ₀, D₁, D₂, hΦ₀, hD₁, hD₂, hfpos, hfneg⟩ := Q.toData.exists_form_neg
  obtain ⟨G₁, G₀, C, C₁, C₂, hconn⟩ := Q.toData.exists_connection Q.two_θ₀ Q.two_θ₁
  have hrel : D₂ = D₁ * Q.MInf := by
    obtain ⟨A, hApos, hAneg⟩ := hconn.negative (-1) (by norm_num)
    have hs : -((-1 : ℝ) : ℂ) ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp))
    have hc := (hΦ₀ ((-1 : ℝ) : ℂ) hs).1.continuousAt
    have u1 := tendsto_of_formula (S := {z | 0 < z.im}) (Ψ := Q.toData.hgSol)
      (F := fun z ↦ Φ₀ z * D₁) univ_mem (hc.mul continuousAt_const) fun z _ hi ↦ hfpos z hi
    have u2 := tendsto_of_formula (S := {z | z.im < 0}) (Ψ := Q.toData.hgSol)
      (F := fun z ↦ Φ₀ z * D₂) univ_mem (hc.mul continuousAt_const) fun z _ hi ↦ hfneg z hi
    have v1 := tendsto_nhds_unique u1 hApos
    have v2 := tendsto_nhds_unique u2 hAneg
    refine mul_cancel_det (hΦ₀ ((-1 : ℝ) : ℂ) hs).2 ?_
    rw [v2, ← v1, Matrix.mul_assoc]; rfl
  refine ⟨fun ζ ↦ Φ₀ ζ * D₁, fun ζ hζ ↦ (hΦ₀ ζ hζ).1.mul_const D₁, fun ζ hζ ↦ ?_⟩
  rcases hζ.lt_or_gt with hi | hi
  · rw [altPsi, ite_eq_left hi, hfneg ζ hi, hrel, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (by rw [Q.det_MInf]; exact isUnit_one), Matrix.mul_one]
  · rw [altPsi, ite_eq_right (not_lt.2 hi.le), hfpos ζ hi]

end HGParam

/-! ### Exact Weyl-type sign symmetries (Remark 6.6) -/

namespace HGParam

variable (Q : HGParam)

/-- Negating `θ₀` preserves the non-resonance conditions. -/
def negθ₀ : HGParam where
  θ₀ := -Q.θ₀
  θ₁ := Q.θ₁
  θ := Q.θ
  two_θ₀ k h := Q.two_θ₀ (-k) (by push_cast; linear_combination -h)
  two_θ₁ := Q.two_θ₁
  two_θ := Q.two_θ
  sum_ppp k h := Q.sum_pmm (-k) (by push_cast; linear_combination -h)
  sum_ppm k h := Q.sum_pmp (-k) (by push_cast; linear_combination -h)
  sum_pmp k h := Q.sum_ppm (-k) (by push_cast; linear_combination -h)
  sum_pmm k h := Q.sum_ppp (-k) (by push_cast; linear_combination -h)

/-- Negating `θ₁` preserves the non-resonance conditions. -/
def negθ₁ : HGParam where
  θ₀ := Q.θ₀
  θ₁ := -Q.θ₁
  θ := Q.θ
  two_θ₀ := Q.two_θ₀
  two_θ₁ k h := Q.two_θ₁ (-k) (by push_cast; linear_combination -h)
  two_θ := Q.two_θ
  sum_ppp k h := Q.sum_pmp k (by linear_combination h)
  sum_ppm k h := Q.sum_pmm k (by linear_combination h)
  sum_pmp k h := Q.sum_ppp k (by linear_combination h)
  sum_pmm k h := Q.sum_ppm k (by linear_combination h)

/-- Negating `θ_∞` preserves the non-resonance conditions. -/
def negθ : HGParam where
  θ₀ := Q.θ₀
  θ₁ := Q.θ₁
  θ := -Q.θ
  two_θ₀ := Q.two_θ₀
  two_θ₁ := Q.two_θ₁
  two_θ k h := Q.two_θ (-k) (by push_cast; linear_combination -h)
  sum_ppp k h := Q.sum_ppm k (by linear_combination h)
  sum_ppm k h := Q.sum_ppp k (by linear_combination h)
  sum_pmp k h := Q.sum_pmm k (by linear_combination h)
  sum_pmm k h := Q.sum_pmp k (by linear_combination h)

/-- **Sign symmetry `θ₀ ↦ -θ₀`** (Remark 6.6): `Ψ(ζ; -θ₀, θ₁, θ_∞) = Ψ(ζ; θ₀, θ₁, θ_∞)`. -/
theorem hgSol_negθ₀ {ζ : ℂ} (hζ : ζ ∈ hgDomain) :
    Q.negθ₀.toData.hgSol ζ = Q.toData.hgSol ζ := by
  have hM₁ : Q.negθ₀.M₁ = Q.M₁ := by
    simp only [M₁, negθ₀, mul_neg, Complex.cos_neg]
  have hMInf : Q.negθ₀.MInf = Q.MInf := rfl
  have hM₀ : Q.negθ₀.M₀ = Q.M₀ := by rw [M₀, M₀, hM₁, hMInf]
  have hp : ∀ t : ℂ, pCoeff (-Q.θ₀) Q.θ₁ t = pCoeff Q.θ₀ Q.θ₁ t := fun t ↦ by
    simp only [pCoeff, sub_neg_eq_add, show 1 - t - Q.θ₁ + -Q.θ₀ = 1 - t - Q.θ₁ - Q.θ₀ by ring,
      show t - Q.θ₁ + -Q.θ₀ = t - Q.θ₁ - Q.θ₀ by ring]
    ring
  have hcoeff : Q.negθ₀.coeffOne = Q.coeffOne := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coeffOne, negθ₀, HGData.a₁, toData, hp]
  have hsol : Q.negθ₀.hgRHP.IsSolution Q.toData.hgSol := by
    have h0 := Q.hgSol_isSolution
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact h0.differentiableOn
    · intro k z hz hb
      have hj := h0.hasJump k z hz hb
      simpa [hgRHP, hM₁, hMInf] using hj
    · obtain ⟨⟨G₁, C₁, hG₁, hC₁, hCM₁, hf₁⟩, ⟨G₀, C₀, hG₀, hC₀, hCM₀, hf₀⟩⟩ := Q.hgSol_isLocal
      refine ⟨⟨G₁, C₁, hG₁, hC₁, ?_, hf₁⟩,
        ⟨fun z ↦ G₀ z * hgSigma1, hgSigma1 * C₀, ?_, ?_, ?_, ?_⟩⟩
      · rw [hM₁]; exact hCM₁
      · filter_upwards [hG₀] with z hz
        exact ⟨hz.1.mul_const _, by rw [Matrix.det_mul, det_hgSigma1]; simp [hz.2]⟩
      · rw [Matrix.det_mul, det_hgSigma1]; simp [hC₀]
      · rw [hM₀, Matrix.mul_assoc, hCM₀]
        change hgSigma1 * (expDiag Q.θ₀ (2 * π * I) * C₀) =
          expDiag (-Q.θ₀) (2 * π * I) * (hgSigma1 * C₀)
        rw [← hgSigma1_conj_expDiag, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc hgSigma1 hgSigma1, hgSigma1_sq, Matrix.one_mul]
      · filter_upwards [hf₀] with z hz
        have hstep : ∀ R : Matrix (Fin 2) (Fin 2) ℂ,
            G₀ z * hgSigma1 * expDiag (-Q.θ₀) (log z) * (hgSigma1 * R) =
              G₀ z * expDiag Q.θ₀ (log z) * R := fun R ↦ by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc hgSigma1 (expDiag (-Q.θ₀) (log z)),
            ← Matrix.mul_assoc (hgSigma1 * expDiag (-Q.θ₀) (log z)) hgSigma1,
            hgSigma1_conj_expDiag, neg_neg]
        refine ⟨fun hi ↦ by rw [hz.1 hi]; exact (hstep C₀).symm, fun hi ↦ ?_⟩
        rw [hz.2 hi, hM₁, Matrix.mul_assoc hgSigma1 C₀]
        exact (hstep (C₀ * Q.M₁⁻¹)).symm
    · have hat : Q.negθ₀.hgRHP.atInfinity = Q.hgRHP.atInfinity := by
        simp only [ModelRHP.atInfinity, hgRHP_contour]
      rw [hat]
      refine h0.isBigO.congr_left fun z ↦ ?_
      change _ = (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * Q.toData.hgSol z *
          (expDiag Q.θ (-log z))⁻¹ - (1 + z⁻¹ • Q.negθ₀.coeffOne)
      rw [hcoeff]; rfl
  exact (Q.negθ₀.hgRHP_unique hsol ζ hζ).symm

/-- **Sign symmetry `θ_∞ ↦ -θ_∞`** (Remark 6.6):
`Ψ(ζ; θ₀, θ₁, -θ_∞) = σ₁ Ψ(ζ; θ₀, θ₁, θ_∞) σ₁`. -/
theorem hgSol_negθ {ζ : ℂ} (hζ : ζ ∈ hgDomain) :
    Q.negθ.toData.hgSol ζ = hgSigma1 * Q.toData.hgSol ζ * hgSigma1 := by
  have hMInf : Q.negθ.MInf = hgSigma1 * Q.MInf * hgSigma1 := by
    rw [MInf, MInf, negθ, hgSigma1_conj_expDiag]
  have hM₁ : Q.negθ.M₁ = hgSigma1 * Q.M₁ * hgSigma1 := by
    have hcos1 : cos (2 * π * (-Q.θ - Q.θ₁)) = cos (2 * π * (Q.θ + Q.θ₁)) := by
      rw [show 2 * π * (-Q.θ - Q.θ₁) = -(2 * π * (Q.θ + Q.θ₁)) by ring, Complex.cos_neg]
    have hcos2 : cos (2 * π * (-Q.θ + Q.θ₁)) = cos (2 * π * (Q.θ - Q.θ₁)) := by
      rw [show 2 * π * (-Q.θ + Q.θ₁) = -(2 * π * (Q.θ - Q.θ₁)) by ring, Complex.cos_neg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M₁, negθ, hgSigma1, hcos1, hcos2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hM₁_inv : Q.negθ.M₁⁻¹ = hgSigma1 * Q.M₁⁻¹ * hgSigma1 := by
    rw [hM₁, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hgSigma1_sq,
      Matrix.mul_assoc]
  have hM₀ : Q.negθ.M₀ = hgSigma1 * Q.M₀ * hgSigma1 := by
    rw [M₀, M₀, hM₁_inv, hMInf, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.inv_eq_right_inv hgSigma1_sq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc hgSigma1 hgSigma1, hgSigma1_sq, Matrix.one_mul]
  have hcoeff : Q.negθ.coeffOne = hgSigma1 * Q.coeffOne * hgSigma1 := by
    have ha : Q.negθ.toData.a₁ = -Q.toData.a₁ := by
      simp [negθ, toData, HGData.a₁]; ring
    rw [coeffOne, coeffOne, ha]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [negθ, hgSigma1, Matrix.mul_apply, Fin.sum_univ_two]
  have hsol : Q.negθ.hgRHP.IsSolution fun z ↦ hgSigma1 * Q.toData.hgSol z * hgSigma1 := by
    refine Q.hgSol_isSolution.sandwich (R' := Q.negθ.hgRHP) rfl hgSigma1_sq (fun k z ↦ ?_)
      (fun _ ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) rfl ?_
    · change (if k = 0 ∧ 0 < z.re then Q.negθ.M₁⁻¹ else Q.negθ.MInf) =
        hgSigma1 * (if k = 0 ∧ 0 < z.re then Q.M₁⁻¹ else Q.MInf) * hgSigma1
      split_ifs
      · exact hM₁_inv
      · exact hMInf
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) = hgSigma1 * 1 * hgSigma1
      rw [Matrix.mul_one, hgSigma1_sq]
    · change expDiag (-Q.θ) (-log z) = hgSigma1 * expDiag Q.θ (-log z) * hgSigma1
      exact (hgSigma1_conj_expDiag Q.θ (-log z)).symm
    · change 1 + z⁻¹ • Q.negθ.coeffOne = hgSigma1 * (1 + z⁻¹ • Q.coeffOne) * hgSigma1
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hgSigma1_sq, Matrix.mul_smul,
        Matrix.smul_mul, hcoeff]
    · obtain ⟨⟨G₁, C₁, hG₁, hC₁, hCM₁, hf₁⟩, ⟨G₀, C₀, hG₀, hC₀, hCM₀, hf₀⟩⟩ := Q.hgSol_isLocal
      refine ⟨⟨fun z ↦ hgSigma1 * G₁ z, C₁ * hgSigma1, ?_, ?_, ?_, ?_⟩,
        ⟨fun z ↦ hgSigma1 * G₀ z, C₀ * hgSigma1, ?_, ?_, ?_, ?_⟩⟩
      · filter_upwards [hG₁] with z hz
        exact ⟨hz.1.const_mul _, by rw [Matrix.det_mul, det_hgSigma1]; simp [hz.2]⟩
      · rw [Matrix.det_mul, det_hgSigma1]; simp [hC₁]
      · rw [hM₁]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc hgSigma1 hgSigma1, hgSigma1_sq, Matrix.one_mul,
          ← Matrix.mul_assoc C₁ Q.M₁, hCM₁, Matrix.mul_assoc]; rfl
      · filter_upwards [hf₁] with z hz hd
        rw [hz hd]; simp only [Matrix.mul_assoc]; rfl
      · filter_upwards [hG₀] with z hz
        exact ⟨hz.1.const_mul _, by rw [Matrix.det_mul, det_hgSigma1]; simp [hz.2]⟩
      · rw [Matrix.det_mul, det_hgSigma1]; simp [hC₀]
      · rw [hM₀]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc hgSigma1 hgSigma1, hgSigma1_sq, Matrix.one_mul,
          ← Matrix.mul_assoc C₀ Q.M₀, hCM₀, Matrix.mul_assoc]; rfl
      · filter_upwards [hf₀] with z hz
        refine ⟨fun hi ↦ by rw [hz.1 hi]; simp only [Matrix.mul_assoc]; rfl, fun hi ↦ ?_⟩
        rw [hz.2 hi, hM₁_inv]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc hgSigma1 hgSigma1, hgSigma1_sq, Matrix.one_mul]; rfl
  exact (Q.negθ.hgRHP_unique hsol ζ hζ).symm

/-- The squared gauge factor `κ²` for the `θ₁ ↦ -θ₁` symmetry (Remark 6.6). -/
noncomputable def kappaSq : ℂ :=
  (sin (π * (Q.θ + Q.θ₁ + Q.θ₀)) * sin (π * (Q.θ + Q.θ₁ - Q.θ₀))) /
    (sin (π * (Q.θ - Q.θ₁ + Q.θ₀)) * sin (π * (Q.θ - Q.θ₁ - Q.θ₀)))

private theorem sin_pi_ne_zero_of_ne_int {z : ℂ} (h : ∀ k : ℤ, z ≠ k) : sin (π * z) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h0
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact h k (mul_left_cancel₀ hπ (by linear_combination hk))

theorem kappaSq_ne_zero : Q.kappaSq ≠ 0 := by
  obtain ⟨n1, n2, n3, n4⟩ := Q.ne_int
  exact div_ne_zero
    (mul_ne_zero (sin_pi_ne_zero_of_ne_int n1) (sin_pi_ne_zero_of_ne_int n2))
    (mul_ne_zero (sin_pi_ne_zero_of_ne_int n4) (sin_pi_ne_zero_of_ne_int n3))

private theorem pCoeff_negθ₁ :
    pCoeff Q.θ₀ (-Q.θ₁) Q.θ = Q.kappaSq * pCoeff Q.θ₀ Q.θ₁ Q.θ := by
  obtain ⟨n1, n2, n3, n4⟩ := Q.ne_int
  have r1 := Gamma_reflection n1
  have r2 := Gamma_reflection n2
  have r3 := Gamma_reflection n3
  have r4 := Gamma_reflection n4
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have s1 := sin_pi_ne_zero_of_ne_int n1
  have s2 := sin_pi_ne_zero_of_ne_int n2
  have s3 := sin_pi_ne_zero_of_ne_int n3
  have s4 := sin_pi_ne_zero_of_ne_int n4
  have g1 := Gamma_ne_zero_of_int n1
  have g2 := Gamma_ne_zero_of_int n2
  have g3 := Gamma_ne_zero_of_int n3
  have g4 := Gamma_ne_zero_of_int n4
  have e1 : 1 - Q.θ - -Q.θ₁ - Q.θ₀ = 1 - (Q.θ - Q.θ₁ + Q.θ₀) := by ring
  have e2 : 1 - Q.θ - -Q.θ₁ + Q.θ₀ = 1 - (Q.θ - Q.θ₁ - Q.θ₀) := by ring
  have e3 : Q.θ - -Q.θ₁ - Q.θ₀ = Q.θ + Q.θ₁ - Q.θ₀ := by ring
  have e4 : Q.θ - -Q.θ₁ + Q.θ₀ = Q.θ + Q.θ₁ + Q.θ₀ := by ring
  have e5 : 1 - Q.θ - Q.θ₁ - Q.θ₀ = 1 - (Q.θ + Q.θ₁ + Q.θ₀) := by ring
  have e6 : 1 - Q.θ - Q.θ₁ + Q.θ₀ = 1 - (Q.θ + Q.θ₁ - Q.θ₀) := by ring
  rw [pCoeff, pCoeff, kappaSq, e1, e2, e3, e4, e5, e6]
  have f1 : Gamma (1 - (Q.θ + Q.θ₁ + Q.θ₀)) =
      π / (Gamma (Q.θ + Q.θ₁ + Q.θ₀) * sin (π * (Q.θ + Q.θ₁ + Q.θ₀))) :=
    eq_div_of_mul_eq (mul_ne_zero g1 s1) (by linear_combination r1)
  have f2 : Gamma (1 - (Q.θ + Q.θ₁ - Q.θ₀)) =
      π / (Gamma (Q.θ + Q.θ₁ - Q.θ₀) * sin (π * (Q.θ + Q.θ₁ - Q.θ₀))) :=
    eq_div_of_mul_eq (mul_ne_zero g2 s2) (by linear_combination r2)
  have f3 : Gamma (1 - (Q.θ - Q.θ₁ - Q.θ₀)) =
      π / (Gamma (Q.θ - Q.θ₁ - Q.θ₀) * sin (π * (Q.θ - Q.θ₁ - Q.θ₀))) :=
    eq_div_of_mul_eq (mul_ne_zero g3 s3) (by linear_combination r3)
  have f4 : Gamma (1 - (Q.θ - Q.θ₁ + Q.θ₀)) =
      π / (Gamma (Q.θ - Q.θ₁ + Q.θ₀) * sin (π * (Q.θ - Q.θ₁ + Q.θ₀))) :=
    eq_div_of_mul_eq (mul_ne_zero g4 s4) (by linear_combination r4)
  rw [f1, f2, f3, f4]
  field_simp [g1, g2, g3, g4, s1, s2, s3, s4]

/-- **Sign symmetry `θ₁ ↦ -θ₁`** (Remark 6.6): for `κ² = Q.kappaSq`,
`Ψ(ζ; θ₀, -θ₁, θ_∞) = κ^{σ₃} Ψ(ζ; θ₀, θ₁, θ_∞) κ^{-σ₃}`. -/
theorem hgSol_negθ₁ {κ : ℂ} (hκ : κ ^ 2 = Q.kappaSq) {ζ : ℂ} (hζ : ζ ∈ hgDomain) :
    Q.negθ₁.toData.hgSol ζ = hgDiag κ * Q.toData.hgSol ζ * hgDiag κ⁻¹ := by
  have hκ0 : κ ≠ 0 := fun h ↦ Q.kappaSq_ne_zero (by rw [← hκ, h]; simp)
  have hcos_p : cos (2 * π * Q.θ₀) - cos (2 * π * (Q.θ + Q.θ₁)) =
      2 * sin (π * (Q.θ + Q.θ₁ + Q.θ₀)) * sin (π * (Q.θ + Q.θ₁ - Q.θ₀)) := by
    rw [cos_sub_cos,
      show (2 * π * Q.θ₀ + 2 * π * (Q.θ + Q.θ₁)) / 2 = π * (Q.θ + Q.θ₁ + Q.θ₀) by ring,
      show (2 * π * Q.θ₀ - 2 * π * (Q.θ + Q.θ₁)) / 2 = -(π * (Q.θ + Q.θ₁ - Q.θ₀)) by ring,
      Complex.sin_neg]
    ring
  have hcos_m : cos (2 * π * Q.θ₀) - cos (2 * π * (Q.θ - Q.θ₁)) =
      2 * sin (π * (Q.θ - Q.θ₁ + Q.θ₀)) * sin (π * (Q.θ - Q.θ₁ - Q.θ₀)) := by
    rw [cos_sub_cos,
      show (2 * π * Q.θ₀ + 2 * π * (Q.θ - Q.θ₁)) / 2 = π * (Q.θ - Q.θ₁ + Q.θ₀) by ring,
      show (2 * π * Q.θ₀ - 2 * π * (Q.θ - Q.θ₁)) / 2 = -(π * (Q.θ - Q.θ₁ - Q.θ₀)) by ring,
      Complex.sin_neg]
    ring
  obtain ⟨n1, n2, n3, n4⟩ := Q.ne_int
  have hs1 := sin_pi_ne_zero_of_ne_int n1
  have hs2 := sin_pi_ne_zero_of_ne_int n2
  have hs3 := sin_pi_ne_zero_of_ne_int n3
  have hs4 := sin_pi_ne_zero_of_ne_int n4
  have hM₁ : Q.negθ₁.M₁ = hgDiag κ * Q.M₁ * hgDiag κ⁻¹ := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [M₁, negθ₁, hgDiag, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hκ0]
    · simp [M₁, negθ₁, hgDiag, Matrix.mul_apply, Fin.sum_univ_two, sub_neg_eq_add]
      have h1 : κ * ((sin (2 * π * Q.θ))⁻¹ * I *
          (cos (2 * π * Q.θ₀) - cos (2 * π * (Q.θ - Q.θ₁)))) * κ =
          (sin (2 * π * Q.θ))⁻¹ * I *
            (κ ^ 2 * (cos (2 * π * Q.θ₀) - cos (2 * π * (Q.θ - Q.θ₁)))) := by ring
      rw [h1, hκ, kappaSq, hcos_p, hcos_m]
      congr 1; field_simp [hs3, hs4]
    · simp [M₁, negθ₁, hgDiag, Matrix.mul_apply, Fin.sum_univ_two]
      have h1 : κ⁻¹ * ((sin (2 * π * Q.θ))⁻¹ * I *
          (cos (2 * π * (Q.θ + Q.θ₁)) - cos (2 * π * Q.θ₀))) * κ⁻¹ =
          (sin (2 * π * Q.θ))⁻¹ * I *
            ((κ ^ 2)⁻¹ * (-(cos (2 * π * Q.θ₀) - cos (2 * π * (Q.θ + Q.θ₁))))) := by
        rw [sq, mul_inv]; ring
      have h2 : cos (2 * π * (Q.θ + -Q.θ₁)) - cos (2 * π * Q.θ₀) =
          -(cos (2 * π * Q.θ₀) - cos (2 * π * (Q.θ - Q.θ₁))) := by ring_nf
      rw [h1, h2, hκ, kappaSq, hcos_p, hcos_m]
      congr 1; field_simp [hs1, hs2, hs3, hs4]
    · simp [M₁, negθ₁, hgDiag, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hκ0]
  have hM₁_inv : Q.negθ₁.M₁⁻¹ = hgDiag κ * Q.M₁⁻¹ * hgDiag κ⁻¹ := by
    rw [hM₁, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hgDiag_inv hκ0, hgDiag_inv (inv_ne_zero hκ0),
      inv_inv, Matrix.mul_assoc]
  have hMInf : Q.negθ₁.MInf = hgDiag κ * Q.MInf * hgDiag κ⁻¹ :=
    (hgDiag_conj_expDiag hκ0 Q.θ (2 * π * I)).symm
  have hM₀ : Q.negθ₁.M₀ = hgDiag κ * Q.M₀ * hgDiag κ⁻¹ := by
    rw [M₀, M₀, hM₁_inv, hMInf, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hgDiag_inv hκ0,
      hgDiag_inv (inv_ne_zero hκ0), inv_inv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (hgDiag κ⁻¹) (hgDiag κ), hgDiag_inv_mul hκ0, Matrix.one_mul]
  have hkappa_negθ : Q.negθ.kappaSq = Q.kappaSq⁻¹ := by
    rw [kappaSq, kappaSq, negθ]
    have a1 : sin (π * (-Q.θ + Q.θ₁ + Q.θ₀)) = -sin (π * (Q.θ - Q.θ₁ - Q.θ₀)) := by
      rw [show π * (-Q.θ + Q.θ₁ + Q.θ₀) = -(π * (Q.θ - Q.θ₁ - Q.θ₀)) by ring, Complex.sin_neg]
    have a2 : sin (π * (-Q.θ + Q.θ₁ - Q.θ₀)) = -sin (π * (Q.θ - Q.θ₁ + Q.θ₀)) := by
      rw [show π * (-Q.θ + Q.θ₁ - Q.θ₀) = -(π * (Q.θ - Q.θ₁ + Q.θ₀)) by ring, Complex.sin_neg]
    have a3 : sin (π * (-Q.θ - Q.θ₁ + Q.θ₀)) = -sin (π * (Q.θ + Q.θ₁ - Q.θ₀)) := by
      rw [show π * (-Q.θ - Q.θ₁ + Q.θ₀) = -(π * (Q.θ + Q.θ₁ - Q.θ₀)) by ring, Complex.sin_neg]
    have a4 : sin (π * (-Q.θ - Q.θ₁ - Q.θ₀)) = -sin (π * (Q.θ + Q.θ₁ + Q.θ₀)) := by
      rw [show π * (-Q.θ - Q.θ₁ - Q.θ₀) = -(π * (Q.θ + Q.θ₁ + Q.θ₀)) by ring, Complex.sin_neg]
    rw [a1, a2, a3, a4, inv_div]
    ring
  have hp12 : pCoeff Q.θ₀ (-Q.θ₁) Q.θ = κ ^ 2 * pCoeff Q.θ₀ Q.θ₁ Q.θ := by
    rw [hκ, Q.pCoeff_negθ₁]
  have hp21 : pCoeff Q.θ₀ (-Q.θ₁) (-Q.θ) = (κ ^ 2)⁻¹ * pCoeff Q.θ₀ Q.θ₁ (-Q.θ) := by
    have := Q.negθ.pCoeff_negθ₁
    rw [hkappa_negθ, ← hκ] at this
    exact this
  have hcoeff : Q.negθ₁.coeffOne = hgDiag κ * Q.coeffOne * hgDiag κ⁻¹ := by
    rw [Q.diagGauge_coeffOne hκ0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coeffOne, negθ₁, HGData.a₁, toData, hp12, hp21]
  have hsol : Q.negθ₁.hgRHP.IsSolution fun z ↦ hgDiag κ * Q.toData.hgSol z * hgDiag κ⁻¹ := by
    refine Q.hgSol_isSolution.const_conj (M' := Q.negθ₁.hgRHP) rfl (hgDiag κ) (hgDiag κ⁻¹)
      (hgDiag_mul_inv hκ0) (hgDiag_inv_mul hκ0) (fun k z ↦ ?_) (fun _ ↦ ?_) (fun z ↦ ?_)
      (fun z ↦ ?_) rfl ?_
    · change (if k = 0 ∧ 0 < z.re then Q.negθ₁.M₁⁻¹ else Q.negθ₁.MInf) =
        hgDiag κ * (if k = 0 ∧ 0 < z.re then Q.M₁⁻¹ else Q.MInf) * hgDiag κ⁻¹
      split_ifs
      · exact hM₁_inv
      · exact hMInf
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) = hgDiag κ * 1 * hgDiag κ⁻¹
      rw [Matrix.mul_one, hgDiag_mul_inv hκ0]
    · exact (hgDiag_conj_expDiag hκ0 Q.θ (-log z)).symm
    · change 1 + z⁻¹ • Q.negθ₁.coeffOne = hgDiag κ * (1 + z⁻¹ • Q.coeffOne) * hgDiag κ⁻¹
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hgDiag_mul_inv hκ0,
        Matrix.mul_smul, Matrix.smul_mul, hcoeff]
    · obtain ⟨⟨G₁, C₁, hG₁, hC₁, hCM₁, hf₁⟩, ⟨G₀, C₀, hG₀, hC₀, hCM₀, hf₀⟩⟩ := Q.hgSol_isLocal
      refine ⟨⟨fun z ↦ hgDiag κ * G₁ z * hgSigma1, hgSigma1 * C₁ * hgDiag κ⁻¹,
          ?_, ?_, ?_, ?_⟩,
        ⟨fun z ↦ hgDiag κ * G₀ z, C₀ * hgDiag κ⁻¹, ?_, ?_, ?_, ?_⟩⟩
      · filter_upwards [hG₁] with z hz
        exact ⟨(hz.1.const_mul _).mul_const _, by
          rw [Matrix.det_mul, Matrix.det_mul, det_hgDiag hκ0, det_hgSigma1]; simp [hz.2]⟩
      · rw [Matrix.det_mul, Matrix.det_mul, det_hgSigma1, det_hgDiag (inv_ne_zero hκ0)]
        simp [hC₁]
      · rw [hM₁]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (hgDiag κ⁻¹) (hgDiag κ), hgDiag_inv_mul hκ0, Matrix.one_mul,
          ← Matrix.mul_assoc C₁ Q.M₁, hCM₁, Matrix.mul_assoc (expDiag Q.θ₁ (2 * π * I))]
        change hgSigma1 * (expDiag Q.θ₁ (2 * π * I) * (C₁ * hgDiag κ⁻¹)) =
          expDiag (-Q.θ₁) (2 * π * I) * (hgSigma1 * (C₁ * hgDiag κ⁻¹))
        rw [← hgSigma1_conj_expDiag]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc hgSigma1 hgSigma1, hgSigma1_sq, Matrix.one_mul]
      · filter_upwards [hf₁] with z hz hd
        rw [hz hd]
        change hgDiag κ * (G₁ z * expDiag Q.θ₁ (log (z - 1)) * C₁) * hgDiag κ⁻¹ =
          hgDiag κ * G₁ z * hgSigma1 * expDiag (-Q.θ₁) (log (z - 1)) * (hgSigma1 * C₁ * hgDiag κ⁻¹)
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc hgSigma1 (expDiag (-Q.θ₁) (log (z - 1))),
          ← Matrix.mul_assoc (hgSigma1 * expDiag (-Q.θ₁) (log (z - 1))) hgSigma1,
          hgSigma1_conj_expDiag, neg_neg]
      · filter_upwards [hG₀] with z hz
        exact ⟨hz.1.const_mul _, by rw [Matrix.det_mul, det_hgDiag hκ0, one_mul]; exact hz.2⟩
      · rw [Matrix.det_mul, det_hgDiag (inv_ne_zero hκ0), mul_one]; exact hC₀
      · rw [hM₀]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (hgDiag κ⁻¹) (hgDiag κ), hgDiag_inv_mul hκ0, Matrix.one_mul,
          ← Matrix.mul_assoc C₀ Q.M₀, hCM₀, Matrix.mul_assoc]; rfl
      · filter_upwards [hf₀] with z hz
        refine ⟨fun hi ↦ by rw [hz.1 hi]; simp only [Matrix.mul_assoc]; rfl, fun hi ↦ ?_⟩
        rw [hz.2 hi, hM₁_inv]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (hgDiag κ⁻¹) (hgDiag κ), hgDiag_inv_mul hκ0, Matrix.one_mul]; rfl
  exact (Q.negθ₁.hgRHP_unique hsol ζ hζ).symm

end HGParam

end RiemannHilbert
