module

public import LocalParametrices.Model.HypergeometricConnection

/-!
# The Gauss hypergeometric model problem (chapter 21)

The contour is `(-∞, 1]`. It is described by two rays in the direction `-1`: the first one starts at
`1` and carries the jump `M₁⁻¹` up to the origin and `M_∞` beyond it, the second one starts at `0`
and carries the jump `M_∞`. On the segment this is the jump `M₁` of the chapter for the
orientation `0 → 1`.

* `hgRHP`: the model problem, with the local forms at `0` and `1` of the chapter.
* `hgRHP_regular`: it has at most one solution, with determinant one.
* `hgSol_isSolution`: the solution of the Fuchsian equation given by `₂F₁ (1 / ζ)` for `1 < |ζ|`
  solves it.
* `hgRHP_unique`: it is the only solution.
-/

@[expose] public section

open Complex Filter Topology Set Metric Bornology Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

/-- The ray from the real point `b` to `-∞`. -/
def leftRay (b : ℝ) : Ray := ⟨b, -1, by simp⟩

theorem mem_leftRay {b : ℝ} {z : ℂ} : z ∈ (leftRay b).carrier ↔ z.re < b ∧ z.im = 0 := by
  rw [Ray.mem_carrier_iff]; simp [leftRay]

theorem mem_leftRay_closed {b : ℝ} {z : ℂ} :
    z ∈ (leftRay b).closedCarrier ↔ z.re ≤ b ∧ z.im = 0 := by
  simp [Ray.closedCarrier, leftRay]

theorem leftRay_left (b : ℝ) : (leftRay b).left = {z | z.im < 0} := by
  ext z; simp [Ray.left, leftRay]

theorem leftRay_right (b : ℝ) : (leftRay b).right = {z | 0 < z.im} := by
  ext z; simp [Ray.right, leftRay]

theorem expDiag_mul_neg (x L : ℂ) : expDiag x L * expDiag x (-L) = 1 := by
  rw [← expDiag_add, add_neg_cancel, expDiag_zero]

theorem expDiag_inv (x L : ℂ) : (expDiag x L)⁻¹ = expDiag x (-L) :=
  Matrix.inv_eq_right_inv (expDiag_mul_neg x L)

/-- The matrices `expDiag x (log z)` are the powers `z ^ (x σ₃)`. -/
theorem expDiag_log (x : ℂ) {z : ℂ} (hz : z ≠ 0) :
    expDiag x (log z) = !![z ^ x, 0; 0, z ^ (-x)] := by
  rw [expDiag, cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hz, mul_comm x, mul_comm (-x)]

theorem expDiag_neg_log (x : ℂ) {z : ℂ} (hz : z ≠ 0) :
    expDiag x (-log z) = !![z ^ (-x), 0; 0, z ^ x] := by
  rw [expDiag, cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hz, show x * -log z = log z * -x by ring,
    show -x * -log z = log z * x by ring]

/-- A matrix which intertwines two connection matrices of the same monodromy commutes with the
powers. -/
theorem conj_expDiag {x : ℂ} (hx : ∀ k : ℤ, 2 * x ≠ k) {M C C' : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.det = 1) (hC : C * M = expDiag x (2 * π * I) * C)
    (hC' : C' * M = expDiag x (2 * π * I) * C') (L : ℂ) :
    expDiag x L * (C * C'.adjugate) * (expDiag x L).adjugate = C * C'.adjugate := by
  set D := C * C'.adjugate with hD
  set E := expDiag x (2 * π * I) with hE
  have h1 : M * C'.adjugate = C'.adjugate * E := by
    have h2 := congrArg Matrix.adjugate hC'
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib] at h2
    calc M * C'.adjugate = M * (C'.adjugate * (E.adjugate * E)) := by
          rw [Matrix.adjugate_mul, det_expDiag, one_smul, Matrix.mul_one]
      _ = M * M.adjugate * (C'.adjugate * E) := by
          rw [← Matrix.mul_assoc C'.adjugate, ← h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_adjugate, hM, one_smul, Matrix.one_mul]
  have h3 : D * E = E * D := by
    rw [hD, Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc, hC, Matrix.mul_assoc]
  have hne : exp (x * (2 * π * I)) ≠ exp (-x * (2 * π * I)) := by
    intro h
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
    refine hx k (mul_right_cancel₀ two_pi_I_ne_zero ?_)
    linear_combination hk
  have h01 := congrFun (congrFun h3 0) 1
  have h10 := congrFun (congrFun h3 1) 0
  simp only [hE, expDiag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, zero_add, add_zero] at h01 h10
  have d01 : D 0 1 = 0 := by
    have : D 0 1 * (exp (x * (2 * π * I)) - exp (-x * (2 * π * I))) = 0 := by
      linear_combination -h01
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have d10 : D 1 0 = 0 := by
    have : D 1 0 * (exp (x * (2 * π * I)) - exp (-x * (2 * π * I))) = 0 := by
      linear_combination h10
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have h5 : expDiag x L * D = D * expDiag x L := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [expDiag, Matrix.mul_apply, Fin.sum_univ_two, d01, d10, mul_comm]
  rw [h5, Matrix.mul_assoc, Matrix.mul_adjugate, det_expDiag, one_smul, Matrix.mul_one]

namespace HGParam

variable (Q : HGParam)

/-- The matrix `M_∞ = e^{2πi θ_∞ σ₃}`. -/
noncomputable def MInf : Matrix (Fin 2) (Fin 2) ℂ := expDiag Q.θ (2 * π * I)

/-- The matrix `M₀ = M₁⁻¹ M_∞⁻¹`. -/
noncomputable def M₀ : Matrix (Fin 2) (Fin 2) ℂ := Q.M₁⁻¹ * Q.MInf⁻¹

theorem det_M₁ : Q.M₁.det = 1 := by
  obtain ⟨_, _, _, _, _, h⟩ := Q.toData.exists_connection Q.two_θ₀ Q.two_θ₁
  exact h.det_M₁

theorem M₁_inv : Q.M₁⁻¹ = Q.M₁.adjugate := by
  rw [Matrix.inv_def, Q.det_M₁, Ring.inverse_one, one_smul]

/-- The cyclic relation of the monodromy matrices. -/
theorem MInf_mul_M₁_mul_M₀ : Q.MInf * Q.M₁ * Q.M₀ = 1 := by
  have h1 : IsUnit Q.M₁.det := by rw [Q.det_M₁]; exact isUnit_one
  have h2 : IsUnit Q.MInf.det := by rw [MInf, det_expDiag]; exact isUnit_one
  rw [M₀, Matrix.mul_assoc, ← Matrix.mul_assoc Q.M₁, Matrix.mul_nonsing_inv _ h1, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ h2]

/-- The first coefficient `Ψ₁` at infinity. -/
noncomputable def coeffOne : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Q.toData.a₁, pCoeff Q.θ₀ Q.θ₁ Q.θ; pCoeff Q.θ₀ Q.θ₁ (-Q.θ), Q.toData.a₁]

/-- The conditions at `ζ = 1` and `ζ = 0`: `Ψ = G₁ (ζ - 1) ^ (θ₁ σ₃) C` near `1`, and
`Ψ = G₀ ζ ^ (θ₀ σ₃) C` for `im ζ > 0`, `Ψ = G₀ ζ ^ (θ₀ σ₃) C M₁⁻¹` for `im ζ < 0` near `0`, with
holomorphic `G₁`, `G₀` and connection matrices which diagonalize `M₁` and `M₀`. -/
structure IsLocal (Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  one : ∃ (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
    (∀ᶠ ζ in 𝓝 1, DifferentiableAt ℂ G ζ ∧ (G ζ).det ≠ 0) ∧ C.det ≠ 0 ∧
    C * Q.M₁ = expDiag Q.θ₁ (2 * π * I) * C ∧
    ∀ᶠ ζ in 𝓝 1, ζ ∈ hgDomain → Ψ ζ = G ζ * expDiag Q.θ₁ (log (ζ - 1)) * C
  zero : ∃ (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
    (∀ᶠ ζ in 𝓝 0, DifferentiableAt ℂ G ζ ∧ (G ζ).det ≠ 0) ∧ C.det ≠ 0 ∧
    C * Q.M₀ = expDiag Q.θ₀ (2 * π * I) * C ∧
    ∀ᶠ ζ in 𝓝 0, (0 < ζ.im → Ψ ζ = G ζ * expDiag Q.θ₀ (log ζ) * C) ∧
      (ζ.im < 0 → Ψ ζ = G ζ * expDiag Q.θ₀ (log ζ) * (C * Q.M₁⁻¹))

/-- **The Gauss hypergeometric model problem.** -/
noncomputable def hgRHP : ModelRHP (Fin 2) (Fin 2) where
  ray := ![leftRay 1, leftRay 0]
  jump k ζ := if k = 0 ∧ 0 < ζ.re then Q.M₁⁻¹ else Q.MInf
  localBehavior := Q.IsLocal
  leftFactor _ := 1
  rightFactor ζ := expDiag Q.θ (-log ζ)
  expansion ζ := 1 + ζ⁻¹ • Q.coeffOne
  decay := 2

theorem hgRHP_contour : Q.hgRHP.contour = hgDomainᶜ := by
  ext z
  simp only [JumpData.contour, mem_iUnion, Fin.exists_fin_two, hgRHP, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_leftRay_closed, mem_compl_iff, mem_hgDomain, not_or, not_lt, not_not]
  constructor
  · rintro (h | h)
    · exact h
    · exact ⟨h.1.trans zero_le_one, h.2⟩
  · exact Or.inl

theorem hgRHP_basePoints : Q.hgRHP.basePoints = {0, 1} := by
  ext z
  simp only [JumpData.basePoints, mem_range, Fin.exists_fin_two, hgRHP, Matrix.cons_val_zero,
    Matrix.cons_val_one, leftRay, ofReal_one, ofReal_zero, mem_insert_iff, mem_singleton_iff]
  rw [or_comm, eq_comm, eq_comm (a := (1 : ℂ))]

theorem hgRHP_isPiecewiseLinear : IsPiecewiseLinear Q.hgRHP.contour Q.hgRHP.basePoints where
  isClosed := by rw [hgRHP_contour]; exact isOpen_hgDomain.isClosed_compl
  finite := finite_range _
  subset := by
    rw [hgRHP_contour, hgRHP_basePoints]
    rintro z (rfl | rfl) <;> rw [mem_compl_iff, mem_hgDomain] <;> norm_num
  line z hz := by
    refine ⟨1, one_ne_zero, .of_forall fun w hw ↦ ?_⟩
    rw [hgRHP_contour] at hz hw
    have h1 : z.im = 0 := by
      by_contra h; exact hz.1 (hgDomain_of_im h)
    have h2 : w.im = 0 := by
      by_contra h; exact hw (hgDomain_of_im h)
    simp [h1, h2]

/-- The part of the uniqueness argument at one base point. -/
theorem weak_of_eventually {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {f : ℂ → ℂ} {c : ℝ} {d : ℂ}
    (hc : c ≤ 1)
    {G G' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {D : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ᶠ ζ in 𝓝 (c : ℂ), DifferentiableAt ℂ G ζ ∧ (G ζ).det ≠ 0)
    (hG' : ∀ᶠ ζ in 𝓝 (c : ℂ), DifferentiableAt ℂ G' ζ ∧ (G' ζ).det ≠ 0)
    (hF : ∀ᶠ ζ in 𝓝 (c : ℂ), ζ ∈ hgDomain → F ζ = G ζ * D * (G' ζ).adjugate)
    (hf : ∀ᶠ ζ in 𝓝 (c : ℂ), ζ ∈ hgDomain → f ζ = (G ζ).det * d) :
    HasWeakSingularity F hgDomainᶜ c ∧ HasWeakSingularity f hgDomainᶜ c := by
  have hmem : (c : ℂ) ∈ hgDomainᶜ := by
    rw [mem_compl_iff, mem_hgDomain]; simpa using hc
  have hne : (𝓝[hgDomainᶜᶜ] (c : ℂ)).NeBot := by
    rw [compl_compl]
    exact (neBot_upper c).mono (nhdsWithin_mono _ fun z hz ↦ hgDomain_of_im (ne_of_gt hz))
  have h1 := hG.self_of_nhds.1
  have h2 := hG'.self_of_nhds.1
  constructor
  · refine .of_isBigO_one hmem ?_
    have h3 : ContinuousAt (fun ζ ↦ G ζ * D * (G' ζ).adjugate) c :=
      ((h1.mul_const D).mul ((ModelRHP.differentiable_adjugate _).comp _ h2)).continuousAt
    refine ((h3.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).congr' ?_ .rfl
    filter_upwards [nhdsWithin_le_nhds hF, self_mem_nhdsWithin] with ζ h h'
    exact (h (by simpa using h')).symm
  · refine .of_isBigO_one hmem ?_
    have h3 : ContinuousAt (fun ζ ↦ (G ζ).det * d) c :=
      (((ModelRHP.differentiable_det _).comp _ h1).mul_const _).continuousAt
    refine ((h3.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).congr' ?_ .rfl
    filter_upwards [nhdsWithin_le_nhds hf, self_mem_nhdsWithin] with ζ h h'
    exact (h (by simpa using h')).symm

theorem im_ne_zero_near_zero : ∀ᶠ ζ : ℂ in 𝓝 0, ζ ∈ hgDomain → ζ.im ≠ 0 := by
  have : ∀ᶠ ζ : ℂ in 𝓝 0, ζ.re < 1 :=
    (isOpen_lt continuous_re continuous_const).mem_nhds (by simp)
  filter_upwards [this] with ζ h h'
  exact (mem_hgDomain.1 h').resolve_left (not_lt.2 h.le)

theorem pair_eq (G G' E C C' : Matrix (Fin 2) (Fin 2) ℂ) :
    G * E * C * (G' * E * C').adjugate =
      G * (E * (C * C'.adjugate) * E.adjugate) * G'.adjugate := by
  simp only [Matrix.adjugate_mul_distrib, Matrix.mul_assoc]

theorem det_M₁_inv : Q.M₁⁻¹.det = 1 := by
  rw [M₁_inv, Matrix.det_adjugate, Q.det_M₁, one_pow]

theorem weak_pair {Ψ Ψ' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : Q.IsLocal Ψ) (h' : Q.IsLocal Ψ') :
    ∀ s ∈ Q.hgRHP.basePoints,
      HasWeakSingularity (fun z ↦ Ψ z * (Ψ' z).adjugate) Q.hgRHP.contour s ∧
      HasWeakSingularity (fun z ↦ (Ψ z).det) Q.hgRHP.contour s := by
  rw [hgRHP_basePoints, hgRHP_contour]
  have hM := Q.det_M₁
  have hM' := Q.det_M₁_inv
  have hM₀ : Q.M₀.det = 1 := by
    rw [M₀, Matrix.det_mul, hM', MInf, expDiag_inv, det_expDiag, one_mul]
  rintro s (rfl | rfl)
  · obtain ⟨G, C, hG, hC, hCM, hΨ⟩ := h.zero
    obtain ⟨G', C', hG', hC', hCM', hΨ'⟩ := h'.zero
    have key := conj_expDiag Q.two_θ₀ hM₀ hCM hCM'
    have e1 : C * Q.M₁⁻¹ * (C' * Q.M₁⁻¹).adjugate = C * C'.adjugate := by
      rw [Matrix.adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc Q.M₁⁻¹,
        Matrix.mul_adjugate, hM', one_smul, Matrix.one_mul]
    rw [← ofReal_zero] at hG hG' hΨ hΨ' ⊢
    have him := im_ne_zero_near_zero
    rw [← ofReal_zero] at him
    refine weak_of_eventually (d := C.det) (D := C * C'.adjugate) zero_le_one hG hG' ?_ ?_
    · filter_upwards [hΨ, hΨ', him] with ζ h1 h2 h3 hd
      rcases (h3 hd).lt_or_gt with hi | hi
      · rw [h1.2 hi, h2.2 hi, pair_eq, e1, key]
      · rw [h1.1 hi, h2.1 hi, pair_eq, key]
    · filter_upwards [hΨ, him] with ζ h1 h3 hd
      rcases (h3 hd).lt_or_gt with hi | hi
      · rw [h1.2 hi, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_expDiag, hM', mul_one,
          mul_one]
      · rw [h1.1 hi, Matrix.det_mul, Matrix.det_mul, det_expDiag, mul_one]
  · obtain ⟨G, C, hG, hC, hCM, hΨ⟩ := h.one
    obtain ⟨G', C', hG', hC', hCM', hΨ'⟩ := h'.one
    have key := conj_expDiag Q.two_θ₁ hM hCM hCM'
    rw [← ofReal_one] at hG hG' hΨ hΨ' ⊢
    refine weak_of_eventually (d := C.det) (D := C * C'.adjugate) le_rfl hG hG' ?_ ?_
    · filter_upwards [hΨ, hΨ'] with ζ h1 h2 hd
      rw [h1 hd, h2 hd, pair_eq, key]
    · filter_upwards [hΨ] with ζ h1 hd
      rw [h1 hd, Matrix.det_mul, Matrix.det_mul, det_expDiag, mul_one]

/-- **The model problem determines its solution**, with determinant one. -/
theorem hgRHP_regular : Q.hgRHP.Regular where
  isPiecewiseLinear := Q.hgRHP_isPiecewiseLinear
  det_jump k z _ _ := by
    change (if k = 0 ∧ 0 < z.re then Q.M₁⁻¹ else Q.MInf).det = 1
    split_ifs
    · exact Q.det_M₁_inv
    · exact det_expDiag _ _
  det_factor := .of_forall fun z ↦ by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).det * (expDiag Q.θ (-log z)).det = 1
    rw [Matrix.det_one, det_expDiag, one_mul]
  tendsto_expansion := by
    have h1 : Tendsto (fun z : ℂ ↦ z⁻¹) Q.hgRHP.atInfinity (𝓝 0) :=
      tendsto_inv₀_cobounded.mono_left inf_le_left
    have h2 := (h1.smul_const Q.coeffOne).const_add 1
    rw [zero_smul, add_zero] at h2
    exact h2
  decay_pos := two_pos
  isLittleO_leftFactor := by
    have hl : Q.hgRHP.atInfinity ≤ cobounded ℂ := inf_le_left
    have h1 := isLittleO_norm_rpow (show (0 : ℝ) < 2 by norm_num) hl
    simp only [Real.rpow_zero] at h1
    refine IsBigO.trans_isLittleO ?_ h1
    exact isBigO_const_const (‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹‖) one_ne_zero _
  weak_det Ψ h s hs := (Q.weak_pair h h s hs).2
  weak_mul_adjugate Ψ Ψ' h h' s hs := (Q.weak_pair h h' s hs).1

/-! ### The explicit solution -/

/-- Taylor's formula of order two at the origin. -/
theorem taylor_two {f : ℂ → ℂ} {b : ℂ} (hf : AnalyticAt ℂ f 0) (hb : HasDerivAt f b 0) :
    (fun w ↦ f w - (f 0 + w * b)) =O[𝓝 0] fun w ↦ ‖w‖ ^ 2 := by
  obtain ⟨p, hp⟩ := hf
  have h1 := hp.isBigO_sub_partialSum_pow 2
  have h2 : p.coeff 1 = b := hp.deriv.symm.trans hb.deriv
  have h3 : p.coeff 0 = f 0 := hp.coeff_zero _
  refine h1.congr_left fun w ↦ ?_
  rw [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
    p.apply_eq_pow_smul_coeff, p.apply_eq_pow_smul_coeff, h2, h3]
  simp

theorem hasDerivAt_diagFun_zero (P : HGData) : HasDerivAt P.diagFun (-P.a₁) 0 := by
  refine (P.hasDerivAt_diagFun (by simp)).congr_deriv ?_
  simp [HGData.diagFun, HGData.offFun]

theorem hasDerivAt_offFun_zero (P : HGData) : HasDerivAt P.offFun 1 0 := by
  have h1 : (0 : ℂ) = 0 := rfl
  have hc := GaussHypergeometric.succ_ne (GaussHypergeometric.succ_ne P.two_θ_ne)
  rw [show 2 * P.θ + 1 + 1 = 2 * P.θ + 2 by ring] at hc
  refine ((HGData.hasDerivAt_one_sub_cpow (w := 0) (by simp) P.θ₁).mul
    ((hasDerivAt_id' (0 : ℂ)).fun_mul
    (GaussHypergeometric.analyticAt_gauss (a := P.θ + P.θ₁ + P.θ₀ + 1)
      (b := P.θ + P.θ₁ - P.θ₀ + 1) hc (x := 0)
      (by simp)).differentiableAt.hasDerivAt)).congr_deriv ?_
  simp

/-- The expansion of the matrix of hypergeometric functions at `w = 0`. -/
theorem hgMat_taylor : (fun w ↦ Q.toData.hgMat w - (1 + w • Q.coeffOne)) =O[𝓝 0]
    fun w ↦ ‖w‖ ^ 2 := by
  have an : ∀ {f : ℂ → ℂ}, (∀ w : ℂ, ‖w‖ < 1 → DifferentiableAt ℂ f w) → AnalyticAt ℂ f 0 :=
    fun h ↦ DifferentiableOn.analyticAt (s := ball 0 1)
      (fun w hw ↦ (h w (mem_ball_zero_iff.1 hw)).differentiableWithinAt)
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have ha : Q.toData.swap.a₁ = -Q.toData.a₁ := by
    have := Q.toData.θ_ne_zero
    simp only [HGData.a₁, HGData.swap]; field_simp
  have h1 := taylor_two (an fun w ↦ Q.toData.differentiableAt_diagFun)
    (hasDerivAt_diagFun_zero Q.toData)
  have h2 := (taylor_two (an fun w ↦ Q.toData.swap.differentiableAt_offFun)
    (hasDerivAt_offFun_zero Q.toData.swap)).const_mul_left Q.toData.p
  have h3 := (taylor_two (an fun w ↦ Q.toData.differentiableAt_offFun)
    (hasDerivAt_offFun_zero Q.toData)).const_mul_left Q.toData.q
  have h4 := taylor_two (an fun w ↦ Q.toData.swap.differentiableAt_diagFun)
    (hasDerivAt_diagFun_zero Q.toData.swap)
  have o1 : ∀ P : HGData, P.diagFun 0 = 1 := fun P ↦ by simp [HGData.diagFun]
  have o2 : ∀ P : HGData, P.offFun 0 = 0 := fun P ↦ by simp [HGData.offFun]
  refine isBigO_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · refine h1.congr_left fun w ↦ ?_
    rw [o1]; simp [HGData.hgMat, coeffOne]
  · refine h2.congr_left fun w ↦ ?_
    rw [o2]; simp [HGData.hgMat, coeffOne, show Q.toData.p = pCoeff Q.θ₀ Q.θ₁ Q.θ from rfl]; ring
  · refine h3.congr_left fun w ↦ ?_
    rw [o2]; simp [HGData.hgMat, coeffOne, show Q.toData.q = pCoeff Q.θ₀ Q.θ₁ (-Q.θ) from rfl]; ring
  · refine h4.congr_left fun w ↦ ?_
    rw [o1, ha]; simp [HGData.hgMat, coeffOne]

/-- **The explicit formula of the chapter**, where the series of `₂F₁ (1 / ζ)` converges. Elsewhere
`hgSol` is its analytic continuation. -/
theorem hgSol_apply {ζ : ℂ} (hs : ζ ∈ slitPlane) (h1 : 1 < ‖ζ‖) :
    Q.toData.hgSol ζ = (1 - ζ⁻¹) ^ Q.θ₁ •
      (!![₂F₁ (Q.θ + Q.θ₁ + Q.θ₀) (Q.θ + Q.θ₁ - Q.θ₀) (2 * Q.θ) ζ⁻¹,
        pCoeff Q.θ₀ Q.θ₁ Q.θ * (ζ⁻¹ *
          ₂F₁ (1 - Q.θ + Q.θ₁ + Q.θ₀) (1 - Q.θ + Q.θ₁ - Q.θ₀) (2 - 2 * Q.θ) ζ⁻¹);
        pCoeff Q.θ₀ Q.θ₁ (-Q.θ) * (ζ⁻¹ *
          ₂F₁ (1 + Q.θ + Q.θ₁ + Q.θ₀) (1 + Q.θ + Q.θ₁ - Q.θ₀) (2 + 2 * Q.θ) ζ⁻¹),
        ₂F₁ (-Q.θ + Q.θ₁ + Q.θ₀) (-Q.θ + Q.θ₁ - Q.θ₀) (-(2 * Q.θ)) ζ⁻¹] *
      !![ζ ^ (-Q.θ), 0; 0, ζ ^ Q.θ]) := by
  rw [Q.toData.hgSol_eq hs h1, HGData.hgExplicit]
  change _ * expDiag Q.θ (-log ζ) = _
  rw [expDiag_neg_log _ (slitPlane_ne_zero hs), ← Matrix.smul_mul]
  congr 1
  have a1 : 1 - Q.θ + Q.θ₁ + Q.θ₀ = -Q.θ + Q.θ₁ + Q.θ₀ + 1 := by ring
  have a2 : 1 - Q.θ + Q.θ₁ - Q.θ₀ = -Q.θ + Q.θ₁ - Q.θ₀ + 1 := by ring
  have a3 : 2 - 2 * Q.θ = 2 * -Q.θ + 2 := by ring
  have a4 : 1 + Q.θ + Q.θ₁ + Q.θ₀ = Q.θ + Q.θ₁ + Q.θ₀ + 1 := by ring
  have a5 : 1 + Q.θ + Q.θ₁ - Q.θ₀ = Q.θ + Q.θ₁ - Q.θ₀ + 1 := by ring
  have a6 : 2 + 2 * Q.θ = 2 * Q.θ + 2 := by ring
  have a7 : -(2 * Q.θ) = 2 * -Q.θ := by ring
  rw [a1, a2, a3, a4, a5, a6, a7]
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact mul_left_comm _ _ _
  · exact mul_left_comm _ _ _
  · rfl

theorem hgSol_isLocal : Q.IsLocal Q.toData.hgSol := by
  obtain ⟨G₁, G₀, C, C₁, C₂, h⟩ := Q.toData.exists_connection Q.two_θ₀ Q.two_θ₁
  have hm := h.monodromy_eq
  have hs : C₂ = C₁ * Q.M₁⁻¹ := by rw [Q.M₁_inv, ← hm]; exact h.relation_segment
  constructor
  · refine ⟨G₁, C, ?_, h.det_C, ?_, ?_⟩
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with ζ hζ
      exact h.left_one ζ hζ
    · have h1 : C * Q.M₁.adjugate = expDiag Q.θ₁ (-(2 * π * I)) * C := by
        rw [← hm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h.det_C.isUnit,
          Matrix.one_mul]
      calc C * Q.M₁ = expDiag Q.θ₁ (2 * π * I) * (expDiag Q.θ₁ (-(2 * π * I)) * C) * Q.M₁ := by
            rw [← Matrix.mul_assoc, expDiag_mul_neg, Matrix.one_mul]
        _ = expDiag Q.θ₁ (2 * π * I) * C * (Q.M₁.adjugate * Q.M₁) := by
            rw [← h1]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.adjugate_mul, Q.det_M₁, one_smul, Matrix.mul_one]
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with ζ hζ hd
      exact h.form_one ζ hζ hd
  · refine ⟨G₀, C₁, ?_, h.det_C₁, ?_, ?_⟩
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with ζ hζ
      exact h.left_zero ζ hζ
    · rw [M₀, ← Matrix.mul_assoc, ← hs, h.relation_negative, MInf, expDiag_inv, Matrix.mul_assoc]
      change _ * (expDiag Q.θ _ * _) = _
      rw [expDiag_mul_neg, Matrix.mul_one]
      rfl
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with ζ hζ
      refine ⟨h.form_zero_pos ζ hζ, fun hi ↦ ?_⟩
      rw [← hs]; exact h.form_zero_neg ζ hζ hi

/-- **The solution of the Gauss hypergeometric model problem.** -/
theorem hgSol_isSolution : Q.hgRHP.IsSolution Q.toData.hgSol where
  differentiableOn z hz := by
    rw [hgRHP_contour, compl_compl] at hz
    exact (Q.toData.hasDerivAt_hgSol hz).differentiableAt.differentiableWithinAt
  hasJump k z hz hb := by
    obtain ⟨G₁, G₀, C, C₁, C₂, h⟩ := Q.toData.exists_connection Q.two_θ₀ Q.two_θ₁
    rw [hgRHP_basePoints] at hb
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hb
    have hz' : z.re < 1 ∧ z.im = 0 ∧ (k = 1 → z.re < 0) := by
      fin_cases k
      · exact ⟨(mem_leftRay.1 hz).1, (mem_leftRay.1 hz).2, by simp⟩
      · exact ⟨(mem_leftRay.1 hz).1.trans one_pos, (mem_leftRay.1 hz).2,
          fun _ ↦ (mem_leftRay.1 hz).1⟩
    have hx : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz'.2.1])
    have hr : (Q.hgRHP.ray k).right = {z | 0 < z.im} := by
      fin_cases k <;> exact leftRay_right _
    have hl : (Q.hgRHP.ray k).left = {z | z.im < 0} := by
      fin_cases k <;> exact leftRay_left _
    rw [hr, hl]
    change ∃ A, _ ∧ HasBoundaryValue _ _ _ (A * if k = 0 ∧ 0 < z.re then Q.M₁⁻¹ else Q.MInf)
    rcases lt_or_gt_of_ne (show z.re ≠ 0 from fun h0 ↦ hb.1 (by rw [hx, h0, ofReal_zero]))
      with hn | hp
    · obtain ⟨A, hA, hA'⟩ := h.negative z.re hn
      rw [ite_eq_right fun h ↦ absurd h.2 hn.not_gt]
      rw [← hx] at hA hA'
      exact ⟨A, hA, hA'⟩
    · obtain ⟨A, hA, hA'⟩ := h.segment z.re hp hz'.1
      have hk : k = 0 := by
        fin_cases k
        · rfl
        · exact absurd (hz'.2.2 rfl) hp.not_gt
      rw [ite_eq_left ⟨hk, hp⟩, Q.M₁_inv, ← h.monodromy_eq]
      rw [← hx] at hA hA'
      exact ⟨A, hA, hA'⟩
  localBehavior := Q.hgSol_isLocal
  isBigO := by
    have h1 : Tendsto (fun z : ℂ ↦ z⁻¹) Q.hgRHP.atInfinity (𝓝 0) :=
      tendsto_inv₀_cobounded.mono_left inf_le_left
    have h2 := Q.hgMat_taylor.comp_tendsto h1
    refine h2.congr' ?_ ?_
    · have h3 : ∀ᶠ z : ℂ in Q.hgRHP.atInfinity, 1 < ‖z‖ :=
        (tendsto_norm_cobounded_atTop.eventually_gt_atTop 1).filter_mono inf_le_left
      filter_upwards [h3, mem_inf_of_right (mem_principal_self _)] with z hz hd
      rw [hgRHP_contour, compl_compl, mem_hgDomain] at hd
      have hs : z ∈ slitPlane := mem_slitPlane_iff.2 (hd.imp_left fun h ↦ one_pos.trans h)
      change _ = (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * _ * (expDiag Q.θ (-log z))⁻¹ -
        (1 + z⁻¹ • Q.coeffOne)
      rw [Q.toData.hgSol_eq hs hz, HGData.hgExplicit, inv_one, Matrix.one_mul, expDiag_inv,
        Matrix.mul_assoc]
      change _ = _ * (expDiag Q.θ _ * _) - _
      rw [expDiag_mul_neg, Matrix.mul_one]
      rfl
    · refine .of_forall fun z ↦ ?_
      change ‖z⁻¹‖ ^ 2 = ‖z‖ ^ (-(2 : ℝ))
      rw [norm_inv, inv_pow, Real.rpow_neg (norm_nonneg z)]
      norm_cast

/-- **Uniqueness**: every solution of the model problem is the one of the chapter. -/
theorem hgRHP_unique {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : Q.hgRHP.IsSolution Ψ) :
    ∀ ζ ∈ hgDomain, Ψ ζ = Q.toData.hgSol ζ := fun ζ hζ ↦
  Q.hgRHP_regular.unique h Q.hgSol_isSolution ζ (by rwa [hgRHP_contour, compl_compl])

/-- The residue `A₁` in terms of the first coefficient at infinity. -/
theorem A₁_eq : Q.toData.A₁ = -Q.coeffOne +
    Q.θ • (diagPM 1 * Q.coeffOne - Q.coeffOne * diagPM 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [HGData.A₁, coeffOne, diagPM,
      show Q.toData.p = pCoeff Q.θ₀ Q.θ₁ Q.θ from rfl,
      show Q.toData.q = pCoeff Q.θ₀ Q.θ₁ (-Q.θ) from rfl, show Q.toData.θ = Q.θ from rfl] <;> ring

end HGParam

end RiemannHilbert
