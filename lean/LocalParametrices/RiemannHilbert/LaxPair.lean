module

public import LocalParametrices.RiemannHilbert.Isomonodromy

/-!
# Lax pairs of model problems

Tools which are common to all model problems with constant jumps whose solution is normalized by
`Ψ = G R` at infinity, `R` being explicit and `G = 1 + O(1/z)`.

* `HasLocalForm`: near a base point `Ψ = H F`, where `F` is an explicit function with determinant
  one and `H` is holomorphic. This gives uniqueness and the residue of `Ψ' Ψ⁻¹`.
* `hasDerivAt_of_defect`, `hasDerivAt_param_of_defect`: the two linear equations, from the behaviour
  of `G' + G Q - P G` at infinity, where `R' = Q R`.
* `hasDerivAt_deriv_comm`, `hasDerivAt_lax`: the mixed derivatives agree, and the resulting
  compatibility condition `∂_s A = ∂_z B + B A - A B`.
* `RayGauge.of_exp`, `RayGauge.of_exact`: the condition on `R` near the rays.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate

namespace RiemannHilbert

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-! ### Explicit local forms -/

/-- Near `c`, off the contour `Γ`, `Ψ = H F` with `H` holomorphic at `c`. -/
def HasLocalForm (F Ψ : ℂ → Matrix n n ℂ) (Γ : Set ℂ) (c : ℂ) : Prop :=
  ∃ H : ℂ → Matrix n n ℂ, (∀ᶠ z in 𝓝 c, DifferentiableAt ℂ H z) ∧ ∀ᶠ z in 𝓝[Γᶜ] c, Ψ z = H z * F z

namespace HasLocalForm

variable {F Ψ Ψ' : ℂ → Matrix n n ℂ} {Γ : Set ℂ} {c : ℂ}

theorem weak_det (h : HasLocalForm F Ψ Γ c) (hF : ∀ᶠ z in 𝓝[Γᶜ] c, (F z).det = 1) (hc : c ∈ Γ)
    (hΓ : Dense Γᶜ) : HasWeakSingularity (fun z ↦ (Ψ z).det) Γ c := by
  have : (𝓝[Γᶜ] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hΓ c)
  obtain ⟨H, hH, h⟩ := h
  have h1 : ContinuousAt (fun z ↦ (H z).det) c :=
    ((ModelRHP.differentiable_det _).comp c hH.self_of_nhds).continuousAt
  refine .of_isBigO_one hc (((h1.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).congr' ?_ .rfl)
  filter_upwards [h, hF] with z hz hz'
  rw [hz, Matrix.det_mul, hz', mul_one]

theorem weak_mul_adjugate (h : HasLocalForm F Ψ Γ c) (h' : HasLocalForm F Ψ' Γ c)
    (hF : ∀ᶠ z in 𝓝[Γᶜ] c, (F z).det = 1) (hc : c ∈ Γ) (hΓ : Dense Γᶜ) :
    HasWeakSingularity (fun z ↦ Ψ z * (Ψ' z).adjugate) Γ c := by
  have : (𝓝[Γᶜ] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hΓ c)
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨H', hH', h'⟩ := h'
  have h1 : ContinuousAt (fun z ↦ H z * (H' z).adjugate) c :=
    (hH.self_of_nhds.mul ((ModelRHP.differentiable_adjugate _).comp c
      hH'.self_of_nhds)).continuousAt
  refine .of_isBigO_one hc (((h1.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).congr' ?_ .rfl)
  filter_upwards [h, h', hF] with z hz hz' hFz
  rw [hz, hz', Matrix.adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc (F z),
    Matrix.mul_adjugate, hFz, one_smul, Matrix.one_mul]

/-- If `F' = (K / (z - c) + O(1)) F`, then `Ψ' Ψ⁻¹` has a simple pole with residue
`T * K * T⁻¹`, where `T` is the limit of `Ψ F⁻¹`. -/
theorem exists_residue_tendsto (h : HasLocalForm F Ψ Γ c) (hΓo : IsOpen Γᶜ) (hc : c ∈ Γ)
    (hΓ : Dense Γᶜ)
    (hF : ∀ᶠ z in 𝓝[Γᶜ] c, (F z).det = 1) (hΨ : ∀ᶠ z in 𝓝[Γᶜ] c, (Ψ z).det = 1)
    {K : Matrix n n ℂ} {Λ : ℂ → Matrix n n ℂ}
    (hF' : ∀ᶠ z in 𝓝[Γᶜ] c, HasDerivAt F (((z - c)⁻¹ • K + Λ z) * F z) z)
    (hΛ : Λ =O[𝓝[Γᶜ] c] fun _ ↦ (1 : ℝ)) :
    ∃ T : Matrix n n ℂ, T.det = 1 ∧ Tendsto (fun z ↦ Ψ z * (F z)⁻¹) (𝓝[Γᶜ] c) (𝓝 T) ∧
      (fun z ↦ deriv Ψ z * (Ψ z)⁻¹ - (z - c)⁻¹ • (T * K * T⁻¹))
      =O[𝓝[Γᶜ] c] fun _ ↦ (1 : ℝ) := by
  have : (𝓝[Γᶜ] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hΓ c)
  obtain ⟨H, hH, h⟩ := h
  have hHc := hH.self_of_nhds
  have hdet : (H c).det = 1 := by
    have h1 : ContinuousAt (fun z ↦ (H z).det) c :=
      ((ModelRHP.differentiable_det _).comp c hHc).continuousAt
    refine tendsto_nhds_unique (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Γᶜ)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, hF, hΨ] with z hz hz' hz''
    rw [hz, Matrix.det_mul, hz', mul_one] at hz''
    exact hz''.symm
  have hdet' : ∀ᶠ z in 𝓝 c, (H z).det ≠ 0 :=
    ((ModelRHP.differentiable_det _).comp c hHc).continuousAt.eventually_ne
      (by rw [Function.comp_apply, hdet]; exact one_ne_zero)
  have hHd : DifferentiableAt ℂ (deriv H) c := by
    obtain ⟨U, hU, hUo, hcU⟩ := _root_.mem_nhds_iff.1 hH
    have : DifferentiableOn ℂ H U := fun w hw ↦ (hU hw).differentiableWithinAt
    exact (this.deriv hUo).differentiableAt (hUo.mem_nhds hcU)
  have hinv := hHc.matrix_inv_of_ne hdet'.self_of_nhds
  have hc1 : ∀ {f : ℂ → Matrix n n ℂ}, ContinuousAt f c → f =O[𝓝[Γᶜ] c] fun _ ↦ (1 : ℝ) :=
    fun hf ↦ (hf.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  set L : ℂ → Matrix n n ℂ := fun z ↦ H z * K * (H z)⁻¹
  have hL : DifferentiableAt ℂ L c := (hHc.mul_const _).mul hinv
  have h1 : (fun z ↦ deriv H z * (H z)⁻¹) =O[𝓝[Γᶜ] c] fun _ ↦ (1 : ℝ) :=
    hc1 (hHd.mul hinv).continuousAt
  have h2 : (fun z ↦ (z - c)⁻¹ • (L z - L c)) =O[𝓝[Γᶜ] c] fun _ ↦ (1 : ℝ) := by
    have h3 := (isBigO_refl (fun z ↦ (z - c)⁻¹) (𝓝[Γᶜ] c)).smul
      (hL.isBigO_sub.mono (nhdsWithin_le_nhds (s := Γᶜ)))
    refine h3.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z - c ≠ 0 := sub_ne_zero.2 fun e ↦ hz (e ▸ hc)
    rw [smul_eq_mul, inv_mul_cancel₀ hz0]; simp
  have h3 : (fun z ↦ H z * Λ z * (H z)⁻¹) =O[𝓝[Γᶜ] c] fun _ ↦ (1 : ℝ) := by
    simpa using ((hc1 hHc.continuousAt).mul hΛ).mul (hc1 hinv.continuousAt)
  have hlim : Tendsto (fun z ↦ Ψ z * (F z)⁻¹) (𝓝[Γᶜ] c) (𝓝 (H c)) := by
    refine (hHc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [h, hF] with z hz hz'
    rw [hz, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [hz']; exact isUnit_one),
      Matrix.mul_one]
  refine ⟨H c, hdet, hlim, ((h1.add h2).add h3).congr' ?_ .rfl⟩
  have h4 : ∀ᶠ z in 𝓝[Γᶜ] c, ∀ᶠ w in 𝓝 z, Ψ w = H w * F w := by
    filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with z hz hzΓ
    rwa [hΓo.nhdsWithin_eq hzΓ] at hz
  filter_upwards [h4, hF, hF', nhdsWithin_le_nhds hdet', nhdsWithin_le_nhds hH]
    with z hz hFz hFz' hd hHz
  have hu : IsUnit (H z).det := isUnit_iff_ne_zero.2 hd
  have huF : IsUnit (F z).det := by rw [hFz]; exact isUnit_one
  have hz' : Ψ =ᶠ[𝓝 z] fun w ↦ H w * F w := hz
  have e0 : deriv Ψ z = deriv H z * F z + H z * (((z - c)⁻¹ • K + Λ z) * F z) :=
    hz'.deriv_eq.trans (hHz.hasDerivAt.mul hFz').deriv
  have e0' : (Ψ z)⁻¹ = (F z)⁻¹ * (H z)⁻¹ := by rw [hz'.eq_of_nhds, Matrix.mul_inv_rev]
  have e1 : deriv H z * F z * ((F z)⁻¹ * (H z)⁻¹) = deriv H z * (H z)⁻¹ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F z), Matrix.mul_nonsing_inv _ huF, Matrix.one_mul]
  have e2 : ∀ X : Matrix n n ℂ, H z * (X * F z) * ((F z)⁻¹ * (H z)⁻¹) = H z * X * (H z)⁻¹ := by
    intro X
    rw [Matrix.mul_assoc, Matrix.mul_assoc X, ← Matrix.mul_assoc (F z),
      Matrix.mul_nonsing_inv _ huF, Matrix.one_mul, ← Matrix.mul_assoc]
  rw [e0, e0', Matrix.add_mul, e1, e2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_sub]
  abel

/-- If `F' = (K / (z - c) + O(1)) F`, then `Ψ' Ψ⁻¹` has a simple pole with residue
`H c * K * (H c)⁻¹`. -/
theorem exists_residue (h : HasLocalForm F Ψ Γ c) (hΓo : IsOpen Γᶜ) (hc : c ∈ Γ) (hΓ : Dense Γᶜ)
    (hF : ∀ᶠ z in 𝓝[Γᶜ] c, (F z).det = 1) (hΨ : ∀ᶠ z in 𝓝[Γᶜ] c, (Ψ z).det = 1)
    {K : Matrix n n ℂ} {Λ : ℂ → Matrix n n ℂ}
    (hF' : ∀ᶠ z in 𝓝[Γᶜ] c, HasDerivAt F (((z - c)⁻¹ • K + Λ z) * F z) z)
    (hΛ : Λ =O[𝓝[Γᶜ] c] fun _ ↦ (1 : ℝ)) :
    ∃ T : Matrix n n ℂ, T.det = 1 ∧ (fun z ↦ deriv Ψ z * (Ψ z)⁻¹ - (z - c)⁻¹ • (T * K * T⁻¹))
      =O[𝓝[Γᶜ] c] fun _ ↦ (1 : ℝ) := by
  obtain ⟨T, h1, -, h2⟩ := h.exists_residue_tendsto hΓo hc hΓ hF hΨ hF' hΛ
  exact ⟨T, h1, h2⟩

end HasLocalForm

/-- A normalized problem whose solutions have explicit local forms `F s` at the base points `s` is
admissible. -/
theorem ModelRHP.Admissible.of_localForms [Finite ι] {R : ModelRHP n ι} {F : ℂ → ℂ → Matrix n n ℂ}
    (hdisj : Pairwise fun j k ↦ Disjoint (R.ray j).carrier (R.ray k).carrier)
    (hJ : ∀ k z, (R.jump k z).det = 1)
    (hL : ∀ z, R.leftFactor z = 1) (hR : ∀ᶠ z in R.atInfinity, (R.rightFactor z).det = 1)
    (hE : ∀ z, R.expansion z = 1) (hdec : 0 < R.decay)
    (hloc : ∀ Ψ, R.localBehavior Ψ → ∀ s ∈ R.basePoints,
      HasLocalForm (F s) Ψ R.contour s)
    (hF : ∀ s ∈ R.basePoints, ∀ᶠ z in 𝓝[R.contourᶜ] s, (F s z).det = 1) : R.Admissible where
  disjoint := hdisj
  det_jump k z _ := hJ k z
  det_factor := by
    filter_upwards [hR] with z hz
    rw [hL, Matrix.det_one, one_mul, hz]
  tendsto_expansion := by
    simp only [funext hE]; exact tendsto_const_nhds
  decay_pos := hdec
  isLittleO_leftFactor := by
    have h := isLittleO_norm_rpow hdec (l := R.atInfinity) inf_le_left
    simp only [Real.rpow_zero] at h
    simp only [hL]
    exact IsBigO.trans_isLittleO (isBigO_const_const (‖(1 : Matrix n n ℂ)‖ *
      ‖(1 : Matrix n n ℂ)⁻¹‖) one_ne_zero _) h
  weak_det Ψ hΨ s hs := by
    have hpl := R.isPiecewiseLinear hdisj
    exact (hloc Ψ hΨ s hs).weak_det (hF s hs) (hpl.subset hs) hpl.dense_compl
  weak_mul_adjugate Ψ Ψ' hΨ hΨ' s hs := by
    have hpl := R.isPiecewiseLinear hdisj
    exact (hloc Ψ hΨ s hs).weak_mul_adjugate (hloc Ψ' hΨ' s hs) (hF s hs) (hpl.subset hs)
      hpl.dense_compl

/-- A normalized problem whose solutions have the explicit local form `F` at the origin, the only
base point, is admissible. -/
theorem ModelRHP.Admissible.of_localForm [Finite ι] {R : ModelRHP n ι} {F : ℂ → Matrix n n ℂ}
    (hdisj : Pairwise fun j k ↦ Disjoint (R.ray j).carrier (R.ray k).carrier)
    (hb : R.basePoints = {0}) (hJ : ∀ k z, (R.jump k z).det = 1)
    (hL : ∀ z, R.leftFactor z = 1) (hR : ∀ᶠ z in R.atInfinity, (R.rightFactor z).det = 1)
    (hE : ∀ z, R.expansion z = 1) (hdec : 0 < R.decay)
    (hloc : ∀ Ψ, R.localBehavior Ψ → HasLocalForm F Ψ R.contour 0)
    (hF : ∀ᶠ z in 𝓝[R.contourᶜ] 0, (F z).det = 1) : R.Admissible :=
  .of_localForms (F := fun _ ↦ F) hdisj hJ hL hR hE hdec
    (fun Ψ hΨ s hs ↦ by obtain rfl : s = 0 := by rwa [hb] at hs
                        exact hloc Ψ hΨ)
    fun s hs ↦ by obtain rfl : s = 0 := by rwa [hb] at hs
                  exact hF

/-! ### The two linear equations -/

/-- If the first `d + 1` coefficients of `z ^ (-d) * M z` vanish, then `M` tends to zero. -/
theorem HasExpansion.tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter ℂ} {d : ℕ} {c : ℕ → E} {M : ℂ → E} (hl : l ≤ cobounded ℂ)
    (h : HasExpansion l (d + 1) c fun z ↦ (z ^ d)⁻¹ • M z) (hc : ∀ k < d + 1, c k = 0) :
    Tendsto M l (𝓝 0) := by
  have h1 := h.isBigO hc
  have h2 : Tendsto (fun z : ℂ ↦ ‖z‖⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop.mono_left hl)
  refine IsBigO.trans_tendsto ?_ h2
  have h3 := (isBigO_refl (fun z : ℂ ↦ ‖z ^ d‖) l).mul h1.norm_left
  have hz : ∀ᶠ z : ℂ in l, z ≠ 0 := by
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl] with z hz
    exact norm_pos_iff.1 hz
  refine (h3.congr' ?_ ?_).of_norm_left
  · filter_upwards [hz] with z hz
    rw [← norm_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hz), one_smul]
  · filter_upwards [hz] with z hz
    have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    rw [norm_pow, pow_succ]
    field_simp

/-- **The equation in `z`.** Write `Ψ = G R` with `R' = Q R`. If `G' + G Q - P G` tends to zero at
infinity, and `Ψ' Ψ⁻¹ - P` has removable singularities at the base points, then `Ψ' = P Ψ`. -/
theorem hasDerivAt_of_defect [Finite ι] {D : JumpData n ι} {Ψ P Q R : ℂ → Matrix n n ℂ}
    {J : ι → Matrix n n ℂ}
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (hJ : D.IsPiecewiseConst J)
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ)
    (h1 : ∀ z ∈ D.contourᶜ, (Ψ z).det = 1)
    (hP : DifferentiableOn ℂ P D.basePointsᶜ)
    (hs : ∀ s ∈ D.basePoints, HasWeakSingularity (fun z ↦ deriv Ψ z * (Ψ z)⁻¹ - P z) D.contour s)
    (hR : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, HasDerivAt R (Q z * R z) z ∧ (R z).det = 1)
    (hG : Tendsto (fun z ↦ Ψ z * (R z)⁻¹) (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (𝓝 1))
    (hinf : Tendsto (fun z ↦ deriv (fun z ↦ Ψ z * (R z)⁻¹) z + Ψ z * (R z)⁻¹ * Q z -
      P z * (Ψ z * (R z)⁻¹)) (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (𝓝 0)) :
    ∀ z ∈ D.contourᶜ, HasDerivAt Ψ (P z * Ψ z) z := by
  have hΓo : IsOpen D.contourᶜ := (D.isPiecewiseLinear hdisj).isClosed.isOpen_compl
  refine hasDerivAt_of_tendsto hdisj hJ hd hj h1 hP hs ?_
  have h2 := hinf.mul ((ModelRHP.differentiable_adjugate.continuous.tendsto _).comp hG)
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [hR, mem_inf_of_right (mem_principal_self _)] with z ⟨hRz, hRd⟩ hz
  have hu : IsUnit (R z).det := by rw [hRd]; exact isUnit_one
  have huΨ : IsUnit (Ψ z).det := by rw [h1 z hz]; exact isUnit_one
  have hΨz := hd.differentiableAt (hΓo.mem_nhds hz)
  set G : ℂ → Matrix n n ℂ := fun z ↦ Ψ z * (R z)⁻¹
  have hGd : DifferentiableAt ℂ G z := hΨz.mul (hRz.differentiableAt.matrix_inv_of_ne
    (by rw [hRd]; exact one_ne_zero))
  have hGdet : (G z).det = 1 := by
    simp only [G, Matrix.det_mul, h1 z hz, Matrix.det_nonsing_inv, hRd, Ring.inverse_one, mul_one]
  have e1 : Ψ =ᶠ[𝓝 z] fun w ↦ G w * R w := by
    have : ∀ᶠ w in 𝓝 z, (R w).det ≠ 0 :=
      ((ModelRHP.differentiable_det _).comp z hRz.differentiableAt).continuousAt.eventually_ne
        (by rw [Function.comp_apply, hRd]; exact one_ne_zero)
    filter_upwards [this] with w hw
    simp only [G]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hw), Matrix.mul_one]
  have e2 : deriv Ψ z = deriv G z * R z + G z * (Q z * R z) :=
    e1.deriv_eq.trans (hGd.hasDerivAt.mul hRz).deriv
  have e3 : (Ψ z)⁻¹ = (R z)⁻¹ * (G z)⁻¹ := by rw [e1.eq_of_nhds, Matrix.mul_inv_rev]
  have e4 : (G z).adjugate = (G z)⁻¹ := by
    rw [Matrix.inv_def, hGdet, Ring.inverse_one, one_smul]
  have huG : IsUnit (G z).det := by rw [hGdet]; exact isUnit_one
  have e5 : ∀ X : Matrix n n ℂ, X * R z * ((R z)⁻¹ * (G z)⁻¹) = X * (G z)⁻¹ := fun X ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R z), Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  change (deriv G z + G z * Q z - P z * G z) * (G z).adjugate = _
  rw [e2, e3, Matrix.add_mul, e5, ← Matrix.mul_assoc (G z), e5, e4, Matrix.sub_mul,
    Matrix.add_mul, Matrix.mul_assoc (P z), Matrix.mul_nonsing_inv _ huG, Matrix.mul_one]

/-- **The equation in the parameter.** Write `Ψ = G R` with `∂_s R = Q R` and let `G` have an
expansion which is locally uniform in `s`. If `∂_s G + G Q - P G` tends to zero at infinity, then
`∂_s Ψ = P Ψ`. -/
theorem hasDerivAt_param_of_defect [Finite ι] {D : JumpData n ι} {Ψ R : ℂ → ℂ → Matrix n n ℂ}
    {P Q : ℂ → Matrix n n ℂ} {c : ℕ → ℂ → Matrix n n ℂ} {N : ℕ} {s₀ : ℂ}
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (hJ1 : ∀ k z, (D.jump k z).det = 1)
    (hsol : ∀ᶠ s in 𝓝 s₀, DifferentiableOn ℂ (Ψ s) D.contourᶜ ∧ D.HasJump (Ψ s) ∧
      ∀ b ∈ D.basePoints, HasWeakSingularity (fun z ↦ Ψ s z * (Ψ s₀ z).adjugate) D.contour b)
    (h1 : ∀ z ∈ D.contourᶜ, (Ψ s₀ z).det = 1)
    (hd : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ D.contourᶜ, DifferentiableAt ℂ (fun t ↦ Ψ t z) s)
    (hR : ∀ᶠ p in 𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 D.contourᶜ), (R p.1 p.2).det = 1 ∧
      DifferentiableAt ℂ (fun s ↦ R s p.2) p.1)
    (hRb : ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ D.contourᶜ, r < ‖z‖ → ‖z‖ < r + 1 →
      ‖R s z * (R s₀ z)⁻¹‖ ≤ C)
    (hexp : HasUniformExpansion s₀ (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N c fun s z ↦ Ψ s z * (R s z)⁻¹)
    (hP : Differentiable ℂ P)
    (hRQ : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, HasDerivAt (fun s ↦ R s z) (Q z * R s₀ z) s₀)
    (hG : Tendsto (fun z ↦ Ψ s₀ z * (R s₀ z)⁻¹) (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (𝓝 1))
    (hinf : Tendsto (fun z ↦ deriv (fun s ↦ Ψ s z * (R s z)⁻¹) s₀ + Ψ s₀ z * (R s₀ z)⁻¹ * Q z -
      P z * (Ψ s₀ z * (R s₀ z)⁻¹)) (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (𝓝 0)) :
    ∀ z ∈ D.contourᶜ, HasDerivAt (fun s ↦ Ψ s z) (P z * Ψ s₀ z) s₀ := by
  refine hasDerivAt_param_of_expansion hdisj hJ1 hsol h1 hd hR hRb hexp hP ?_
  have h2 := hinf.mul ((ModelRHP.differentiable_adjugate.continuous.tendsto _).comp hG)
  rw [zero_mul] at h2
  refine h2.congr' ?_
  have hR0 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, (R s₀ z).det = 1 := by
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hR
    exact hpb.mono fun z hz ↦ (hp hpa.self_of_nhds hz).1
  filter_upwards [hRQ, hR0, mem_inf_of_right (mem_principal_self _)] with z hRz hRd hz
  have hu : IsUnit (R s₀ z).det := by rw [hRd]; exact isUnit_one
  have hΨz := hd.self_of_nhds z hz
  set G : ℂ → Matrix n n ℂ := fun s ↦ Ψ s z * (R s z)⁻¹
  have hGd : DifferentiableAt ℂ G s₀ := hΨz.mul (hRz.differentiableAt.matrix_inv_of_ne
    (by rw [hRd]; exact one_ne_zero))
  have hGdet : (G s₀).det = 1 := by
    simp only [G, Matrix.det_mul, h1 z hz, Matrix.det_nonsing_inv, hRd, Ring.inverse_one, mul_one]
  have e1 : (fun s ↦ Ψ s z) =ᶠ[𝓝 s₀] fun w ↦ G w * R w z := by
    have : ∀ᶠ w in 𝓝 s₀, (R w z).det ≠ 0 :=
      ((ModelRHP.differentiable_det _).comp s₀ hRz.differentiableAt).continuousAt.eventually_ne
        (by rw [Function.comp_apply, hRd]; exact one_ne_zero)
    filter_upwards [this] with w hw
    simp only [G]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hw), Matrix.mul_one]
  have e2 : deriv (fun s ↦ Ψ s z) s₀ = deriv G s₀ * R s₀ z + G s₀ * (Q z * R s₀ z) :=
    e1.deriv_eq.trans (hGd.hasDerivAt.mul hRz).deriv
  have e3 : (Ψ s₀ z)⁻¹ = (R s₀ z)⁻¹ * (G s₀)⁻¹ := by
    rw [show Ψ s₀ z = G s₀ * R s₀ z from e1.eq_of_nhds, Matrix.mul_inv_rev]
  have e4 : (G s₀).adjugate = (G s₀)⁻¹ := by
    rw [Matrix.inv_def, hGdet, Ring.inverse_one, one_smul]
  have huG : IsUnit (G s₀).det := by rw [hGdet]; exact isUnit_one
  have e5 : ∀ X : Matrix n n ℂ, X * R s₀ z * ((R s₀ z)⁻¹ * (G s₀)⁻¹) = X * (G s₀)⁻¹ := fun X ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R s₀ z), Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mul]
  change (deriv G s₀ + G s₀ * Q z - P z * G s₀) * (G s₀).adjugate = _
  rw [e2, e3, Matrix.add_mul, e5, ← Matrix.mul_assoc (G s₀), e5, e4, Matrix.sub_mul,
    Matrix.add_mul, Matrix.mul_assoc (P z), Matrix.mul_nonsing_inv _ huG, Matrix.mul_one]

/-! ### Compatibility -/

/-- The mixed derivatives of a locally bounded function which is holomorphic in each of two
variables agree. -/
theorem hasDerivAt_deriv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → ℂ → E} {s₀ : ℂ} {r C : ℝ} {U : Set ℂ} (hr : 0 < r) (hU : IsOpen U)
    (hs : ∀ z ∈ U, DifferentiableOn ℂ (fun s ↦ f s z) (ball s₀ r))
    (hz : ∀ s ∈ ball s₀ r, DifferentiableOn ℂ (f s) U)
    (hC : ∀ s ∈ ball s₀ r, ∀ z ∈ U, ‖f s z‖ ≤ C) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    HasDerivAt (fun s ↦ deriv (f s) z₀) (deriv (fun z ↦ deriv (fun s ↦ f s z) s₀) z₀) s₀ := by
  have h0 : s₀ ∈ ball s₀ r := mem_ball_self hr
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : TendstoLocallyUniformlyOn (fun s z ↦ dslope (fun t ↦ f t z) s₀ s)
      (fun z ↦ deriv (fun s ↦ f s z) s₀) (𝓝[≠] s₀) U := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h2 : Tendsto (fun s ↦ 4 * C / r / r * dist s s₀) (𝓝[≠] s₀) (𝓝 0) := by
      have : Continuous fun s ↦ 4 * C / r / r * dist s s₀ := by fun_prop
      have := this.tendsto s₀
      rw [dist_self, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h2.eventually (gt_mem_nhds hε), nhdsWithin_le_nhds (ball_mem_nhds s₀ hr)]
      with s hs1 hs2 z hzU
    rw [dist_comm, dist_eq_norm]
    exact (norm_dslope_sub_deriv_le (hs z hzU) (fun t ht ↦ hC t ht z hzU) hs2).trans_lt hs1
  have hev : ∀ᶠ s in 𝓝[≠] s₀, s ≠ s₀ ∧ s ∈ ball s₀ r :=
    Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds s₀ hr))
  have e : ∀ s, s ≠ s₀ → (fun z ↦ dslope (fun t ↦ f t z) s₀ s) =
      fun z ↦ (s - s₀)⁻¹ • (f s z - f s₀ z) := by
    intro s h; funext z; rw [dslope_of_ne _ h, slope_def_module]
  have h3 := (h1.deriv (hev.mono fun s hs' ↦ by
    rw [e s hs'.1]
    exact ((hz s hs'.2).sub (hz s₀ h0)).const_smul _) hU).tendsto_at hz₀
  refine h3.congr' ?_
  filter_upwards [hev] with s hs'
  have d1 := (hz s hs'.2).differentiableAt (hU.mem_nhds hz₀)
  have d2 := (hz s₀ h0).differentiableAt (hU.mem_nhds hz₀)
  change deriv (fun z ↦ dslope (fun t ↦ f t z) s₀ s) z₀ = _
  rw [e s hs'.1, slope_def_module]
  exact ((d1.hasDerivAt.sub d2.hasDerivAt).const_smul (s - s₀)⁻¹).deriv

/-- **Compatibility of a Lax pair.** If `∂_z Ψ = A Ψ` for all `s` near `s₀`, and `∂_s Ψ = B Ψ` at
`s₀`, then `A` is differentiable in `s` and `∂_s A = ∂_z B + B A - A B`. -/
theorem hasDerivAt_lax {Ψ A : ℂ → ℂ → Matrix n n ℂ} {B : ℂ → Matrix n n ℂ} {s₀ : ℂ} {r C : ℝ}
    {U : Set ℂ} (hr : 0 < r) (hU : IsOpen U)
    (hs : ∀ z ∈ U, DifferentiableOn ℂ (fun s ↦ Ψ s z) (ball s₀ r))
    (hC : ∀ s ∈ ball s₀ r, ∀ z ∈ U, ‖Ψ s z‖ ≤ C)
    (hdet : ∀ s ∈ ball s₀ r, ∀ z ∈ U, (Ψ s z).det = 1)
    (hA : ∀ s ∈ ball s₀ r, ∀ z ∈ U, HasDerivAt (Ψ s) (A s z * Ψ s z) z)
    (hB : ∀ z ∈ U, HasDerivAt (fun s ↦ Ψ s z) (B z * Ψ s₀ z) s₀)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hBd : DifferentiableAt ℂ B z₀) :
    HasDerivAt (fun s ↦ A s z₀) (deriv B z₀ + B z₀ * A s₀ z₀ - A s₀ z₀ * B z₀) s₀ := by
  have h0 : s₀ ∈ ball s₀ r := mem_ball_self hr
  have hball : ∀ᶠ s in 𝓝 s₀, s ∈ ball s₀ r := ball_mem_nhds s₀ hr
  have h1 := hasDerivAt_deriv_comm hr hU hs
    (fun s hs' z hz ↦ (hA s hs' z hz).differentiableAt.differentiableWithinAt) hC hz₀
  have e1 : (fun z ↦ deriv (fun s ↦ Ψ s z) s₀) =ᶠ[𝓝 z₀] fun z ↦ B z * Ψ s₀ z := by
    filter_upwards [hU.mem_nhds hz₀] with z hz using (hB z hz).deriv
  have h2 : HasDerivAt (fun s ↦ A s z₀ * Ψ s z₀)
      (deriv B z₀ * Ψ s₀ z₀ + B z₀ * (A s₀ z₀ * Ψ s₀ z₀)) s₀ := by
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv
      (e1.deriv_eq.trans (hBd.hasDerivAt.mul (hA s₀ h0 z₀ hz₀)).deriv)
    filter_upwards [hball] with s hs' using (hA s hs' z₀ hz₀).deriv.symm
  have hadj : HasDerivAt (fun s ↦ (Ψ s z₀)⁻¹) (-((Ψ s₀ z₀)⁻¹ * B z₀)) s₀ := by
    have hu : IsUnit (Ψ s₀ z₀).det := by rw [hdet s₀ h0 z₀ hz₀]; exact isUnit_one
    have hd : DifferentiableAt ℂ (fun s ↦ (Ψ s z₀)⁻¹) s₀ :=
      (hB z₀ hz₀).differentiableAt.matrix_inv (hball.mono fun s hs' ↦ hdet s hs' z₀ hz₀)
    have e2 : (fun s ↦ Ψ s z₀ * (Ψ s z₀)⁻¹) =ᶠ[𝓝 s₀] fun _ ↦ 1 := by
      filter_upwards [hball] with s hs'
      exact Matrix.mul_nonsing_inv _ (by rw [hdet s hs' z₀ hz₀]; exact isUnit_one)
    have e3 := ((hB z₀ hz₀).mul hd.hasDerivAt).unique
      ((hasDerivAt_const s₀ (1 : Matrix n n ℂ)).congr_of_eventuallyEq e2)
    refine hd.hasDerivAt.congr_deriv ?_
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] at e3
    have e4 := congrArg ((Ψ s₀ z₀)⁻¹ * ·) (eq_neg_of_add_eq_zero_right e3)
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_neg] at e4
  have hu : IsUnit (Ψ s₀ z₀).det := by rw [hdet s₀ h0 z₀ hz₀]; exact isUnit_one
  refine ((h2.mul hadj).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hball] with s hs'
    have hu : IsUnit (Ψ s z₀).det := by rw [hdet s hs' z₀ hz₀]; exact isUnit_one
    change _ = A s z₀ * Ψ s z₀ * (Ψ s z₀)⁻¹
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  · rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
      Matrix.mul_assoc (B z₀), Matrix.mul_assoc (A s₀ z₀), Matrix.mul_nonsing_inv _ hu,
      Matrix.mul_one, Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (Ψ s₀ z₀),
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, ← sub_eq_add_neg]

/-- **Compatibility, for a family of solutions.** The local bounds needed in `hasDerivAt_lax` follow
from the expansion at infinity. -/
theorem hasDerivAt_lax_of_expansion {Γ : Set ℂ} (hΓo : IsOpen Γᶜ) {Ψ R A : ℂ → ℂ → Matrix n n ℂ}
    {B : ℂ → Matrix n n ℂ} {c : ℕ → ℂ → Matrix n n ℂ} {N : ℕ} {s₀ : ℂ}
    [hne : (cobounded ℂ ⊓ 𝓟 Γᶜ).NeBot]
    (h1 : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Γᶜ, (Ψ s z).det = 1)
    (hd : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Γᶜ, DifferentiableAt ℂ (fun t ↦ Ψ t z) s)
    (hR : ∀ᶠ p in 𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 Γᶜ), (R p.1 p.2).det = 1 ∧
      DifferentiableAt ℂ (fun s ↦ R s p.2) p.1)
    (hRc : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 Γᶜ, ContinuousAt (fun p : ℂ × ℂ ↦ R p.1 p.2) (s₀, z))
    (hexp : HasUniformExpansion s₀ (cobounded ℂ ⊓ 𝓟 Γᶜ) N c fun s z ↦ Ψ s z * (R s z)⁻¹)
    (hA : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Γᶜ, HasDerivAt (Ψ s) (A s z * Ψ s z) z)
    (hB : ∀ z ∈ Γᶜ, HasDerivAt (fun s ↦ Ψ s z) (B z * Ψ s₀ z) s₀) (hBd : Differentiable ℂ B) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 Γᶜ, HasDerivAt (fun s ↦ A s z)
      (deriv B z + B z * A s₀ z - A s₀ z * B z) s₀ := by
  set l := cobounded ℂ ⊓ 𝓟 Γᶜ
  have hlΓ : ∀ᶠ z in l, z ∈ Γᶜ := mem_inf_of_right (mem_principal_self _)
  have hMd : ∀ᶠ p in 𝓝 s₀ ×ˢ l,
      DifferentiableAt ℂ (fun s ↦ Ψ s p.2 * (R s p.2)⁻¹) p.1 := by
    filter_upwards [hR, hd.prod_mk hlΓ] with p hp hq
    exact (hq.1 p.2 hq.2).mul (hp.2.matrix_inv_of_ne (by rw [hp.1]; exact one_ne_zero))
  obtain ⟨C, hC⟩ := hexp.exists_bound inf_le_left hMd
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 (hC.and hR)
  obtain ⟨r₀, -, hr₀⟩ := (hasBasis_cobounded_norm).eventually_iff.1 (eventually_inf_principal.1 hpb)
  have hbig : ∀ᶠ z in l, r₀ < ‖z‖ :=
    ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop r₀).filter_mono inf_le_left
  filter_upwards [hlΓ, hbig, hRc] with z hz hzr hRz
  -- a neighbourhood on which everything is bounded
  have hRb : ∀ᶠ p in 𝓝 s₀ ×ˢ 𝓝 z, ‖R p.1 p.2‖ ≤ ‖R s₀ z‖ + 1 := by
    rw [← nhds_prod_eq]
    exact hRz.norm.eventually (Iic_mem_nhds (lt_add_one _))
  obtain ⟨qa, hqa, qb, hqb, hq⟩ := eventually_prod_iff.1 hRb
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
    ((((hpa.and hqa).and h1).and hd).and hA)
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.1
    ((hqb.and (hΓo.mem_nhds hz)).and ((isOpen_lt continuous_const continuous_norm).mem_nhds hzr))
  refine hasDerivAt_lax (Ψ := Ψ) (A := A) (r := r) (C := C * (‖R s₀ z‖ + 1)) hr hVo
    (fun w hw s hs ↦ ((hr' s hs).1.2 w (hV hw).1.2).differentiableWithinAt) ?_
    (fun s hs w hw ↦ (hr' s hs).1.1.2 w (hV hw).1.2)
    (fun s hs w hw ↦ (hr' s hs).2 w (hV hw).1.2) (fun w hw ↦ hB w (hV hw).1.2) hzV (hBd z)
  intro s hs w hw
  obtain ⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩ := hr' s hs
  obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hV hw
  obtain ⟨g1, g2, -⟩ := hp hs1 (hr₀ (le_of_lt hw3) hw2)
  have hu : IsUnit (R s w).det := by rw [g2]; exact isUnit_one
  have e : Ψ s w = Ψ s w * (R s w)⁻¹ * R s w := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul g1 (hq hs2 hw1) (norm_nonneg _)
    ((norm_nonneg _).trans g1))

/-- The coefficients of `X + z⁻¹ Y` can be differentiated separately. -/
theorem hasDerivAt_of_laurent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Filter ℂ}
    [l.NeBot] (hl : l ≤ cobounded ℂ) {X Y : ℂ → E} {X' Y' : E} {s₀ : ℂ}
    (h : ∀ᶠ z in l, HasDerivAt (fun s ↦ X s + z⁻¹ • Y s) (X' + z⁻¹ • Y') s₀) :
    HasDerivAt X X' s₀ ∧ HasDerivAt Y Y' s₀ := by
  have hn := (tendsto_norm_cobounded_atTop (E := ℂ)).mono_left hl
  obtain ⟨z₁, h1, hz1⟩ := (h.and (hn.eventually_gt_atTop 0)).exists
  obtain ⟨z₂, h2, hz2⟩ := (h.and (hn.eventually_gt_atTop ‖z₁‖)).exists
  have hz1' : z₁ ≠ 0 := norm_pos_iff.1 hz1
  have hz2' : z₂ ≠ 0 := norm_pos_iff.1 (hz1.trans hz2)
  have hd : z₁⁻¹ - z₂⁻¹ ≠ 0 := by
    intro e
    rw [inv_injective (sub_eq_zero.1 e)] at hz2
    exact lt_irrefl _ hz2
  have hY : HasDerivAt Y Y' s₀ := by
    have h3 := ((h1.sub h2).const_smul (z₁⁻¹ - z₂⁻¹)⁻¹)
    refine (h3.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
    · change Y s = (z₁⁻¹ - z₂⁻¹)⁻¹ • (X s + z₁⁻¹ • Y s - (X s + z₂⁻¹ • Y s))
      rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]
    · rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  refine ⟨?_, hY⟩
  refine ((h1.sub (hY.const_smul z₁⁻¹)).congr_of_eventuallyEq
    (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · change X s = X s + z₁⁻¹ • Y s - z₁⁻¹ • Y s
    rw [add_sub_cancel_right]
  · rw [add_sub_cancel_right]

/-- The equation satisfied by `G = Ψ R⁻¹`. -/
theorem hasDerivAt_mul_inv {Ψ R : ℂ → Matrix n n ℂ} {P Q : Matrix n n ℂ} {s : ℂ}
    (h : HasDerivAt Ψ (P * Ψ s) s) (hR : HasDerivAt R (Q * R s) s) (hd : (R s).det = 1) :
    HasDerivAt (fun t ↦ Ψ t * (R t)⁻¹) (P * (Ψ s * (R s)⁻¹) - Ψ s * (R s)⁻¹ * Q) s := by
  have hu : IsUnit (R s).det := by rw [hd]; exact isUnit_one
  have hi : DifferentiableAt ℂ (fun t ↦ (R t)⁻¹) s :=
    hR.differentiableAt.matrix_inv_of_ne (by rw [hd]; exact one_ne_zero)
  have hne : ∀ᶠ t in 𝓝 s, (R t).det ≠ 0 :=
    ((ModelRHP.differentiable_det _).comp s hR.differentiableAt).continuousAt.eventually_ne
      (by rw [Function.comp_apply, hd]; exact one_ne_zero)
  have e2 : (fun t ↦ R t * (R t)⁻¹) =ᶠ[𝓝 s] fun _ ↦ 1 := by
    filter_upwards [hne] with t ht using Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ht)
  have e3 := (hR.mul hi.hasDerivAt).unique
    ((hasDerivAt_const s (1 : Matrix n n ℂ)).congr_of_eventuallyEq e2)
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] at e3
  have e4 : deriv (fun t ↦ (R t)⁻¹) s = -((R s)⁻¹ * Q) := by
    have := congrArg ((R s)⁻¹ * ·) (eq_neg_of_add_eq_zero_right e3)
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_neg] at this
  refine (h.mul hi.hasDerivAt).congr_deriv ?_
  rw [e4, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc, ← sub_eq_add_neg]

/-! ### The gauge condition near a ray -/

theorem upper_inv (t : ℂ) : (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1, -t; 0, 1] := by
  rw [inv_eq_of_det_one (by simp [Matrix.det_fin_two])]; simp

theorem lower_inv (t : ℂ) : (!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1, 0; -t, 1] := by
  rw [inv_eq_of_det_one (by simp [Matrix.det_fin_two])]; simp


/-- For `R = P * diag (exp φ)`, the ratio of two values of the parameter is bounded on annuli. -/
theorem exists_ratio_bound {P : ℂ → Matrix n n ℂ} {R : ℂ → ℂ → Matrix n n ℂ}
    {φ : n → ℂ → ℂ → ℂ} {S : Set ℂ} {s₀ : ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hR : ∀ s w, R s w = P w * Matrix.diagonal fun i ↦ exp (φ i s w))
    (hP : P =O[cobounded ℂ ⊓ 𝓟 S] fun w ↦ ‖w‖ ^ b)
    (hP' : (fun w ↦ (P w)⁻¹) =O[cobounded ℂ ⊓ 𝓟 S] fun w ↦ ‖w‖ ^ b)
    (hφ : ∀ r : ℝ, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ i, ∀ z, ‖z‖ ≤ r → ‖φ i s z - φ i s₀ z‖ ≤ C) :
    ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ S, r < ‖z‖ → ‖z‖ < r + 1 →
      ‖R s z * (R s₀ z)⁻¹‖ ≤ C := by
  obtain ⟨C₁, hC₁, h1⟩ := hP.exists_pos
  obtain ⟨C₂, hC₂, h2⟩ := hP'.exists_pos
  obtain ⟨r₀, -, hr₀⟩ := (hasBasis_cobounded_norm).eventually_iff.1
    (eventually_inf_principal.1 (h1.bound.and h2.bound))
  filter_upwards [eventually_ge_atTop r₀, eventually_ge_atTop 0] with r hr hr0
  obtain ⟨C, hC⟩ := hφ (r + 1)
  refine ⟨C₁ * (r + 1) ^ b * Real.exp C * (C₂ * (r + 1) ^ b), ?_⟩
  filter_upwards [hC] with s hs z hz hz1 hz2
  obtain ⟨g1, g2⟩ := hr₀ (show r₀ ≤ ‖z‖ by linarith) hz
  have hpow : ‖‖z‖ ^ b‖ ≤ (r + 1) ^ b := by
    rw [Real.norm_of_nonneg (by positivity)]; gcongr
  have e : R s z * (R s₀ z)⁻¹ =
      P z * (Matrix.diagonal fun i ↦ exp (φ i s z - φ i s₀ z)) * (P z)⁻¹ := by
    have hE : (Matrix.diagonal fun i ↦ exp (φ i s₀ z)) *
        (Matrix.diagonal fun i ↦ exp (-φ i s₀ z)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; rw [← exp_add, add_neg_cancel, exp_zero]
    rw [hR, hR, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hE, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
    simp only [sub_eq_add_neg, exp_add]
  have hD : ‖Matrix.diagonal fun i ↦ exp (φ i s z - φ i s₀ z)‖ ≤ Real.exp C := by
    rw [Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos C).le).2 fun i ↦ ?_
    rw [norm_exp]
    exact Real.exp_le_exp.2 ((re_le_norm _).trans (hs i z hz2.le))
  rw [e]
  have g1' := g1.trans (mul_le_mul_of_nonneg_left hpow hC₁.le)
  have g2' := g2.trans (mul_le_mul_of_nonneg_left hpow hC₂.le)
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul g1' hD (norm_nonneg _) (by positivity))) g2' (norm_nonneg _) (by positivity))

/-- Along a strip around a ray from the origin, `w / ‖w‖` tends to the direction of the ray. -/
theorem Ray.tendsto_div_norm {γ : Ray} (h0 : γ.base = 0) (ρ : ℝ) :
    Tendsto (fun w : ℂ ↦ w / ‖w‖) (cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier))
      (𝓝 γ.dir) := by
  have h1 : Tendsto (fun w : ℂ ↦ 4 * ρ * ‖w‖⁻¹) (cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier))
      (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))).const_mul (4 * ρ)
    rw [mul_zero] at this
    exact this.mono_left inf_le_left
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h1)
  filter_upwards [Ray.eventually_strip h0 ρ 1] with w ⟨hre, him, hw⟩
  set q := w * conj γ.dir
  have hn : ‖w‖ = ‖q‖ := by rw [hw, norm_mul, γ.norm_dir, one_mul]
  have hq : 0 < ‖q‖ := lt_of_lt_of_le (by linarith) (re_le_norm q)
  have hq' : (‖q‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  have e : w / ‖w‖ - γ.dir = γ.dir * (q - ‖q‖) / ‖q‖ := by
    rw [hn]; conv_lhs => rw [hw]
    field_simp
  have h2 : ‖q - ‖q‖‖ ≤ 4 * ρ := by
    have h3 := norm_le_abs_re_add_abs_im q
    rw [abs_of_nonneg (by linarith : 0 ≤ q.re)] at h3
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (re_le_norm q))]
    linarith
  rw [e, norm_div, norm_mul, γ.norm_dir, one_mul, norm_real, norm_norm, hn, div_eq_mul_inv]
  gcongr

/-- Far out in a strip around a ray which is not the negative axis, there is no branch cut. -/
theorem Ray.eventually_slitPlane {γ : Ray} (h0 : γ.base = 0) (ρ : ℝ) (hs : γ.dir ∈ slitPlane) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier), w ∈ slitPlane := by
  filter_upwards [(Ray.tendsto_div_norm h0 ρ).eventually (isOpen_slitPlane.mem_nhds hs),
    (tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0 |>.filter_mono inf_le_left]
    with w hw hw0
  rw [div_ofReal_re, div_ofReal_im] at hw
  rw [mem_slitPlane_iff]
  refine hw.imp (fun h ↦ (div_pos_iff_of_pos_right hw0).1 h) fun h h' ↦ h (by rw [h', zero_div])

/-- Along the strip, `w ^ a` behaves like `‖w‖ ^ a * dir ^ a`. -/
theorem Ray.tendsto_cpow_div {γ : Ray} (h0 : γ.base = 0) (ρ : ℝ) (hs : γ.dir ∈ slitPlane) (a : ℝ) :
    Tendsto (fun w : ℂ ↦ w ^ (a : ℂ) / (‖w‖ ^ a : ℝ))
      (cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)) (𝓝 (γ.dir ^ (a : ℂ))) := by
  have h1 := (continuousAt_cpow_const (b := (a : ℂ)) hs).tendsto.comp
    (Ray.tendsto_div_norm h0 ρ)
  refine h1.congr' ?_
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0 |>.filter_mono
    inf_le_left] with w hw
  have hw' : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  have e : w ^ (a : ℂ) = ((‖w‖ : ℂ) * (w / ‖w‖)) ^ (a : ℂ) := by rw [mul_div_cancel₀ _ hw']
  rw [e, ofReal_mul_cpow' hw.le, ← ofReal_cpow hw.le]
  simp only [Function.comp_apply]
  rw [mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (Real.rpow_pos_of_pos hw a).ne')]

/-- If `f w / ‖w‖ ^ a` tends to a number with negative real part, `a > 1`, then
`re (f w) ≤ -‖w‖`. -/
theorem eventually_re_le {f : ℂ → ℂ} {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {a : ℝ} (ha : 1 < a)
    {κ : ℂ} (h : Tendsto (fun w ↦ f w / (‖w‖ ^ a : ℝ)) l (𝓝 κ)) (hκ : κ.re < 0) :
    ∀ᶠ w in l, (f w).re ≤ -‖w‖ := by
  have hn := (tendsto_norm_cobounded_atTop (E := ℂ)).mono_left hl
  have h1 := ((continuous_re.tendsto κ).comp h).eventually
    (gt_mem_nhds (by linarith : κ.re < κ.re / 2))
  have h2 := ((tendsto_rpow_atTop (sub_pos.2 ha)).comp hn).eventually_ge_atTop (-2 / κ.re)
  filter_upwards [h1, h2, hn.eventually_gt_atTop 0] with w hw1 hw2 hw0
  have hp := Real.rpow_pos_of_pos hw0 a
  simp only [Function.comp_apply, div_ofReal_re] at hw1 hw2
  rw [div_lt_iff₀ hp] at hw1
  have e : ‖w‖ ^ a = ‖w‖ ^ (a - 1) * ‖w‖ := by
    rw [← Real.rpow_add_one hw0.ne']; congr 1; ring
  have h3 : κ.re / 2 * ‖w‖ ^ (a - 1) ≤ -1 := by
    rw [div_le_iff_of_neg hκ] at hw2
    linarith
  calc (f w).re ≤ κ.re / 2 * ‖w‖ ^ a := hw1.le
    _ = κ.re / 2 * ‖w‖ ^ (a - 1) * ‖w‖ := by rw [e]; ring
    _ ≤ -1 * ‖w‖ := by gcongr
    _ = _ := by ring

/-- Conjugation by `P * diag (exp φ)`, if the exponentials in front of the entries of `J - 1` decay
faster than any power. -/
theorem isBigO_conj_of_isBigO {P : ℂ → Matrix n n ℂ} {φ : n → ℂ → ℂ} {l : Filter ℂ}
    (hl : l ≤ cobounded ℂ) {b : ℝ} (hP : P =O[l] fun w ↦ ‖w‖ ^ b)
    (hP' : (fun w ↦ (P w)⁻¹) =O[l] fun w ↦ ‖w‖ ^ b) (hPd : ∀ᶠ w in l, (P w).det = 1)
    {J : Matrix n n ℂ} {m : ℝ}
    (h : ∀ i j, (J - 1) i j ≠ 0 →
      (fun w ↦ exp (φ i w - φ j w)) =O[l] fun w ↦ ‖w‖ ^ (-m - 2 * b)) :
    (fun w ↦ (P w * Matrix.diagonal fun i ↦ exp (φ i w)) * J *
      (P w * Matrix.diagonal fun i ↦ exp (φ i w))⁻¹ - 1) =O[l] fun w ↦ ‖w‖ ^ (-m) := by
  have hK : (fun w ↦ (Matrix.of fun i j ↦ exp (φ i w - φ j w) * (J - 1) i j : Matrix n n ℂ))
      =O[l] fun w ↦ ‖w‖ ^ (-m - 2 * b) := by
    refine isBigO_matrix fun i j ↦ ?_
    by_cases h0 : (J - 1) i j = 0
    · exact (isBigO_zero _ _).congr_left fun w ↦ by rw [Matrix.of_apply, h0, mul_zero]
    · exact ((h i j h0).const_mul_left ((J - 1) i j)).congr_left
        fun w ↦ mul_comm _ _
  refine ((hP.mul hK).mul hP').congr' ?_ ?_
  · filter_upwards [hPd] with w hw
    set E : Matrix n n ℂ := Matrix.diagonal fun i ↦ exp (φ i w)
    set E' : Matrix n n ℂ := Matrix.diagonal fun i ↦ exp (-φ i w)
    have hE : E * E' = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; rw [← exp_add, add_neg_cancel, exp_zero]
    have hu : IsUnit (P w).det := by rw [hw]; exact isUnit_one
    have e : (Matrix.of fun i j ↦ exp (φ i w - φ j w) * (J - 1) i j : Matrix n n ℂ) =
        E * (J - 1) * E' := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, sub_eq_add_neg, exp_add]
      ring
    rw [e, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hE, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, hE, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hu]
    simp only [Matrix.mul_assoc]
  · filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0 |>.filter_mono hl]
      with w hw
    rw [← Real.rpow_add hw, ← Real.rpow_add hw]
    congr 1; ring

theorem isBigO_conj_exp {P : ℂ → Matrix n n ℂ} {φ : n → ℂ → ℂ} {l : Filter ℂ}
    (hl : l ≤ cobounded ℂ) {b : ℝ} (hP : P =O[l] fun w ↦ ‖w‖ ^ b)
    (hP' : (fun w ↦ (P w)⁻¹) =O[l] fun w ↦ ‖w‖ ^ b) (hPd : ∀ᶠ w in l, (P w).det = 1)
    {J : Matrix n n ℂ}
    (h : ∀ i j, (J - 1) i j ≠ 0 → ∀ᶠ w in l, (φ i w - φ j w).re ≤ -‖w‖) (m : ℝ) :
    (fun w ↦ (P w * Matrix.diagonal fun i ↦ exp (φ i w)) * J *
      (P w * Matrix.diagonal fun i ↦ exp (φ i w))⁻¹ - 1) =O[l] fun w ↦ ‖w‖ ^ (-m) :=
  isBigO_conj_of_isBigO hl hP hP' hPd fun i j hij ↦ isBigO_exp_of_re_le hl (h i j hij) _

/-- The gauge condition for `R = P * diag (exp φ)` on a ray where the jump matrix `J` only has
entries which are damped by the exponentials. -/
theorem RayGauge.of_isBigO {γ : Ray} {P R : ℂ → Matrix n n ℂ} {φ : n → ℂ → ℂ} {J : Matrix n n ℂ}
    {ρ b : ℝ} (m : ℝ) (hR : ∀ w, R w = P w * Matrix.diagonal fun i ↦ exp (φ i w))
    (hd : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier),
      DifferentiableAt ℂ R w ∧ (R w).det = 1)
    (hP : P =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)] fun w ↦ ‖w‖ ^ b)
    (hP' : (fun w ↦ (P w)⁻¹) =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)]
      fun w ↦ ‖w‖ ^ b)
    (hPd : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier), (P w).det = 1)
    (h : ∀ i j, (J - 1) i j ≠ 0 ∨ (J⁻¹ - 1) i j ≠ 0 →
      (fun w ↦ exp (φ i w - φ j w)) =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)]
        fun w ↦ ‖w‖ ^ (-m - 2 * b)) : RayGauge γ R J ρ m R R where
  right_diff := hd
  left_diff := hd
  right_eq := .of_forall fun _ _ ↦ rfl
  left_eq := .of_forall fun _ _ ↦ rfl
  right_jump := by
    simp only [hR]
    exact (isBigO_conj_of_isBigO inf_le_left hP hP' hPd fun i j hij ↦ h i j (Or.inr hij)).mono
      (inf_le_inf_left _ (principal_mono.2 inter_subset_left))
  left_jump := by
    simp only [hR]
    exact (isBigO_conj_of_isBigO inf_le_left hP hP' hPd fun i j hij ↦ h i j (Or.inl hij)).mono
      (inf_le_inf_left _ (principal_mono.2 inter_subset_left))

/-- The same, if the entries decay like `exp (-‖w‖)`. -/
theorem RayGauge.of_exp {γ : Ray} {P R : ℂ → Matrix n n ℂ} {φ : n → ℂ → ℂ} {J : Matrix n n ℂ}
    {ρ b : ℝ} (m : ℝ) (hR : ∀ w, R w = P w * Matrix.diagonal fun i ↦ exp (φ i w))
    (hd : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier),
      DifferentiableAt ℂ R w ∧ (R w).det = 1)
    (hP : P =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)] fun w ↦ ‖w‖ ^ b)
    (hP' : (fun w ↦ (P w)⁻¹) =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)]
      fun w ↦ ‖w‖ ^ b)
    (hPd : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier), (P w).det = 1)
    (h : ∀ i j, (J - 1) i j ≠ 0 → ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier),
      (φ i w - φ j w).re ≤ -‖w‖)
    (h' : ∀ i j, (J⁻¹ - 1) i j ≠ 0 → ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier),
      (φ i w - φ j w).re ≤ -‖w‖) : RayGauge γ R J ρ m R R :=
  .of_isBigO m hR hd hP hP' hPd fun i j hij ↦
    isBigO_exp_of_re_le inf_le_left (hij.elim (h i j) (h' i j)) _

/-- The gauge condition on a ray where `R` satisfies the jump relation exactly. -/
theorem RayGauge.of_exact {γ : Ray} {R Rr Rl : ℂ → Matrix n n ℂ} {J : Matrix n n ℂ} {ρ : ℝ} (m : ℝ)
    (hJ : J.det = 1)
    (hr : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier),
      DifferentiableAt ℂ Rr w ∧ (Rr w).det = 1 ∧ (w ∈ γ.right → Rr w = R w))
    (hl : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier),
      DifferentiableAt ℂ Rl w ∧ (Rl w).det = 1 ∧ (w ∈ γ.left → Rl w = R w))
    (h : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier), Rl w = Rr w * J) :
    RayGauge γ R J ρ m Rr Rl := by
  have hu : IsUnit J.det := by rw [hJ]; exact isUnit_one
  refine ⟨hr.mono fun w h ↦ ⟨h.1, h.2.1⟩, hl.mono fun w h ↦ ⟨h.1, h.2.1⟩, hr.mono fun w h ↦ h.2.2,
    hl.mono fun w h ↦ h.2.2, ?_, ?_⟩
  · refine (isBigO_zero _ _).congr' ?_ .rfl
    have hle := inf_le_inf_left (cobounded ℂ)
      (principal_mono.2 (inter_subset_left (s := thickening (2 * ρ) γ.carrier) (t := γ.left)))
    filter_upwards [hr.filter_mono hle, hl.filter_mono hle, h.filter_mono hle,
      mem_inf_of_right (mem_principal_self _)] with w h1 h2 h3 h4
    have hur : IsUnit (Rr w).det := by rw [h1.2.1]; exact isUnit_one
    rw [← h2.2.2 h4.2, h3, Matrix.mul_assoc (Rr w), Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hur, sub_self]
  · refine (isBigO_zero _ _).congr' ?_ .rfl
    have hle := inf_le_inf_left (cobounded ℂ)
      (principal_mono.2 (inter_subset_left (s := thickening (2 * ρ) γ.carrier) (t := γ.right)))
    filter_upwards [hr.filter_mono hle, hl.filter_mono hle, h.filter_mono hle,
      mem_inf_of_right (mem_principal_self _)] with w h1 h2 h3 h4
    have hul : IsUnit (Rl w).det := by rw [h2.2.1]; exact isUnit_one
    rw [← h1.2.2 h4.2, ← h3, Matrix.mul_nonsing_inv _ hul, sub_self]

end RiemannHilbert
