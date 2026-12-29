module

public import LocalParametrices.Model.ParabolicCylinder
public import LocalParametrices.RiemannHilbert.Gauge

/-!
# Extensions for Chapter 18: Parabolic Cylinder Parametrix

* `pcDefocusingPsi`, `pcDefocusingPsi_conj`: defocusing Schwarz symmetry
  `Ψ^d(ζ; r₀) = σ₁ conj(Ψ^d(conj ζ; r₀)) σ₁` (and `millerP_defocusing_conj`,
  `millerP_focusing_conj` for Remark 18.8(iii)).
* `pcZ`, `pcFourRayJumpData`, `pcZ_noJump_sigma3`, `pcZ_hasJump_fourRay`,
  `pcZ_tendsto_one`, `pcZ_differentiableOn_fourRay`: the 4-ray collapsed Deift–Zhou form
  `Z(ζ) = Ψ(ζ) ζ^(-iν σ₃) exp(-i ζ² σ₃ / 4)` (Remark 18.5).
* `millerZ`, `millerFourRayJumpData`, `millerZ_noJump_sigma3`, `millerZ_hasJump_fourRay`,
  `millerZ_tendsto_one`, `millerZ_differentiableOn_fourRay`: the 4-ray collapsed Miller form
  `Z^{PC}(ξ) = P^{PC}(ξ) ξ^(i p σ₃)` (Remark 18.8(v)).
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

/-! ### Defocusing Schwarz symmetry -/

/-- The explicit solution of the defocusing parabolic cylinder problem. -/
noncomputable def pcDefocusingPsi (r₀ : ℂ) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  pcPsi (pcNuDefocusing r₀) (pcBetaOneTwo (pcNuDefocusing r₀) r₀)
    (pcBetaTwoOne (pcNuDefocusing r₀) (-conj r₀))

/-- In the defocusing case, `β₁₂ = conj β₂₁`. -/
theorem pcDefocusing_beta (r₀ : ℂ) :
    pcBetaOneTwo (pcNuDefocusing r₀) r₀ =
      conj (pcBetaTwoOne (pcNuDefocusing r₀) (-conj r₀)) := by
  rw [conj_pcBetaTwoOne, map_neg, conj_conj]
  simp [pcBetaOneTwo, neg_mul, div_neg]

/-- In the defocusing case (`|r₀| < 1`), `β₁₂ β₂₁ = -ν`. -/
theorem pcDefocusing_beta_mul {r₀ : ℂ} (h : ‖r₀‖ < 1) :
    pcBetaOneTwo (pcNuDefocusing r₀) r₀ *
      pcBetaTwoOne (pcNuDefocusing r₀) (-conj r₀) = -pcNuDefocusing r₀ := by
  have hab : -conj r₀ * r₀ = exp (2 * π * pcNuDefocusing r₀) - 1 := by
    rw [exp_pcNuDefocusing h, neg_mul, conj_mul']; ring
  obtain ⟨r, s, hm⟩ := exists_millerCoeff hab (not_millerExceptional _ _ _)
  exact pcBeta_mul hm (by simp)

/-- In the defocusing case (`|r₀| < 1`), `|β₂₁|² = -ν = ν_d`. -/
theorem pcDefocusing_normSq_beta {r₀ : ℂ} (h : ‖r₀‖ < 1) :
    ‖pcBetaTwoOne (pcNuDefocusing r₀) (-conj r₀)‖ ^ 2 = -pcNuDefocusing r₀ := by
  have hm := pcDefocusing_beta_mul h
  rw [pcDefocusing_beta, conj_mul'] at hm
  exact_mod_cast hm

/-- **Defocusing Schwarz symmetry**: `Ψ^d(ζ; r₀) = σ₁ conj(Ψ^d(conj ζ; r₀)) σ₁`. -/
theorem pcDefocusingPsi_conj (r₀ : ℂ) {ζ : ℂ}
    (hζ : ζ ∈ (pcDefocusingRHP r₀).contourᶜ) :
    pcDefocusingPsi r₀ ζ =
      !![0, 1; 1, 0] * (pcDefocusingPsi r₀ (conj ζ)).map (starRingEnd ℂ) * !![0, 1; 1, 0] := by
  have h1 := pcDefocusing_beta r₀
  have h2 : conj (pcBetaOneTwo (pcNuDefocusing r₀) r₀) =
      pcBetaTwoOne (pcNuDefocusing r₀) (-conj r₀) := by
    rw [h1, conj_conj]
  have hσ : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [pcDefocusingPsi, pcPsi_conj (a := -conj r₀) (b := r₀) _ _ _ hζ, ← h1, h2]
  simp only [Matrix.mul_assoc]
  rw [hσ, Matrix.mul_one, ← Matrix.mul_assoc, hσ, Matrix.one_mul]

/-- **Defocusing Schwarz symmetry** for the unique solution of `pcDefocusingRHP r₀`
(`|r₀| < 1`). -/
theorem pcDefocusing_schwarz {r₀ : ℂ} (h : ‖r₀‖ < 1)
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : (pcDefocusingRHP r₀).IsSolution Ψ)
    {ζ : ℂ} (hζ : ζ ∈ (pcDefocusingRHP r₀).contourᶜ) :
    Ψ ζ = !![0, 1; 1, 0] * (Ψ (conj ζ)).map (starRingEnd ℂ) * !![0, 1; 1, 0] := by
  obtain ⟨-, huniq⟩ := pcDefocusing_existsUnique h
  have hζc : conj ζ ∈ (pcDefocusingRHP r₀).contourᶜ := by
    rw [millerAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)] at hζ ⊢
    refine ⟨by simpa using hζ.1, fun k ↦ ?_⟩
    have h4 : ζ.arg ≠ π := hζ.2 4
    rw [arg_conj, ite_eq_right h4]
    match k with
    | 0 => exact fun e ↦ hζ.2 3 (neg_injective e)
    | 1 => exact fun e ↦ hζ.2 2 (neg_injective e)
    | 2 => exact fun e ↦ hζ.2 1 (neg_eq_iff_eq_neg.1 e)
    | 3 => exact fun e ↦ hζ.2 0 (neg_eq_iff_eq_neg.1 e)
    | 4 => intro e; linarith [neg_pi_lt_arg ζ, show -arg ζ = π from e]
  rw [huniq Ψ hΨ ζ hζ, huniq Ψ hΨ (conj ζ) hζc]
  exact pcDefocusingPsi_conj r₀ hζ

/-- **Miller defocusing Schwarz symmetry** (Remark 18.8(iii)): for `p ∈ ℝ` and
`τ₊ = -conj τ₋`, `P^{PC}(ξ) = σ₁ conj(P^{PC}(conj ξ)) σ₁`. -/
theorem millerP_defocusing_conj {p : ℝ} {τp τm r s ξ : ℂ} (h : MillerCoeff p τp τm r s)
    (hτ : τp = -conj τm) (hm : τm ≠ 0) (hc : ξ ∈ (millerJumpData p τp τm).contourᶜ) :
    millerP p r s ξ =
      !![0, 1; 1, 0] * (millerP p r s (conj ξ)).map (starRingEnd ℂ) * !![0, 1; 1, 0] := by
  have hs : s = conj r := miller_defocusing h hτ hm
  have hr : conj s = r := by rw [hs, conj_conj]
  have hσ : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [millerP_conj p r s hc, conj_ofReal, hr, ← hs]
  simp only [Matrix.mul_assoc]
  rw [hσ, Matrix.mul_one, ← Matrix.mul_assoc, hσ, Matrix.one_mul]

/-- **Miller focusing Schwarz symmetry** (Remark 18.8(iii)): for `p ∈ ℝ` and
`τ₊ = conj τ₋`, `P^{PC}(ξ) = σ₂ conj(P^{PC}(conj ξ)) σ₂`. -/
theorem millerP_focusing_conj {p : ℝ} {τp τm r s ξ : ℂ} (h : MillerCoeff p τp τm r s)
    (hτ : τp = conj τm) (hm : τm ≠ 0) (hc : ξ ∈ (millerJumpData p τp τm).contourᶜ) :
    millerP p r s ξ =
      !![0, -I; I, 0] * (millerP p r s (conj ξ)).map (starRingEnd ℂ) * !![0, -I; I, 0] := by
  have hs : s = -conj r := miller_focusing h hτ hm
  have hr : conj s = -r := by rw [hs, map_neg, conj_conj]
  have hs' : conj r = -s := by rw [hs, neg_neg]
  rw [millerP_conj p r s hc, conj_ofReal, hr, hs']
  have key : ∀ (γ₁ γ₂ : ℝ), millerMat p r s γ₁ γ₂ ξ =
      !![0, -I; I, 0] * (!![0, 1; 1, 0] * millerMat p (-r) (-s) γ₁ γ₂ ξ * !![0, 1; 1, 0]) *
        !![0, -I; I, 0] := fun γ₁ γ₂ ↦ by
    simp only [millerMat, millerU, millerV, Matrix.mul_fin_two]
    refine fin_two_congr ?_ ?_ ?_ ?_ <;> simp <;> ring_nf <;> simp <;> ring
  simp only [millerP, onSheets]
  split_ifs <;> exact key _ _

/-! ### Boundary values of principal powers on the negative real axis -/

private theorem hasBoundaryValue_log_pi_right {z : ℂ} (hz : z ∈ (Ray.ofAngle π).carrier) :
    HasBoundaryValue Complex.log (Ray.ofAngle π).right z (Complex.log z) := by
  obtain ⟨hre, him⟩ := Ray.re_neg_of_mem_pi hz
  have h0 : z ≠ 0 := by intro h; simp [h] at hre
  have harg : arg z = π := arg_eq_pi_iff.2 ⟨hre, him⟩
  have h1 : Tendsto (fun w : ℂ ↦ (Real.log ‖w‖ : ℂ)) (𝓝[(Ray.ofAngle π).right] z)
      (𝓝 (Real.log ‖z‖ : ℂ)) :=
    (continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (norm_ne_zero_iff.2 h0)).comp continuous_norm.continuousAt)).tendsto
      |>.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w : ℂ ↦ (arg w : ℂ) * I) (𝓝[(Ray.ofAngle π).right] z)
      (𝓝 ((arg z : ℂ) * I)) := by
    have ha : ContinuousWithinAt arg {w : ℂ | 0 < w.im} z :=
      (continuousWithinAt_arg_of_re_neg_of_im_zero hre him).mono fun _ (hw : 0 < _) ↦ le_of_lt hw
    have he : (Ray.ofAngle π).right = {w : ℂ | 0 < w.im} := by ext w; exact Ray.mem_right_pi
    rw [he]
    exact (continuous_ofReal.continuousAt.tendsto.comp ha.tendsto).mul_const I
  refine (h1.add h2).congr' (.of_forall fun w ↦ ?_)
  conv_rhs => rw [← re_add_im (Complex.log w), log_re, log_im]

private theorem hasBoundaryValue_log_pi_left {z : ℂ} (hz : z ∈ (Ray.ofAngle π).carrier) :
    HasBoundaryValue Complex.log (Ray.ofAngle π).left z (Complex.log z - 2 * π * I) := by
  obtain ⟨hre, him⟩ := Ray.re_neg_of_mem_pi hz
  have h0 : z ≠ 0 := by intro h; simp [h] at hre
  have harg : arg z = π := arg_eq_pi_iff.2 ⟨hre, him⟩
  have h1 : Tendsto (fun w : ℂ ↦ (Real.log ‖w‖ : ℂ)) (𝓝[(Ray.ofAngle π).left] z)
      (𝓝 (Real.log ‖z‖ : ℂ)) :=
    (continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (norm_ne_zero_iff.2 h0)).comp continuous_norm.continuousAt)).tendsto
      |>.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w : ℂ ↦ (arg w : ℂ) * I) (𝓝[(Ray.ofAngle π).left] z)
      (𝓝 (((-π : ℝ) : ℂ) * I)) := by
    have ha := tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him
    have he : (Ray.ofAngle π).left = {w : ℂ | w.im < 0} := by ext w; exact Ray.mem_left_pi
    rw [he]
    exact (continuous_ofReal.continuousAt.tendsto.comp ha).mul_const I
  have heq : (Real.log ‖z‖ : ℂ) + ((-π : ℝ) : ℂ) * I = Complex.log z - 2 * π * I := by
    conv_rhs => rw [← re_add_im (Complex.log z), log_re, log_im, harg]
    push_cast; ring
  rw [← heq]
  refine (h1.add h2).congr' (.of_forall fun w ↦ ?_)
  conv_rhs => rw [← re_add_im (Complex.log w), log_re, log_im]

private theorem hasBoundaryValue_cpow_pi_right {z : ℂ}
    (hz : z ∈ (Ray.ofAngle π).carrier) (c : ℂ) :
    HasBoundaryValue (fun w : ℂ ↦ w ^ c) (Ray.ofAngle π).right z (z ^ c) := by
  obtain ⟨hre, -⟩ := Ray.re_neg_of_mem_pi hz
  have h0 : z ≠ 0 := by intro h; simp [h] at hre
  have h := (continuous_exp.tendsto _).comp ((hasBoundaryValue_log_pi_right hz).mul_const c)
  rw [← cpow_def_of_ne_zero h0] at h
  refine h.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with w hw
  exact (cpow_def_of_ne_zero hw c).symm

private theorem hasBoundaryValue_cpow_pi_left {z : ℂ}
    (hz : z ∈ (Ray.ofAngle π).carrier) (c : ℂ) :
    HasBoundaryValue (fun w : ℂ ↦ w ^ c) (Ray.ofAngle π).left z
      (exp (-(2 * π * I * c)) * z ^ c) := by
  obtain ⟨hre, -⟩ := Ray.re_neg_of_mem_pi hz
  have h0 : z ≠ 0 := by intro h; simp [h] at hre
  have h := (continuous_exp.tendsto _).comp ((hasBoundaryValue_log_pi_left hz).mul_const c)
  have heq : exp ((Complex.log z - 2 * π * I) * c) = exp (-(2 * π * I * c)) * z ^ c := by
    rw [cpow_def_of_ne_zero h0, ← exp_add]; congr 1; ring
  rw [heq] at h
  refine h.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with w hw
  exact (cpow_def_of_ne_zero hw c).symm

private theorem mem_slitPlane_millerAngle (k : Fin 4) {z : ℂ}
    (hz : z ∈ (Ray.ofAngle (millerAngle k.castSucc)).carrier) : z ∈ slitPlane := by
  have hθ := millerAngle_isSectorAngles
  obtain ⟨h0, harg⟩ := (Ray.mem_carrier_ofAngle (hθ.mem k.castSucc)).1 hz
  exact mem_slitPlane_iff_arg.2 ⟨harg.symm ▸ (hθ.lt_pi k).ne, h0⟩

private theorem miller_mem_slitPlane {D : JumpData (Fin 2) (Fin 5)}
    (hD : ∀ k, D.ray k = Ray.ofAngle (millerAngle k)) {z : ℂ} (hz : z ∈ D.contourᶜ) :
    z ∈ slitPlane := by
  obtain ⟨h0, h1⟩ := (millerAngle_isSectorAngles.mem_contour_compl hD).1 hz
  exact mem_slitPlane_iff_arg.2 ⟨h1 4, h0⟩

private theorem differentiableAt_cpow_slitPlane {z : ℂ} (hz : z ∈ slitPlane) (c : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ ↦ w ^ c) z := by
  have h0 : z ≠ 0 := slitPlane_ne_zero hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ exp (Complex.log w * c)) z :=
    (((hasDerivAt_log hz).mul_const c).cexp).differentiableAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h0] with w hw
  exact cpow_def_of_ne_zero hw c

private theorem continuousAt_cpow_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) (c : ℂ) :
    ContinuousAt (fun w : ℂ ↦ w ^ c) z :=
  (differentiableAt_cpow_slitPlane hz c).continuousAt

private theorem continuousAt_matrix_fin_two {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (h : ∀ i j, ContinuousAt (fun w ↦ F w i j) z) : ContinuousAt F z :=
  continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ h i j

private theorem hasBoundaryValue_matrix_fin_two
    {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {S : Set ℂ}
    {z : ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ i j, HasBoundaryValue (fun w ↦ F w i j) S z (A i j)) :
    HasBoundaryValue F S z A :=
  tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ h i j

/-! ### 4-ray collapsed Deift–Zhou form (Remark 18.5) -/

/-- The 4-ray collapsed matrix `Z(ζ) := Ψ(ζ) ζ^(-iν σ₃) exp(-i ζ² σ₃ / 4)`. -/
noncomputable def pcZ (ν : ℂ) (Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Ψ ζ * (pcRight ν ζ)⁻¹

/-- The 4-ray Deift–Zhou jump data on `Σ₄, Σ₅, Σ₁, Σ₂` (no jump on `Σ₃`). -/
noncomputable def pcFourRayJumpData (ν a b : ℂ) : JumpData (Fin 2) (Fin 4) where
  ray k := Ray.ofAngle (millerAngle k.castSucc)
  jump k ζ := pcRight ν ζ * (pcJumpData ν a b).jump k.castSucc ζ * (pcRight ν ζ)⁻¹

/-- Explicit entries of the four Deift–Zhou jumps on `Σ₄, Σ₅, Σ₁, Σ₂`. -/
theorem pcFourRayJumpData_jump (ν a b : ℂ) {ζ : ℂ} (h0 : ζ ≠ 0) :
    (fun k ↦ (pcFourRayJumpData ν a b).jump k ζ) =
      ![!![1, -a * exp (-(2 * π * ν)) * ζ ^ (2 * (I * ν)) * exp (I * ζ ^ 2 / 2); 0, 1],
        !![1, 0; b * ζ ^ (-(2 * (I * ν))) * exp (-(I * ζ ^ 2 / 2)), 1],
        !![1, a * ζ ^ (2 * (I * ν)) * exp (I * ζ ^ 2 / 2); 0, 1],
        !![1, 0; -b * exp (-(2 * π * ν)) * ζ ^ (-(2 * (I * ν))) *
            exp (-(I * ζ ^ 2 / 2)), 1]] := by
  have hp1 : ζ ^ (I * ν) * ζ ^ (I * ν) = ζ ^ (2 * (I * ν)) := by
    rw [← cpow_add _ _ h0]; congr 1; ring
  have hp2 : ζ ^ (-(I * ν)) * ζ ^ (-(I * ν)) = ζ ^ (-(2 * (I * ν))) := by
    rw [← cpow_add _ _ h0]; congr 1; ring
  have hp0 : ζ ^ (I * ν) * ζ ^ (-(I * ν)) = 1 := by rw [← cpow_add _ _ h0]; simp
  have he1 : exp (I * ζ ^ 2 / 4) * exp (I * ζ ^ 2 / 4) = exp (I * ζ ^ 2 / 2) := by
    rw [← exp_add]; congr 1; ring
  have he2 : exp (-(I * ζ ^ 2 / 4)) * exp (-(I * ζ ^ 2 / 4)) = exp (-(I * ζ ^ 2 / 2)) := by
    rw [← exp_add]; congr 1; ring
  have he0 : exp (I * ζ ^ 2 / 4) * exp (-(I * ζ ^ 2 / 4)) = 1 := by rw [← exp_add]; simp
  funext k
  fin_cases k <;>
    (simp only [pcFourRayJumpData, pcRight_inv h0]
     ext i j
     fin_cases i <;> fin_cases j <;> simp [pcJumpData, pcRight])
  all_goals first
    | linear_combination exp (I * ζ ^ 2 / 4) * exp (-(I * ζ ^ 2 / 4)) * hp0 + he0
    | (rw [← hp1, ← he1]; ring)
    | (rw [← hp2, ← he2]; ring)

private theorem hasBoundaryValue_pcRight_inv_pi_right (ν : ℂ) {z : ℂ}
    (hz : z ∈ (Ray.ofAngle π).carrier) :
    HasBoundaryValue (fun ζ ↦ (pcRight ν ζ)⁻¹) (Ray.ofAngle π).right z
      (pcRight ν z)⁻¹ := by
  obtain ⟨hre, -⟩ := Ray.re_neg_of_mem_pi hz
  have h0 : z ≠ 0 := by intro h; simp [h] at hre
  have he1 : HasBoundaryValue (fun w : ℂ ↦ exp (-(I * w ^ 2 / 4))) (Ray.ofAngle π).right z
      (exp (-(I * z ^ 2 / 4))) :=
    (by fun_prop : Continuous fun w : ℂ ↦ exp (-(I * w ^ 2 / 4))).tendsto z
      |>.mono_left nhdsWithin_le_nhds
  have he2 : HasBoundaryValue (fun w : ℂ ↦ exp (I * w ^ 2 / 4)) (Ray.ofAngle π).right z
      (exp (I * z ^ 2 / 4)) :=
    (by fun_prop : Continuous fun w : ℂ ↦ exp (I * w ^ 2 / 4)).tendsto z
      |>.mono_left nhdsWithin_le_nhds
  have h1 : HasBoundaryValue
      (fun w : ℂ ↦ !![w ^ (-(I * ν)) * exp (-(I * w ^ 2 / 4)), 0;
        0, w ^ (I * ν) * exp (I * w ^ 2 / 4)])
      (Ray.ofAngle π).right z (pcRight ν z)⁻¹ := by
    rw [pcRight_inv h0]
    refine hasBoundaryValue_matrix_fin_two fun i j ↦ ?_
    match i, j with
    | 0, 0 => exact (hasBoundaryValue_cpow_pi_right hz _).mul he1
    | 0, 1 => exact tendsto_const_nhds
    | 1, 0 => exact tendsto_const_nhds
    | 1, 1 => exact (hasBoundaryValue_cpow_pi_right hz _).mul he2
  refine h1.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with w hw
  exact (pcRight_inv hw).symm

private theorem hasBoundaryValue_pcRight_inv_pi_left (ν : ℂ) {z : ℂ}
    (hz : z ∈ (Ray.ofAngle π).carrier) :
    HasBoundaryValue (fun ζ ↦ (pcRight ν ζ)⁻¹) (Ray.ofAngle π).left z
      ((pcRight ν z)⁻¹ * !![exp (-(2 * π * ν)), 0; 0, exp (2 * π * ν)]) := by
  obtain ⟨hre, -⟩ := Ray.re_neg_of_mem_pi hz
  have h0 : z ≠ 0 := by intro h; simp [h] at hre
  have he1 : HasBoundaryValue (fun w : ℂ ↦ exp (-(I * w ^ 2 / 4))) (Ray.ofAngle π).left z
      (exp (-(I * z ^ 2 / 4))) :=
    (by fun_prop : Continuous fun w : ℂ ↦ exp (-(I * w ^ 2 / 4))).tendsto z
      |>.mono_left nhdsWithin_le_nhds
  have he2 : HasBoundaryValue (fun w : ℂ ↦ exp (I * w ^ 2 / 4)) (Ray.ofAngle π).left z
      (exp (I * z ^ 2 / 4)) :=
    (by fun_prop : Continuous fun w : ℂ ↦ exp (I * w ^ 2 / 4)).tendsto z
      |>.mono_left nhdsWithin_le_nhds
  have e1 : -(2 * π * I * -(I * ν)) = -(2 * π * ν) := by linear_combination 2 * π * ν * I_sq
  have e2 : -(2 * π * I * (I * ν)) = 2 * π * ν := by linear_combination -(2 * π * ν) * I_sq
  have h1 : HasBoundaryValue
      (fun w : ℂ ↦ !![w ^ (-(I * ν)) * exp (-(I * w ^ 2 / 4)), 0;
        0, w ^ (I * ν) * exp (I * w ^ 2 / 4)])
      (Ray.ofAngle π).left z
      ((pcRight ν z)⁻¹ * !![exp (-(2 * π * ν)), 0; 0, exp (2 * π * ν)]) := by
    rw [pcRight_inv h0]
    refine hasBoundaryValue_matrix_fin_two fun i j ↦ ?_
    match i, j with
    | 0, 0 =>
      have := (hasBoundaryValue_cpow_pi_left hz (-(I * ν))).mul he1
      rw [e1] at this
      simpa [HasBoundaryValue, Matrix.mul_apply, mul_comm, mul_left_comm, mul_assoc] using this
    | 0, 1 => simpa [HasBoundaryValue, Matrix.mul_apply] using (tendsto_const_nhds (x := (0 : ℂ)))
    | 1, 0 => simpa [HasBoundaryValue, Matrix.mul_apply] using (tendsto_const_nhds (x := (0 : ℂ)))
    | 1, 1 =>
      have := (hasBoundaryValue_cpow_pi_left hz (I * ν)).mul he2
      rw [e2] at this
      simpa [HasBoundaryValue, Matrix.mul_apply, mul_comm, mul_left_comm, mul_assoc] using this
  refine h1.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with w hw
  exact (pcRight_inv hw).symm

private theorem continuousAt_pcRight_inv (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt (fun ζ ↦ (pcRight ν ζ)⁻¹) z := by
  have h0 : z ≠ 0 := slitPlane_ne_zero hz
  have h1 : ContinuousAt (fun w : ℂ ↦ !![w ^ (-(I * ν)) * exp (-(I * w ^ 2 / 4)), 0;
      0, w ^ (I * ν) * exp (I * w ^ 2 / 4)]) z := by
    refine continuousAt_matrix_fin_two fun i j ↦ ?_
    match i, j with
    | 0, 0 => exact (continuousAt_cpow_of_mem_slitPlane hz _).mul (by fun_prop)
    | 0, 1 => exact continuousAt_const
    | 1, 0 => exact continuousAt_const
    | 1, 1 => exact (continuousAt_cpow_of_mem_slitPlane hz _).mul (by fun_prop)
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds h0] with w hw
  exact (pcRight_inv hw).symm

/-- **No jump across `Σ₃ = (-∞, 0)`** for the 4-ray collapsed form
`Z(ζ) = Ψ(ζ) (pcRight ν ζ)⁻¹` of any solution `Ψ` of `pcRHP` (Remark 18.5). -/
theorem pcZ_noJump_sigma3 {ν a b : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hJ : (pcJumpData ν a b).HasJump Ψ) {z : ℂ} (hz : z ∈ (Ray.ofAngle π).carrier) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      HasBoundaryValue (pcZ ν Ψ) (Ray.ofAngle π).right z A ∧
      HasBoundaryValue (pcZ ν Ψ) (Ray.ofAngle π).left z A := by
  have hz' : z ∈ ((pcJumpData ν a b).ray 4).carrier := hz
  have hzb : z ∉ (pcJumpData ν a b).basePoints :=
    (pcJumpData ν a b).notMem_basePoints (fun _ ↦ rfl) hz'
  obtain ⟨A, hR, hL⟩ := hJ 4 z hz' hzb
  have h0 : z ≠ 0 := by obtain ⟨hre, -⟩ := Ray.re_neg_of_mem_pi hz; intro h; simp [h] at hre
  refine ⟨A * (pcRight ν z)⁻¹, hR.mul (hasBoundaryValue_pcRight_inv_pi_right ν hz), ?_⟩
  have hprod : (pcJumpData ν a b).jump 4 z *
      ((pcRight ν z)⁻¹ * !![exp (-(2 * π * ν)), 0; 0, exp (2 * π * ν)]) =
        (pcRight ν z)⁻¹ := by
    rw [pcRight_inv h0]
    change !![exp (2 * π * ν), 0; 0, exp (-(2 * π * ν))] *
      (!![z ^ (-(I * ν)) * exp (-(I * z ^ 2 / 4)), 0; 0, z ^ (I * ν) * exp (I * z ^ 2 / 4)] *
        !![exp (-(2 * π * ν)), 0; 0, exp (2 * π * ν)]) = _
    have e1 : exp (2 * π * ν) * exp (-(2 * π * ν)) = 1 := by rw [← exp_add]; simp
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · linear_combination (z ^ (-(I * ν)) * exp (-(I * z ^ 2 / 4))) * e1
    · linear_combination (z ^ (I * ν) * exp (I * z ^ 2 / 4)) * e1
  have hL' := hL.mul (hasBoundaryValue_pcRight_inv_pi_left ν hz)
  rwa [Matrix.mul_assoc, hprod] at hL'

/-- **4-ray Deift–Zhou jumps on `Σ₄, Σ₅, Σ₁, Σ₂`** for
`Z(ζ) = Ψ(ζ) (pcRight ν ζ)⁻¹` (Remark 18.5). -/
theorem pcZ_hasJump_fourRay {ν a b : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hJ : (pcJumpData ν a b).HasJump Ψ) :
    (pcFourRayJumpData ν a b).HasJump (pcZ ν Ψ) := by
  intro k z hz _
  have hslit : z ∈ slitPlane := mem_slitPlane_millerAngle k hz
  have h0 : z ≠ 0 := slitPlane_ne_zero hslit
  have hz' : z ∈ ((pcJumpData ν a b).ray k.castSucc).carrier := hz
  have hzb : z ∉ (pcJumpData ν a b).basePoints :=
    (pcJumpData ν a b).notMem_basePoints (fun _ ↦ rfl) hz'
  obtain ⟨A, hR, hL⟩ := hJ k.castSucc z hz' hzb
  have hH := continuousAt_pcRight_inv ν hslit
  have hinv : (pcRight ν z)⁻¹ * pcRight ν z = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [det_pcRight h0]; exact isUnit_one)
  refine ⟨A * (pcRight ν z)⁻¹, hR.mul (hH.tendsto.mono_left nhdsWithin_le_nhds), ?_⟩
  have heq : A * (pcRight ν z)⁻¹ * (pcFourRayJumpData ν a b).jump k z =
      A * (pcJumpData ν a b).jump k.castSucc z * (pcRight ν z)⁻¹ := by
    simp only [pcFourRayJumpData, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pcRight ν z)⁻¹ (pcRight ν z), hinv, Matrix.one_mul]
  rw [heq]
  exact hL.mul (hH.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Asymptotic normalization `Z(ζ) → I` as `ζ → ∞`** for any solution of `pcRHP`
(Remark 18.5). -/
theorem pcZ_tendsto_one {ν a b β₁₂ β₂₁ : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (pcRHP ν a b β₁₂ β₂₁).IsSolution Ψ) :
    Tendsto (pcZ ν Ψ) (pcRHP ν a b β₁₂ β₂₁).atInfinity (𝓝 1) := by
  have hl : (pcRHP ν a b β₁₂ β₂₁).atInfinity ≤ cobounded ℂ := inf_le_left
  have h1 : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (-2 : ℝ))
      (pcRHP ν a b β₁₂ β₂₁).atInfinity (𝓝 0) :=
    ((tendsto_rpow_neg_atTop two_pos).comp tendsto_norm_cobounded_atTop).mono_left hl
  have h2 : Tendsto (fun z ↦ pcZ ν Ψ z - (1 + z⁻¹ • pcPsiOne β₁₂ β₂₁))
      (pcRHP ν a b β₁₂ β₂₁).atInfinity (𝓝 0) := by
    refine (hΨ.isBigO.trans_tendsto h1).congr' (.of_forall fun z ↦ ?_)
    simp [pcRHP, pcZ]
  have h3 : Tendsto (fun z : ℂ ↦ 1 + z⁻¹ • pcPsiOne β₁₂ β₂₁)
      (pcRHP ν a b β₁₂ β₂₁).atInfinity (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℂ))).add
      ((tendsto_inv₀_cobounded.mono_left hl).smul_const (pcPsiOne β₁₂ β₂₁))
    simpa using this
  simpa using h2.add h3

/-- For the explicit solution `pcPsi`, the 4-ray collapsed matrix `Z` is analytic across `Σ₃`
(holomorphic on the complement of the 4 rays `Σ₁, Σ₂, Σ₄, Σ₅` and `0`). -/
theorem pcZ_differentiableOn_fourRay {ν a b r s : ℂ} (h : MillerCoeff ν a b r s) :
    DifferentiableOn ℂ
      (pcZ ν (pcPsi ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2)))
      (pcFourRayJumpData ν a b).contourᶜ := by
  set Ψ := pcPsi ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2)
  set Z := pcZ ν Ψ
  set U := (pcFourRayJumpData ν a b).contourᶜ
  have hdisj : Pairwise fun j k : Fin 4 ↦
      Disjoint ((pcFourRayJumpData ν a b).ray j).carrier
        ((pcFourRayJumpData ν a b).ray k).carrier :=
    fun j k hjk ↦ millerAngle_isSectorAngles.disjoint (Fin.castSucc_injective 4 |>.ne hjk)
  have hUopen : IsOpen U :=
    ((pcFourRayJumpData ν a b).isPiecewiseLinear hdisj).isClosed.isOpen_compl
  have hΨsol := pcPsi_isSolution h
  have hRdiff : DifferentiableOn ℂ (fun ζ ↦ (pcRight ν ζ)⁻¹) slitPlane := by
    intro z hz
    have h0 : z ≠ 0 := slitPlane_ne_zero hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ !![w ^ (-(I * ν)) * exp (-(I * w ^ 2 / 4)), 0;
        0, w ^ (I * ν) * exp (I * w ^ 2 / 4)]) z := by
      rw [← differentiableWithinAt_univ]
      refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
        DifferentiableAt.differentiableWithinAt ?_
      match i, j with
      | 0, 0 => exact (differentiableAt_cpow_slitPlane hz _).mul (by fun_prop)
      | 0, 1 => exact differentiableAt_const _
      | 1, 0 => exact differentiableAt_const _
      | 1, 1 => exact (differentiableAt_cpow_slitPlane hz _).mul (by fun_prop)
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds h0] with w hw using pcRight_inv hw
  have hU5 : ∀ z ∈ U, z.im ≠ 0 → z ∈ (pcJumpData ν a b).contourᶜ := by
    intro z hz him hc
    obtain ⟨k, hk⟩ := mem_iUnion.1 hc
    fin_cases k
    · exact hz (mem_iUnion.2 ⟨0, hk⟩)
    · exact hz (mem_iUnion.2 ⟨1, hk⟩)
    · exact hz (mem_iUnion.2 ⟨2, hk⟩)
    · exact hz (mem_iUnion.2 ⟨3, hk⟩)
    · change z ∈ (Ray.ofAngle π).closedCarrier at hk
      rw [Ray.closedCarrier_eq, mem_insert_iff] at hk
      rcases hk with rfl | hk
      · simp at him
      · exact him (Ray.re_neg_of_mem_pi hk).2
  have hdiff_off : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ Z z := by
    intro z hz him
    have hz5 := hU5 z hz him
    have hΓ5o : IsOpen (pcJumpData ν a b).contourᶜ :=
      ((pcJumpData ν a b).isPiecewiseLinear
        millerAngle_isSectorAngles.disjoint).isClosed.isOpen_compl
    have hslit : z ∈ slitPlane := miller_mem_slitPlane (fun _ ↦ rfl) hz5
    exact (hΨsol.differentiableOn.differentiableAt (hΓ5o.mem_nhds hz5)).mul
      (hRdiff.differentiableAt (isOpen_slitPlane.mem_nhds hslit))
  refine differentiableOn_of_continuousOn_of_im_ne (c := 0) hUopen ?_ hdiff_off
  intro z hz
  by_cases him : z.im = 0
  · have h0 : z ≠ 0 :=
      fun e ↦ hz (mem_iUnion.2 ⟨0, by rw [e, Ray.closedCarrier_eq]; left; rfl⟩)
    rcases lt_or_gt_of_ne (show z.re ≠ 0 from fun hr ↦ h0 (Complex.ext hr him)) with hre | hre
    · -- `z ∈ Σ₃ = (-∞, 0)`: `Z` equals its `-` (UHP) limit, which equals its `+` limit
      have hzpi : z ∈ (Ray.ofAngle π).carrier :=
        (Ray.mem_carrier_ofAngle ⟨by linarith [Real.pi_pos], le_rfl⟩).2
          ⟨h0, arg_eq_pi_iff.2 ⟨hre, him⟩⟩
      have harg : arg z = π := arg_eq_pi_iff.2 ⟨hre, him⟩
      have hπ := Real.pi_pos
      have hΨz : Ψ z = pcMat ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2)
          (-(3 * π / 4)) (-(5 * π / 4)) z := by
        simp only [Ψ, pcPsi, onSheets, harg]
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_right (by linarith), ite_eq_right (by linarith)]
      have hR_mat : HasBoundaryValue Ψ (Ray.ofAngle π).right z (Ψ z) := by
        have hd : ContinuousAt (pcMat ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2)
            (-(3 * π / 4)) (-(5 * π / 4))) z :=
          (hasDerivAt_pcMat (millerSheet_sq 4).1 (millerSheet_sq 4).2 h.mul_eq z).continuousAt
        rw [hΨz]
        refine (hd.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ray.eventually_right_pi (ε := π / 4) (by positivity) hzpi] with w hw
        have hw1 : 3 * π / 4 < arg w := by linarith [hw.2.1]
        simp only [Ψ, pcPsi, onSheets]
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_right (by linarith), ite_eq_right (by linarith)]
      obtain ⟨A, hZR, hZL⟩ := pcZ_noJump_sigma3 hΨsol.hasJump hzpi
      have hZR' : HasBoundaryValue Z (Ray.ofAngle π).right z (Z z) :=
        hR_mat.mul (hasBoundaryValue_pcRight_inv_pi_right ν hzpi)
      have hne : (𝓝[(Ray.ofAngle π).right] z).NeBot := by
        rw [show (Ray.ofAngle π).right = {w : ℂ | 0 < w.im} by ext w; exact Ray.mem_right_pi]
        refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_seq_limit.2 ?_)
        refine ⟨fun n : ℕ ↦ z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I, fun n ↦ ?_, ?_⟩
        · change 0 < (z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I).im
          rw [add_im, him, zero_add, mul_I_im, ofReal_re]
          exact inv_pos.2 (Nat.cast_add_one_pos n)
        have hinv : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I)
            atTop (𝓝 0) := by
          simpa [one_div] using (continuous_ofReal.tendsto 0 |>.comp
            tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
        simpa using tendsto_const_nhds.add hinv
      have hAZ : A = Z z := tendsto_nhds_unique hZR hZR'
      rw [hAZ] at hZL
      have h5 : Tendsto Z (𝓝[(pcJumpData ν a b).contourᶜ] z) (𝓝 (Z z)) :=
        (pcJumpData ν a b).tendsto_of_left_right (k := 4) hzpi hZR' hZL
      -- Extend across `Σ₃` itself using continuity of `Z` on `Σ₃`
      have hline : Tendsto Z (𝓝[(Ray.ofAngle π).carrier] z) (𝓝 (Z z)) := by
        have hmat : ContinuousAt (pcMat ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2)
            (-(3 * π / 4)) (-(5 * π / 4))) z :=
          (hasDerivAt_pcMat (millerSheet_sq 4).1 (millerSheet_sq 4).2 h.mul_eq z).continuousAt
        have hlog_pi : Tendsto Complex.log
            (𝓝[(Ray.ofAngle π).carrier] z) (𝓝 (Complex.log z)) := by
          have hl1 : Tendsto (fun w : ℂ ↦ (Real.log ‖w‖ : ℂ))
              (𝓝[(Ray.ofAngle π).carrier] z)
              (𝓝 (Real.log ‖z‖ : ℂ)) :=
            (continuous_ofReal.continuousAt.comp
              ((Real.continuousAt_log (norm_ne_zero_iff.2 h0)).comp
                continuous_norm.continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
          have hl2 : Tendsto (fun w : ℂ ↦ (arg w : ℂ) * I) (𝓝[(Ray.ofAngle π).carrier] z)
              (𝓝 ((arg z : ℂ) * I)) := by
            rw [harg]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with w hw
            rw [arg_eq_pi_iff.2 (Ray.re_neg_of_mem_pi hw)]
          refine (hl1.add hl2).congr' (.of_forall fun w ↦ ?_)
          conv_rhs => rw [← re_add_im (Complex.log w), log_re, log_im]
        have hcpow : ∀ c : ℂ, Tendsto (fun w : ℂ ↦ w ^ c) (𝓝[(Ray.ofAngle π).carrier] z)
            (𝓝 (z ^ c)) := fun c ↦ by
          have hc := (continuous_exp.tendsto _).comp (hlog_pi.mul_const c)
          rw [← cpow_def_of_ne_zero h0] at hc
          refine hc.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with w hw
          exact (cpow_def_of_ne_zero hw c).symm
        have hR_line : Tendsto (fun w ↦ (pcRight ν w)⁻¹) (𝓝[(Ray.ofAngle π).carrier] z)
            (𝓝 (pcRight ν z)⁻¹) := by
          have h1 : Tendsto (fun w : ℂ ↦ !![w ^ (-(I * ν)) * exp (-(I * w ^ 2 / 4)), 0;
              0, w ^ (I * ν) * exp (I * w ^ 2 / 4)]) (𝓝[(Ray.ofAngle π).carrier] z)
              (𝓝 (pcRight ν z)⁻¹) := by
            rw [pcRight_inv h0]
            refine hasBoundaryValue_matrix_fin_two fun i j ↦ ?_
            match i, j with
            | 0, 0 =>
              exact (hcpow _).mul ((by fun_prop : Continuous fun w : ℂ ↦ exp (-(I * w ^ 2 / 4)))
                |>.tendsto z |>.mono_left nhdsWithin_le_nhds)
            | 0, 1 => exact tendsto_const_nhds
            | 1, 0 => exact tendsto_const_nhds
            | 1, 1 =>
              exact (hcpow _).mul ((by fun_prop : Continuous fun w : ℂ ↦ exp (I * w ^ 2 / 4))
                |>.tendsto z |>.mono_left nhdsWithin_le_nhds)
          refine h1.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with w hw
          exact (pcRight_inv hw).symm
        have hΨ_line : Tendsto Ψ (𝓝[(Ray.ofAngle π).carrier] z) (𝓝 (Ψ z)) := by
          rw [hΨz]
          refine (hmat.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with w hw
          have hwa : arg w = π := arg_eq_pi_iff.2 (Ray.re_neg_of_mem_pi hw)
          simp only [Ψ, pcPsi, onSheets, hwa]
          rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
            ite_eq_right (by linarith), ite_eq_right (by linarith)]
        exact hΨ_line.mul hR_line
      have hcov :
          𝓝[U] z ≤ 𝓝[(pcJumpData ν a b).contourᶜ ∪ (Ray.ofAngle π).carrier] z := by
        refine nhdsWithin_le_iff.2 ?_
        have hev := (pcJumpData ν a b).eventually_mem_carrier millerAngle_isSectorAngles.disjoint
          (k := 4) hzpi ((pcJumpData ν a b).notMem_basePoints (k := 4) (fun _ ↦ rfl) hzpi)
        filter_upwards [nhdsWithin_le_nhds hev] with w hw
        by_cases hc : w ∈ (pcJumpData ν a b).contour
        · exact Or.inr (hw hc)
        · exact Or.inl hc
      have htot : Tendsto Z (𝓝[(pcJumpData ν a b).contourᶜ ∪ (Ray.ofAngle π).carrier] z)
          (𝓝 (Z z)) := by
        rw [nhdsWithin_union]
        exact h5.sup hline
      exact htot.mono_left hcov
    · -- `z ∈ (0, ∞)` is already in `(pcJumpData ν a b).contourᶜ`
      have hz5 : z ∈ (pcJumpData ν a b).contourᶜ := by
        rw [millerAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)]
        refine ⟨h0, fun k ↦ ?_⟩
        rw [arg_eq_zero_iff.2 ⟨hre.le, him⟩]
        fin_cases k <;> simp [millerAngle] <;> linarith [Real.pi_pos]
      have hΓ5o : IsOpen (pcJumpData ν a b).contourᶜ :=
        ((pcJumpData ν a b).isPiecewiseLinear
          millerAngle_isSectorAngles.disjoint).isClosed.isOpen_compl
      have hslit : z ∈ slitPlane := miller_mem_slitPlane (fun _ ↦ rfl) hz5
      exact ((hΨsol.differentiableOn.differentiableAt (hΓ5o.mem_nhds hz5)).mul
        (hRdiff.differentiableAt (isOpen_slitPlane.mem_nhds hslit))).continuousAt.continuousWithinAt
  · exact (hdiff_off z hz him).continuousAt.continuousWithinAt

/-! ### 4-ray collapsed Miller form (Remark 18.8(v)) -/

/-- The 4-ray collapsed Miller matrix `Z^{PC}(ξ) := P^{PC}(ξ) ξ^(i p σ₃)`. -/
noncomputable def millerZ (p : ℂ) (P : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ξ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  P ξ * (millerRight p ξ)⁻¹

/-- The 4-ray collapsed Miller jump data on `Σ₄, Σ₅, Σ₁, Σ₂` (no jump on `Σ₃`). -/
noncomputable def millerFourRayJumpData (p τp τm : ℂ) : JumpData (Fin 2) (Fin 4) where
  ray k := Ray.ofAngle (millerAngle k.castSucc)
  jump k ξ :=
    millerRight p ξ * (millerJumpData p τp τm).jump k.castSucc ξ * (millerRight p ξ)⁻¹

/-- Explicit entries of the four collapsed Miller jumps `ξ^(-ip σ₃) J_k^M ξ^(ip σ₃)`. -/
theorem millerFourRayJumpData_jump (p τp τm : ℂ) {ξ : ℂ} (h0 : ξ ≠ 0) :
    (fun k ↦ (millerFourRayJumpData p τp τm).jump k ξ) =
      ![!![1, 0; -τp * exp (-(2 * π * p)) * ξ ^ (2 * (I * p)) * exp (I * ξ ^ 2), 1],
        !![1, τm * ξ ^ (-(2 * (I * p))) * exp (-(I * ξ ^ 2)); 0, 1],
        !![1, 0; τp * ξ ^ (2 * (I * p)) * exp (I * ξ ^ 2), 1],
        !![1, -τm * exp (-(2 * π * p)) * ξ ^ (-(2 * (I * p))) * exp (-(I * ξ ^ 2)); 0, 1]] := by
  have hp1 : ξ ^ (I * p) * ξ ^ (I * p) = ξ ^ (2 * (I * p)) := by
    rw [← cpow_add _ _ h0]; congr 1; ring
  have hp2 : ξ ^ (-(I * p)) * ξ ^ (-(I * p)) = ξ ^ (-(2 * (I * p))) := by
    rw [← cpow_add _ _ h0]; congr 1; ring
  have hp0 : ξ ^ (-(I * p)) * ξ ^ (I * p) = 1 := by rw [← cpow_add _ _ h0]; simp
  funext k
  fin_cases k <;>
    (simp only [millerFourRayJumpData, millerRight_inv h0]
     ext i j
     fin_cases i <;> fin_cases j <;> simp [millerJumpData, millerRight])
  all_goals first
    | exact hp0
    | (rw [mul_comm]; exact hp0)
    | (rw [← hp1]; ring)
    | (rw [← hp2]; ring)

private theorem hasBoundaryValue_millerRight_inv_pi_right (p : ℂ) {z : ℂ}
    (hz : z ∈ (Ray.ofAngle π).carrier) :
    HasBoundaryValue (fun ξ ↦ (millerRight p ξ)⁻¹) (Ray.ofAngle π).right z
      (millerRight p z)⁻¹ := by
  obtain ⟨hre, -⟩ := Ray.re_neg_of_mem_pi hz
  have h0 : z ≠ 0 := by intro h; simp [h] at hre
  have h1 : HasBoundaryValue (fun w : ℂ ↦ !![w ^ (I * p), 0; 0, w ^ (-(I * p))])
      (Ray.ofAngle π).right z (millerRight p z)⁻¹ := by
    rw [millerRight_inv h0]
    refine hasBoundaryValue_matrix_fin_two fun i j ↦ ?_
    match i, j with
    | 0, 0 => exact hasBoundaryValue_cpow_pi_right hz _
    | 0, 1 => exact tendsto_const_nhds
    | 1, 0 => exact tendsto_const_nhds
    | 1, 1 => exact hasBoundaryValue_cpow_pi_right hz _
  refine h1.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with w hw
  exact (millerRight_inv hw).symm

private theorem hasBoundaryValue_millerRight_inv_pi_left (p : ℂ) {z : ℂ}
    (hz : z ∈ (Ray.ofAngle π).carrier) :
    HasBoundaryValue (fun ξ ↦ (millerRight p ξ)⁻¹) (Ray.ofAngle π).left z
      ((millerRight p z)⁻¹ * !![exp (2 * π * p), 0; 0, exp (-(2 * π * p))]) := by
  obtain ⟨hre, -⟩ := Ray.re_neg_of_mem_pi hz
  have h0 : z ≠ 0 := by intro h; simp [h] at hre
  have e1 : -(2 * π * I * (I * p)) = 2 * π * p := by linear_combination -(2 * π * p) * I_sq
  have e2 : -(2 * π * I * -(I * p)) = -(2 * π * p) := by linear_combination 2 * π * p * I_sq
  have h1 : HasBoundaryValue (fun w : ℂ ↦ !![w ^ (I * p), 0; 0, w ^ (-(I * p))])
      (Ray.ofAngle π).left z
      ((millerRight p z)⁻¹ * !![exp (2 * π * p), 0; 0, exp (-(2 * π * p))]) := by
    rw [millerRight_inv h0]
    refine hasBoundaryValue_matrix_fin_two fun i j ↦ ?_
    match i, j with
    | 0, 0 =>
      have := hasBoundaryValue_cpow_pi_left hz (I * p)
      rw [e1] at this
      simpa [HasBoundaryValue, Matrix.mul_apply, mul_comm] using this
    | 0, 1 => simpa [HasBoundaryValue, Matrix.mul_apply] using (tendsto_const_nhds (x := (0 : ℂ)))
    | 1, 0 => simpa [HasBoundaryValue, Matrix.mul_apply] using (tendsto_const_nhds (x := (0 : ℂ)))
    | 1, 1 =>
      have := hasBoundaryValue_cpow_pi_left hz (-(I * p))
      rw [e2] at this
      simpa [HasBoundaryValue, Matrix.mul_apply, mul_comm] using this
  refine h1.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with w hw
  exact (millerRight_inv hw).symm

private theorem continuousAt_millerRight_inv (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt (fun ξ ↦ (millerRight p ξ)⁻¹) z := by
  have h0 : z ≠ 0 := slitPlane_ne_zero hz
  have h1 : ContinuousAt (fun w : ℂ ↦ !![w ^ (I * p), 0; 0, w ^ (-(I * p))]) z := by
    refine continuousAt_matrix_fin_two fun i j ↦ ?_
    match i, j with
    | 0, 0 => exact continuousAt_cpow_of_mem_slitPlane hz _
    | 0, 1 => exact continuousAt_const
    | 1, 0 => exact continuousAt_const
    | 1, 1 => exact continuousAt_cpow_of_mem_slitPlane hz _
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds h0] with w hw
  exact (millerRight_inv hw).symm

/-- **No jump across `Σ₃ = (-∞, 0)`** for the 4-ray collapsed Miller form
`Z^{PC}(ξ) = P^{PC}(ξ) ξ^(i p σ₃)` (Remark 18.8(v)). -/
theorem millerZ_noJump_sigma3 {p τp τm : ℂ} {P : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hJ : (millerJumpData p τp τm).HasJump P) {z : ℂ} (hz : z ∈ (Ray.ofAngle π).carrier) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      HasBoundaryValue (millerZ p P) (Ray.ofAngle π).right z A ∧
      HasBoundaryValue (millerZ p P) (Ray.ofAngle π).left z A := by
  have hz' : z ∈ ((millerJumpData p τp τm).ray 4).carrier := hz
  have hzb : z ∉ (millerJumpData p τp τm).basePoints :=
    (millerJumpData p τp τm).notMem_basePoints (fun _ ↦ rfl) hz'
  obtain ⟨A, hR, hL⟩ := hJ 4 z hz' hzb
  have h0 : z ≠ 0 := by obtain ⟨hre, -⟩ := Ray.re_neg_of_mem_pi hz; intro h; simp [h] at hre
  refine ⟨A * (millerRight p z)⁻¹,
    hR.mul (hasBoundaryValue_millerRight_inv_pi_right p hz), ?_⟩
  have hprod : (millerJumpData p τp τm).jump 4 z *
      ((millerRight p z)⁻¹ * !![exp (2 * π * p), 0; 0, exp (-(2 * π * p))]) =
      (millerRight p z)⁻¹ := by
    rw [millerRight_inv h0]
    change !![exp (-(2 * π * p)), 0; 0, exp (2 * π * p)] *
      (!![z ^ (I * p), 0; 0, z ^ (-(I * p))] *
        !![exp (2 * π * p), 0; 0, exp (-(2 * π * p))]) = _
    have e1 : exp (-(2 * π * p)) * exp (2 * π * p) = 1 := by rw [← exp_add]; simp
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · linear_combination z ^ (I * p) * e1
    · linear_combination z ^ (-(I * p)) * e1
  have hL' := hL.mul (hasBoundaryValue_millerRight_inv_pi_left p hz)
  rwa [Matrix.mul_assoc, hprod] at hL'

/-- **4-ray jumps on `Σ₄, Σ₅, Σ₁, Σ₂`** for `Z^{PC}(ξ) = P^{PC}(ξ) ξ^(i p σ₃)`
(Remark 18.8(v)). -/
theorem millerZ_hasJump_fourRay {p τp τm : ℂ} {P : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hJ : (millerJumpData p τp τm).HasJump P) :
    (millerFourRayJumpData p τp τm).HasJump (millerZ p P) := by
  intro k z hz _
  have hslit : z ∈ slitPlane := mem_slitPlane_millerAngle k hz
  have h0 : z ≠ 0 := slitPlane_ne_zero hslit
  have hz' : z ∈ ((millerJumpData p τp τm).ray k.castSucc).carrier := hz
  have hzb : z ∉ (millerJumpData p τp τm).basePoints :=
    (millerJumpData p τp τm).notMem_basePoints (fun _ ↦ rfl) hz'
  obtain ⟨A, hR, hL⟩ := hJ k.castSucc z hz' hzb
  have hH := continuousAt_millerRight_inv p hslit
  have hinv : (millerRight p z)⁻¹ * millerRight p z = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [det_millerRight h0]; exact isUnit_one)
  refine ⟨A * (millerRight p z)⁻¹, hR.mul (hH.tendsto.mono_left nhdsWithin_le_nhds), ?_⟩
  have heq : A * (millerRight p z)⁻¹ * (millerFourRayJumpData p τp τm).jump k z =
      A * (millerJumpData p τp τm).jump k.castSucc z * (millerRight p z)⁻¹ := by
    simp only [millerFourRayJumpData, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (millerRight p z)⁻¹ (millerRight p z), hinv, Matrix.one_mul]
  rw [heq]
  exact hL.mul (hH.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Asymptotic normalization `Z^{PC}(ξ) → I` as `ξ → ∞`** for any limit solution of
`millerRHP` (Remark 18.8(v)). -/
theorem millerZ_tendsto_one {p τp τm : ℂ} {P : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : (millerRHP p τp τm).IsLimitSolution P) :
    Tendsto (millerZ p P) (millerRHP p τp τm).atInfinity (𝓝 1) := by
  refine hP.tendsto.congr' (.of_forall fun ξ ↦ ?_)
  simp [millerRHP, millerZ]

/-- For the explicit Miller solution `millerP`, `Z^{PC}` is analytic across `Σ₃`
(holomorphic on the complement of the 4 rays `Σ₁, Σ₂, Σ₄, Σ₅` and `0`). -/
theorem millerZ_differentiableOn_fourRay {p τp τm r s : ℂ} (h : MillerCoeff p τp τm r s) :
    DifferentiableOn ℂ (millerZ p (millerP p r s))
      (millerFourRayJumpData p τp τm).contourᶜ := by
  set P := millerP p r s
  set Z := millerZ p P
  set U := (millerFourRayJumpData p τp τm).contourᶜ
  have hdisj : Pairwise fun j k : Fin 4 ↦
      Disjoint ((millerFourRayJumpData p τp τm).ray j).carrier
        ((millerFourRayJumpData p τp τm).ray k).carrier :=
    fun j k hjk ↦ millerAngle_isSectorAngles.disjoint (Fin.castSucc_injective 4 |>.ne hjk)
  have hUopen : IsOpen U :=
    ((millerFourRayJumpData p τp τm).isPiecewiseLinear hdisj).isClosed.isOpen_compl
  have hPsol := millerP_isSolution h
  have hRdiff : DifferentiableOn ℂ (fun ξ ↦ (millerRight p ξ)⁻¹) slitPlane := by
    intro z hz
    have h0 : z ≠ 0 := slitPlane_ne_zero hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ !![w ^ (I * p), 0; 0, w ^ (-(I * p))]) z := by
      rw [← differentiableWithinAt_univ]
      refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
        DifferentiableAt.differentiableWithinAt ?_
      match i, j with
      | 0, 0 => exact differentiableAt_cpow_slitPlane hz _
      | 0, 1 => exact differentiableAt_const _
      | 1, 0 => exact differentiableAt_const _
      | 1, 1 => exact differentiableAt_cpow_slitPlane hz _
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds h0] with w hw using millerRight_inv hw
  have hU5 : ∀ z ∈ U, z.im ≠ 0 → z ∈ (millerJumpData p τp τm).contourᶜ := by
    intro z hz him hc
    obtain ⟨k, hk⟩ := mem_iUnion.1 hc
    fin_cases k
    · exact hz (mem_iUnion.2 ⟨0, hk⟩)
    · exact hz (mem_iUnion.2 ⟨1, hk⟩)
    · exact hz (mem_iUnion.2 ⟨2, hk⟩)
    · exact hz (mem_iUnion.2 ⟨3, hk⟩)
    · change z ∈ (Ray.ofAngle π).closedCarrier at hk
      rw [Ray.closedCarrier_eq, mem_insert_iff] at hk
      rcases hk with rfl | hk
      · simp at him
      · exact him (Ray.re_neg_of_mem_pi hk).2
  have hdiff_off : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ Z z := by
    intro z hz him
    have hz5 := hU5 z hz him
    have hΓ5o : IsOpen (millerJumpData p τp τm).contourᶜ :=
      ((millerJumpData p τp τm).isPiecewiseLinear
        millerAngle_isSectorAngles.disjoint).isClosed.isOpen_compl
    have hslit : z ∈ slitPlane := miller_mem_slitPlane (fun _ ↦ rfl) hz5
    exact (hPsol.differentiableOn.differentiableAt (hΓ5o.mem_nhds hz5)).mul
      (hRdiff.differentiableAt (isOpen_slitPlane.mem_nhds hslit))
  refine differentiableOn_of_continuousOn_of_im_ne (c := 0) hUopen ?_ hdiff_off
  intro z hz
  by_cases him : z.im = 0
  · have h0 : z ≠ 0 :=
      fun e ↦ hz (mem_iUnion.2 ⟨0, by rw [e, Ray.closedCarrier_eq]; left; rfl⟩)
    rcases lt_or_gt_of_ne (show z.re ≠ 0 from fun hr ↦ h0 (Complex.ext hr him)) with hre | hre
    · have hzpi : z ∈ (Ray.ofAngle π).carrier :=
        (Ray.mem_carrier_ofAngle ⟨by linarith [Real.pi_pos], le_rfl⟩).2
          ⟨h0, arg_eq_pi_iff.2 ⟨hre, him⟩⟩
      have harg : arg z = π := arg_eq_pi_iff.2 ⟨hre, him⟩
      have hπ := Real.pi_pos
      have hPz : P z = millerMat p r s (-(3 * π / 4)) (-(5 * π / 4)) z := by
        simp only [P, millerP, onSheets, harg]
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_right (by linarith), ite_eq_right (by linarith)]
      have hR_mat : HasBoundaryValue P (Ray.ofAngle π).right z (P z) := by
        have hd : ContinuousAt (millerMat p r s (-(3 * π / 4)) (-(5 * π / 4))) z :=
          (differentiable_millerMat p r s _ _ z).continuousAt
        rw [hPz]
        refine (hd.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ray.eventually_right_pi (ε := π / 4) (by positivity) hzpi] with w hw
        have hw1 : 3 * π / 4 < arg w := by linarith [hw.2.1]
        simp only [P, millerP, onSheets]
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_right (by linarith), ite_eq_right (by linarith)]
      obtain ⟨A, hZR, hZL⟩ := millerZ_noJump_sigma3 hPsol.hasJump hzpi
      have hZR' : HasBoundaryValue Z (Ray.ofAngle π).right z (Z z) :=
        hR_mat.mul (hasBoundaryValue_millerRight_inv_pi_right p hzpi)
      have hne : (𝓝[(Ray.ofAngle π).right] z).NeBot := by
        rw [show (Ray.ofAngle π).right = {w : ℂ | 0 < w.im} by ext w; exact Ray.mem_right_pi]
        refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_seq_limit.2 ?_)
        refine ⟨fun n : ℕ ↦ z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I, fun n ↦ ?_, ?_⟩
        · change 0 < (z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I).im
          rw [add_im, him, zero_add, mul_I_im, ofReal_re]
          exact inv_pos.2 (Nat.cast_add_one_pos n)
        have hinv : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I)
            atTop (𝓝 0) := by
          simpa [one_div] using (continuous_ofReal.tendsto 0 |>.comp
            tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
        simpa using tendsto_const_nhds.add hinv
      have hAZ : A = Z z := tendsto_nhds_unique hZR hZR'
      rw [hAZ] at hZL
      have h5 : Tendsto Z (𝓝[(millerJumpData p τp τm).contourᶜ] z) (𝓝 (Z z)) :=
        (millerJumpData p τp τm).tendsto_of_left_right (k := 4) hzpi hZR' hZL
      have hline : Tendsto Z (𝓝[(Ray.ofAngle π).carrier] z) (𝓝 (Z z)) := by
        have hmat : ContinuousAt (millerMat p r s (-(3 * π / 4)) (-(5 * π / 4))) z :=
          (differentiable_millerMat p r s _ _ z).continuousAt
        have hlog_pi : Tendsto Complex.log
            (𝓝[(Ray.ofAngle π).carrier] z) (𝓝 (Complex.log z)) := by
          have hl1 : Tendsto (fun w : ℂ ↦ (Real.log ‖w‖ : ℂ))
              (𝓝[(Ray.ofAngle π).carrier] z)
              (𝓝 (Real.log ‖z‖ : ℂ)) :=
            (continuous_ofReal.continuousAt.comp
              ((Real.continuousAt_log (norm_ne_zero_iff.2 h0)).comp
                continuous_norm.continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
          have hl2 : Tendsto (fun w : ℂ ↦ (arg w : ℂ) * I) (𝓝[(Ray.ofAngle π).carrier] z)
              (𝓝 ((arg z : ℂ) * I)) := by
            rw [harg]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with w hw
            rw [arg_eq_pi_iff.2 (Ray.re_neg_of_mem_pi hw)]
          refine (hl1.add hl2).congr' (.of_forall fun w ↦ ?_)
          conv_rhs => rw [← re_add_im (Complex.log w), log_re, log_im]
        have hcpow : ∀ c : ℂ, Tendsto (fun w : ℂ ↦ w ^ c) (𝓝[(Ray.ofAngle π).carrier] z)
            (𝓝 (z ^ c)) := fun c ↦ by
          have hc := (continuous_exp.tendsto _).comp (hlog_pi.mul_const c)
          rw [← cpow_def_of_ne_zero h0] at hc
          refine hc.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with w hw
          exact (cpow_def_of_ne_zero hw c).symm
        have hR_line : Tendsto (fun w ↦ (millerRight p w)⁻¹) (𝓝[(Ray.ofAngle π).carrier] z)
            (𝓝 (millerRight p z)⁻¹) := by
          have h1 : Tendsto (fun w : ℂ ↦ !![w ^ (I * p), 0; 0, w ^ (-(I * p))])
              (𝓝[(Ray.ofAngle π).carrier] z) (𝓝 (millerRight p z)⁻¹) := by
            rw [millerRight_inv h0]
            refine hasBoundaryValue_matrix_fin_two fun i j ↦ ?_
            match i, j with
            | 0, 0 => exact hcpow _
            | 0, 1 => exact tendsto_const_nhds
            | 1, 0 => exact tendsto_const_nhds
            | 1, 1 => exact hcpow _
          refine h1.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with w hw
          exact (millerRight_inv hw).symm
        have hP_line : Tendsto P (𝓝[(Ray.ofAngle π).carrier] z) (𝓝 (P z)) := by
          rw [hPz]
          refine (hmat.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with w hw
          have hwa : arg w = π := arg_eq_pi_iff.2 (Ray.re_neg_of_mem_pi hw)
          simp only [P, millerP, onSheets, hwa]
          rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
            ite_eq_right (by linarith), ite_eq_right (by linarith)]
        exact hP_line.mul hR_line
      have hcov :
          𝓝[U] z ≤
            𝓝[(millerJumpData p τp τm).contourᶜ ∪ (Ray.ofAngle π).carrier] z := by
        refine nhdsWithin_le_iff.2 ?_
        have hev := (millerJumpData p τp τm).eventually_mem_carrier
          millerAngle_isSectorAngles.disjoint (k := 4) hzpi
          ((millerJumpData p τp τm).notMem_basePoints (k := 4) (fun _ ↦ rfl) hzpi)
        filter_upwards [nhdsWithin_le_nhds hev] with w hw
        by_cases hc : w ∈ (millerJumpData p τp τm).contour
        · exact Or.inr (hw hc)
        · exact Or.inl hc
      have htot :
          Tendsto Z (𝓝[(millerJumpData p τp τm).contourᶜ ∪ (Ray.ofAngle π).carrier] z)
            (𝓝 (Z z)) := by
        rw [nhdsWithin_union]
        exact h5.sup hline
      exact htot.mono_left hcov
    · have hz5 : z ∈ (millerJumpData p τp τm).contourᶜ := by
        rw [millerAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)]
        refine ⟨h0, fun k ↦ ?_⟩
        rw [arg_eq_zero_iff.2 ⟨hre.le, him⟩]
        fin_cases k <;> simp [millerAngle] <;> linarith [Real.pi_pos]
      have hΓ5o : IsOpen (millerJumpData p τp τm).contourᶜ :=
        ((millerJumpData p τp τm).isPiecewiseLinear
          millerAngle_isSectorAngles.disjoint).isClosed.isOpen_compl
      have hslit : z ∈ slitPlane := miller_mem_slitPlane (fun _ ↦ rfl) hz5
      exact ((hPsol.differentiableOn.differentiableAt (hΓ5o.mem_nhds hz5)).mul
        (hRdiff.differentiableAt (isOpen_slitPlane.mem_nhds hslit))).continuousAt.continuousWithinAt
  · exact (hdiff_off z hz him).continuousAt.continuousWithinAt

end RiemannHilbert
