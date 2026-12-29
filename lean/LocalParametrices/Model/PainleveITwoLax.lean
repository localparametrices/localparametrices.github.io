module

public import LocalParametrices.Model.PainleveITwo
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The fourth order equation and the KdV equation

For the second member of the Painlevé I hierarchy (`Model/PainleveITwo.lean`), with
`y = ∂_s H = 2 a₁ + b₁²`, `K = 3/2 y² + y''/4 - 15 t` and `P = (ζ² + y ζ + K) / 30`:

* `pi2A_eq`: the matrix of the equation in `ζ` in terms of `P`, `∂_s P`, `∂_s² P` and `H`.
* `pi2_equation`: `s = t y - (y³/6 + ((y')² + 2 y y'')/24 + y''''/240)`.
* `pi2_hamiltonian`: `H` in terms of `y` and its derivatives.
* `pi2_lax_t`: the equation in `t`, for a family which is also holomorphic in `t`.
* `pi2_kdv`: `∂_t y + y y' + y'''/12 = 0`.
* `pi2_lax_canonical`, `pi2_lax_canonical_t`: the canonical Lax pair and the equation in `t`.

The derivatives in `s` are those of functions which are holomorphic in an open set `U`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-! ### Two general facts -/

/-- If `Ψ' = A Ψ` and `det Ψ = 1` near `z`, then `A` has trace zero. -/
theorem trace_eq_zero_of_hasDerivAt {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {A : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ} (h : HasDerivAt Ψ (A * Ψ z) z)
    (h1 : ∀ᶠ w in 𝓝 z, (Ψ w).det = 1) : A.trace = 0 := by
  have h2 := ((hasDerivAt_entry h 0 0).mul (hasDerivAt_entry h 1 1)).sub
    ((hasDerivAt_entry h 0 1).mul (hasDerivAt_entry h 1 0))
  have h3 := h2.unique ((hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq (by
    filter_upwards [h1] with w hw
    rw [← hw, Matrix.det_fin_two]; rfl))
  have h4 := h1.self_of_nhds
  rw [Matrix.det_fin_two] at h4
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h3
  rw [Matrix.trace_fin_two]
  linear_combination h3 - (A 0 0 + A 1 1) * h4

/-- Two entire functions which agree near infinity, in an open set, are equal. -/
theorem eq_of_eventuallyEq_cobounded {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {V : Set ℂ} (hV : IsOpen V) [(cobounded ℂ ⊓ 𝓟 V).NeBot]
    (h : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 V, f z = g z) : f = g := by
  obtain ⟨r, -, hr⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
    (eventually_inf_principal.1 h)
  have h1 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 V, r < ‖z‖ :=
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop r).filter_mono inf_le_left
  obtain ⟨z, hz, hzV⟩ := (h1.and (mem_inf_of_right (mem_principal_self V))).exists
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := z) (fun w _ ↦ hf.analyticAt w)
    (fun w _ ↦ hg.analyticAt w) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz, hV.mem_nhds hzV]
    with w hw hwV using hr hw.le hwV

variable {t s : ℂ} {U : Set ℂ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-! ### The entries of `A` -/

/-- The constant term of `30 P`. By `pi2K_eq` it is `3/2 y² + y''/4 - 15 t`. -/
noncomputable def pi2K (t : ℂ) (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ :=
  -15 * t - I * pi2D C s 0 1

section

variable (h : IsPI2Family t U Ψ C) (hU : IsOpen U)
include h hU

theorem hasDerivAt_pi2H (hs : s ∈ U) : HasDerivAt (sqrtH C) (pi2Y C s) s := by
  rw [pi2Y_eq]; exact IsSqrtFamily.hasDerivAt_H (N := 1) h (pi2_isSqrtData t) hU hs

theorem pi2_differentiableOn_coeff {k : ℕ} (hk : k < 4) (i j : Fin 2) :
    DifferentiableOn ℂ (fun s ↦ C k s i j) U := fun _ hs ↦
  (hasDerivAt_entry (h.differentiableAt_coeff ((pi2_isSqrtData t).isLaxProblem hU) hs
    hk).hasDerivAt i j).differentiableAt.differentiableWithinAt

theorem pi2_differentiableOn_deriv_coeff {k : ℕ} (hk : k < 4) (i j : Fin 2) :
    DifferentiableOn ℂ (fun s ↦ deriv (C k) s i j) U :=
  ((pi2_differentiableOn_coeff h hU hk i j).deriv hU).congr fun _ hs ↦
    (hasDerivAt_entry (h.differentiableAt_coeff ((pi2_isSqrtData t).isLaxProblem hU) hs
      hk).hasDerivAt i j).deriv.symm

/-- `y` is holomorphic. -/
theorem differentiableOn_pi2Y : DifferentiableOn ℂ (pi2Y C) U :=
  ((pi2_differentiableOn_coeff h hU (by norm_num) 0 0).const_mul 2).add
    ((pi2_differentiableOn_coeff h hU (by norm_num) 0 1).pow 2)

theorem differentiableOn_pi2K : DifferentiableOn ℂ (pi2K t C) U := by
  have h1 := fun i j ↦ pi2_differentiableOn_coeff h hU (k := 1) (by norm_num) i j
  have h2 := fun i j ↦ pi2_differentiableOn_deriv_coeff h hU (k := 1) (by norm_num) i j
  have h3 := fun i j ↦ pi2_differentiableOn_deriv_coeff h hU (k := 2) (by norm_num) i j
  refine (((((h2 0 0).mul (h1 0 1)).add ((h2 0 1).mul (h1 1 1))).sub (h3 0 1)).const_mul
    I).const_sub (-15 * t) |>.congr fun s _ ↦ ?_
  simp [pi2K, pi2D, Matrix.mul_apply]

/-- `b₁' = -i y`. -/
theorem pi2_deriv_coeff_zero_one (hs : s ∈ U) : deriv (C 1) s 0 1 = -I * pi2Y C s := by
  have hd := (h.differentiableAt_coeff ((pi2_isSqrtData t).isLaxProblem hU) hs
    (k := 1) (by norm_num)).hasDerivAt
  have h1 : HasDerivAt (sqrtH C) (I * deriv (C 1) s 0 1) s := (hasDerivAt_entry hd 0 1).const_mul I
  have h2 := h1.unique (hasDerivAt_pi2H h hU hs)
  linear_combination (-I) * h2 + deriv (C 1) s 0 1 * I_sq

/-- `2 a₁' = y' + 2 H y`. -/
theorem pi2_deriv_coeff_zero_zero (hs : s ∈ U) :
    deriv (C 1) s 0 0 = deriv (pi2Y C) s / 2 + sqrtH C s * pi2Y C s := by
  have hd := (h.differentiableAt_coeff ((pi2_isSqrtData t).isLaxProblem hU) hs
    (k := 1) (by norm_num)).hasDerivAt
  have h1 : HasDerivAt (sqrtA C) (deriv (C 1) s 0 0) s := hasDerivAt_entry hd 0 0
  have h2 := hasDerivAt_pi2H h hU hs
  have h3 : HasDerivAt (pi2Y C) (2 * deriv (C 1) s 0 0 - 2 * sqrtH C s * pi2Y C s) s := by
    refine (((h1.const_mul 2).sub (h2.pow 2)).congr_of_eventuallyEq
      (.of_forall fun t ↦ pi2Y_eq C t)).congr_deriv ?_
    push_cast; ring
  rw [h3.deriv]; ring

theorem pi2_deriv_coeff_one_one (hs : s ∈ U) : deriv (C 1) s 1 1 = -deriv (C 1) s 0 0 := by
  have hR := (pi2_isSqrtData t).isLaxProblem hU
  have hd := (h.differentiableAt_coeff hR hs (k := 1) (by norm_num)).hasDerivAt
  refine (hasDerivAt_entry hd 1 1).unique ((hasDerivAt_entry hd 0 0).neg.congr_of_eventuallyEq ?_)
  filter_upwards [hU.mem_nhds hs] with t ht using h.coeff_trace hR ht

/-- `A₁₂ = i P`. -/
theorem pi2A_zero_one (hs : s ∈ U) (ζ : ℂ) :
    pi2A t C s ζ 0 1 = I * ((ζ ^ 2 + pi2Y C s * ζ + pi2K t C s) / 30) := by
  simp only [pi2A, pi2K, sqrtB, pi2_deriv_coeff_zero_one h hU hs, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  linear_combination (pi2D C s 0 1 / 30) * I_sq

theorem pi2A_trace (hs : s ∈ U) {ζ : ℂ} (hζ : ζ ∈ (pi2RHP t s).contourᶜ) :
    pi2A t C s ζ 1 1 = -pi2A t C s ζ 0 0 := by
  have hR := (pi2_isSqrtData t).isLaxProblem hU
  have h1 := trace_eq_zero_of_hasDerivAt (pi2_lax_zeta h hU hs ζ hζ) (by
    filter_upwards [(pi2_isSqrtData t).isPiecewiseLinear.isClosed.isOpen_compl.mem_nhds hζ]
      with w hw using h.det_eq_one hR hs w hw)
  rw [Matrix.trace_fin_two] at h1
  linear_combination h1

/-- The compatibility condition of the equations in `ζ` and `s`. -/
theorem pi2_compatibility (hs : s ∈ U) : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (pi2RHP t s).contourᶜ,
    HasDerivAt (fun s ↦ pi2A t C s z)
      (deriv (sqrtB C s) z + sqrtB C s z * pi2A t C s z - pi2A t C s z * sqrtB C s z) s := by
  have hD := pi2_isSqrtData t
  exact h.compatibility (hD.isLaxProblem hU) hs (A := pi2A t C) (B := sqrtB C s)
    (fun t ht ↦ pi2_lax_zeta h hU ht) (IsSqrtFamily.lax_s (N := 2) h hD hU hs)
    (by rw [funext (sqrtB_eq C s)]; fun_prop)

/-- The constant term of `A₁₁`. -/
theorem pi2D_zero_zero (hs : s ∈ U) : pi2D C s 0 0 =
    -deriv (pi2K t C) s / 2 - sqrtH C s * pi2K t C s - 15 * t * sqrtH C s := by
  have : (cobounded ℂ ⊓ 𝓟 (pi2RHP t s).contourᶜ).NeBot :=
    ((pi2_isSqrtData t).isLaxProblem hU).neBot hs
  have hm : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (pi2RHP t s).contourᶜ,
      z ∈ (pi2RHP t s).contourᶜ := mem_inf_of_right (mem_principal_self _)
  obtain ⟨z, hz, hzΓ⟩ := ((pi2_compatibility h hU hs).and hm).exists
  have dy := ((differentiableOn_pi2Y h hU).differentiableAt (hU.mem_nhds hs)).hasDerivAt
  have dK := ((differentiableOn_pi2K h hU).differentiableAt (hU.mem_nhds hs)).hasDerivAt
  have h1 := ((((dy.mul_const z).const_add (z ^ 2)).add dK).div_const 30).const_mul I
  have h2 := (hasDerivAt_entry hz 0 1).unique (h1.congr_of_eventuallyEq (by
    filter_upwards [hU.mem_nhds hs] with t ht using pi2A_zero_one h hU ht z))
  have hB : deriv (sqrtB C s) z 0 1 = 0 := by
    have h2 : HasDerivAt (fun z ↦ sqrtB C s z 0 1) 0 z := hasDerivAt_const z _
    refine (hasDerivAt_entry (DifferentiableAt.hasDerivAt ?_) 0 1).unique h2
    rw [funext (sqrtB_eq C s)]; fun_prop
  rw [Matrix.sub_apply, Matrix.add_apply, hB, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, pi2A_trace h hU hs hzΓ, pi2A_zero_one h hU hs] at h2
  simp only [pi2A, sqrtB, pi2_deriv_coeff_zero_zero h hU hs, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at h2
  refine mul_left_cancel₀ I_ne_zero ?_
  linear_combination (-15) * h2

/-- `A₁₁ = -P'/2 - H P`. -/
theorem pi2A_zero_zero (hs : s ∈ U) (ζ : ℂ) : pi2A t C s ζ 0 0 =
    -(deriv (pi2Y C) s * ζ + deriv (pi2K t C) s) / 60 -
      sqrtH C s * ((ζ ^ 2 + pi2Y C s * ζ + pi2K t C s) / 30) := by
  simp only [pi2A, sqrtB, pi2_deriv_coeff_zero_zero h hU hs, pi2D_zero_zero h hU hs,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_eq_mul]
  ring

theorem pi2A_one_one (hs : s ∈ U) (ζ : ℂ) : pi2A t C s ζ 1 1 = -pi2A t C s ζ 0 0 := by
  have := ((pi2_isSqrtData t).isLaxProblem hU).neBot hs
  have hd : Differentiable ℂ (pi2A t C s) := by unfold pi2A; simp only [sqrtB_eq]; fun_prop
  have he : ∀ i, Differentiable ℂ fun z ↦ pi2A t C s z i i := fun i z ↦
    (hasDerivAt_entry (hd z).hasDerivAt i i).differentiableAt
  refine congrFun (eq_of_eventuallyEq_cobounded (he 1) (he 0).neg
    (pi2_isSqrtData t).isPiecewiseLinear.isClosed.isOpen_compl ?_) ζ
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using pi2A_trace h hU hs hz

/-- `A₂₁` in terms of `P`, its derivatives and `H`. -/
theorem pi2A_one_zero (hs : s ∈ U) (ζ : ℂ) : pi2A t C s ζ 1 0 =
    -I * ((ζ - 2 * pi2Y C s) * ((ζ ^ 2 + pi2Y C s * ζ + pi2K t C s) / 30) -
      (deriv (deriv (pi2Y C)) s * ζ + deriv (deriv (pi2K t C)) s) / 60) +
      I * sqrtH C s * ((deriv (pi2Y C) s * ζ + deriv (pi2K t C) s) / 30) +
      I * sqrtH C s ^ 2 * ((ζ ^ 2 + pi2Y C s * ζ + pi2K t C s) / 30) := by
  have := ((pi2_isSqrtData t).isLaxProblem hU).neBot hs
  have hd : Differentiable ℂ (pi2A t C s) := by unfold pi2A; simp only [sqrtB_eq]; fun_prop
  refine congrFun (eq_of_eventuallyEq_cobounded (f := fun ζ ↦ pi2A t C s ζ 1 0)
    (g := fun ζ ↦ -I * ((ζ - 2 * pi2Y C s) * ((ζ ^ 2 + pi2Y C s * ζ + pi2K t C s) / 30) -
      (deriv (deriv (pi2Y C)) s * ζ + deriv (deriv (pi2K t C)) s) / 60) +
      I * sqrtH C s * ((deriv (pi2Y C) s * ζ + deriv (pi2K t C) s) / 30) +
      I * sqrtH C s ^ 2 * ((ζ ^ 2 + pi2Y C s * ζ + pi2K t C s) / 30))
    (fun z ↦ (hasDerivAt_entry (hd z).hasDerivAt 1 0).differentiableAt) ?_
    (pi2_isSqrtData t).isPiecewiseLinear.isClosed.isOpen_compl ?_) ζ
  · fun_prop
  have oy := differentiableOn_pi2Y h hU
  have oK := differentiableOn_pi2K h hU
  have dH := hasDerivAt_pi2H h hU hs
  have dy := (oy.differentiableAt (hU.mem_nhds hs)).hasDerivAt
  have dK := (oK.differentiableAt (hU.mem_nhds hs)).hasDerivAt
  have dy' := ((oy.deriv hU).differentiableAt (hU.mem_nhds hs)).hasDerivAt
  have dK' := ((oK.deriv hU).differentiableAt (hU.mem_nhds hs)).hasDerivAt
  filter_upwards [pi2_compatibility h hU hs] with z hz
  have h1 := (((dy'.mul_const z).add dK').neg.div_const 60).sub
    (dH.mul ((((dy.mul_const z).const_add (z ^ 2)).add dK).div_const 30))
  have h2 := (hasDerivAt_entry hz 0 0).unique (h1.congr_of_eventuallyEq (by
    filter_upwards [hU.mem_nhds hs] with t ht using pi2A_zero_zero h hU ht z))
  have hB : deriv (sqrtB C s) z 0 0 = 0 := by
    have h2 : HasDerivAt (fun z ↦ sqrtB C s z 0 0) 0 z := hasDerivAt_const z _
    refine (hasDerivAt_entry (DifferentiableAt.hasDerivAt ?_) 0 0).unique h2
    rw [funext (sqrtB_eq C s)]; fun_prop
  rw [Matrix.sub_apply, Matrix.add_apply, hB, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, pi2A_zero_one h hU hs] at h2
  simp only [sqrtB, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply] at h2
  have h6 := pi2Y_eq C s
  set P := (z ^ 2 + pi2Y C s * z + pi2K t C s) / 30 with hP
  linear_combination (-I) * h2 + (pi2A t C s z 1 0 + I * P * (z - 2 * sqrtA C s)) * I_sq -
    I * P * h6

/-! ### The equation -/

/-- The three relations contained in the trace of `A²`. -/
theorem pi2_trace (hs : s ∈ U) :
    pi2K t C s = 3 / 2 * pi2Y C s ^ 2 + deriv (deriv (pi2Y C)) s / 4 - 15 * t ∧
    -2 * pi2Y C s * pi2K t C s - 2 * pi2Y C s ^ 3 + deriv (pi2Y C) s ^ 2 / 4 -
      (deriv (deriv (pi2K t C)) s + pi2Y C s * deriv (deriv (pi2Y C)) s) / 2 = 30 * s ∧
    30 * sqrtH C s = pi2K t C s ^ 2 - 4 * pi2Y C s ^ 2 * pi2K t C s +
      deriv (pi2Y C) s * deriv (pi2K t C) s / 2 - (pi2K t C s * deriv (deriv (pi2Y C)) s +
      pi2Y C s * deriv (deriv (pi2K t C)) s) / 2 - 225 * t ^ 2 := by
  have hD := pi2_isSqrtData t
  have := (hD.isLaxProblem hU).neBot hs
  have hl : cobounded ℂ ⊓ 𝓟 (rayJumpData pi2Angle pi2Jump).contourᶜ ≤ cobounded ℂ := inf_le_left
  have h1 := IsSqrtFamily.tendsto_trace_sq (N := 1) h hD hU hs (d := 3)
    (pi2_lax_zeta h hU hs) ((pi2Q_expansion hl 1 t s).tendsto hl)
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ ⊓ 𝓟 (rayJumpData pi2Angle pi2Jump).contourᶜ)
      (𝓝 0) := tendsto_inv₀_cobounded.mono_left hl
  have e1 := pi2A_zero_one h hU hs
  have e2 := pi2A_zero_zero h hU hs
  have e3 := pi2A_one_one h hU hs
  have e4 := pi2A_one_zero h hU hs
  set H := sqrtH C s with hH
  set y := pi2Y C s
  set K := pi2K t C s
  set y₁ := deriv (pi2Y C) s
  set K₁ := deriv (pi2K t C) s
  set y₂ := deriv (deriv (pi2Y C)) s
  set K₂ := deriv (deriv (pi2K t C)) s
  have h2 := h1.add ((hinv.const_mul
    (-(s * t) - (-2 * y * K ^ 2 + K₁ ^ 2 / 4 - K * K₂ / 2) / 450)).add
    (((hinv.pow 2).const_mul (s ^ 2 / 2)).add ((hinv.pow 3).const_mul (1 / 8))))
  have key := coeff_of_tendsto hl 2 (coeffs
    [(K ^ 2 - 4 * y ^ 2 * K + y₁ * K₁ / 2 - (K * y₂ + y * K₂) / 2 - 225 * t ^ 2) / 450,
      (-2 * y * K - 2 * y ^ 3 + y₁ ^ 2 / 4 - (K₂ + y * y₂) / 2 - 30 * s) / 450,
      (2 * K - 3 * y ^ 2 - y₂ / 2 + 30 * t) / 450]) (h2.congr' ?_)
  · have e : -2 * (C 1 s * (1 / 30 : ℂ) • sqrtLead).trace = H / 15 := by
      simp [Matrix.trace_fin_two, sqrtLead, Matrix.mul_apply, hH, sqrtH]; ring
    rw [coeffs_zero, coeffs_zero, e] at key
    have k2 : (-2 * y * K - 2 * y ^ 3 + y₁ ^ 2 / 4 - (K₂ + y * y₂) / 2 - 30 * s) / 450 = 0 :=
      key.2 1 one_pos (by norm_num)
    have k3 : (2 * K - 3 * y ^ 2 - y₂ / 2 + 30 * t) / 450 = 0 := key.2 2 two_pos le_rfl
    refine ⟨?_, ?_, ?_⟩
    · linear_combination 225 * k3
    · linear_combination 450 * k2
    · linear_combination -450 * key.1
  · filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl]
      with z hz0
    have hz : z ≠ 0 := norm_pos_iff.1 hz0
    have hA : (pi2A t C s z * pi2A t C s z).trace =
        2 * (((y₁ * z + K₁) / 60) ^ 2 + (z ^ 2 + y * z + K) / 30 *
          ((z - 2 * y) * ((z ^ 2 + y * z + K) / 30) - (y₂ * z + K₂) / 60)) := by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, e3, e1, e2, e4]
      ring_nf
      simp only [I_sq]
      ring
    have hQ : (sqrtQ (pi2Poly t s z) (pi2PolyZ t z) z *
        sqrtQ (pi2Poly t s z) (pi2PolyZ t z) z).trace = 2 * (z ^ 5 / 900 - t * z ^ 3 / 30 +
          s * z ^ 2 / 30 + t ^ 2 * z / 4 - s * t / 2 + s ^ 2 / 4 * z⁻¹) + 1 / 8 * z⁻¹ ^ 2 := by
      simp only [sqrtQ, pi2Poly, pi2PolyZ, Matrix.trace_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring_nf
      simp only [I_sq]
      ring
    rw [hA, hQ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [coeffs_zero, coeffs_succ]
    field_simp
    ring

/-- `K = 3/2 y² + y''/4 - 15 t`. -/
theorem pi2K_eq (hs : s ∈ U) :
    pi2K t C s = 3 / 2 * pi2Y C s ^ 2 + deriv (deriv (pi2Y C)) s / 4 - 15 * t :=
  (pi2_trace h hU hs).1

/-- `K' = 3 y y' + y'''/4`. -/
theorem deriv_pi2K (hs : s ∈ U) : deriv (pi2K t C) s =
    3 * pi2Y C s * deriv (pi2Y C) s + deriv (deriv (deriv (pi2Y C))) s / 4 := by
  have oy := differentiableOn_pi2Y h hU
  have hn := hU.mem_nhds hs
  have dy := (oy.differentiableAt hn).hasDerivAt
  have dy₂ := (((oy.deriv hU).deriv hU).differentiableAt hn).hasDerivAt
  refine (((((dy.pow 2).const_mul (3 / 2)).add (dy₂.div_const 4)).sub_const
    (15 * t)).congr_of_eventuallyEq ?_).deriv.trans ?_
  · filter_upwards [hn] with r hr using pi2K_eq h hU hr
  · push_cast; ring

/-- `K'' = 3 (y')² + 3 y y'' + y''''/4`. -/
theorem deriv_deriv_pi2K (hs : s ∈ U) : deriv (deriv (pi2K t C)) s =
    3 * deriv (pi2Y C) s ^ 2 + 3 * pi2Y C s * deriv (deriv (pi2Y C)) s +
      deriv (deriv (deriv (deriv (pi2Y C)))) s / 4 := by
  have oy := differentiableOn_pi2Y h hU
  have hn := hU.mem_nhds hs
  have dy := (oy.differentiableAt hn).hasDerivAt
  have dy₁ := ((oy.deriv hU).differentiableAt hn).hasDerivAt
  have dy₃ := ((((oy.deriv hU).deriv hU).deriv hU).differentiableAt hn).hasDerivAt
  refine ((((dy.const_mul 3).mul dy₁).add (dy₃.div_const 4)).congr_of_eventuallyEq
    ?_).deriv.trans ?_
  · filter_upwards [hn] with r hr using deriv_pi2K h hU hr
  · ring

/-- **The fourth order equation** of the Painlevé I hierarchy:
`s = t y - (y³/6 + ((y')² + 2 y y'')/24 + y''''/240)`. -/
theorem pi2_equation (hs : s ∈ U) : s = t * pi2Y C s - (pi2Y C s ^ 3 / 6 +
    (deriv (pi2Y C) s ^ 2 + 2 * pi2Y C s * iteratedDeriv 2 (pi2Y C) s) / 24 +
      iteratedDeriv 4 (pi2Y C) s / 240) := by
  obtain ⟨h1, h2, -⟩ := pi2_trace h hU hs
  rw [deriv_deriv_pi2K h hU hs] at h2
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq]
  linear_combination (-1 / 30) * h2 - pi2Y C s / 15 * h1

/-- **The Hamiltonian** in terms of `y` and its derivatives. -/
theorem pi2_hamiltonian (hs : s ∈ U) : sqrtH C s = s * pi2Y C s - t * pi2Y C s ^ 2 / 2 +
    pi2Y C s ^ 4 / 24 + pi2Y C s * deriv (pi2Y C) s ^ 2 / 24 +
      deriv (pi2Y C) s * iteratedDeriv 3 (pi2Y C) s / 240 -
        iteratedDeriv 2 (pi2Y C) s ^ 2 / 480 := by
  obtain ⟨h1, h2, h3⟩ := pi2_trace h hU hs
  rw [deriv_pi2K h hU hs] at h3
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq]
  rw [h1] at h3 h2
  linear_combination h3 / 30 + pi2Y C s / 30 * h2

end

end RiemannHilbert
