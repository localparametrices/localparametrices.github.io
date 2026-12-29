module

public import LocalParametrices.Model.HardEdgePearceyOrigin
public import LocalParametrices.SpecialFunctions.HardEdgePearceyLaplace
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Chapter 22: the main theorem and its formulas

* `hpPsi_isSolution`: the explicit matrix solves the hard-edge Pearcey problem.
* `hpPsi_det`, `hp_unique`: its determinant is one, and it is the only solution.
* `hp_ode`, `hepV_ode`: the equation `ζ q''' + (2 - α) q'' + σ q' + q = 0`.
* `hpPsi_hasDerivAt`: the first order system, with trace zero.
* `det_hpPhi`: the Wronskian `W (p₀, p_u, p_l) = -i (2 π)^(3/2) e^(σ² / 2) ζ^(α - 2)`.
* `hpW_monodromy`, `det_sub_hpMonodromy`: the monodromy `J₁ J₂ J₃` and its eigenvalues.
* `hpPsi_schwarz`: Schwarz reflection.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

/-! ### Existence and uniqueness -/

/-- **The explicit matrix solves the hard-edge Pearcey model problem**, for all real `α`, `σ`. -/
theorem hpPsi_isSolution (α σ : ℝ) : (hpRHP α σ).IsSolution (hpPsi α σ) where
  differentiableOn := hpPsi_differentiableOn α σ
  hasJump := hpPsi_hasJump α σ
  localBehavior := hpPsi_localBehavior α σ
  isBigO := hpPsi_isBigO α σ

theorem hpPsi_det (α σ : ℝ) : ∀ z ∈ (hpRHP α σ).contourᶜ, (hpPsi α σ z).det = 1 :=
  (hp_admissible α σ).det_eq_one (hpPsi_isSolution α σ)

/-- **Uniqueness**: every solution is the explicit one. -/
theorem hp_unique {α σ : ℝ} {Ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (h : (hpRHP α σ).IsSolution Ψ) :
    ∀ z ∈ (hpRHP α σ).contourᶜ, Ψ z = hpPsi α σ z :=
  (hp_admissible α σ).unique h (hpPsi_isSolution α σ)

/-! ### The equation of third order -/

/-- The derivatives of a family with `d/dζ f_β = -f_{β - 1}`. -/
theorem iteratedDeriv_of_shift {f : ℝ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ β, ∀ z ∈ U, HasDerivAt (f β) (-f (β - 1) z) z) (n : ℕ) (β : ℝ) :
    ∀ z ∈ U, iteratedDeriv n (f β) z = (-1) ^ n * f (β - n) z := by
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    have h1 : iteratedDeriv n (f β) =ᶠ[𝓝 z] fun z ↦ (-1) ^ n * f (β - n) z := by
      filter_upwards [hU.mem_nhds hz] with w hw using ih w hw
    rw [iteratedDeriv_succ, h1.deriv_eq, ((h _ z hz).const_mul _).deriv, pow_succ,
      show β - ((n + 1 : ℕ) : ℝ) = β - n - 1 by push_cast; ring]
    ring

/-- **The hard-edge Pearcey equation** for the entire solutions `p_u` and `p_l`, that is for
`a = π i` and `a = -π i`. -/
theorem hepV_ode (α σ : ℝ) {a : ℂ} (ha : a.re = 0) (ha2 : exp (2 * a) = 1) (ζ : ℂ) :
    ζ * iteratedDeriv 3 (hepV α σ a) ζ + (2 - α) * iteratedDeriv 2 (hepV α σ a) ζ +
      σ * iteratedDeriv 1 (hepV α σ a) ζ + hepV α σ a ζ = 0 := by
  have h := iteratedDeriv_of_shift (f := fun β ↦ hepV β σ a) isOpen_univ
    fun β z _ ↦ hasDerivAt_hepV β σ ha ha2 z
  rw [h 3 α ζ trivial, h 2 α ζ trivial, h 1 α ζ trivial]
  have h1 := hepV_recurrence (α - 2) σ ha ha2 ζ
  rw [show α - 2 + 2 = α by ring, show α - 2 + 1 = α - 1 by ring,
    show α - 2 - 1 = α - 3 by ring] at h1
  push_cast at h1 ⊢
  linear_combination -h1

/-- The recessive solution `p₀` as a function of `ζ`. -/
noncomputable def hpRecessive (α σ : ℝ) (ζ : ℂ) : ℂ := hepP α σ (log ζ)

/-- The recessive solution as an integral over the positive half-line. -/
theorem hpRecessive_eq_integral (α σ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) : hpRecessive α σ ζ =
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1 : ℂ) * exp (-s ^ 2 / 2 + σ * s - ζ / s) :=
  hepP_log α σ hζ

theorem hasDerivAt_hpRecessive (α σ : ℝ) {ζ : ℂ} (h : ζ ∈ slitPlane) :
    HasDerivAt (hpRecessive α σ) (-hpRecessive (α - 1) σ ζ) ζ := by
  refine ((hasDerivAt_hepP α σ (log ζ)).comp ζ (hasDerivAt_log h)).congr_deriv ?_
  rw [exp_log (slitPlane_ne_zero h), hpRecessive]
  field_simp [slitPlane_ne_zero h]

/-- **The hard-edge Pearcey equation** for the recessive solution `p₀`. -/
theorem hp_ode (α σ : ℝ) {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    ζ * iteratedDeriv 3 (hpRecessive α σ) ζ + (2 - α) * iteratedDeriv 2 (hpRecessive α σ) ζ +
      σ * iteratedDeriv 1 (hpRecessive α σ) ζ + hpRecessive α σ ζ = 0 := by
  have h := iteratedDeriv_of_shift (f := fun β ↦ hpRecessive β σ) isOpen_slitPlane
    fun β z hz ↦ hasDerivAt_hpRecessive β σ hz
  rw [h 3 α ζ hζ, h 2 α ζ hζ, h 1 α ζ hζ]
  have h1 := hepP_recurrence (α - 2) σ (log ζ)
  rw [exp_log (slitPlane_ne_zero hζ), show α - 2 + 2 = α by ring,
    show α - 2 + 1 = α - 1 by ring, show α - 2 - 1 = α - 3 by ring] at h1
  simp only [hpRecessive]
  push_cast at h1 ⊢
  linear_combination -h1

/-! ### The system of first order -/

/-- The companion matrix of the equation. -/
noncomputable def hpCompanion (α σ : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(2 - α) / 3, ζ, 0; 0, (2 - α) / 3, ζ; -1, -σ, (2 - α) / 3 + (α - 2)]

theorem trace_hpCompanion (α σ : ℝ) (ζ : ℂ) : (hpCompanion α σ ζ).trace = 0 := by
  rw [Matrix.trace_fin_three]
  change (2 - (α : ℂ)) / 3 + (2 - α) / 3 + ((2 - α) / 3 + (α - 2)) = 0
  ring

theorem hasDerivAt_hpFactor (α σ : ℝ) (ℓ : ℂ) :
    HasDerivAt (hpFactor α σ) ((2 - α) / 3 * hpFactor α σ ℓ) ℓ := by
  have h1 := (((hasDerivAt_id' ℓ).const_mul ((2 - (α : ℂ)) / 3)).cexp).div_const
    (exp (-(I * π / 6)) * √(2 * π) * Real.exp (σ ^ 2 / 6))
  refine h1.congr_deriv ?_
  rw [hpFactor]; ring

/-- The system in the variable `ℓ = log ζ`. -/
theorem hasDerivAt_hpW (α σ : ℝ) (s : Fin 3) (ℓ : ℂ) :
    HasDerivAt (hpW α σ s) (hpCompanion α σ (exp ℓ) * hpW α σ s ℓ) ℓ := by
  refine hasDerivAt_matrix fun j k ↦ ?_
  have h1 := (hasDerivAt_hpFactor α σ ℓ).mul
    ((hasDerivAt_hpCol σ s k (α - (j : ℕ)) ℓ).const_mul ((-1) ^ (j : ℕ)))
  refine h1.congr_deriv ?_
  have h2 := hpCol_recurrence σ s k (α - 2) ℓ
  rw [show α - 2 + 2 = α by ring, show α - 2 + 1 = α - 1 by ring,
    show α - 2 - 1 = α - 3 by ring] at h2
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [hpW, Matrix.of_apply]
  fin_cases j
  · simp [hpCompanion]; ring
  · have e : α - 1 - 1 = α - 2 := by ring
    simp [hpCompanion, e]; ring
  · have e : α - 2 - 1 = α - 3 := by ring
    simp [hpCompanion, e]
    push_cast at h2
    linear_combination -hpFactor α σ ℓ * h2

/-- The logarithm of each sector. -/
theorem hasDerivAt_meijerLog {k : Fin 3} {z : ℂ} (hz0 : z ≠ 0)
    (hk : arg z ∈ Ioo (sectorLo (meijerAngle (π / 3)) k) (meijerAngle (π / 3) k)) :
    HasDerivAt (meijerLog k) z⁻¹ z ∧ exp (meijerLog k z) = z := by
  have hπ := hp_angle_pos
  have hπ' := hp_angle_lt
  have e2 : arg z ≠ 0 → HasDerivAt (fun z ↦ log (-z)) z⁻¹ z := fun h ↦ by
    refine ((hasDerivAt_log (neg_mem_slitPlane h)).comp z (hasDerivAt_neg z)).congr_deriv ?_
    rw [inv_neg]; ring
  obtain ⟨h3, h4⟩ := hk
  fin_cases k
  · change arg z < -(π / 3) at h4
    refine ⟨(e2 (by linarith)).sub_const _, ?_⟩
    change exp (log (-z) - π * I) = z
    rw [log_neg_of_neg (by linarith), exp_log hz0]
  · change arg z < π / 3 at h4
    exact ⟨hasDerivAt_log (mem_slitPlane_of_arg hz0 (by linarith)), exp_log hz0⟩
  · change π / 3 < arg z at h3
    refine ⟨(e2 (by linarith)).add_const _, ?_⟩
    change exp (log (-z) + π * I) = z
    rw [log_neg_of_pos hz0 (by linarith), exp_log hz0]

/-- **The first order system** `ζ Ψ' = C₀⁻¹ A(ζ) C₀ Ψ`. -/
theorem hpPsi_hasDerivAt (α σ : ℝ) {z : ℂ} (hz : z ∈ (hpRHP α σ).contourᶜ) :
    HasDerivAt (hpPsi α σ)
      (z⁻¹ • ((hpC0 α σ)⁻¹ * hpCompanion α σ z * hpC0 α σ * hpPsi α σ z)) z := by
  obtain ⟨hz0, k, hk⟩ := hp_isSectorAngles.exists_sector (fun _ ↦ rfl) hz
  have h2 := hpPsi_isSectorial α σ
  rw [h2 k z hz0 hk]
  have hlog := hasDerivAt_meijerLog hz0 hk
  have h3 := ((hasDerivAt_hpW α σ k (meijerLog k z)).scomp z hlog.1).const_mul (hpC0 α σ)⁻¹
  rw [hlog.2] at h3
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [hpPiece, Matrix.mul_smul]
    congr 1
    rw [Matrix.mul_assoc _ (hpC0 α σ), Matrix.mul_nonsing_inv_cancel_left _ _
      (isUnit_det_hpC0 α σ), Matrix.mul_assoc]
  · filter_upwards [eventually_arg_mem (hp_isSectorAngles.mem k).2 hz0 hk] with w hw
      using h2 k w hw.1 hw.2

/-! ### The Wronskian -/

/-- The Wronskian matrix of `p₀, p_u, p_l`, as a function of `ℓ = log ζ`. -/
noncomputable def hpPhi (α σ : ℝ) (ℓ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  .of fun j k ↦ (-1) ^ (j : ℕ) * hpCol σ 1 k (α - (j : ℕ)) ℓ

theorem hpW_eq_smul (α σ : ℝ) (ℓ : ℂ) : hpW α σ 1 ℓ = hpFactor α σ ℓ • hpPhi α σ ℓ := rfl

theorem det_hpW (α σ : ℝ) (ℓ : ℂ) : (hpW α σ 1 ℓ).det = 1 := by
  have h1 : Differentiable ℂ fun ℓ ↦ (hpW α σ 1 ℓ).det :=
    ModelRHP.differentiable_det.comp (differentiable_hpW α σ 1)
  have h2 : (fun ℓ ↦ (hpW α σ 1 ℓ).det) =ᶠ[𝓝 0] fun _ ↦ 1 := by
    have h3 : ∀ᶠ ℓ : ℂ in 𝓝 0, |ℓ.im| < π / 3 := by
      have : Tendsto (fun ℓ : ℂ ↦ |ℓ.im|) (𝓝 0) (𝓝 |(0 : ℂ).im|) :=
        (continuous_im.abs).tendsto 0
      rw [zero_im, abs_zero] at this
      exact this.eventually_lt_const hp_angle_pos
    filter_upwards [h3] with ℓ hℓ
    obtain ⟨h4, h5⟩ := abs_lt.1 hℓ
    have hl : log (exp ℓ) = ℓ := log_exp (by linarith [hp_angle_lt]) (by linarith [hp_angle_lt])
    have ha : arg (exp ℓ) = ℓ.im := by rw [← log_im, hl]
    have hs : exp ℓ ∈ sector (sectorLo (meijerAngle (π / 3)) 1) (meijerAngle (π / 3) 1) := by
      refine ⟨exp_ne_zero _, ?_⟩
      rw [ha]; exact ⟨h4, h5⟩
    have hc : exp ℓ ∈ (hpRHP α σ).contourᶜ := by
      refine (hp_isSectorAngles.mem_contour_compl fun _ ↦ rfl).2 ⟨exp_ne_zero _, fun k ↦ ?_⟩
      rw [ha]
      fin_cases k
      · exact h4.ne'
      · exact h5.ne
      · exact (h5.trans hp_angle_lt).ne
    have h6 := hpPsi_det α σ _ hc
    rw [hpPsi_eq hs, hl, Matrix.det_mul, Matrix.det_nonsing_inv, det_hpC0, Ring.inverse_one,
      one_mul] at h6
    exact h6
  have h3 := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0)
    (fun z _ ↦ h1.analyticAt z) (fun z _ ↦ analyticAt_const) h2
  exact congrFun h3 ℓ

/-- **The Wronskian** of `p₀, p_u, p_l`. -/
theorem det_hpPhi (α σ : ℝ) (ℓ : ℂ) : (hpPhi α σ ℓ).det =
    -(√(2 * π) ^ 3 * I * Real.exp (σ ^ 2 / 2) * exp ((α - 2) * ℓ)) := by
  have h1 := det_hpW α σ ℓ
  rw [hpW_eq_smul, Matrix.det_smul, Fintype.card_fin, hpFactor, div_pow, mul_pow, mul_pow,
    ← exp_natCast_mul, ← exp_natCast_mul, ← ofReal_pow (Real.exp _), ← Real.exp_natCast_mul,
    show ((3 : ℕ) : ℝ) * (σ ^ 2 / 6) = σ ^ 2 / 2 by push_cast; ring,
    show ((3 : ℕ) : ℂ) * ((2 - α) / 3 * ℓ) = -((α - 2) * ℓ) by push_cast; ring,
    show ((3 : ℕ) : ℂ) * -(I * π / 6) = -(π / 2 * I) by push_cast; ring, exp_neg, exp_neg,
    exp_pi_div_two_mul_I, inv_I] at h1
  have h2 := exp_ne_zero ((α - 2) * ℓ)
  have h3 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h4 : ((Real.exp (σ ^ 2 / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  field_simp at h1
  linear_combination -h1

/-! ### Monodromy -/

/-- **The monodromy**: continuation of the solution in `Ω₁` once around the origin, in the
negative direction, multiplies it by `J₁ J₂ J₃`. -/
theorem hpW_monodromy (α σ : ℝ) (ℓ : ℂ) :
    hpW α σ 1 (ℓ - 2 * π * I) = hpW α σ 1 ℓ * (hpJ1 * hpJ2 α * hpJ3) := by
  rw [hpW_J3, hpW_J2, sub_add_cancel, hpW_J1]
  simp only [Matrix.mul_assoc]

/-- **The eigenvalues of the monodromy** are `η, η, η exp (-2 π i α)`. -/
theorem det_sub_hpMonodromy (α : ℝ) (x : ℂ) :
    (Matrix.scalar (Fin 3) x - hpJ1 * hpJ2 α * hpJ3).det =
      (x - hpEta α) ^ 2 * (x - hpEta α * exp (-(2 * π * I * α))) := by
  set q := exp (-(2 * π * I * α))
  have h : hpJ1 * hpJ2 α * hpJ3 = hpEta α • !![q, 0, 0; -q, 1, 0; 1, 0, 1] := by
    rw [hpJ2, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hpJ1, hpJ3, Matrix.mul_apply, Fin.sum_univ_three, q]
  rw [h, Matrix.det_fin_three]
  simp [Matrix.scalar_apply]
  ring

/-! ### Schwarz reflection -/

theorem conj_hepN (β σ : ℝ) (a ℓ : ℂ) : conj (hepN β σ a ℓ) = hepN β σ (conj a) (conj ℓ) := by
  rw [hepN, map_neg, map_mul, conj_hepP, ← exp_conj, map_mul, conj_ofReal, map_sub, hepN]

theorem conj_hpFactor (α σ : ℝ) (ℓ : ℂ) :
    conj (hpFactor α σ ℓ) = exp (-(I * π / 3)) * hpFactor α σ (conj ℓ) := by
  have h1 : exp (-(I * π / 3)) = exp (-(I * π / 6)) / exp (I * π / 6) := by
    rw [← exp_sub]; congr 1; ring
  have h2 : conj (exp (-(I * π / 6))) = exp (I * π / 6) := by
    rw [← exp_conj]; congr 1
    simp only [map_neg, map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat]; ring
  have h3 : conj (exp ((2 - α) / 3 * ℓ)) = exp ((2 - α) / 3 * conj ℓ) := by
    rw [← exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_sub, conj_ofReal, map_ofNat]
  have h4 := exp_ne_zero (-(I * π / 6))
  have h5 := exp_ne_zero (I * π / 6)
  rw [hpFactor, hpFactor, map_div₀, map_mul, map_mul, conj_ofReal, conj_ofReal, h2, h3, h1]
  field_simp

/-- The exchange of the last two columns. -/
def hpSwap : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

theorem conj_hpW (α σ : ℝ) (s : Fin 3) (ℓ : ℂ) :
    (hpW α σ s ℓ).map conj = exp (-(I * π / 3)) • (hpW α σ s.rev (conj ℓ) * hpSwap) := by
  have ha : conj (π * I : ℂ) = -(π * I) := by simp
  have ha' : conj (-(π * I) : ℂ) = π * I := by simp
  have hs : ∀ n : ℕ, conj ((-1 : ℂ) ^ n) = (-1) ^ n := fun n ↦ by simp
  have p0 := fun β ↦ conj_hepP β σ ℓ
  have pu := fun β ↦ conj_hepV β σ (π * I) (exp ℓ)
  have pl := fun β ↦ conj_hepV β σ (-(π * I)) (exp ℓ)
  have n1 := fun β ↦ conj_hepN β σ (π * I) ℓ
  have n2 := fun β ↦ conj_hepN β σ (-(π * I)) ℓ
  simp only [ha, ha', ← exp_conj] at pu pl n1 n2
  have key : ∀ (s k : Fin 3) (β : ℝ), conj (hpCol σ s k β ℓ) =
      hpCol σ s.rev (![0, 2, 1] k) β (conj ℓ) := by
    intro s k β
    fin_cases s <;> fin_cases k
    · exact p0 β
    · exact pu β
    · exact n2 β
    · exact p0 β
    · exact pu β
    · exact pl β
    · exact p0 β
    · exact n1 β
    · exact pl β
  have hsw : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (j k : Fin 3),
      (M * hpSwap) j k = M j (![0, 2, 1] k) := fun M j k ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases k <;> simp [hpSwap]
  ext j k
  rw [Matrix.map_apply, Matrix.smul_apply, hsw, hpW, hpW, Matrix.of_apply, Matrix.of_apply,
    map_mul, map_mul, hs, conj_hpFactor, key, smul_eq_mul, mul_assoc]

theorem conj_hpC0 (α σ : ℝ) : (hpC0 α σ).map conj = hpC0 α σ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hpC0, hepD1, hepD2, map_ofNat]

/-- **Schwarz reflection.** -/
theorem hpPsi_schwarz (α σ : ℝ) {ζ : ℂ} (hζ : ζ ∈ (hpRHP α σ).contourᶜ) :
    (hpPsi α σ (conj ζ)).map conj = exp (-(I * π / 3)) • (hpPsi α σ ζ * hpSwap) := by
  obtain ⟨hz0, k, hk⟩ := hp_isSectorAngles.exists_sector (fun _ ↦ rfl) hζ
  have h0 := hp_angle_pos
  have h1 := hp_angle_lt
  have hpi : arg ζ ≠ π := (hk.2.trans_le (hp_isSectorAngles.mem k).2).ne
  have ha : arg (conj ζ) = -arg ζ := by rw [arg_conj, ite_eq_right hpi]
  have hk' : conj ζ ∈ sector (sectorLo (meijerAngle (π / 3)) k.rev)
      (meijerAngle (π / 3) k.rev) := by
    refine ⟨(map_ne_zero _).2 hz0, ?_⟩
    rw [ha]
    obtain ⟨h2, h3⟩ := hk
    have h4 := neg_pi_lt_arg ζ
    have h5 := lt_of_le_of_ne (arg_le_pi ζ) hpi
    fin_cases k
    · change arg ζ < -(π / 3) at h3
      change π / 3 < -arg ζ ∧ -arg ζ < π
      constructor <;> linarith
    · change -(π / 3) < arg ζ at h2
      change arg ζ < π / 3 at h3
      change -(π / 3) < -arg ζ ∧ -arg ζ < π / 3
      constructor <;> linarith
    · change π / 3 < arg ζ at h2
      change -π < -arg ζ ∧ -arg ζ < -(π / 3)
      constructor <;> linarith
  have hC : ((hpC0 α σ)⁻¹).map conj = (hpC0 α σ)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    conv_lhs => rw [← conj_hpC0 α σ]
    rw [← Matrix.map_mul, conj_hpC0, Matrix.nonsing_inv_mul _ (isUnit_det_hpC0 α σ)]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [hpPsi_eq hk', hpPsi_eq ⟨hz0, hk⟩, Matrix.map_mul, hC, conj_hpW, Fin.rev_rev,
    log_conj _ hpi, conj_conj, Matrix.mul_smul, Matrix.mul_assoc]

end RiemannHilbert
