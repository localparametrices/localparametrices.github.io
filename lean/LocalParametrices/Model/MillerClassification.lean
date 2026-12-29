module

public import LocalParametrices.Model.MillerSolution

/-!
# Chapter 10: for which parameters is the problem solvable?

* `exists_millerCoeff`: outside two exceptional families, the coefficients `r`, `s` exist.
* `miller_solvable_iff`: the problem has a solution if and only if the parameters are not in one of
  the two exceptional families. This is the complete classification of the chapter.
* `millerP_rescale`, `millerP_neg`: rescaling of the parameters and parity.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

variable {p τp τm r s ξ : ℂ}

/-! ### The connection coefficients exist -/

theorem fin_two_congr {a b c d a' b' c' d' : ℂ} (h₁ : a = a') (h₂ : b = b') (h₃ : c = c')
    (h₄ : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by rw [h₁, h₂, h₃, h₄]

theorem inv_Gamma_mul_inv_Gamma (z : ℂ) :
    (Gamma (1 + z))⁻¹ * (Gamma (1 - z))⁻¹ * (π * z) = sin (π * z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := congrArg (·⁻¹) (Gamma_mul_Gamma_one_sub z)
  have h2 := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z
  simp only [mul_inv, inv_div] at h1
  rw [h2, add_comm z 1] at h1
  field_simp at h1 ⊢
  linear_combination h1

private theorem inv_Gamma_aux (p : ℂ) : (Gamma (1 + I * p))⁻¹ * (Gamma (1 - I * p))⁻¹ *
    (2 * π * p) * exp (π * p / 4) ^ 4 = exp (π * p / 4) ^ 8 - 1 := by
  have h := inv_Gamma_mul_inv_Gamma (I * p)
  have e1 : exp (-(π * (I * p)) * I) = exp (π * p / 4) ^ 4 := by
    rw [← exp_natCast_mul]; congr 1; push_cast; linear_combination -π * p * I_sq
  have e2 : exp (π * (I * p) * I) = (exp (π * p / 4) ^ 4)⁻¹ := (exp_connection p).1
  rw [sin, e1, e2] at h
  have hq := exp_ne_zero (π * p / 4)
  generalize (Gamma (1 + I * p))⁻¹ * (Gamma (1 - I * p))⁻¹ = G at h ⊢
  field_simp at h
  linear_combination h

theorem exp_two_pi (p : ℂ) : exp (2 * π * p) = exp (π * p / 4) ^ 8 := by
  rw [← exp_natCast_mul]; congr 1; push_cast; ring

private theorem inv_Gamma_pos (p : ℂ) : (Gamma (I * p))⁻¹ = I * p * (Gamma (1 + I * p))⁻¹ := by
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, add_comm]

private theorem inv_Gamma_neg (p : ℂ) :
    (Gamma (-(I * p)))⁻¹ = -(I * p) * (Gamma (1 - I * p))⁻¹ := by
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]; congr 3; ring

/-- The coefficients when `τ₊ ≠ 0`. -/
theorem millerCoeff_of_plus (hc : τp * τm = exp (2 * π * p) - 1) (hτ : τp ≠ 0)
    (hp : Gamma (1 + I * p) ≠ 0) : ∃ r s, MillerCoeff p τp τm r s := by
  obtain ⟨d1, -, d3⟩ := two_cpow_facts p
  obtain ⟨e1, e2, e3⟩ := exp_coeff p
  have hT : (2 : ℂ) ^ (I * p / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hq := exp_ne_zero (π * p / 4)
  have hω0 := exp_ne_zero (π / 4 * I)
  have hω := exp_quarter_sq
  have hπ := sqrt_pi_ne_zero
  have hππ := sqrt_pi_mul_self
  have hG := inv_Gamma_aux p
  rw [exp_two_pi] at hc
  have hIs := I_sq
  set s := exp (π / 4 * I) / √π * τp * Gamma (1 + I * p) * (exp (π * p / 4) ^ 2)⁻¹ *
    ((2 ^ (I * p / 2)) ^ 2)⁻¹ with hs
  have hs0 : s ≠ 0 := by positivity
  refine ⟨-2 * p / s, s, by rw [exp_two_pi]; exact hc, by field_simp, ?_, ?_, ?_, ?_⟩
  · rw [e1, e2, d1, hs]
    generalize exp (π / 4 * I) = ω at hω hω0 ⊢
    generalize exp (π * p / 4) = q at hq hc hG ⊢
    generalize (Gamma (1 - I * p))⁻¹ = G' at hG ⊢
    generalize Gamma (1 + I * p) = G at hG hp ⊢
    field_simp at hG ⊢
    linear_combination -hG - 2 * G' * p * q ^ 4 * hππ - G * I * ω ^ 2 * hc -
      G * (q ^ 8 - 1) * (I * hω + I_sq)
  · rw [inv_Gamma_pos, e3, d1, hs]
    generalize exp (π / 4 * I) = ω at hω hω0 ⊢
    generalize exp (π * p / 4) = q at hq hc hG ⊢
    generalize Gamma (1 + I * p) = G at hG hp ⊢
    field_simp
    linear_combination -p * (I * hω + I_sq)
  · rw [e2, d3, hs]
    field_simp
  · rw [inv_Gamma_neg, e1, e3, d3, hs]
    generalize exp (π / 4 * I) = ω at hω hω0 ⊢
    generalize exp (π * p / 4) = q at hq hc hG ⊢
    generalize (Gamma (1 - I * p))⁻¹ = G' at hG ⊢
    generalize Gamma (1 + I * p) = G at hG hp ⊢
    field_simp at hG ⊢
    linear_combination G * hc - hG - 2 * G' * p * q ^ 4 * hππ +
      2 * G' * p * q ^ 4 * √π ^ 2 * I_sq

/-- The coefficients when `τ₋ ≠ 0`. -/
theorem millerCoeff_of_minus (hc : τp * τm = exp (2 * π * p) - 1) (hτ : τm ≠ 0)
    (hp : Gamma (1 - I * p) ≠ 0) : ∃ r s, MillerCoeff p τp τm r s := by
  obtain ⟨d1, -, d3⟩ := two_cpow_facts p
  obtain ⟨e1, e2, e3⟩ := exp_coeff p
  have hT : (2 : ℂ) ^ (I * p / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hq := exp_ne_zero (π * p / 4)
  have hω0 := exp_ne_zero (π / 4 * I)
  have hω := exp_quarter_sq
  have hπ := sqrt_pi_ne_zero
  have hππ := sqrt_pi_mul_self
  have hG := inv_Gamma_aux p
  rw [exp_two_pi] at hc
  have hIs := I_sq
  have hI := I_ne_zero
  set r := I * exp (π / 4 * I) / √π * τm * Gamma (1 - I * p) * (exp (π * p / 4) ^ 2)⁻¹ *
    (2 ^ (I * p / 2)) ^ 2 with hr
  have hr0 : r ≠ 0 := by positivity
  refine ⟨r, -2 * p / r, by rw [exp_two_pi]; exact hc, by field_simp, ?_, ?_, ?_, ?_⟩
  · rw [e1, e2, d1, hr]
    field_simp
  · rw [inv_Gamma_pos, e3, d1, hr]
    generalize exp (π / 4 * I) = ω at hω hω0 ⊢
    generalize exp (π * p / 4) = q at hq hc hG ⊢
    generalize (Gamma (1 + I * p))⁻¹ = G' at hG ⊢
    generalize Gamma (1 - I * p) = G at hG hp ⊢
    field_simp at hG ⊢
    linear_combination G * hc - hG - 2 * G' * p * q ^ 4 * hππ
  · rw [e2, d3, hr]
    generalize exp (π / 4 * I) = ω at hω hω0 ⊢
    generalize exp (π * p / 4) = q at hq hc hG ⊢
    generalize (Gamma (1 + I * p))⁻¹ = G' at hG ⊢
    generalize Gamma (1 - I * p) = G at hG hp ⊢
    field_simp at hG ⊢
    linear_combination -hG - 2 * G' * p * q ^ 4 * hππ - G * I * ω ^ 2 * hc -
      G * (q ^ 8 - 1) * (I * hω + I_sq)
  · rw [inv_Gamma_neg, e1, e3, d3, hr]
    generalize exp (π / 4 * I) = ω at hω hω0 ⊢
    generalize exp (π * p / 4) = q at hq hc hG ⊢
    generalize Gamma (1 - I * p) = G at hG hp ⊢
    field_simp
    linear_combination p * I ^ 2 * (I * hω + I_sq) - p * I_sq

/-- The two exceptional families: `p = i m` with `τ₋ = 0`, and `p = -i m` with `τ₊ = 0`, where
`m = 1, 2, 3, …`. -/
def MillerExceptional (p τp τm : ℂ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ((p = m * I ∧ τm = 0) ∨ (p = -(m * I) ∧ τp = 0))

private theorem exists_int_of_exp (h : exp (2 * π * p) = 1) : ∃ n : ℤ, p = n * I := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact mul_left_cancel₀ hπ (by linear_combination hn)

private theorem Gamma_plus (hp : ∀ m : ℕ, 1 ≤ m → p ≠ m * I) : Gamma (1 + I * p) ≠ 0 :=
  Gamma_ne_zero fun m h ↦ hp (m + 1) (by omega) (by
    push_cast; linear_combination (-I) * h + p * I_sq)

private theorem Gamma_minus (hp : ∀ m : ℕ, 1 ≤ m → p ≠ -(m * I)) : Gamma (1 - I * p) ≠ 0 :=
  Gamma_ne_zero fun m h ↦ hp (m + 1) (by omega) (by
    push_cast; linear_combination I * h + p * I_sq)

/-- Outside the exceptional families the connection coefficients exist. -/
theorem exists_millerCoeff (hc : τp * τm = exp (2 * π * p) - 1)
    (h : ¬ MillerExceptional p τp τm) : ∃ r s, MillerCoeff p τp τm r s := by
  have hI := I_ne_zero
  by_cases hp : τp = 0
  · by_cases hm : τm = 0
    · -- both vanish, hence `p = 0`
      obtain ⟨n, rfl⟩ := exists_int_of_exp (p := p) (by rw [hp] at hc; linear_combination -hc)
      have h0 : n = 0 := by
        by_contra hn
        refine h ⟨n.natAbs, by omega, ?_⟩
        rcases le_total 0 n with h1 | h1
        · left
          exact ⟨by rw [Nat.cast_natAbs, abs_of_nonneg h1], hm⟩
        · right
          exact ⟨by rw [Nat.cast_natAbs, abs_of_nonpos h1]; push_cast; ring, hp⟩
      subst h0 hp hm
      exact ⟨0, 0, by simp, by simp, by simp, by simp, by simp, by simp⟩
    · refine millerCoeff_of_minus hc hm (Gamma_minus fun m hm' e ↦ h ⟨m, hm', .inr ⟨e, hp⟩⟩)
  · by_cases hm : τm = 0
    · exact millerCoeff_of_plus hc hp (Gamma_plus fun m hm' e ↦ h ⟨m, hm', .inl ⟨e, hm⟩⟩)
    · refine millerCoeff_of_plus hc hp (Gamma_plus fun m hm' e ↦ ?_)
      have : exp (2 * π * p) = 1 := exp_eq_one_iff.2 ⟨m, by rw [e]; push_cast; ring⟩
      rw [this, sub_self] at hc
      exact (mul_ne_zero hp hm) hc

/-! ### No solution in the exceptional families -/

private theorem tendsto_atInfinity (p τp τm : ℂ) :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) atTop (millerRHP p τp τm).atInfinity := by
  have hπ := Real.pi_pos
  refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
  · simpa using tendsto_abs_atTop_atTop
  filter_upwards [eventually_gt_atTop 0] with x hx
  refine (millerAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).2
    ⟨ofReal_ne_zero.2 hx.ne', fun k ↦ ?_⟩
  rw [arg_ofReal_of_nonneg hx.le]
  fin_cases k
  · change (0 : ℝ) ≠ -(3 * π / 4); linarith
  · change (0 : ℝ) ≠ -(π / 4); linarith
  · change (0 : ℝ) ≠ π / 4; linarith
  · change (0 : ℝ) ≠ 3 * π / 4; linarith
  · exact hπ.ne

/-- An entry without jumps which is bounded at the origin and tends to `0` at infinity cannot have
a multiple which tends to `1`. -/
private theorem no_entry {P : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (millerRHP p τp τm).IsLimitSolution P) (i : Fin 2) {m : ℕ} (hm : 1 ≤ m)
    (hj : ∀ k z (A : Matrix (Fin 2) (Fin 2) ℂ), (A * (millerJumpData p τp τm).jump k z) i i = A i i)
    (h1 : Tendsto (fun z ↦ P z i i * z ^ m) (millerRHP p τp τm).atInfinity (𝓝 1)) : False := by
  set D := millerRHP p τp τm with hD
  have hR := millerRHP_admissible p τp τm
  have hl : D.atInfinity ≤ cobounded ℂ := inf_le_left
  have hne : ∀ᶠ z in D.atInfinity, z ≠ 0 := (eventually_ne_cobounded (0 : ℂ)).filter_mono hl
  have hent : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A i i := by fun_prop
  have h2 : Tendsto (fun z : ℂ ↦ (z ^ m)⁻¹) D.atInfinity (𝓝 0) :=
    (tendsto_inv₀_cobounded.comp (tendsto_pow_cobounded_cobounded (by omega))).mono_left hl
  have h3 : Tendsto (fun z ↦ P z i i) D.atInfinity (𝓝 0) := by
    have := h1.mul h2
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hne] with z hz
    field_simp
  have hpl := D.isPiecewiseLinear hR.disjoint
  have h4 : ∀ z ∈ D.contourᶜ, P z i i = 0 := by
    refine eq_const_of_noJump hpl (Φ := fun z ↦ P z i i) (fun z hz ↦ ?_) (fun z hz ↦ ?_) ?_ h3
    · exact differentiableWithinAt_pi.1 (differentiableWithinAt_pi.1 (h.differentiableOn z hz) i) i
    · obtain ⟨k, hk⟩ := D.exists_mem_carrier hz
      obtain ⟨A, hA, hA'⟩ := h.hasJump k z hk hz.2
      refine ⟨A i i, D.tendsto_of_left_right hk ((hent.tendsto _).comp hA) ?_⟩
      have := (hent.tendsto _).comp hA'
      rwa [show (A * D.jump k z) i i = A i i from hj k z A] at this
    · rintro _ ⟨k, rfl⟩
      have : (𝓝[D.contourᶜ] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hpl.dense_compl 0)
      change HasWeakSingularity (fun z ↦ P z i i) D.contour 0
      exact HasWeakSingularity.of_isBigO_one (hpl.subset ⟨k, rfl⟩)
        (isBigO_entry (g := fun _ ↦ 1) h.localBehavior i i)
  have h5 : Tendsto (fun z ↦ P z i i * z ^ m) D.atInfinity (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    rw [h4 z hz, zero_mul]
  have : D.atInfinity.NeBot := (tendsto_atInfinity p τp τm).neBot
  exact zero_ne_one (tendsto_nhds_unique h5 h1)

/-- **No solution** in the exceptional families. -/
theorem miller_not_solvable (h : MillerExceptional p τp τm) (P : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ (millerRHP p τp τm).IsLimitSolution P := by
  intro hP
  have hl : (millerRHP p τp τm).atInfinity ≤ cobounded ℂ := inf_le_left
  have hne := (eventually_ne_cobounded (0 : ℂ)).filter_mono hl
  obtain ⟨m, hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · have he : exp (2 * π * (m * I)) = 1 := exp_eq_one_iff.2 ⟨m, by push_cast; ring⟩
    refine no_entry hP 1 hm (fun k z A ↦ ?_) ?_
    · fin_cases k <;> simp [millerJumpData, Matrix.mul_apply, he]
    · have := ((by fun_prop : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 1).tendsto _).comp
        hP.tendsto
      rw [Matrix.one_apply_eq] at this
      refine this.congr' ?_
      filter_upwards [hne] with z hz
      change (P z * (millerRight _ z)⁻¹) 1 1 = _
      rw [millerRight_inv hz, show -(I * (m * I)) = (m : ℂ) by linear_combination -(m : ℂ) * I_sq,
        cpow_natCast]
      simp [Matrix.mul_apply]
  · have he : exp (-(2 * π * -(m * I))) = 1 := exp_eq_one_iff.2 ⟨m, by push_cast; ring⟩
    refine no_entry hP 0 hm (fun k z A ↦ ?_) ?_
    · fin_cases k <;> simp [millerJumpData, Matrix.mul_apply, he, -mul_neg, -neg_mul]
    · have := ((by fun_prop : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0).tendsto _).comp
        hP.tendsto
      rw [Matrix.one_apply_eq] at this
      refine this.congr' ?_
      filter_upwards [hne] with z hz
      change (P z * (millerRight _ z)⁻¹) 0 0 = _
      rw [millerRight_inv hz, show I * -(m * I) = (m : ℂ) by linear_combination -(m : ℂ) * I_sq,
        cpow_natCast]
      simp [Matrix.mul_apply]

/-- **The complete classification.** When `τ₊ τ₋ = exp (2πp) - 1`, the problem has a solution if and
only if the parameters do not belong to one of the two exceptional families. -/
theorem miller_solvable_iff (hc : τp * τm = exp (2 * π * p) - 1) :
    (∃ P, (millerRHP p τp τm).IsLimitSolution P) ↔ ¬ MillerExceptional p τp τm := by
  refine ⟨fun ⟨P, hP⟩ h ↦ miller_not_solvable h P hP, fun h ↦ ?_⟩
  obtain ⟨r, s, hrs⟩ := exists_millerCoeff hc h
  exact ⟨_, (miller_existsUnique hrs).1⟩

/-! ### Closed formulas for the coefficients -/

namespace MillerCoeff

theorem r_eq (h : MillerCoeff p τp τm r s) (hp : Gamma (1 - I * p) ≠ 0) :
    r = exp (3 * π / 4 * I) / √π * τm * Gamma (1 - I * p) * exp (-(π * p / 2)) * 2 ^ (I * p) := by
  have := h.r_minus
  have hπ := sqrt_pi_ne_zero
  field_simp at this ⊢
  linear_combination this

theorem s_eq (h : MillerCoeff p τp τm r s) (hp : Gamma (1 + I * p) ≠ 0) :
    s = exp (π / 4 * I) / √π * τp * Gamma (1 + I * p) * exp (-(π * p / 2)) * 2 ^ (-(I * p)) := by
  have := h.s_plus
  have hπ := sqrt_pi_ne_zero
  field_simp at this ⊢
  linear_combination this

/-- Rescaling of the parameters. -/
theorem rescale (h : MillerCoeff p τp τm r s) {κ : ℂ} (hκ : κ ≠ 0) :
    MillerCoeff p ((κ ^ 2)⁻¹ * τp) (κ ^ 2 * τm) (κ ^ 2 * r) ((κ ^ 2)⁻¹ * s) where
  compat := by rw [← h.compat]; field_simp
  mul_eq := by rw [← h.mul_eq]; field_simp
  r_minus := by linear_combination κ ^ 2 * h.r_minus
  r_plus := by rw [← h.r_plus]; field_simp
  s_plus := by linear_combination (κ ^ 2)⁻¹ * h.s_plus
  s_minus := by rw [← h.s_minus]; field_simp

end MillerCoeff

/-! ### Symmetries -/

/-- **Rescaling** `κ^σ₃ P κ^(-σ₃)`. -/
theorem millerP_rescale (p r s : ℂ) {κ : ℂ} (hκ : κ ≠ 0) (ξ : ℂ) :
    !![κ, 0; 0, κ⁻¹] * millerP p r s ξ * !![κ⁻¹, 0; 0, κ] =
      millerP p (κ ^ 2 * r) ((κ ^ 2)⁻¹ * s) ξ := by
  have key : ∀ γ₁ γ₂ : ℝ, !![κ, 0; 0, κ⁻¹] * millerMat p r s γ₁ γ₂ ξ * !![κ⁻¹, 0; 0, κ] =
      millerMat p (κ ^ 2 * r) ((κ ^ 2)⁻¹ * s) γ₁ γ₂ ξ := by
    intro γ₁ γ₂
    ext i j
    fin_cases i <;> fin_cases j <;> simp [millerMat, millerU, millerV] <;> field_simp
  simp only [millerP, onSheets]
  split_ifs <;> exact key _ _

/-- **Parity** `σ₃ P(-ξ) σ₃ = P(ξ) exp (∓πp σ₃)`, in the upper half-plane. The case of the lower
half-plane is obtained by replacing `ξ` by `-ξ`. -/
theorem millerP_neg (p r s : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (hc : ξ ∈ (millerJumpData p τp τm).contourᶜ) : millerP p r s (-ξ) =
      !![1, 0; 0, -1] * millerP p r s ξ * !![exp (-(π * p)), 0; 0, -exp (π * p)] := by
  have hπ := Real.pi_pos
  have key : ∀ γ₁ γ₂ δ₁ δ₂ : ℝ, δ₁ = γ₁ - π → δ₂ = γ₂ - π → millerMat p r s γ₁ γ₂ (-ξ) =
      !![1, 0; 0, -1] * millerMat p r s δ₁ δ₂ ξ * !![exp (-(π * p)), 0; 0, -exp (π * p)] := by
    rintro γ₁ γ₂ _ _ rfl rfl
    have e1 : ∀ γ : ℝ, exp (γ * I) = -exp ((γ - π : ℝ) * I) := fun γ ↦ by
      rw [← neg_one_mul, ← exp_pi_mul_I, ← exp_add]; congr 1; push_cast; ring
    have e2 : ∀ γ : ℝ, exp (γ * (I * p) * I) =
        exp ((γ - π : ℝ) * (I * p) * I) * exp (-(π * p)) := fun γ ↦ by
      rw [← exp_add]; congr 1; push_cast; linear_combination π * p * I_sq
    have e3 : ∀ γ : ℝ, exp (γ * -(I * p) * I) =
        exp ((γ - π : ℝ) * -(I * p) * I) * exp (π * p) := fun γ ↦ by
      rw [← exp_add]; congr 1; push_cast; linear_combination -(π * p) * I_sq
    have e4 : ∀ x : ℂ, -x * -ξ = x * ξ := fun x ↦ by ring
    simp only [millerMat, millerU, millerV, e1 γ₁, e1 γ₂, e2 γ₁, e3 γ₂, e4, Matrix.mul_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine fin_two_congr ?_ ?_ ?_ ?_ <;> ring
  obtain ⟨γ₁, γ₂, h1, h2⟩ := onSheets_neg (millerMat p r s) (millerMat p r s) hξ
    ((millerAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).1 hc).2
  rw [millerP, millerP, h1, h2]
  exact key _ _ _ _ rfl rfl

/-- **Schwarz reflection** for arbitrary parameters. -/
theorem millerP_conj (p r s : ℂ) {ξ : ℂ} (hc : ξ ∈ (millerJumpData p τp τm).contourᶜ) :
    (millerP p r s (conj ξ)).map (starRingEnd ℂ) =
      !![0, 1; 1, 0] * millerP (conj p) (conj s) (conj r) ξ * !![0, 1; 1, 0] := by
  have hπ := Real.pi_pos
  have key : ∀ γ₁ γ₂ δ₁ δ₂ : ℝ, δ₁ = -γ₂ → δ₂ = -γ₁ →
      (millerMat p r s γ₁ γ₂ (conj ξ)).map (starRingEnd ℂ) =
        !![0, 1; 1, 0] * millerMat (conj p) (conj s) (conj r) δ₁ δ₂ ξ * !![0, 1; 1, 0] := by
    rintro γ₁ γ₂ _ _ rfl rfl
    have e0 : ∀ (a : ℂ) (γ : ℝ), conj (weberH a (√2 * (exp (γ * I) * conj ξ))) =
        weberH (conj a) (√2 * (exp ((-γ : ℝ) * I) * ξ)) := fun a γ ↦ by
      rw [← weberH_conj]
      congr 2
      simp [← exp_conj, conj_ofReal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [millerMat, millerU, millerV, e0, conj_two_cpow, ← exp_conj, conj_ofReal, map_ofNat,
        neg_div, sub_eq_add_neg]
  obtain ⟨γ₁, γ₂, h1, h2⟩ := onSheets_conj (millerMat (conj p) (conj s) (conj r)) (millerMat p r s)
    ((millerAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).1 hc).2
  rw [millerP, millerP, h1, h2]
  exact key _ _ _ _ (neg_neg _).symm (neg_neg _).symm

theorem Gamma_real_ne_zero (p : ℝ) : Gamma (1 + I * p) ≠ 0 ∧ Gamma (1 - I * p) ≠ 0 := by
  constructor <;> refine Gamma_ne_zero_of_re_pos ?_ <;> simp

private theorem conj_r {p : ℝ} (h : MillerCoeff p τp τm r s) :
    conj r * τp = -(s * conj τm) := by
  have e : exp (-(3 * π / 4 * I)) = -exp (π / 4 * I) := by
    rw [← exp_angles.2.2.2.1]; congr 1; push_cast; ring
  rw [h.r_eq (Gamma_real_ne_zero p).2, h.s_eq (Gamma_real_ne_zero p).1]
  simp only [map_mul, map_div₀, conj_ofReal, ← exp_conj, ← Gamma_conj, map_sub, map_one, conj_I,
    map_neg, map_ofNat, conj_two_cpow]
  rw [show 3 * (π : ℂ) / 4 * -I = -(3 * π / 4 * I) by ring, e,
    show 1 - -I * (p : ℂ) = 1 + I * p by ring, show -I * (p : ℂ) = -(I * p) by ring]
  ring

/-- **The focusing symmetry**: `p` real and `τ₊` the conjugate of `τ₋`. -/
theorem miller_focusing {p : ℝ} (h : MillerCoeff p τp τm r s) (hτ : τp = conj τm) (hm : τm ≠ 0) :
    s = -conj r := by
  have := conj_r h
  have h0 : conj τm ≠ 0 := by simpa using hm
  rw [hτ] at this
  exact mul_right_cancel₀ h0 (by linear_combination this)

/-- **The defocusing symmetry**: `p` real and `τ₊` minus the conjugate of `τ₋`. -/
theorem miller_defocusing {p : ℝ} (h : MillerCoeff p τp τm r s) (hτ : τp = -conj τm)
    (hm : τm ≠ 0) : s = conj r := by
  have := conj_r h
  have h0 : conj τm ≠ 0 := by simpa using hm
  rw [hτ] at this
  exact mul_right_cancel₀ h0 (by linear_combination this)

/-! ### The solution in terms of Weber's function `U` -/

/-- **The printed formula** for `Q`, with `a = 1/2 - i p`, on given sheets. -/
theorem millerQ_eq_parabolicU {γ₁ γ₂ : ℝ} (h₁ : exp (γ₁ * I) ^ 2 = I) (h₂ : exp (γ₂ * I) ^ 2 = -I)
    (p r s ξ : ℂ) : millerQ p r s γ₁ γ₂ ξ =
      !![2 ^ (I * p / 2) * exp (γ₁ * (I * p) * I) *
          parabolicU (-(1 / 2 - I * p)) (√2 * (exp (γ₁ * I) * ξ)),
        -(I * r / 2) * (√2 * exp (γ₂ * I)) * (2 ^ (-(I * p / 2)) * exp (γ₂ * -(I * p) * I)) *
          parabolicU (1 / 2 - I * p) (√2 * (exp (γ₂ * I) * ξ));
        I * s / 2 * (√2 * exp (γ₁ * I)) * (2 ^ (I * p / 2) * exp (γ₁ * (I * p) * I)) *
          parabolicU (1 - (1 / 2 - I * p)) (√2 * (exp (γ₁ * I) * ξ)),
        2 ^ (-(I * p / 2)) * exp (γ₂ * -(I * p) * I) *
          parabolicU (1 / 2 - I * p - 1) (√2 * (exp (γ₂ * I) * ξ))] := by
  have hs := sqrt_two_mul_self'
  have z1 : -((√2 : ℂ) * (exp (γ₁ * I) * ξ)) ^ 2 / 4 = -(I * ξ ^ 2 / 2) := by
    linear_combination (-(exp (γ₁ * I) ^ 2 * ξ ^ 2 / 4)) * hs - ξ ^ 2 / 2 * h₁
  have z2 : -((√2 : ℂ) * (exp (γ₂ * I) * ξ)) ^ 2 / 4 = I * ξ ^ 2 / 2 := by
    linear_combination (-(exp (γ₂ * I) ^ 2 * ξ ^ 2 / 4)) * hs - ξ ^ 2 / 2 * h₂
  simp only [parabolicU, z1, z2]
  rw [show -(1 / 2 - I * p) + 1 / 2 = I * p by ring,
    show 1 / 2 - I * p + 1 / 2 = 1 - I * p by ring,
    show 1 - (1 / 2 - I * p) + 1 / 2 = 1 + I * p by ring,
    show 1 / 2 - I * p - 1 + 1 / 2 = -(I * p) by ring]
  simp only [millerQ, millerMat, millerU, millerV, Matrix.mul_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine fin_two_congr ?_ ?_ ?_ ?_ <;> ring

/-- **The cyclic relation** between the jumps. -/
theorem miller_cyclic (hc : τp * τm = exp (2 * π * p) - 1) (ξ : ℂ) :
    let J := (millerJumpData p τp τm).jump
    J 2 ξ * J 3 ξ * J 4 ξ * J 0 ξ * J 1 ξ = 1 := by
  have e3 : exp (-(2 * π * p)) * exp (2 * π * p) = 1 := by rw [← exp_add]; simp
  have e4 : exp (I * ξ ^ 2) * exp (-(I * ξ ^ 2)) = 1 := by rw [← exp_add]; simp
  change !![1, 0; τp * exp (I * ξ ^ 2), 1] *
    !![1, -τm * exp (-(2 * π * p)) * exp (-(I * ξ ^ 2)); 0, 1] *
    !![exp (-(2 * π * p)), 0; 0, exp (2 * π * p)] *
    !![1, 0; -τp * exp (-(2 * π * p)) * exp (I * ξ ^ 2), 1] *
    !![1, τm * exp (-(I * ξ ^ 2)); 0, 1] = 1
  generalize exp (I * ξ ^ 2) = E at e4 ⊢
  generalize exp (-(I * ξ ^ 2)) = F at e4 ⊢
  generalize exp (-(2 * π * p)) = f at e3 ⊢
  generalize exp (2 * π * p) = e at hc e3 ⊢
  simp only [Matrix.mul_fin_two, Matrix.one_fin_two]
  refine fin_two_congr ?_ ?_ ?_ ?_
  · linear_combination f ^ 2 * e * τp * τm * e4 + f * τp * τm * e3 + f * hc + e3
  · linear_combination τm * F * (f ^ 2 * e * τp * τm * e4 + f * τp * τm * e3 + f * hc)
  · linear_combination τp * E * (f ^ 2 * e * τp * τm * e4 + f * τp * τm * e3 + f * hc)
  · linear_combination (τp * τm * f - 2 * (τp * τm) * f * e +
      (τp * τm) ^ 2 * f ^ 2 * e * (E * F + 1)) * e4 + ((τp * τm) ^ 2 * f - τp * τm) * e3 +
      (τp * τm * f - 1) * hc

end RiemannHilbert
