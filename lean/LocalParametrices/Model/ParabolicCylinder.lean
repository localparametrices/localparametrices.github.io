module

public import LocalParametrices.Model.MillerClassification

/-!
# Chapter 3: the parabolic cylinder parametrix

The problem of chapter 3 is the problem of chapter 10 with real `p = ν`, in the variable
`ξ = ζ / √2`, after the exchange of the two rows and of the two columns. The jumps are written with
two independent numbers `a`, `b` which satisfy `a b = exp (2πν) - 1`.

* `a = conj r₀`, `b = r₀`, `2πν = log (1 + |r₀|²)` is the focusing case, `pcFocusing_existsUnique`.
* `a = -conj r₀`, `b = r₀`, `2πν = log (1 - |r₀|²)` is the defocusing case,
  `pcDefocusing_existsUnique`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

variable {ν a b β₁₂ β₂₁ r s ζ : ℂ}

/-! ### The model problem -/

/-- Rays and constant jumps. The jumps are those of `Σ₄, Σ₅, Σ₁, Σ₂, Σ₃`, in this order. -/
noncomputable def pcJumpData (ν a b : ℂ) : JumpData (Fin 2) (Fin 5) where
  ray k := Ray.ofAngle (millerAngle k)
  jump := ![fun _ ↦ !![1, -a * exp (-(2 * π * ν)); 0, 1], fun _ ↦ !![1, 0; b, 1],
    fun _ ↦ !![1, a; 0, 1], fun _ ↦ !![1, 0; -b * exp (-(2 * π * ν)), 1],
    fun _ ↦ !![exp (2 * π * ν), 0; 0, exp (-(2 * π * ν))]]

/-- `ζ ^ (iν σ₃) exp (i ζ² σ₃ / 4)`. -/
noncomputable def pcRight (ν ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ζ ^ (I * ν) * exp (I * ζ ^ 2 / 4), 0; 0, ζ ^ (-(I * ν)) * exp (-(I * ζ ^ 2 / 4))]

/-- The coefficient `Ψ₁`. -/
def pcPsiOne (β₁₂ β₂₁ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, I * β₁₂; -(I * β₂₁), 0]

/-- The coefficient `Ψ₂`. -/
noncomputable def pcPsiTwo (ν : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ν * (I * ν - 1) / 2, 0; 0, ν * (-(I * ν) - 1) / 2]

/-- **The model problem**, with the prescribed term `Ψ₁ / ζ` and error `O(ζ⁻²)`. -/
noncomputable def pcRHP (ν a b β₁₂ β₂₁ : ℂ) : ModelRHP (Fin 2) (Fin 5) where
  toJumpData := pcJumpData ν a b
  localBehavior Ψ := Ψ =O[𝓝[(pcJumpData ν a b).contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor := pcRight ν
  expansion ζ := 1 + ζ⁻¹ • pcPsiOne β₁₂ β₂₁
  decay := 2

theorem det_pcRight (h : ζ ≠ 0) : (pcRight ν ζ).det = 1 := by
  rw [pcRight, Matrix.det_fin_two_of]
  have h1 : ζ ^ (I * ν) * ζ ^ (-(I * ν)) = 1 := by rw [← cpow_add _ _ h]; simp
  have h2 : exp (I * ζ ^ 2 / 4) * exp (-(I * ζ ^ 2 / 4)) = 1 := by rw [← exp_add]; simp
  linear_combination exp (I * ζ ^ 2 / 4) * exp (-(I * ζ ^ 2 / 4)) * h1 + h2

theorem pcRight_inv (h : ζ ≠ 0) : (pcRight ν ζ)⁻¹ =
    !![ζ ^ (-(I * ν)) * exp (-(I * ζ ^ 2 / 4)), 0; 0, ζ ^ (I * ν) * exp (I * ζ ^ 2 / 4)] := by
  rw [inv_eq_of_det_one (det_pcRight h), pcRight]; simp

theorem pcRHP_admissible (ν a b β₁₂ β₂₁ : ℂ) : (pcRHP ν a b β₁₂ β₂₁).Admissible := by
  have hl : (pcRHP ν a b β₁₂ β₂₁).atInfinity ≤ cobounded ℂ := inf_le_left
  refine .of_bounded (fun _ ↦ rfl) millerAngle_isSectorAngles.disjoint (fun _ h ↦ h) (fun _ ↦ rfl)
    (fun j z _ ↦ ?_) ?_ ?_ two_pos
  · change ((pcJumpData ν a b).jump j z).det = 1
    fin_cases j <;> simp [pcJumpData, Matrix.det_fin_two, ← exp_add]
  · filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono hl] with z hz
    exact det_pcRight hz
  · have h : Tendsto (fun z : ℂ ↦ 1 + z⁻¹ • pcPsiOne β₁₂ β₂₁) (cobounded ℂ)
        (𝓝 (1 + (0 : ℂ) • pcPsiOne β₁₂ β₂₁)) :=
      tendsto_const_nhds.add (tendsto_inv₀_cobounded.smul_const _)
    rw [zero_smul, add_zero] at h
    exact h.mono_left hl

/-! ### The explicit solution -/

/-- The entire matrix on the sheets `γ₁`, `γ₂`. -/
noncomputable def pcMat (ν β₁₂ β₂₁ : ℂ) (γ₁ γ₂ : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (ν * γ₂) * whittakerD (I * ν) (exp (γ₂ * I) * ζ),
    I * β₁₂ * exp (γ₁ * I) * exp (-(ν * γ₁)) * whittakerD (-(I * ν) - 1) (exp (γ₁ * I) * ζ);
    -(I * β₂₁) * exp (γ₂ * I) * exp (ν * γ₂) * whittakerD (I * ν - 1) (exp (γ₂ * I) * ζ),
    exp (-(ν * γ₁)) * whittakerD (-(I * ν)) (exp (γ₁ * I) * ζ)]

/-- **The explicit solution**, sector by sector. -/
noncomputable def pcPsi (ν β₁₂ β₂₁ ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  onSheets (pcMat ν β₁₂ β₂₁) ζ

/-- The printed formula in the sector `-π/4 < arg ζ < π/4`. -/
theorem pcPsi_sector_one (h : arg ζ ∈ Ioo (-(π / 4)) (π / 4)) : pcPsi ν β₁₂ β₂₁ ζ =
    exp (-(π * ν / 4)) • !![whittakerD (I * ν) (exp (-(π / 4 * I)) * ζ),
      exp (3 * π / 4 * I) * β₁₂ * whittakerD (-(I * ν) - 1) (exp (π / 4 * I) * ζ);
      exp (-(3 * π / 4 * I)) * β₂₁ * whittakerD (I * ν - 1) (exp (-(π / 4 * I)) * ζ),
      whittakerD (-(I * ν)) (exp (π / 4 * I) * ζ)] := by
  have hπ := Real.pi_pos
  have e1 : exp (3 * π / 4 * I) = I * exp (π / 4 * I) := (exp_coeff 0).1
  have e2 : exp (-(3 * π / 4 * I)) = -I * exp (-(π / 4 * I)) := by
    rw [exp_neg, e1, mul_inv, inv_I, exp_neg]
  rw [pcPsi, onSheets, ite_eq_right (by linarith [h.1]), ite_eq_right (by linarith [h.1]),
    ite_eq_left h.2, pcMat, e1, e2]
  have a1 : ((π / 4 : ℝ) : ℂ) * I = π / 4 * I := by push_cast; ring
  have a2 : ((-(π / 4) : ℝ) : ℂ) * I = -(π / 4 * I) := by push_cast; ring
  have a3 : -(ν * ((π / 4 : ℝ) : ℂ)) = -(π * ν / 4) := by push_cast; ring
  have a4 : ν * ((-(π / 4) : ℝ) : ℂ) = -(π * ν / 4) := by push_cast; ring
  rw [a1, a2, a3, a4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem sqrt_two_ne_zero' : (√2 : ℂ) ≠ 0 := fun h ↦ by
  have := sqrt_two_mul_self'
  rw [h] at this
  norm_num at this

/-- The relation with chapter 10, for the entire matrices. -/
theorem pcMat_eq {γ₁ γ₂ : ℝ} (h₁ : exp (γ₁ * I) ^ 2 = I) (h₂ : exp (γ₂ * I) ^ 2 = -I)
    (ν r s ζ : ℂ) : pcMat ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2) γ₁ γ₂ ζ =
      !![0, 2 ^ (I * ν / 2); 2 ^ (-(I * ν / 2)), 0] * millerQ ν r s γ₁ γ₂ (ζ / √2) *
        !![0, 1; 1, 0] := by
  have h2 := sqrt_two_ne_zero'
  have h22 := sqrt_two_mul_self'
  obtain ⟨d1, d2, d3⟩ := two_cpow_facts ν
  have hT : (2 : ℂ) ^ (I * ν / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hz : ∀ γ : ℝ, (√2 : ℂ) * (exp (γ * I) * (ζ / √2)) = exp (γ * I) * ζ := fun γ ↦ by
    field_simp
  have e1 : exp (γ₁ * (I * ν) * I) = exp (-(ν * γ₁)) := by
    congr 1; linear_combination γ₁ * ν * I_sq
  have e2 : exp (γ₂ * -(I * ν) * I) = exp (ν * γ₂) := by
    congr 1; linear_combination -(γ₂ * ν) * I_sq
  rw [millerQ_eq_parabolicU h₁ h₂, hz, hz, e1, e2, d1, d2, d3]
  simp only [pcMat, whittakerD]
  rw [show -1 / 2 - I * ν = 1 / 2 - I * ν - 1 by ring,
    show -1 / 2 - (-(I * ν) - 1) = 1 - (1 / 2 - I * ν) by ring,
    show -1 / 2 - (I * ν - 1) = 1 / 2 - I * ν by ring,
    show -1 / 2 - -(I * ν) = -(1 / 2 - I * ν) by ring]
  generalize (2 : ℂ) ^ (I * ν / 2) = T at hT ⊢
  generalize parabolicU (1 / 2 - I * ν - 1) _ = A
  generalize parabolicU (1 - (1 / 2 - I * ν)) _ = B
  generalize parabolicU (1 / 2 - I * ν) _ = C
  generalize parabolicU (-(1 / 2 - I * ν)) _ = D
  generalize exp (γ₁ * I) = u
  generalize exp (γ₂ * I) = v
  generalize exp (-(ν * γ₁)) = f
  generalize exp (ν * γ₂) = g
  simp only [Matrix.mul_fin_two, zero_mul, mul_zero, zero_add, add_zero, mul_one]
  refine fin_two_congr ?_ ?_ ?_ ?_ <;> field_simp
  · linear_combination -(s * u * f * B) * h22
  · linear_combination r * v * g * C * h22

theorem arg_div_sqrt_two (ζ : ℂ) : arg (ζ / √2) = arg ζ := by
  rw [div_eq_mul_inv, mul_comm, ← ofReal_inv, arg_ofReal_mul (by positivity)]

/-- The relation with chapter 10. -/
theorem pcPsi_eq (ν r s ζ : ℂ) :
    pcPsi ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2) ζ =
      !![0, 2 ^ (I * ν / 2); 2 ^ (-(I * ν / 2)), 0] * (millerP ν r s (ζ / √2) *
        !![exp (-(I * ζ ^ 2 / 4)), 0; 0, exp (I * ζ ^ 2 / 4)]) * !![0, 1; 1, 0] := by
  have hz : I * (ζ / √2) ^ 2 / 2 = I * ζ ^ 2 / 4 := by
    have h2 := sqrt_two_ne_zero'
    field_simp
    linear_combination -2 * ζ ^ 2 * sqrt_two_mul_self'
  have key : ∀ k : Fin 5, pcMat ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2)
      (millerSheet k).1 (millerSheet k).2 ζ = !![0, 2 ^ (I * ν / 2); 2 ^ (-(I * ν / 2)), 0] *
        (millerMat ν r s (millerSheet k).1 (millerSheet k).2 (ζ / √2) *
          !![exp (-(I * ζ ^ 2 / 4)), 0; 0, exp (I * ζ ^ 2 / 4)]) * !![0, 1; 1, 0] := fun k ↦ by
    rw [pcMat_eq (millerSheet_sq k).1 (millerSheet_sq k).2, millerQ, hz]
  simp only [pcPsi, millerP, onSheets, arg_div_sqrt_two]
  split_ifs
  exacts [key 0, key 1, key 2, key 3, key 4]

theorem pcMat_jump (h : MillerCoeff ν a b r s) (z : ℂ) :
    let M := fun k ↦ pcMat ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2)
      (millerSheet k).1 (millerSheet k).2 z
    (∀ j : Fin 4, M j.succ = M j.castSucc * (pcJumpData ν a b).jump j.castSucc z) ∧
      M 0 = M 4 * (pcJumpData ν a b).jump 4 z := by
  intro M
  obtain ⟨h1, h2⟩ := millerMat_jump h (z / √2)
  have hM : ∀ k, M k = !![0, 2 ^ (I * ν / 2); 2 ^ (-(I * ν / 2)), 0] *
      (millerMat ν r s (millerSheet k).1 (millerSheet k).2 (z / √2) *
        !![exp (-(I * (z / √2) ^ 2 / 2)), 0; 0, exp (I * (z / √2) ^ 2 / 2)]) * !![0, 1; 1, 0] :=
    fun k ↦ pcMat_eq (millerSheet_sq k).1 (millerSheet_sq k).2 _ _ _ _
  have key : ∀ j, (millerJumpData ν a b).jump j (z / √2) *
      !![exp (-(I * (z / √2) ^ 2 / 2)), 0; 0, exp (I * (z / √2) ^ 2 / 2)] * !![0, 1; 1, 0] =
      !![exp (-(I * (z / √2) ^ 2 / 2)), 0; 0, exp (I * (z / √2) ^ 2 / 2)] * !![0, 1; 1, 0] *
        (pcJumpData ν a b).jump j z := by
    intro j
    generalize z / √2 = w
    have e1 : exp (I * w ^ 2) = exp (I * w ^ 2 / 2) * exp (I * w ^ 2 / 2) := by
      rw [← exp_add]; ring_nf
    have e2 : exp (-(I * w ^ 2)) = exp (-(I * w ^ 2 / 2)) * exp (-(I * w ^ 2 / 2)) := by
      rw [← exp_add]; ring_nf
    have e3 : exp (I * w ^ 2 / 2) * exp (-(I * w ^ 2 / 2)) = 1 := by rw [← exp_add]; simp
    fin_cases j
    all_goals
      simp only [millerJumpData, pcJumpData, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.mul_fin_two, e1, e2]
      generalize exp (I * w ^ 2 / 2) = E at e3 ⊢
      generalize exp (-(I * w ^ 2 / 2)) = F at e3 ⊢
      simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one, one_mul]
      refine fin_two_congr ?_ ?_ ?_ ?_
    all_goals try ring1
    · linear_combination -a * exp (-(2 * π * ν)) * E * e3
    · linear_combination b * F * e3
    · linear_combination a * E * e3
    · linear_combination -b * exp (-(2 * π * ν)) * F * e3
  constructor
  · intro j
    simp only [hM, h1, Matrix.mul_assoc] at key ⊢
    rw [key]
  · simp only [hM, h2, Matrix.mul_assoc] at key ⊢
    rw [key]

/-! ### Behaviour at infinity -/

/-- The normalized solution in terms of the one of chapter 10. -/
theorem pcPsi_mul_inv (ν r s : ℂ) (h0 : ζ ≠ 0) :
    pcPsi ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2) ζ * (pcRight ν ζ)⁻¹ =
      !![0, 2 ^ (I * ν / 2); 2 ^ (-(I * ν / 2)), 0] *
        (millerP ν r s (ζ / √2) * (millerRight ν (ζ / √2))⁻¹) *
          !![0, 2 ^ (I * ν / 2); 2 ^ (-(I * ν / 2)), 0] := by
  have h2 := sqrt_two_ne_zero'
  have hs : (0 : ℝ) < √2 := by positivity
  have hp : ∀ c : ℂ, ζ ^ c = 2 ^ (c / 2) * (ζ / √2) ^ c := fun c ↦ by
    have e1 : ζ = ((√2 : ℝ) : ℂ) * (ζ / √2) := by field_simp
    have e2 : ((√2 : ℝ) : ℂ) ^ c = 2 ^ (c / 2) := by
      rw [cpow_def_of_ne_zero h2, cpow_def_of_ne_zero two_ne_zero, ← ofReal_log hs.le,
        Real.log_sqrt (by norm_num)]
      congr 1
      push_cast
      rw [ofReal_log (by norm_num)]
      push_cast
      ring
    conv_lhs => rw [e1]
    rw [ofReal_mul_cpow hs.le, e2]
  have e3 : exp (I * ζ ^ 2 / 4) * exp (-(I * ζ ^ 2 / 4)) = 1 := by rw [← exp_add]; simp
  rw [pcPsi_eq, pcRight_inv h0, millerRight_inv (div_ne_zero h0 h2), hp, hp, neg_div]
  rw [Matrix.eta_fin_two (millerP ν r s (ζ / √2))]
  simp only [Matrix.mul_fin_two, zero_mul, mul_zero, zero_add, add_zero, mul_one]
  refine fin_two_congr ?_ ?_ ?_ ?_
  · linear_combination (2 ^ (I * ν / 2) * millerP ν r s (ζ / √2) 1 1 * 2 ^ (-(I * ν / 2)) *
      (ζ / √2) ^ (-(I * ν))) * e3
  · linear_combination (2 ^ (I * ν / 2) * millerP ν r s (ζ / √2) 1 0 * 2 ^ (I * ν / 2) *
      (ζ / √2) ^ (I * ν)) * e3
  · linear_combination (2 ^ (-(I * ν / 2)) * millerP ν r s (ζ / √2) 0 1 * 2 ^ (-(I * ν / 2)) *
      (ζ / √2) ^ (-(I * ν))) * e3
  · linear_combination (2 ^ (-(I * ν / 2)) * millerP ν r s (ζ / √2) 0 0 * 2 ^ (I * ν / 2) *
      (ζ / √2) ^ (I * ν)) * e3

theorem tendsto_div_sqrt_two (ν a b : ℂ) : Tendsto (fun ζ : ℂ ↦ ζ / √2)
    (cobounded ℂ ⊓ 𝓟 (pcJumpData ν a b).contourᶜ)
    (cobounded ℂ ⊓ 𝓟 (millerJumpData ν a b).contourᶜ) := by
  have h2 := sqrt_two_ne_zero'
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
  · refine Tendsto.mono_left ?_ inf_le_left
    simp only [div_eq_mul_inv]
    exact tendsto_mul_right_cobounded (inv_ne_zero h2)
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    obtain ⟨h0, h1⟩ := (millerAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).1 hz
    exact (millerAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).2
      ⟨div_ne_zero h0 h2, by simpa only [arg_div_sqrt_two] using h1⟩

set_option linter.flexible false in
/-- **The expansion at infinity** with `Ψ₁` and `Ψ₂`. -/
theorem pcPsi_isBigO (ν a b r s : ℂ) :
    (fun ζ ↦ pcPsi ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2) ζ * (pcRight ν ζ)⁻¹ -
      (1 + ζ⁻¹ • pcPsiOne (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2) +
        (ζ ^ 2)⁻¹ • pcPsiTwo ν))
      =O[cobounded ℂ ⊓ 𝓟 (pcJumpData ν a b).contourᶜ] fun ζ ↦ ‖ζ‖ ^ (-3 : ℝ) := by
  have h2 := sqrt_two_ne_zero'
  have h22 := sqrt_two_mul_self'
  set l := cobounded ℂ ⊓ 𝓟 (pcJumpData ν a b).contourᶜ with hl
  have hl' : l ≤ cobounded ℂ := inf_le_left
  set R : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun ζ ↦ millerP ν r s (ζ / √2) *
    (millerRight ν (ζ / √2))⁻¹ - millerExpansion ν r s (ζ / √2) with hR
  have h1 : R =O[l] fun ζ ↦ ‖ζ‖ ^ (-3 : ℝ) := by
    refine ((millerP_isBigO (τp := a) (τm := b) ν r s).comp_tendsto
      (tendsto_div_sqrt_two ν a b)).trans ?_
    refine IsBigO.trans ?_ (isLittleO_norm_rpow (a := -4) (b := -3) (by norm_num) hl').isBigO
    refine IsBigO.of_bound (‖(√2 : ℂ)‖ ^ (4 : ℝ)) (.of_forall fun z ↦ le_of_eq ?_)
    simp only [Function.comp, norm_div]
    rw [Real.div_rpow (norm_nonneg _) (norm_nonneg _), norm_div,
      Real.rpow_neg (norm_nonneg (√2 : ℂ)), norm_inv, div_inv_eq_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖(√2 : ℂ)‖ ^ (4 : ℝ)), mul_comm]
  have h3 : ∀ c : ℂ, (fun ζ : ℂ ↦ c * (ζ ^ 3)⁻¹) =O[l] fun ζ ↦ ‖ζ‖ ^ (-3 : ℝ) := fun c ↦ by
    refine IsBigO.of_bound ‖c‖ (.of_forall fun z ↦ le_of_eq ?_)
    rw [norm_mul, norm_inv, norm_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat, norm_inv,
      norm_pow, norm_norm]
  obtain ⟨d1, d2, d3⟩ := two_cpow_facts ν
  have hT : (2 : ℂ) ^ (I * ν / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hne : ∀ᶠ z in l, z ≠ 0 := (eventually_ne_cobounded (0 : ℂ)).filter_mono hl'
  have hRz : ∀ z i j, R z i j = (millerP ν r s (z / √2) * (millerRight ν (z / √2))⁻¹) i j -
      millerExpansion ν r s (z / √2) i j := fun _ _ _ ↦ rfl
  have hR' := fun i j ↦ isBigO_entry h1 i j
  refine isBigO_matrix fun i j ↦ ?_
  have e2 : ∀ z : ℂ, ((z / √2) ^ 2)⁻¹ = 2 * (z ^ 2)⁻¹ := fun z ↦ by
    rw [div_pow, pow_two (√2 : ℂ), h22, inv_div]; ring
  have e3 : ∀ z : ℂ, ((z / √2) ^ 3)⁻¹ = 2 * √2 * (z ^ 3)⁻¹ := fun z ↦ by
    rw [div_pow, pow_succ (√2 : ℂ), pow_two, h22, inv_div]; ring
  match i, j with
  | 0, 0 =>
    refine (hR' 1 1).congr' ?_ .rfl
    filter_upwards [hne] with z hz
    rw [Matrix.sub_apply, pcPsi_mul_inv ν r s hz, hRz]
    generalize millerP ν r s (z / √2) * (millerRight ν (z / √2))⁻¹ = W
    rw [Matrix.eta_fin_two W]
    simp [Matrix.mul_apply, millerExpansion, pcPsiOne, pcPsiTwo, e2, d2]
    field_simp
    ring
  | 0, 1 =>
    refine (((hR' 1 0).const_mul_left (2 ^ (I * ν))).add
      (h3 (-(2 ^ (I * ν) * s * (1 + I * ν) * (2 + I * ν) / 8 * (2 * √2))))).congr' ?_ .rfl
    filter_upwards [hne] with z hz
    rw [Matrix.sub_apply, pcPsi_mul_inv ν r s hz, hRz]
    generalize millerP ν r s (z / √2) * (millerRight ν (z / √2))⁻¹ = W
    rw [Matrix.eta_fin_two W]
    simp [Matrix.mul_apply, millerExpansion, pcPsiOne, pcPsiTwo, e2, e3, d1, d2]
    field_simp
    linear_combination -(8 * s * I * z ^ 2) * h22
  | 1, 0 =>
    refine (((hR' 0 1).const_mul_left (2 ^ (-(I * ν)))).add
      (h3 (-(2 ^ (-(I * ν)) * r * (1 - I * ν) * (2 - I * ν) / 8 * (2 * √2))))).congr' ?_ .rfl
    filter_upwards [hne] with z hz
    rw [Matrix.sub_apply, pcPsi_mul_inv ν r s hz, hRz]
    generalize millerP ν r s (z / √2) * (millerRight ν (z / √2))⁻¹ = W
    rw [Matrix.eta_fin_two W]
    simp [Matrix.mul_apply, millerExpansion, pcPsiOne, pcPsiTwo, e2, e3, d2, d3]
    field_simp
    linear_combination (8 * r * I * z ^ 2) * h22
  | 1, 1 =>
    refine (hR' 0 0).congr' ?_ .rfl
    filter_upwards [hne] with z hz
    rw [Matrix.sub_apply, pcPsi_mul_inv ν r s hz, hRz]
    generalize millerP ν r s (z / √2) * (millerRight ν (z / √2))⁻¹ = W
    rw [Matrix.eta_fin_two W]
    simp [Matrix.mul_apply, millerExpansion, pcPsiOne, pcPsiTwo, e2, d2]
    field_simp
    ring

/-! ### Existence and uniqueness -/

theorem hasDerivAt_pcMat {γ₁ γ₂ : ℝ} (h₁ : exp (γ₁ * I) ^ 2 = I) (h₂ : exp (γ₂ * I) ^ 2 = -I)
    (hrs : r * s = -2 * ν) (ζ : ℂ) :
    HasDerivAt (pcMat ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2) γ₁ γ₂)
      (!![I * ζ / 2, 2 ^ (I * ν) * s / √2; 2 ^ (-(I * ν)) * r / √2, -(I * ζ / 2)] *
        pcMat ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2) γ₁ γ₂ ζ) ζ := by
  have h2 := sqrt_two_ne_zero'
  have h22 := sqrt_two_mul_self'
  obtain ⟨d1, d2, d3⟩ := two_cpow_facts ν
  have hT : (2 : ℂ) ^ (I * ν / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have e : pcMat ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2) γ₁ γ₂ = fun ζ ↦
      !![0, 2 ^ (I * ν / 2); 2 ^ (-(I * ν / 2)), 0] * millerQ ν r s γ₁ γ₂ (ζ / √2) *
        !![0, 1; 1, 0] := funext fun ζ ↦ pcMat_eq h₁ h₂ ν r s ζ
  have h3 : HasDerivAt (fun ζ : ℂ ↦ ζ / √2) (1 / √2) ζ := (hasDerivAt_id ζ).div_const _
  have h4 := (hasDerivAt_millerQ hrs h₁ h₂ (ζ / √2)).scomp ζ h3
  rw [e]
  refine ((h4.const_mul !![0, 2 ^ (I * ν / 2); 2 ^ (-(I * ν / 2)), 0]).mul_const
    !![0, 1; 1, 0]).congr_deriv ?_
  beta_reduce
  generalize millerQ ν r s γ₁ γ₂ (ζ / √2) = Q
  rw [Matrix.eta_fin_two Q, d1, d2, d3]
  generalize (2 : ℂ) ^ (I * ν / 2) = T at hT ⊢
  simp only [Matrix.mul_fin_two, Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul,
    zero_mul, mul_zero, zero_add, add_zero, mul_one]
  refine fin_two_congr ?_ ?_ ?_ ?_ <;> field_simp
  · linear_combination -(I * ζ * Q 1 1) * h22
  · linear_combination -(I * ζ * Q 1 0) * h22
  · linear_combination I * ζ * Q 0 1 * h22
  · linear_combination I * ζ * Q 0 0 * h22

/-- The solution in terms of the coefficients of chapter 10. -/
theorem pcPsi_isSolution (h : MillerCoeff ν a b r s) :
    (pcRHP ν a b (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2)).IsSolution
      (pcPsi ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2)) := by
  have hd := fun k z ↦ (hasDerivAt_pcMat (millerSheet_sq k).1 (millerSheet_sq k).2
    h.mul_eq z).differentiableAt
  have hs := onSheets_isSectorial (pcMat ν (2 ^ (I * ν) * s / √2) (2 ^ (-(I * ν)) * r / √2))
  refine ⟨hs.differentiableOn millerAngle_isSectorAngles (fun _ ↦ rfl) fun k z _ _ ↦ hd k z,
    hs.hasJump millerAngle_isSectorAngles (fun _ ↦ rfl) (fun k z _ _ ↦ (hd k z).continuousAt)
      (fun k z _ _ ↦ (hd _ z).continuousAt) (fun z _ _ ↦ (hd 0 z).continuousAt)
      (fun j z _ _ ↦ (pcMat_jump h z).1 j) fun z _ _ ↦ (pcMat_jump h z).2,
    hs.isBigO_one millerAngle_isSectorAngles (fun _ ↦ rfl) fun k ↦ (hd k 0).continuousAt, ?_⟩
  have hl : cobounded ℂ ⊓ 𝓟 (pcJumpData ν a b).contourᶜ ≤ cobounded ℂ := inf_le_left
  have h1 := (pcPsi_isBigO ν a b r s).trans
    (isLittleO_norm_rpow (a := -3) (b := -2) (by norm_num) hl).isBigO
  have h2 : (fun ζ : ℂ ↦ (ζ ^ 2)⁻¹ • pcPsiTwo ν)
      =O[cobounded ℂ ⊓ 𝓟 (pcJumpData ν a b).contourᶜ] fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
    refine IsBigO.of_bound ‖pcPsiTwo ν‖ (.of_forall fun z ↦ le_of_eq ?_)
    rw [norm_smul, norm_inv, norm_pow, Real.rpow_neg (norm_nonneg z), Real.rpow_ofNat, norm_inv,
      norm_pow, norm_norm, mul_comm]
  refine (h1.add h2).congr_left fun z ↦ ?_
  simp only [pcRHP, inv_one, Matrix.one_mul]
  abel

/-! ### The constants -/

/-- The constant `β₂₁` of the chapter; it is `0` when `a = 0`. -/
noncomputable def pcBetaTwoOne (ν a : ℂ) : ℂ :=
  √2 * √π * exp (π / 4 * I) * exp (π * ν / 2) / (a * Gamma (I * ν))

/-- The constant `β₁₂` of the chapter; it is `0` when `b = 0`. -/
noncomputable def pcBetaOneTwo (ν b : ℂ) : ℂ :=
  -(√2 * √π * exp (-(π / 4 * I)) * exp (π * ν / 2)) / (b * Gamma (-(I * ν)))

theorem pcBeta_eq {ν : ℝ} (h : MillerCoeff ν a b r s) (h0 : a = 0 ↔ b = 0) :
    pcBetaOneTwo ν b = 2 ^ (I * ν) * s / √2 ∧ pcBetaTwoOne ν a = 2 ^ (-(I * ν)) * r / √2 := by
  have h2 := sqrt_two_ne_zero'
  have h22 := sqrt_two_mul_self'
  have hπ := sqrt_pi_ne_zero
  by_cases ha : a = 0
  · have hb := h0.1 ha
    have hr := h.r_eq (Gamma_real_ne_zero ν).2
    have hs := h.s_eq (Gamma_real_ne_zero ν).1
    simp [pcBetaOneTwo, pcBetaTwoOne, hr, hs, ha, hb]
  · have hb : b ≠ 0 := fun h ↦ ha (h0.2 h)
    have h1 := h.r_plus
    have h3 := h.s_minus
    have e1 : exp (3 * π / 4 * I) = -exp (-(π / 4 * I)) := by
      trans exp (π * I) * exp (-(π / 4 * I))
      · rw [← exp_add]; congr 1; ring
      · rw [exp_pi_mul_I, neg_one_mul]
    have hT : (2 : ℂ) ^ (I * ν) ≠ 0 := by simp [cpow_eq_zero_iff]
    rw [cpow_neg, e1] at h3
    rw [pcBetaOneTwo, pcBetaTwoOne, cpow_neg, div_eq_mul_inv, div_eq_mul_inv _ (a * _), mul_inv,
      mul_inv]
    generalize exp (-(π / 4 * I)) = u at h3 ⊢
    generalize exp (π / 4 * I) = v at h1 ⊢
    generalize exp (π * ν / 2) = q at h1 h3 ⊢
    generalize (2 : ℂ) ^ (I * ν) = T at hT h1 h3 ⊢
    generalize (Gamma (-(I * ν)))⁻¹ = G at h3 ⊢
    generalize (Gamma (I * ν))⁻¹ = G' at h1 ⊢
    constructor
    · field_simp at h3 ⊢
      linear_combination -(u * √π * q * G) * h22 - h3
    · field_simp at h1 ⊢
      linear_combination v * √π * q * T * G' * h22 - h1

theorem pcBeta_mul {ν : ℝ} (h : MillerCoeff ν a b r s) (h0 : a = 0 ↔ b = 0) :
    pcBetaOneTwo ν b * pcBetaTwoOne ν a = -ν := by
  obtain ⟨h1, h2⟩ := pcBeta_eq h h0
  have h3 := h.mul_eq
  have h4 := sqrt_two_ne_zero'
  have h22 := sqrt_two_mul_self'
  have hT : (2 : ℂ) ^ (I * ν) ≠ 0 := by simp [cpow_eq_zero_iff]
  rw [h1, h2, cpow_neg]
  field_simp
  linear_combination h3 + ν * h22

theorem not_millerExceptional (ν : ℝ) (a b : ℂ) : ¬ MillerExceptional ν a b := by
  rintro ⟨m, hm, ⟨h, -⟩ | ⟨h, -⟩⟩
  · have := congrArg Complex.im h
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp at this
    linarith
  · have := congrArg Complex.im h
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp at this
    linarith

/-- **Existence and uniqueness** for real `ν` and `a b = exp (2πν) - 1`, where `a` and `b` vanish
together. The focusing and the defocusing problems are special cases. -/
theorem pc_existsUnique {ν : ℝ} (hab : a * b = exp (2 * π * ν) - 1) (h0 : a = 0 ↔ b = 0) :
    let R := pcRHP ν a b (pcBetaOneTwo ν b) (pcBetaTwoOne ν a)
    R.IsSolution (pcPsi ν (pcBetaOneTwo ν b) (pcBetaTwoOne ν a)) ∧
      ∀ Ψ, R.IsSolution Ψ → ∀ ζ ∈ R.contourᶜ,
        Ψ ζ = pcPsi ν (pcBetaOneTwo ν b) (pcBetaTwoOne ν a) ζ := by
  intro R
  obtain ⟨r, s, h⟩ := exists_millerCoeff hab (not_millerExceptional ν a b)
  obtain ⟨h1, h2⟩ := pcBeta_eq h h0
  have h3 : R.IsSolution (pcPsi ν (pcBetaOneTwo ν b) (pcBetaTwoOne ν a)) := by
    simp only [R, h1, h2]
    exact pcPsi_isSolution h
  exact ⟨h3, fun Ψ hΨ ↦ (pcRHP_admissible _ _ _ _ _).unique hΨ h3⟩

/-- Every solution has determinant one. -/
theorem pc_det_eq_one {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (pcRHP ν a b β₁₂ β₂₁).IsSolution Ψ) :
    ∀ ζ ∈ (pcRHP ν a b β₁₂ β₂₁).contourᶜ, (Ψ ζ).det = 1 :=
  (pcRHP_admissible _ _ _ _ _).det_eq_one h

/-- **The differential equation** `Ψ' = A Ψ` with `A = [[iζ/2, β₁₂], [β₂₁, -iζ/2]]`. -/
theorem hasDerivAt_pcPsi {ν : ℝ} (hab : a * b = exp (2 * π * ν) - 1) (h0 : a = 0 ↔ b = 0)
    (hζ : ζ ∈ (pcJumpData ν a b).contourᶜ) :
    HasDerivAt (pcPsi ν (pcBetaOneTwo ν b) (pcBetaTwoOne ν a))
      (!![I * ζ / 2, pcBetaOneTwo ν b; pcBetaTwoOne ν a, -(I * ζ / 2)] *
        pcPsi ν (pcBetaOneTwo ν b) (pcBetaTwoOne ν a) ζ) ζ := by
  obtain ⟨r, s, h⟩ := exists_millerCoeff hab (not_millerExceptional ν a b)
  obtain ⟨h1, h2⟩ := pcBeta_eq h h0
  rw [h1, h2]
  exact (onSheets_isSectorial _).hasDerivAt millerAngle_isSectorAngles (fun _ ↦ rfl)
    (A := fun ζ ↦ !![I * ζ / 2, 2 ^ (I * ν) * s / √2; 2 ^ (-(I * ν)) * r / √2, -(I * ζ / 2)])
    (fun k z ↦ hasDerivAt_pcMat (millerSheet_sq k).1 (millerSheet_sq k).2 h.mul_eq z) hζ

/-- The expansion with the coefficient `Ψ₂`. -/
theorem pcPsi_expansion {ν : ℝ} (hab : a * b = exp (2 * π * ν) - 1) (h0 : a = 0 ↔ b = 0) :
    (fun ζ ↦ pcPsi ν (pcBetaOneTwo ν b) (pcBetaTwoOne ν a) ζ * (pcRight ν ζ)⁻¹ -
      (1 + ζ⁻¹ • pcPsiOne (pcBetaOneTwo ν b) (pcBetaTwoOne ν a) + (ζ ^ 2)⁻¹ • pcPsiTwo ν))
      =O[cobounded ℂ ⊓ 𝓟 (pcJumpData ν a b).contourᶜ] fun ζ ↦ ‖ζ‖ ^ (-3 : ℝ) := by
  obtain ⟨r, s, h⟩ := exists_millerCoeff hab (not_millerExceptional ν a b)
  obtain ⟨h1, h2⟩ := pcBeta_eq h h0
  rw [h1, h2]
  exact pcPsi_isBigO _ _ _ _ _

/-! ### The focusing problem -/

/-- `ν = log (1 + |r₀|²) / (2π)`. -/
noncomputable def pcNu (r₀ : ℂ) : ℝ := Real.log (1 + ‖r₀‖ ^ 2) / (2 * π)

theorem exp_pcNu (r₀ : ℂ) : exp (2 * π * pcNu r₀) = 1 + ‖r₀‖ ^ 2 := by
  have h : (0 : ℝ) < 1 + ‖r₀‖ ^ 2 := by positivity
  have e : 2 * π * pcNu r₀ = Real.log (1 + ‖r₀‖ ^ 2) := by
    rw [pcNu]; field_simp
  calc exp (2 * π * pcNu r₀) = (Real.exp (2 * π * pcNu r₀) : ℂ) := by push_cast; rfl
    _ = ((1 + ‖r₀‖ ^ 2 : ℝ) : ℂ) := by rw [e, Real.exp_log h]
    _ = 1 + ‖r₀‖ ^ 2 := by push_cast; rfl

theorem pcNu_nonneg (r₀ : ℂ) : 0 ≤ pcNu r₀ :=
  div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg ‖r₀‖])) (by positivity)

private theorem focusing_aux (r₀ : ℂ) : conj r₀ * r₀ = exp (2 * π * pcNu r₀) - 1 := by
  rw [exp_pcNu, conj_mul']; ring

private theorem focusing_zero (r₀ : ℂ) : conj r₀ = 0 ↔ r₀ = 0 := map_eq_zero _

/-- The jumps of the focusing problem, as printed, in the order `Σ₄, Σ₅, Σ₁, Σ₂, Σ₃`. -/
theorem pcFocusing_jump (r₀ ζ : ℂ) : (fun k ↦ (pcJumpData (pcNu r₀) (conj r₀) r₀).jump k ζ) =
    ![!![1, -(conj r₀ / (1 + ‖r₀‖ ^ 2)); 0, 1], !![1, 0; r₀, 1], !![1, conj r₀; 0, 1],
      !![1, 0; -(r₀ / (1 + ‖r₀‖ ^ 2)), 1],
      !![1 + (‖r₀‖ : ℂ) ^ 2, 0; 0, (1 + (‖r₀‖ : ℂ) ^ 2)⁻¹]] := by
  funext k
  fin_cases k <;> simp [pcJumpData, exp_neg, exp_pcNu, div_eq_mul_inv]

/-- The focusing model problem for `r₀`. -/
noncomputable def pcFocusingRHP (r₀ : ℂ) : ModelRHP (Fin 2) (Fin 5) :=
  pcRHP (pcNu r₀) (conj r₀) r₀ (pcBetaOneTwo (pcNu r₀) r₀) (pcBetaTwoOne (pcNu r₀) (conj r₀))

/-- The explicit solution of the focusing problem. -/
noncomputable def pcFocusingPsi (r₀ : ℂ) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  pcPsi (pcNu r₀) (pcBetaOneTwo (pcNu r₀) r₀) (pcBetaTwoOne (pcNu r₀) (conj r₀))

/-- **Chapter 3, focusing case: existence and uniqueness** for every complex `r₀`. -/
theorem pcFocusing_existsUnique (r₀ : ℂ) : (pcFocusingRHP r₀).IsSolution (pcFocusingPsi r₀) ∧
    ∀ Ψ, (pcFocusingRHP r₀).IsSolution Ψ →
      ∀ ζ ∈ (pcFocusingRHP r₀).contourᶜ, Ψ ζ = pcFocusingPsi r₀ ζ :=
  pc_existsUnique (focusing_aux r₀) (focusing_zero r₀)

theorem conj_pcBetaTwoOne (ν : ℝ) (a : ℂ) : conj (pcBetaTwoOne ν a) = -pcBetaOneTwo ν (conj a) := by
  simp only [pcBetaTwoOne, pcBetaOneTwo, map_div₀, map_mul, conj_ofReal, ← exp_conj, ← Gamma_conj,
    conj_I, map_ofNat, neg_div, neg_neg]
  rw [show (π : ℂ) / 4 * -I = -(π / 4 * I) by ring, show -I * (ν : ℂ) = -(I * ν) by ring]

/-- `β₁₂ = -conj β₂₁`. -/
theorem pcFocusing_beta (r₀ : ℂ) : pcBetaOneTwo (pcNu r₀) r₀ =
    -conj (pcBetaTwoOne (pcNu r₀) (conj r₀)) := by
  rw [conj_pcBetaTwoOne, conj_conj, neg_neg]

/-- `β₁₂ β₂₁ = -ν`. -/
theorem pcFocusing_beta_mul (r₀ : ℂ) : pcBetaOneTwo (pcNu r₀) r₀ *
    pcBetaTwoOne (pcNu r₀) (conj r₀) = -pcNu r₀ := by
  obtain ⟨r, s, h⟩ := exists_millerCoeff (focusing_aux r₀) (not_millerExceptional _ _ _)
  exact pcBeta_mul h (focusing_zero r₀)

/-- `|β₂₁|² = ν`. -/
theorem pcFocusing_normSq_beta (r₀ : ℂ) :
    ‖pcBetaTwoOne (pcNu r₀) (conj r₀)‖ ^ 2 = pcNu r₀ := by
  have h := pcFocusing_beta_mul r₀
  rw [pcFocusing_beta, neg_mul, conj_mul', neg_inj] at h
  exact_mod_cast h

/-! ### The defocusing problem -/

/-- `ν = log (1 - |r₀|²) / (2π)`, which is `-ν_d` in the notation of the chapter. -/
noncomputable def pcNuDefocusing (r₀ : ℂ) : ℝ := Real.log (1 - ‖r₀‖ ^ 2) / (2 * π)

theorem exp_pcNuDefocusing {r₀ : ℂ} (h : ‖r₀‖ < 1) :
    exp (2 * π * pcNuDefocusing r₀) = 1 - ‖r₀‖ ^ 2 := by
  have h : (0 : ℝ) < 1 - ‖r₀‖ ^ 2 := by nlinarith [norm_nonneg r₀]
  have e : 2 * π * pcNuDefocusing r₀ = Real.log (1 - ‖r₀‖ ^ 2) := by
    rw [pcNuDefocusing]; field_simp
  calc exp (2 * π * pcNuDefocusing r₀) = (Real.exp (2 * π * pcNuDefocusing r₀) : ℂ) := by
        push_cast; rfl
    _ = ((1 - ‖r₀‖ ^ 2 : ℝ) : ℂ) := by rw [e, Real.exp_log h]
    _ = 1 - ‖r₀‖ ^ 2 := by push_cast; rfl

private theorem defocusing_aux {r₀ : ℂ} (h : ‖r₀‖ < 1) :
    -conj r₀ * r₀ = exp (2 * π * pcNuDefocusing r₀) - 1 := by
  rw [exp_pcNuDefocusing h, neg_mul, conj_mul']; ring

/-- The jumps of the defocusing problem, as printed, in the order `Σ₄, Σ₅, Σ₁, Σ₂, Σ₃`. -/
theorem pcDefocusing_jump {r₀ : ℂ} (h : ‖r₀‖ < 1) (ζ : ℂ) :
    (fun k ↦ (pcJumpData (pcNuDefocusing r₀) (-conj r₀) r₀).jump k ζ) =
      ![!![1, conj r₀ / (1 - ‖r₀‖ ^ 2); 0, 1], !![1, 0; r₀, 1], !![1, -conj r₀; 0, 1],
        !![1, 0; -(r₀ / (1 - ‖r₀‖ ^ 2)), 1],
        !![1 - (‖r₀‖ : ℂ) ^ 2, 0; 0, (1 - (‖r₀‖ : ℂ) ^ 2)⁻¹]] := by
  funext k
  fin_cases k <;> simp [pcJumpData, exp_neg, exp_pcNuDefocusing h, div_eq_mul_inv]

private theorem defocusing_zero (r₀ : ℂ) : -conj r₀ = 0 ↔ r₀ = 0 := by simp

/-- The defocusing model problem for `|r₀| < 1`. -/
noncomputable def pcDefocusingRHP (r₀ : ℂ) : ModelRHP (Fin 2) (Fin 5) :=
  pcRHP (pcNuDefocusing r₀) (-conj r₀) r₀ (pcBetaOneTwo (pcNuDefocusing r₀) r₀)
    (pcBetaTwoOne (pcNuDefocusing r₀) (-conj r₀))

/-- **Chapter 3, defocusing case: existence and uniqueness** for `|r₀| < 1`. -/
theorem pcDefocusing_existsUnique {r₀ : ℂ} (h : ‖r₀‖ < 1) :
    (pcDefocusingRHP r₀).IsSolution (pcPsi (pcNuDefocusing r₀)
      (pcBetaOneTwo (pcNuDefocusing r₀) r₀) (pcBetaTwoOne (pcNuDefocusing r₀) (-conj r₀))) ∧
    ∀ Ψ, (pcDefocusingRHP r₀).IsSolution Ψ → ∀ ζ ∈ (pcDefocusingRHP r₀).contourᶜ,
      Ψ ζ = pcPsi (pcNuDefocusing r₀) (pcBetaOneTwo (pcNuDefocusing r₀) r₀)
        (pcBetaTwoOne (pcNuDefocusing r₀) (-conj r₀)) ζ :=
  pc_existsUnique (defocusing_aux h) (defocusing_zero r₀)

/-! ### Schwarz reflection -/

theorem whittakerD_conj (α z : ℂ) : conj (whittakerD α (conj z)) = whittakerD (conj α) z := by
  simp only [whittakerD, parabolicU, map_mul, ← exp_conj, weberH_conj, map_div₀, map_neg, map_pow,
    conj_conj, map_ofNat, map_add, map_sub, map_one]

/-- **Schwarz reflection** for real `ν` and arbitrary `β₁₂`, `β₂₁`. -/
theorem pcPsi_conj (ν : ℝ) (β₁₂ β₂₁ : ℂ) (hζ : ζ ∈ (pcJumpData ν a b).contourᶜ) :
    (pcPsi ν β₁₂ β₂₁ (conj ζ)).map (starRingEnd ℂ) =
      !![0, 1; 1, 0] * pcPsi ν (conj β₂₁) (conj β₁₂) ζ * !![0, 1; 1, 0] := by
  obtain ⟨γ₁, γ₂, h1, h2⟩ := onSheets_conj (pcMat ν (conj β₂₁) (conj β₁₂)) (pcMat ν β₁₂ β₂₁)
    ((millerAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).1 hζ).2
  rw [pcPsi, pcPsi, h1, h2]
  have e0 : ∀ (α : ℂ) (γ : ℝ), conj (whittakerD α (exp (-(γ * I)) * conj ζ)) =
      whittakerD (conj α) (exp (γ * I) * ζ) := fun α γ ↦ by
    rw [← whittakerD_conj]
    congr 2
    simp [← exp_conj, conj_ofReal]
  rw [Matrix.eta_fin_two (Matrix.map _ _)]
  simp only [Matrix.mul_fin_two, pcMat]
  refine fin_two_congr ?_ ?_ ?_ ?_ <;>
    simp [e0, ← exp_conj, conj_ofReal]

/-- **The focusing symmetry** `Ψ(ζ) = σ₂ conj Ψ(conj ζ) σ₂`. -/
theorem pcFocusingPsi_conj (r₀ : ℂ) (hζ : ζ ∈ (pcFocusingRHP r₀).contourᶜ) : pcFocusingPsi r₀ ζ =
    !![0, -I; I, 0] * (pcFocusingPsi r₀ (conj ζ)).map (starRingEnd ℂ) * !![0, -I; I, 0] := by
  have h1 := pcFocusing_beta r₀
  have h2 : conj (pcBetaOneTwo (pcNu r₀) r₀) = -pcBetaTwoOne (pcNu r₀) (conj r₀) := by
    rw [h1, map_neg, conj_conj]
  have h3 : conj (pcBetaTwoOne (pcNu r₀) (conj r₀)) = -pcBetaOneTwo (pcNu r₀) r₀ := by
    rw [h1, neg_neg]
  rw [pcFocusingPsi, pcPsi_conj (a := conj r₀) (b := r₀) _ _ _ hζ, h2, h3]
  have key : ∀ (γ₁ γ₂ : ℝ) (ν β₁₂ β₂₁ : ℂ), pcMat ν β₁₂ β₂₁ γ₁ γ₂ ζ = !![0, -I; I, 0] *
      (!![0, 1; 1, 0] * pcMat ν (-β₁₂) (-β₂₁) γ₁ γ₂ ζ * !![0, 1; 1, 0]) * !![0, -I; I, 0] := by
    intro γ₁ γ₂ ν β₁₂ β₂₁
    simp only [pcMat, Matrix.mul_fin_two]
    refine fin_two_congr ?_ ?_ ?_ ?_ <;> simp <;> ring_nf <;> simp
  simp only [pcPsi, onSheets]
  split_ifs <;> exact key _ _ _ _ _

end RiemannHilbert
