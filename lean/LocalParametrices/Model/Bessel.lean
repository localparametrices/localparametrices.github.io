module

public import LocalParametrices.RiemannHilbert.Angle
public import LocalParametrices.SpecialFunctions.BesselGeneral

/-!
# Chapter 2: the Bessel local parametrix

For a real parameter `α > -1`:

* `besselRHP α`: the Bessel model Riemann-Hilbert problem, with the prescribed `ζ^(-1/2)` term.
* `besselPsi α`: the explicit solution in terms of `I_α`, `K_α` and their derivatives.
* `besselPsi_isSolution`: existence.
* `besselRHP_admissible`: the data are admissible, hence every solution has determinant one
  (`bessel_det_eq_one`) and the solution is unique (`bessel_unique`).

The chapter writes the solution in `|arg ζ| > 2π/3` with Hankel functions of `2 (-ζ)^(1/2)`. Here
the same functions are written as `K_α (± 2 ζ^(1/2))` [DLMF 10.27.8].
`Model/BesselHankel.lean` proves that the two forms agree.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The model problem -/

/-- The angles of the three rays. -/
noncomputable def besselAngle : Fin 3 → ℝ := ![2 * π / 3, π, -(2 * π / 3)]

/-- The three jump matrices. -/
noncomputable def besselJump (α : ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; -exp (π * α * I), 1], !![0, -1; 1, 0], !![1, 0; -exp (-(π * α * I)), 1]]

/-- Rays and jumps of the Bessel problem. All rays are oriented outward. -/
noncomputable def besselJumpData (α : ℝ) : JumpData (Fin 2) (Fin 3) where
  ray k := Ray.ofAngle (besselAngle k)
  jump k _ := besselJump α k

/-- The sector `Ω₁`, `|arg ζ| < 2π/3`. -/
def besselOmega : Set ℂ := {ζ | ζ ≠ 0 ∧ |arg ζ| < 2 * π / 3}

/-- The behaviour prescribed at the origin. -/
def besselLocal (α : ℝ) (Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (α < 0 → Ψ =O[𝓝[(besselJumpData α).contourᶜ] 0] fun ζ ↦ ‖ζ‖ ^ (α / 2)) ∧
  (α = 0 → Ψ =O[𝓝[(besselJumpData α).contourᶜ] 0] fun ζ ↦ Real.log ‖ζ‖) ∧
  (0 < α → (∀ i, (fun ζ ↦ Ψ ζ i 0) =O[𝓝[besselOmega] 0] fun ζ ↦ ‖ζ‖ ^ (α / 2)) ∧
    (∀ i, (fun ζ ↦ Ψ ζ i 1) =O[𝓝[besselOmega] 0] fun ζ ↦ ‖ζ‖ ^ (-α / 2)) ∧
    Ψ =O[𝓝[(besselJumpData α).contourᶜ \ besselOmega] 0] fun ζ ↦ ‖ζ‖ ^ (-α / 2))

/-- `(2πζ^(1/2))^(-σ₃/2) M₀`, with `M₀ = (1/√2) [[1, i], [i, 1]]`. -/
noncomputable def besselLeft (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ), 0; 0, (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)] *
    ((Real.sqrt 2 : ℂ)⁻¹ • !![1, I; I, 1])

/-- `exp (2 ζ^(1/2) σ₃)`. -/
noncomputable def besselRight (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (2 * ζ ^ (1 / 2 : ℂ)), 0; 0, exp (-(2 * ζ ^ (1 / 2 : ℂ)))]

/-- The coefficient `Ψ₁(α)` of `ζ^(-1/2)`. -/
noncomputable def besselPsiOne (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 16 : ℂ) • !![-(4 * (α : ℂ) ^ 2 + 1), -2 * I; -2 * I, 4 * (α : ℂ) ^ 2 + 1]

/-- **The Bessel model Riemann-Hilbert problem.** -/
noncomputable def besselRHP (α : ℝ) : ModelRHP (Fin 2) (Fin 3) where
  toJumpData := besselJumpData α
  localBehavior := besselLocal α
  leftFactor := besselLeft
  rightFactor := besselRight
  expansion ζ := 1 + ζ ^ (-1 / 2 : ℂ) • besselPsiOne α
  decay := 1

variable {α : ℝ}

/-! ### The contour -/

theorem besselAngle_mem (k : Fin 3) : besselAngle k ∈ Ioc (-π) π := by
  have := Real.pi_pos
  fin_cases k <;> norm_num [besselAngle, mem_Ioc] <;> first | linarith | (constructor <;> linarith)

theorem besselAngle_injective : Function.Injective besselAngle := by
  have := Real.pi_pos
  intro j k h
  fin_cases j <;> fin_cases k <;> simp [besselAngle] at h ⊢ <;> linarith

theorem notMem_bessel_contour {ζ : ℂ} : ζ ∈ (besselJumpData α).contourᶜ ↔
    ζ ≠ 0 ∧ arg ζ ≠ 2 * π / 3 ∧ arg ζ ≠ π ∧ arg ζ ≠ -(2 * π / 3) := by
  simp only [JumpData.contour, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · intro h
    have h' : ∀ k, ζ ≠ 0 ∧ arg ζ ≠ besselAngle k := fun k ↦
      not_or.1 (mt (Ray.mem_closedCarrier_ofAngle (besselAngle_mem k)).2 (h k))
    exact ⟨(h' 0).1, (h' 0).2, (h' 1).2, (h' 2).2⟩
  · rintro ⟨h0, h1, h2, h3⟩ k hk
    rcases (Ray.mem_closedCarrier_ofAngle (besselAngle_mem k)).1 hk with h | h
    · exact h0 h
    · fin_cases k
      exacts [h1 h, h2 h, h3 h]

theorem bessel_disjoint : Pairwise fun j k ↦
    Disjoint ((besselRHP α).ray j).carrier ((besselRHP α).ray k).carrier := fun j k h ↦
  Ray.disjoint_ofAngle (besselAngle_mem j) (besselAngle_mem k) (besselAngle_injective.ne h)

theorem bessel_basePoints {s : ℂ} (hs : s ∈ (besselRHP α).basePoints) : s = 0 := by
  obtain ⟨k, rfl⟩ := hs; rfl

theorem besselOmega_subset : besselOmega ⊆ (besselJumpData α).contourᶜ := by
  rintro ζ ⟨h0, h1⟩
  have hπ := Real.pi_pos
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  exact notMem_bessel_contour.2 ⟨h0, h3.ne, by linarith, h2.ne'⟩

theorem neBot_besselOmega : (𝓝[besselOmega] (0 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have := Real.pi_pos
  exact ⟨ofReal_ne_zero.2 hr.ne', by rw [arg_ofReal_of_nonneg hr.le, abs_zero]; positivity⟩

/-! ### The factors at infinity -/

private theorem two_pi_ne : (2 * π : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)

private theorem inv_sqrt_two_sq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem besselLeft_eq (ζ : ℂ) : besselLeft ζ =
    !![(Real.sqrt 2 : ℂ)⁻¹ * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ),
      (Real.sqrt 2 : ℂ)⁻¹ * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) * I;
      (Real.sqrt 2 : ℂ)⁻¹ * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) * I,
      (Real.sqrt 2 : ℂ)⁻¹ * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [besselLeft, Matrix.mul_apply] <;> ring

private theorem half_mul {ζ : ℂ} (h : ζ ≠ 0) :
    (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
  rw [← cpow_add _ _ (mul_ne_zero two_pi_ne (sqrt_ne_zero' h))]; norm_num

theorem det_besselLeft {ζ : ℂ} (h : ζ ≠ 0) : (besselLeft ζ).det = 1 := by
  rw [besselLeft_eq, Matrix.det_fin_two_of]
  have h1 := half_mul h
  generalize (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) = X at *
  generalize (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = Y at *
  linear_combination 2 * X * Y * inv_sqrt_two_sq + h1 -
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * X * Y * I_sq

theorem det_besselRight (ζ : ℂ) : (besselRight ζ).det = 1 := by
  rw [besselRight, Matrix.det_fin_two_of, ← exp_add]; simp

theorem besselLeft_inv {ζ : ℂ} (h : ζ ≠ 0) : (besselLeft ζ)⁻¹ =
    !![(Real.sqrt 2 : ℂ)⁻¹ * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ),
      -((Real.sqrt 2 : ℂ)⁻¹ * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) * I);
      -((Real.sqrt 2 : ℂ)⁻¹ * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) * I),
      (Real.sqrt 2 : ℂ)⁻¹ * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ)] := by
  rw [inv_eq_of_det_one (det_besselLeft h), besselLeft_eq]; simp

theorem besselRight_inv (ζ : ℂ) : (besselRight ζ)⁻¹ =
    !![exp (-(2 * ζ ^ (1 / 2 : ℂ))), 0; 0, exp (2 * ζ ^ (1 / 2 : ℂ))] := by
  rw [inv_eq_of_det_one (det_besselRight ζ), besselRight]; simp

theorem norm_two_sqrt (ζ : ℂ) : ‖2 * ζ ^ (1 / 2 : ℂ)‖ = 2 * ‖ζ‖ ^ (1 / 2 : ℝ) := by
  rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]; norm_num

private theorem isBigO_half {a : ℝ} (ha : a ≤ 1 / 2) {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (c : ℂ) :
    (fun ζ : ℂ ↦ c * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (a : ℂ)) =O[l] fun ζ ↦ ‖ζ‖ ^ (1 / 4 : ℝ) := by
  refine IsBigO.const_mul_left (IsBigO.of_bound ((2 * π) ^ a) ?_) c
  filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono hl] with ζ hζ
  have hπ := Real.pi_pos
  have e : ‖2 * π * ζ ^ (1 / 2 : ℂ)‖ = 2 * π * ‖ζ‖ ^ (1 / 2 : ℝ) := by
    rw [show 2 * π * ζ ^ (1 / 2 : ℂ) = π * (2 * ζ ^ (1 / 2 : ℂ)) by ring, norm_mul, norm_two_sqrt,
      norm_real, Real.norm_of_nonneg hπ.le]; ring
  rw [norm_cpow_real, Real.norm_of_nonneg (by positivity), e,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hζ ?_) (by positivity)
  linarith

theorem isBigO_besselLeft {l : Filter ℂ} (hl : l ≤ cobounded ℂ) :
    (fun ζ ↦ besselLeft ζ) =O[l] (fun ζ ↦ ‖ζ‖ ^ (1 / 4 : ℝ)) ∧
    (fun ζ ↦ (besselLeft ζ)⁻¹) =O[l] (fun ζ ↦ ‖ζ‖ ^ (1 / 4 : ℝ)) := by
  have h1 := isBigO_half (a := -1 / 2) (by norm_num) hl
  have h2 := isBigO_half (a := 1 / 2) le_rfl hl
  push_cast at h1 h2
  constructor
  · refine isBigO_matrix fun i j ↦ ?_
    simp only [besselLeft_eq]
    fin_cases i <;> fin_cases j
    · exact h1 (Real.sqrt 2 : ℂ)⁻¹
    · exact (h1 ((Real.sqrt 2 : ℂ)⁻¹ * I)).congr_left fun ζ ↦ mul_right_comm _ _ _
    · exact (h2 ((Real.sqrt 2 : ℂ)⁻¹ * I)).congr_left fun ζ ↦ mul_right_comm _ _ _
    · exact h2 (Real.sqrt 2 : ℂ)⁻¹
  · have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := by
      filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl]
        with ζ hζ using norm_pos_iff.1 hζ
    refine IsBigO.congr' (isBigO_matrix fun i j ↦ ?_)
      (h0.mono fun ζ hζ ↦ (besselLeft_inv hζ).symm) .rfl
    fin_cases i <;> fin_cases j
    · exact h2 (Real.sqrt 2 : ℂ)⁻¹
    · exact (h1 ((Real.sqrt 2 : ℂ)⁻¹ * I)).neg_left.congr_left fun ζ ↦
        congrArg Neg.neg (mul_right_comm _ _ _)
    · exact (h2 ((Real.sqrt 2 : ℂ)⁻¹ * I)).neg_left.congr_left fun ζ ↦
        congrArg Neg.neg (mul_right_comm _ _ _)
    · exact h1 (Real.sqrt 2 : ℂ)⁻¹

/-! ### Admissibility -/

private theorem norm_tendsto_zero {s : Set ℂ} (hs : ∀ ζ ∈ s, ζ ≠ 0) :
    Tendsto (fun ζ : ℂ ↦ ‖ζ‖) (𝓝[s] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw using norm_pos_iff.2 (hs w hw)

private theorem isLittleO_rpow_zero {a : ℝ} (h : -1 < a) {s : Set ℂ} (hs : ∀ ζ ∈ s, ζ ≠ 0) :
    (fun ζ : ℂ ↦ ‖ζ‖ ^ a) =o[𝓝[s] 0] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
  have h1 : (fun x : ℝ ↦ x ^ (a + 1)) =o[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
    refine (isLittleO_one_iff ℝ).2 ?_
    have := (Real.continuousAt_rpow_const 0 (a + 1) (.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (isBigO_refl (fun x : ℝ ↦ x ^ (-1 : ℝ)) (𝓝[>] 0)).mul_isLittleO h1
  have h3 : (fun x : ℝ ↦ x ^ a) =o[𝓝[>] 0] fun x ↦ x ^ (-1 : ℝ) := by
    refine h2.congr' ?_ (.of_forall fun x ↦ mul_one _)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← Real.rpow_add hx]; congr 1; ring
  exact h3.comp_tendsto (norm_tendsto_zero hs)

private theorem hasWeakSingularity_of {E : Type*} [NormedAddCommGroup E] {Φ : ℂ → E} {a : ℝ}
    {g : ℂ → ℝ} (h1 : Φ =O[𝓝[(besselJumpData α).contourᶜ] 0] fun ζ ↦ ‖ζ‖ ^ (-a))
    (h2 : Φ =O[𝓝[besselOmega] 0] g) (hg : g =o[𝓝[besselOmega] 0] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ)) :
    HasWeakSingularity Φ (besselRHP α).contour 0 := by
  refine ⟨⌈a⌉₊, h1.trans (IsBigO.of_bound 1 ?_), _, neBot_besselOmega,
    nhdsWithin_mono _ besselOmega_subset, (h2.trans_isLittleO hg).trans_isBigO
      (IsBigO.of_bound 1 ?_)⟩
  · have hball : ∀ᶠ ζ in 𝓝[(besselJumpData α).contourᶜ] (0 : ℂ), ‖ζ‖ < 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with w hw
      simpa using hw
    filter_upwards [self_mem_nhdsWithin, hball] with ζ hζ h3
    have h0 := norm_pos_iff.2 (notMem_bessel_contour.1 hζ).1
    rw [sub_zero, one_mul, norm_inv, norm_pow, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_neg h0.le]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h3.le (neg_le_neg (Nat.le_ceil a))
  · refine .of_forall fun ζ ↦ ?_
    rw [sub_zero, one_mul, norm_inv, Real.rpow_neg_one, norm_inv, norm_norm]

/-- The local behaviour, reduced to what is needed for uniqueness. -/
private theorem besselLocal_bounds (hα : -1 < α) : ∃ (a : ℝ) (g₀ g₁ : ℂ → ℝ),
    ((fun ζ ↦ g₀ ζ * g₁ ζ) =o[𝓝[besselOmega] 0] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ)) ∧
    ∀ Ψ, besselLocal α Ψ → (∀ i, (fun ζ ↦ Ψ ζ i 0) =O[𝓝[besselOmega] 0] g₀) ∧
      (∀ i, (fun ζ ↦ Ψ ζ i 1) =O[𝓝[besselOmega] 0] g₁) ∧
      Ψ =O[𝓝[(besselJumpData α).contourᶜ] 0] fun ζ ↦ ‖ζ‖ ^ (-a) := by
  have hle : 𝓝[besselOmega] (0 : ℂ) ≤ 𝓝[(besselJumpData α).contourᶜ] 0 :=
    nhdsWithin_mono _ besselOmega_subset
  have hO : ∀ ζ ∈ besselOmega, ζ ≠ 0 := fun _ h ↦ h.1
  have hpow : ∀ (s : Set ℂ), (∀ ζ ∈ s, ζ ≠ 0) → ∀ b : ℝ,
      (fun ζ : ℂ ↦ ‖ζ‖ ^ b * ‖ζ‖ ^ b) =ᶠ[𝓝[s] 0] fun ζ ↦ ‖ζ‖ ^ (2 * b) := by
    intro s hs b
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [← Real.rpow_add (norm_pos_iff.2 (hs ζ hζ))]; congr 1; ring
  rcases lt_trichotomy α 0 with h | h | h
  · refine ⟨-(α / 2), _, _, (isLittleO_rpow_zero (a := 2 * (α / 2)) (by linarith) hO).congr'
      (hpow _ hO _).symm .rfl, fun Ψ hΨ ↦ ?_⟩
    have h1 := hΨ.1 h
    refine ⟨fun i ↦ (isBigO_entry h1 i 0).mono hle, fun i ↦ (isBigO_entry h1 i 1).mono hle, ?_⟩
    simpa only [neg_neg] using h1
  · have hlog : ∀ s : Set ℂ, (∀ ζ ∈ s, ζ ≠ 0) →
        (fun ζ : ℂ ↦ Real.log ‖ζ‖) =o[𝓝[s] 0] fun ζ ↦ ‖ζ‖ ^ (-(1 / 2) : ℝ) := fun s hs ↦
      (isLittleO_log_rpow_nhdsGT_zero (by norm_num)).comp_tendsto (norm_tendsto_zero hs)
    refine ⟨1 / 2, _, _, ((hlog _ hO).mul (hlog _ hO)).congr' .rfl ?_, fun Ψ hΨ ↦ ?_⟩
    · refine (hpow _ hO _).trans (.of_forall fun ζ ↦ ?_)
      norm_num
    · have h1 := hΨ.2.1 h
      exact ⟨fun i ↦ (isBigO_entry h1 i 0).mono hle, fun i ↦ (isBigO_entry h1 i 1).mono hle,
        h1.trans (hlog _ fun ζ hζ ↦ (notMem_bessel_contour.1 hζ).1).isBigO⟩
  · refine ⟨α / 2, fun ζ ↦ ‖ζ‖ ^ (α / 2), fun ζ ↦ ‖ζ‖ ^ (-α / 2), ?_, fun Ψ hΨ ↦ ?_⟩
    · refine (isLittleO_rpow_zero (a := 0) (by norm_num) hO).congr' ?_ .rfl
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      rw [← Real.rpow_add (norm_pos_iff.2 (hO ζ hζ))]; congr 1; ring
    · obtain ⟨h1, h2, h3⟩ := hΨ.2.2 h
      refine ⟨h1, h2, ?_⟩
      rw [← neg_div]
      have e : (besselJumpData α).contourᶜ =
          besselOmega ∪ ((besselJumpData α).contourᶜ \ besselOmega) :=
        (union_sdiff_cancel besselOmega_subset).symm
      rw [e, nhdsWithin_union]
      refine IsBigO.sup (isBigO_matrix fun i j ↦ ?_) h3
      fin_cases j
      · refine (h1 i).trans (IsBigO.of_bound 1 ?_)
        have hball : ∀ᶠ ζ in 𝓝[besselOmega] (0 : ℂ), ‖ζ‖ < 1 := by
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with w hw
          simpa using hw
        filter_upwards [self_mem_nhdsWithin, hball] with ζ hζ h4
        rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 (hO ζ hζ)) h4.le (by linarith)
      · exact h2 i

theorem besselRHP_admissible (hα : -1 < α) : (besselRHP α).Admissible where
  disjoint := bessel_disjoint
  det_jump := by
    intro k z _
    change (besselJump α k).det = 1
    fin_cases k <;> simp [besselJump, Matrix.det_fin_two]
  det_factor := by
    refine eventually_inf_principal.2 (.of_forall fun ζ hζ ↦ ?_)
    change (besselLeft ζ).det * (besselRight ζ).det = 1
    rw [det_besselLeft (notMem_bessel_contour.1 hζ).1, det_besselRight, one_mul]
  tendsto_expansion := by
    have h1 : Tendsto (fun ζ : ℂ ↦ ζ ^ (-1 / 2 : ℂ)) (besselRHP α).atInfinity (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      have h2 := ((tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp
        tendsto_norm_cobounded_atTop).mono_left
        (inf_le_left : (besselRHP α).atInfinity ≤ cobounded ℂ)
      refine h2.congr fun ζ ↦ ?_
      rw [show (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]; rfl
    have h2 := (h1.smul_const (besselPsiOne α)).const_add 1
    rw [zero_smul, add_zero] at h2
    exact h2
  decay_pos := by norm_num [besselRHP]
  isLittleO_leftFactor := by
    have hl : (besselRHP α).atInfinity ≤ cobounded ℂ := inf_le_left
    obtain ⟨h1, h2⟩ := isBigO_besselLeft hl
    refine (h1.norm_left.mul h2.norm_left).trans_isLittleO ?_
    have hpos : ∀ᶠ ζ : ℂ in (besselRHP α).atInfinity, 0 < ‖ζ‖ :=
      (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl
    have h4 := isLittleO_norm_rpow (show (1 / 2 : ℝ) < 1 by norm_num) hl
    refine h4.congr' ?_ .rfl
    filter_upwards [hpos] with ζ hζ
    rw [← Real.rpow_add hζ]; norm_num
  weak_det := by
    intro Ψ hΨ s hs
    rw [bessel_basePoints hs]
    obtain ⟨a, g₀, g₁, hg, hb⟩ := besselLocal_bounds hα
    obtain ⟨b0, b1, b2⟩ := hb Ψ hΨ
    have b := isBigO_entry b2
    refine hasWeakSingularity_of (a := 2 * a) ?_ ?_ hg
    · have h3 := ((b 0 0).mul (b 1 1)).sub ((b 0 1).mul (b 1 0))
      simp only [Matrix.det_fin_two]
      refine h3.congr' .rfl ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      rw [← Real.rpow_add (norm_pos_iff.2 (notMem_bessel_contour.1 hζ).1)]; congr 1; ring
    · simp only [Matrix.det_fin_two]
      exact ((b0 0).mul (b1 1)).sub (((b0 1).mul (b1 0)).congr_left fun ζ ↦ mul_comm _ _)
  weak_mul_adjugate := by
    intro Ψ Ψ' hΨ hΨ' s hs
    rw [bessel_basePoints hs]
    obtain ⟨a, g₀, g₁, hg, hb⟩ := besselLocal_bounds hα
    obtain ⟨b0, b1, b2⟩ := hb Ψ hΨ
    obtain ⟨c0, c1, c2⟩ := hb Ψ' hΨ'
    refine hasWeakSingularity_of (a := 2 * a) ?_ ?_ hg
    · have c := isBigO_entry c2
      have h2 : (fun z ↦ (Ψ' z).adjugate) =O[𝓝[(besselJumpData α).contourᶜ] 0]
          fun ζ ↦ ‖ζ‖ ^ (-a) := by
        refine isBigO_matrix fun i j ↦ ?_
        simp only [Matrix.adjugate_fin_two]
        fin_cases i <;> fin_cases j
        exacts [c 1 1, (c 0 1).neg_left, (c 1 0).neg_left, c 0 0]
      refine (b2.mul h2).congr' .rfl ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      rw [← Real.rpow_add (norm_pos_iff.2 (notMem_bessel_contour.1 hζ).1)]; congr 1; ring
    · refine isBigO_matrix fun i j ↦ ?_
      have hswap : ∀ i j, (fun ζ ↦ Ψ ζ i 1 * Ψ' ζ j 0) =O[𝓝[besselOmega] 0]
          fun ζ ↦ g₀ ζ * g₁ ζ := fun i j ↦
        ((b1 i).mul (c0 j)).congr_right fun ζ ↦ mul_comm _ _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
      fin_cases j
      · refine (((b0 i).mul (c1 1)).sub (hswap i 1)).congr_left fun ζ ↦ ?_
        simp [sub_eq_add_neg]
      · refine ((hswap i 0).sub ((b0 i).mul (c1 0))).congr_left fun ζ ↦ ?_
        simp; ring

/-- Every solution of the Bessel problem has determinant one. -/
theorem bessel_det_eq_one (hα : -1 < α) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (besselRHP α).IsSolution Ψ) : ∀ ζ ∈ (besselRHP α).contourᶜ, (Ψ ζ).det = 1 :=
  (besselRHP_admissible hα).det_eq_one h

/-- The Bessel problem has at most one solution. -/
theorem bessel_unique (hα : -1 < α) {Ψ Ψ' : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (besselRHP α).IsSolution Ψ) (h' : (besselRHP α).IsSolution Ψ') :
    ∀ ζ ∈ (besselRHP α).contourᶜ, Ψ ζ = Ψ' ζ :=
  (besselRHP_admissible hα).unique h h'

/-! ### The explicit solution -/

/-- The solution in `|arg ζ| < 2π/3`, as a function of `w = 2 ζ^(1/2)`. -/
noncomputable def besselMatOne (α : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![besselI α w, I / π * besselK α w; π * I * besselITheta α w, -besselKTheta α w]

/-- The solution in `arg ζ > 2π/3`, as a function of `w = 2 ζ^(1/2)`. -/
noncomputable def besselMatTwo (α : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(I / π * besselK α (-w)), I / π * besselK α w; besselKTheta α (-w), -besselKTheta α w]

/-- The solution in `arg ζ < -2π/3`, as a function of `w = 2 ζ^(1/2)`. -/
noncomputable def besselMatThree (α : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![I / π * besselK α (-w), I / π * besselK α w; -besselKTheta α (-w), -besselKTheta α w]

/-- **The Bessel parametrix.** -/
noncomputable def besselPsi (α : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if arg ζ < -(2 * π / 3) then besselMatThree α (2 * ζ ^ (1 / 2 : ℂ))
  else if arg ζ < 2 * π / 3 then besselMatOne α (2 * ζ ^ (1 / 2 : ℂ))
  else besselMatTwo α (2 * ζ ^ (1 / 2 : ℂ))

theorem besselPsi_one {ζ : ℂ} (h : arg ζ ∈ Ioo (-(2 * π / 3)) (2 * π / 3)) :
    besselPsi α ζ = besselMatOne α (2 * ζ ^ (1 / 2 : ℂ)) := by
  rw [besselPsi, ite_eq_right (by linarith [h.1]), ite_eq_left h.2]

theorem besselPsi_two {ζ : ℂ} (h : 2 * π / 3 < arg ζ) :
    besselPsi α ζ = besselMatTwo α (2 * ζ ^ (1 / 2 : ℂ)) := by
  have := Real.pi_pos
  rw [besselPsi, ite_eq_right (by linarith), ite_eq_right (by linarith)]

theorem besselPsi_three {ζ : ℂ} (h : arg ζ < -(2 * π / 3)) :
    besselPsi α ζ = besselMatThree α (2 * ζ ^ (1 / 2 : ℂ)) := by
  rw [besselPsi, ite_eq_left h]

private theorem pi_I_div (x : ℂ) : I / π * (π * I * x) = -x := by
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  linear_combination x * I_sq

/-- The jump across `arg ζ = 2π/3` is the connection formula. -/
theorem besselMatTwo_eq (hα : -1 < α) {w : ℂ} (hw : w ∈ besselUpper) :
    besselMatTwo α w = besselMatOne α w * !![1, 0; -exp (π * α * I), 1] := by
  have h1 := besselK_neg_arg_upper hα hw
  have h2 := besselKTheta_neg_arg_upper hα hw
  have h3 := pi_I_div (besselI α w)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [besselMatOne, besselMatTwo, Matrix.mul_apply]
  · linear_combination -(I / π) * h1 - h3
  · linear_combination h2

/-- The jump across `arg ζ = -2π/3` is the connection formula. -/
theorem besselMatOne_eq (hα : -1 < α) {w : ℂ} (hw : -w ∈ besselUpper) :
    besselMatOne α w = besselMatThree α w * !![1, 0; -exp (-(π * α * I)), 1] := by
  have h1 := besselK_neg_arg_lower hα hw
  have h2 := besselKTheta_neg_arg_lower hα hw
  have h3 := pi_I_div (besselI α w)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [besselMatOne, besselMatThree, Matrix.mul_apply]
  · linear_combination -(I / π) * h1 + h3
  · linear_combination h2

theorem besselMatThree_neg (w : ℂ) :
    besselMatThree α (-w) = besselMatTwo α w * !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [besselMatTwo, besselMatThree, Matrix.mul_apply]

/-! ### Differentiability -/

private theorem diffK {w : ℂ} (hw : w ∈ besselSector) :
    DifferentiableAt ℂ (besselK α) w ∧ DifferentiableAt ℂ (besselKTheta α) w :=
  ⟨(differentiableOn_besselK α).differentiableAt (isOpen_besselSector.mem_nhds hw),
    (differentiableOn_besselKTheta α).differentiableAt (isOpen_besselSector.mem_nhds hw)⟩

private theorem differentiableAt_matrix {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (h : ∀ i j, DifferentiableAt ℂ (fun z ↦ F z i j) z) : DifferentiableAt ℂ F z := by
  rw [← differentiableWithinAt_univ]
  exact ModelRHP.differentiableWithinAt_matrix fun i j ↦ (h i j).differentiableWithinAt

theorem differentiableAt_besselMatOne {w : ℂ} (hw : w ∈ besselSector) :
    DifferentiableAt ℂ (besselMatOne α) w := by
  obtain ⟨h1, h2⟩ := diffK (α := α) hw
  have hs := isOpen_slitPlane.mem_nhds (mem_slitPlane_of_mem_besselSector hw)
  have h3 := (differentiableOn_besselI α).differentiableAt hs
  have h4 := (differentiableOn_besselITheta α).differentiableAt hs
  refine differentiableAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 => exact h3
  | 0, 1 => exact h1.const_mul _
  | 1, 0 => exact h4.const_mul _
  | 1, 1 => exact h2.neg

theorem differentiableAt_besselMatTwo {w : ℂ} (hw : w ∈ besselSector) (hw' : -w ∈ besselSector) :
    DifferentiableAt ℂ (besselMatTwo α) w := by
  obtain ⟨h1, h2⟩ := diffK (α := α) hw
  obtain ⟨h3, h4⟩ := diffK (α := α) hw'
  have h3 := h3.comp w differentiableAt_id.neg
  have h4 := h4.comp w differentiableAt_id.neg
  refine differentiableAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 => exact (h3.const_mul _).neg
  | 0, 1 => exact h1.const_mul _
  | 1, 0 => exact h4
  | 1, 1 => exact h2.neg

theorem differentiableAt_besselMatThree {w : ℂ} (hw : w ∈ besselSector)
    (hw' : -w ∈ besselSector) : DifferentiableAt ℂ (besselMatThree α) w := by
  obtain ⟨h1, h2⟩ := diffK (α := α) hw
  obtain ⟨h3, h4⟩ := diffK (α := α) hw'
  have h3 := h3.comp w differentiableAt_id.neg
  have h4 := h4.comp w differentiableAt_id.neg
  refine differentiableAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 => exact h3.const_mul _
  | 0, 1 => exact h1.const_mul _
  | 1, 0 => exact h4.neg
  | 1, 1 => exact h2.neg

/-! ### The variable `w = 2 ζ^(1/2)` -/

private theorem arg_w {ζ : ℂ} (h : ζ ≠ 0) : arg (2 * ζ ^ (1 / 2 : ℂ)) = arg ζ / 2 := by
  have h1 := arg_ofReal_mul (r := 2) two_pos (ζ ^ (1 / 2 : ℂ))
  rw [ofReal_ofNat] at h1
  rw [h1, arg_sqrt h]

private theorem w_ne_zero {ζ : ℂ} (h : ζ ≠ 0) : 2 * ζ ^ (1 / 2 : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (sqrt_ne_zero' h)

theorem re_w_pos {ζ : ℂ} (h : ζ ≠ 0) (h1 : arg ζ ≠ π) : 0 < (2 * ζ ^ (1 / 2 : ℂ)).re := by
  have h2 := neg_pi_lt_arg ζ
  have h3 := lt_of_le_of_ne (arg_le_pi ζ) h1
  rw [← norm_mul_cos_arg, arg_w h]
  exact mul_pos (norm_pos_iff.2 (w_ne_zero h))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

private theorem mem_upper_of_arg {w : ℂ} (h0 : w ≠ 0) (h1 : π / 3 ≤ arg w) (h2 : arg w ≤ π / 2) :
    w ∈ besselUpper := by
  have hπ := Real.pi_pos
  have hn := norm_pos_iff.2 h0
  have hc : 0 ≤ Real.cos (arg w) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩
  have hc2 : Real.cos (arg w) ≤ 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1
  have hs : 0 < Real.sin (arg w) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsc := Real.sin_sq_add_cos_sq (arg w)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7' := Real.sqrt_nonneg 7
  have key : Real.sqrt 7 * Real.cos (arg w) < 3 * Real.sin (arg w) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, h7]; nlinarith
  have e1 := norm_mul_cos_arg w
  have e2 := norm_mul_sin_arg w
  constructor
  · rw [← e1, ← e2]; nlinarith [mul_lt_mul_of_pos_left key hn]
  · rw [← e1, ← e2]
    have : 0 ≤ Real.sqrt 7 * (‖w‖ * Real.cos (arg w)) := by positivity
    have : 0 < ‖w‖ * Real.sin (arg w) := by positivity
    linarith

theorem w_mem_upper {ζ : ℂ} (h : ζ ≠ 0) (h1 : 2 * π / 3 ≤ arg ζ) :
    2 * ζ ^ (1 / 2 : ℂ) ∈ besselUpper :=
  mem_upper_of_arg (w_ne_zero h) (by rw [arg_w h]; linarith)
    (by rw [arg_w h]; linarith [arg_le_pi ζ])

theorem neg_w_mem_upper {ζ : ℂ} (h : ζ ≠ 0) (h1 : arg ζ ≤ -(2 * π / 3)) :
    -(2 * ζ ^ (1 / 2 : ℂ)) ∈ besselUpper := by
  -- `conj w` lies in the upper sector, which is symmetric about the imaginary axis
  have h2 := neg_pi_lt_arg ζ
  have hc : arg ((starRingEnd ℂ) (2 * ζ ^ (1 / 2 : ℂ))) = -(arg ζ / 2) := by
    rw [arg_conj, ite_eq_right (by rw [arg_w h]; linarith [Real.pi_pos]), arg_w h]
  have h3 := mem_upper_of_arg (w := (starRingEnd ℂ) (2 * ζ ^ (1 / 2 : ℂ)))
    ((map_ne_zero _).2 (w_ne_zero h)) (by rw [hc]; linarith) (by rw [hc]; linarith)
  obtain ⟨h4, h5⟩ := h3
  rw [conj_re, conj_im] at h4 h5
  exact ⟨by rw [neg_re, neg_im]; linarith, by rw [neg_re, neg_im]; linarith⟩

private theorem differentiableAt_w {ζ : ℂ} (h : ζ ∈ slitPlane) :
    DifferentiableAt ℂ (fun ζ : ℂ ↦ 2 * ζ ^ (1 / 2 : ℂ)) ζ :=
  ((differentiableAt_id).cpow_const h).const_mul 2

theorem bessel_differentiableOn :
    DifferentiableOn ℂ (besselPsi α) (besselRHP α).contourᶜ := by
  have hπ := Real.pi_pos
  intro ζ hζ
  obtain ⟨h0, h1, h2, h3⟩ := notMem_bessel_contour.1 hζ
  have h5 := neg_pi_lt_arg ζ
  have h6 : arg ζ < π := lt_of_le_of_ne (arg_le_pi ζ) h2
  have hs : ζ ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨h2, h0⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_or_gt_of_ne h3 with h | h
  · have hm := mem_besselUpper (neg_w_mem_upper h0 h.le)
    rw [neg_neg] at hm
    refine ((differentiableAt_besselMatThree (α := α) hm.2.2 hm.2.1).comp ζ
      (differentiableAt_w hs)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_arg_mem (by linarith) h0 ⟨h5, h⟩] with w hw
      using besselPsi_three hw.2.2
  · rcases lt_or_gt_of_ne h1 with h' | h'
    · refine ((differentiableAt_besselMatOne (α := α)
        (mem_besselSector_of_re_pos (re_w_pos h0 h2))).comp ζ
        (differentiableAt_w hs)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_arg_mem (by linarith) h0 ⟨h, h'⟩] with w hw
        using besselPsi_one hw.2
    · have hm := mem_besselUpper (w_mem_upper h0 h'.le)
      refine ((differentiableAt_besselMatTwo (α := α) hm.2.1 hm.2.2).comp ζ
        (differentiableAt_w hs)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_arg_mem le_rfl h0 ⟨h', h6⟩] with w hw
        using besselPsi_two hw.2.1

/-! ### The jumps -/

/-- `ζ^(1/2) = i (-ζ)^(1/2)` in the upper half-plane. -/
private theorem sqrt_upper {ζ : ℂ} (h : 0 < ζ.im) :
    ζ ^ (1 / 2 : ℂ) = I * (-ζ) ^ (1 / 2 : ℂ) := by
  rw [neg_cpow_of_im_pos h, show -((π : ℂ) * (1 / 2) * I) = -(π / 2 * I) by ring, exp_neg,
    exp_pi_div_two_mul_I, inv_I]
  linear_combination ζ ^ (1 / 2 : ℂ) * I_sq

/-- `ζ^(1/2) = -i (-ζ)^(1/2)` in the lower half-plane. -/
private theorem sqrt_lower {ζ : ℂ} (h : ζ.im < 0) :
    ζ ^ (1 / 2 : ℂ) = -(I * (-ζ) ^ (1 / 2 : ℂ)) := by
  have h1 := sqrt_upper (ζ := -ζ) (by simpa using h)
  rw [neg_neg] at h1
  rw [h1]; linear_combination (ζ ^ (1 / 2 : ℂ)) * I_sq

private theorem tendsto_comp {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {W : ℂ → ℂ} {z : ℂ} (s : Set ℂ)
    (hF : DifferentiableAt ℂ F (W z)) (hW : DifferentiableAt ℂ W z) :
    Tendsto (fun ζ ↦ F (W ζ)) (𝓝[s] z) (𝓝 (F (W z))) :=
  (ContinuousAt.comp (g := F) hF.continuousAt hW.continuousAt).tendsto.mono_left nhdsWithin_le_nhds

theorem bessel_hasJump (hα : -1 < α) : (besselRHP α).HasJump (besselPsi α) := by
  have hπ := Real.pi_pos
  intro k z hz _
  fin_cases k
  · change z ∈ (Ray.ofAngle (2 * π / 3)).carrier at hz
    have hθ : 2 * π / 3 ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
    obtain ⟨h0, hz1⟩ := (Ray.mem_carrier_ofAngle ⟨hθ.1, hθ.2.le⟩).1 hz
    have hs : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨by rw [hz1]; linarith, h0⟩
    have hu := w_mem_upper h0 hz1.ge
    have hm := mem_besselUpper hu
    refine exists_boundaryValues (M := fun ζ ↦ besselMatOne α (2 * ζ ^ (1 / 2 : ℂ)))
      (M' := fun ζ ↦ besselMatTwo α (2 * ζ ^ (1 / 2 : ℂ))) ?_ ?_ ?_ ?_ (besselMatTwo_eq hα hu)
    · filter_upwards [Ray.eventually_right_ofAngle hθ (ε := 2 * π / 3) (by linarith) hz] with w hw
      exact besselPsi_one ⟨by linarith [hw.2.1], hw.2.2⟩
    · filter_upwards [Ray.eventually_left_ofAngle hθ (ε := 2 * π / 3) (by linarith) hz] with w hw
      exact besselPsi_two hw.2.1
    · exact tendsto_comp _ (differentiableAt_besselMatOne hm.2.1) (differentiableAt_w hs)
    · exact tendsto_comp _ (differentiableAt_besselMatTwo hm.2.1 hm.2.2) (differentiableAt_w hs)
  · change z ∈ (Ray.ofAngle π).carrier at hz
    obtain ⟨hz1, hz2⟩ := Ray.re_neg_of_mem_pi hz
    have hs : -z ∈ slitPlane := .inl (by simpa using hz1)
    have hd : DifferentiableAt ℂ (fun ζ : ℂ ↦ 2 * (I * (-ζ) ^ (1 / 2 : ℂ))) z :=
      ((differentiableAt_id.neg.cpow_const hs).const_mul I).const_mul 2
    -- the argument is on the positive imaginary axis
    have h0 : z ≠ 0 := by rintro rfl; simp at hz1
    have harg : arg z = π := arg_eq_pi_iff.2 ⟨hz1, hz2⟩
    have hw0 : 2 * (I * (-z) ^ (1 / 2 : ℂ)) = 2 * z ^ (1 / 2 : ℂ) := by
      have e : arg (-z) = 0 := by
        rw [arg_eq_zero_iff]; simp [hz2, hz1.le]
      have h1 : z = exp ((π : ℝ) * I) * -z := by rw [exp_pi_mul_I]; ring
      have h2 := exp_mul_cpow (neg_ne_zero.2 h0) (γ := π)
        (by rw [e, zero_add]; exact ⟨by linarith, le_rfl⟩) (1 / 2)
      rw [← h1, show (π : ℂ) * (1 / 2) * I = π / 2 * I by ring, exp_pi_div_two_mul_I] at h2
      rw [h2]
    have hu : 2 * (I * (-z) ^ (1 / 2 : ℂ)) ∈ besselUpper := by
      rw [hw0]; exact w_mem_upper h0 (by rw [harg]; linarith)
    have hm := mem_besselUpper hu
    refine exists_boundaryValues (M := fun ζ ↦ besselMatTwo α (2 * (I * (-ζ) ^ (1 / 2 : ℂ))))
      (M' := fun ζ ↦ besselMatThree α (-(2 * (I * (-ζ) ^ (1 / 2 : ℂ))))) ?_ ?_ ?_ ?_
      (besselMatThree_neg _)
    · filter_upwards [Ray.eventually_right_pi (ε := π / 3) (by linarith) hz, self_mem_nhdsWithin]
        with w hw hw'
      rw [besselPsi_two (by linarith [hw.2.1]), sqrt_upper (Ray.mem_right_pi.1 hw')]
    · filter_upwards [Ray.eventually_left_pi (ε := π / 3) (by linarith) hz, self_mem_nhdsWithin]
        with w hw hw'
      rw [besselPsi_three (by linarith [hw.2.2]), sqrt_lower (Ray.mem_left_pi.1 hw'), mul_neg]
    · exact tendsto_comp _ (differentiableAt_besselMatTwo hm.2.1 hm.2.2) hd
    · exact tendsto_comp _
        (differentiableAt_besselMatThree hm.2.2 (by rw [neg_neg]; exact hm.2.1)) hd.neg
  · change z ∈ (Ray.ofAngle (-(2 * π / 3))).carrier at hz
    have hθ : -(2 * π / 3) ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
    obtain ⟨h0, hz1⟩ := (Ray.mem_carrier_ofAngle ⟨hθ.1, hθ.2.le⟩).1 hz
    have hs : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨by rw [hz1]; linarith, h0⟩
    have hu := neg_w_mem_upper h0 hz1.le
    have hm := mem_besselUpper hu
    rw [neg_neg] at hm
    refine exists_boundaryValues (M := fun ζ ↦ besselMatThree α (2 * ζ ^ (1 / 2 : ℂ)))
      (M' := fun ζ ↦ besselMatOne α (2 * ζ ^ (1 / 2 : ℂ))) ?_ ?_ ?_ ?_ (besselMatOne_eq hα hu)
    · filter_upwards [Ray.eventually_right_ofAngle hθ (ε := 2 * π / 3) (by linarith) hz] with w hw
      exact besselPsi_three hw.2.2
    · filter_upwards [Ray.eventually_left_ofAngle hθ (ε := 2 * π / 3) (by linarith) hz] with w hw
      exact besselPsi_one ⟨hw.2.1, by linarith [hw.2.2]⟩
    · exact tendsto_comp _ (differentiableAt_besselMatThree hm.2.2 hm.2.1) (differentiableAt_w hs)
    · exact tendsto_comp _ (differentiableAt_besselMatOne hm.2.2) (differentiableAt_w hs)

/-! ### Behaviour at the origin -/

/-- The jump matrices are bounded, so `Ψ` is controlled by its expression in `Ω₁`. -/
private theorem exists_besselPsi_le (hα : -1 < α) : ∃ K : ℝ, ∀ ζ ∈ (besselJumpData α).contourᶜ,
    ‖besselPsi α ζ‖ ≤ K * ‖besselMatOne α (2 * ζ ^ (1 / 2 : ℂ))‖ := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -exp (π * α * I), 1]
  set B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; exp (-(π * α * I)), 1] with hB
  refine ⟨max 1 (max ‖A‖ ‖B‖), fun ζ hζ ↦ ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := notMem_bessel_contour.1 hζ
  have fin : ∀ (M C : Matrix (Fin 2) (Fin 2) ℂ), ‖C‖ ≤ max 1 (max ‖A‖ ‖B‖) →
      ‖M * C‖ ≤ max 1 (max ‖A‖ ‖B‖) * ‖M‖ := by
    intro M C hC
    refine (norm_mul_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)
  rcases lt_or_gt_of_ne h3 with h | h
  · have e := besselMatOne_eq hα (neg_w_mem_upper h0 h.le)
    have e2 : besselMatThree α (2 * ζ ^ (1 / 2 : ℂ)) =
        besselMatOne α (2 * ζ ^ (1 / 2 : ℂ)) * B := by
      have : (!![1, 0; -exp (-(π * α * I)), 1] : Matrix (Fin 2) (Fin 2) ℂ) * B = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hB, Matrix.mul_apply]
      rw [e, mul_assoc, this, mul_one]
    rw [besselPsi_three h, e2]
    exact fin _ _ ((le_max_right _ _).trans (le_max_right _ _))
  · rcases lt_or_gt_of_ne h1 with h' | h'
    · rw [besselPsi_one ⟨h, h'⟩]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
    · rw [besselPsi_two h', besselMatTwo_eq hα (w_mem_upper h0 h'.le)]
      exact fin _ _ ((le_max_left _ _).trans (le_max_right _ _))

private theorem tendsto_w_zero :
    Tendsto (fun ζ : ℂ ↦ 2 * ζ ^ (1 / 2 : ℂ)) (𝓝[(besselJumpData α).contourᶜ] 0)
      (𝓝[rightHalf] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [norm_two_sqrt]
    have h1 : Tendsto (fun x : ℝ ↦ 2 * x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (1 / 2) (.inr (by norm_num))).const_mul 2).tendsto
      simpa [Real.zero_rpow] using this
    refine (h1.comp ?_).mono_left nhdsWithin_le_nhds
    simpa using continuous_norm.tendsto (0 : ℂ)
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    obtain ⟨h0, -, h2, -⟩ := notMem_bessel_contour.1 hζ
    exact re_w_pos h0 h2

private theorem isBigO_w_rpow (a : ℝ) {l : Filter ℂ} :
    (fun ζ : ℂ ↦ ‖2 * ζ ^ (1 / 2 : ℂ)‖ ^ a) =O[l] fun ζ ↦ ‖ζ‖ ^ (a / 2) := by
  refine IsBigO.of_bound (2 ^ a) (.of_forall fun ζ ↦ ?_)
  rw [norm_two_sqrt, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (norm_nonneg _),
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact le_of_eq (by congr 2; ring)

private theorem isBigO_const_log (c : ℝ) : (fun _ : ℂ ↦ c)
    =O[𝓝[(besselJumpData α).contourᶜ] 0] fun ζ ↦ Real.log ‖ζ‖ := by
  have h := Real.tendsto_log_nhdsGT_zero.comp
    (norm_tendsto_zero fun ζ hζ ↦ (notMem_bessel_contour (α := α).1 hζ).1)
  exact (isLittleO_const_left.2 (.inr (tendsto_abs_atBot_atTop.comp h))).isBigO

private theorem matOne_isBigO {l : Filter ℂ} {g : ℂ → ℝ} {W : ℂ → ℂ}
    (h1 : (fun ζ ↦ besselI α (W ζ)) =O[l] g) (h2 : (fun ζ ↦ besselITheta α (W ζ)) =O[l] g)
    (h3 : (fun ζ ↦ besselK α (W ζ)) =O[l] g) (h4 : (fun ζ ↦ besselKTheta α (W ζ)) =O[l] g) :
    (fun ζ ↦ besselMatOne α (W ζ)) =O[l] g := by
  refine isBigO_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 => exact h1
  | 0, 1 => exact h3.const_mul_left _
  | 1, 0 => exact h2.const_mul_left _
  | 1, 1 => exact h4.neg_left

theorem bessel_localBehavior (hα : -1 < α) : besselLocal α (besselPsi α) := by
  obtain ⟨K, hK⟩ := exists_besselPsi_le hα
  set l := 𝓝[(besselJumpData α).contourᶜ] (0 : ℂ)
  have hPsi : besselPsi α =O[l] fun ζ ↦ besselMatOne α (2 * ζ ^ (1 / 2 : ℂ)) :=
    IsBigO.of_bound K (by filter_upwards [self_mem_nhdsWithin] with ζ hζ using hK ζ hζ)
  have hw := tendsto_w_zero (α := α)
  have hle : 𝓝[rightHalf] (0 : ℂ) ≤ 𝓝[slitPlane] 0 :=
    nhdsWithin_mono _ fun _ h ↦ mem_slitPlane_of_mem_besselSector (rightHalf_subset h)
  have hI1 := (((isBigO_besselI_zero α).1.mono hle).comp_tendsto hw).trans (isBigO_w_rpow α)
  have hI2 := (((isBigO_besselI_zero α).2.mono hle).comp_tendsto hw).trans (isBigO_w_rpow α)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hK1 := ((isBigO_besselK_zero h.ne).1.comp_tendsto hw).trans (isBigO_w_rpow _)
    have hK2 := ((isBigO_besselK_zero h.ne).2.comp_tendsto hw).trans (isBigO_w_rpow _)
    rw [abs_of_neg h, neg_neg] at hK1 hK2
    exact hPsi.trans (matOne_isBigO hI1 hI2 hK1 hK2)
  · subst h
    have one : (fun ζ : ℂ ↦ ‖ζ‖ ^ ((0 : ℝ) / 2)) =O[l] fun ζ ↦ Real.log ‖ζ‖ := by
      simpa using isBigO_const_log (α := 0) 1
    have hK1 : (fun ζ ↦ besselK 0 (2 * ζ ^ (1 / 2 : ℂ))) =O[l] fun ζ ↦ Real.log ‖ζ‖ := by
      refine (isBigO_besselK_zero_zero.comp_tendsto hw).trans ?_
      refine ((isBigO_const_log (α := 0) (Real.log 2)).add
        ((isBigO_refl (fun ζ : ℂ ↦ Real.log ‖ζ‖) l).const_mul_left (1 / 2))).congr' ?_ .rfl
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      have h0 := norm_pos_iff.2 (notMem_bessel_contour.1 hζ).1
      simp only [Function.comp]
      rw [norm_two_sqrt, Real.log_mul (by norm_num) (by positivity), Real.log_rpow h0]
    have hK2 := (isBigO_besselKTheta_zero_zero.comp_tendsto hw).trans (isBigO_const_log (α := 0) 1)
    exact hPsi.trans (matOne_isBigO (hI1.trans one) (hI2.trans one) hK1 hK2)
  · have hK1 := ((isBigO_besselK_zero h.ne').1.comp_tendsto hw).trans (isBigO_w_rpow _)
    have hK2 := ((isBigO_besselK_zero h.ne').2.comp_tendsto hw).trans (isBigO_w_rpow _)
    rw [abs_of_pos h] at hK1 hK2
    have hO : 𝓝[besselOmega] (0 : ℂ) ≤ l := nhdsWithin_mono _ besselOmega_subset
    have e : ∀ i j, (fun ζ ↦ besselMatOne α (2 * ζ ^ (1 / 2 : ℂ)) i j) =ᶠ[𝓝[besselOmega] 0]
        fun ζ ↦ besselPsi α ζ i j := by
      intro i j
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      obtain ⟨h1, h2⟩ := abs_lt.1 hζ.2
      rw [besselPsi_one ⟨h1, h2⟩]
    refine ⟨fun i ↦ IsBigO.congr' ?_ (e i 0) .rfl, fun i ↦ IsBigO.congr' ?_ (e i 1) .rfl, ?_⟩
    · match i with
      | 0 => exact hI1.mono hO
      | 1 => exact (hI2.mono hO).const_mul_left _
    · match i with
      | 0 => exact (hK1.mono hO).const_mul_left _
      | 1 => exact (hK2.mono hO).neg_left
    · have small : (fun ζ : ℂ ↦ ‖ζ‖ ^ (α / 2)) =O[l] fun ζ ↦ ‖ζ‖ ^ (-α / 2) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ζ hζ h4
        rw [mem_ball_zero_iff] at h4
        have h0 := norm_pos_iff.2 (notMem_bessel_contour.1 hζ).1
        rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_ge h0 h4.le (by linarith)
      exact (hPsi.trans (matOne_isBigO (hI1.trans small) (hI2.trans small) hK1 hK2)).mono
        (nhdsWithin_mono _ sdiff_subset)

/-! ### Asymptotics at infinity -/

/-- The rescaled entries of `M`, up to errors of size `δ`; here `s = (2w)^(1/2)`. -/
def BesselColumns (δ : ℝ) (a b w s : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ e₁ e₂ e₃ e₄ : ℂ,
    (‖e₁‖ ≤ δ ∧ ‖e₂‖ ≤ δ ∧ ‖e₃‖ ≤ δ ∧ ‖e₄‖ ≤ δ) ∧
    s * (Real.sqrt π : ℂ) * exp (-w) * M 0 0 = 1 - a / w + e₁ ∧
    s * exp (-w) * M 1 0 = (Real.sqrt π : ℂ) * w * I * (1 - b / w + e₂) ∧
    s * (Real.sqrt π : ℂ) * exp w * M 0 1 = I * (1 + a / w + e₃) ∧
    s * exp w * M 1 1 = (Real.sqrt π : ℂ) * w * (1 + b / w + e₄)

theorem exists_besselPsi_columns (hα : -1 < α) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧
    ∀ ζ ∈ (besselRHP α).contourᶜ, R ≤ ‖2 * ζ ^ (1 / 2 : ℂ)‖ →
      BesselColumns (C / ‖2 * ζ ^ (1 / 2 : ℂ)‖ ^ 2) (besselCoeff α) (besselCoeff α + 1 / 2)
        (2 * ζ ^ (1 / 2 : ℂ)) ((2 * (2 * ζ ^ (1 / 2 : ℂ))) ^ (1 / 2 : ℂ)) (besselPsi α ζ) := by
  obtain ⟨C, hC0, hC⟩ := exists_besselK_asymptotics' α
  obtain ⟨D, R, hD0, hR, hD⟩ := exists_besselI_asymptotics' hα
  refine ⟨C + D, R, by positivity, hR, fun ζ hζ hwR ↦ ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := notMem_bessel_contour.1 hζ
  have hre := re_w_pos h0 h2
  have hw0 := w_ne_zero h0
  have harg := arg_w h0
  have hw1 := hR.trans hwR
  have hup : 2 * π / 3 < arg ζ → _ := fun h ↦ w_mem_upper h0 h.le
  have hlo : arg ζ < -(2 * π / 3) → _ := fun h ↦ neg_w_mem_upper h0 h.le
  have hpsi1 := fun h ↦ besselPsi_one (α := α) (ζ := ζ) h
  have hpsi2 := fun h ↦ besselPsi_two (α := α) (ζ := ζ) h
  have hpsi3 := fun h ↦ besselPsi_three (α := α) (ζ := ζ) h
  generalize 2 * ζ ^ (1 / 2 : ℂ) = w at *
  have hsp := sqrt_pi_ne_zero
  have hpp := sqrt_pi_mul_self
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hpos : 0 < ‖w‖ := by linarith
  have leC : C / ‖w‖ ^ 2 ≤ (C + D) / ‖w‖ ^ 2 := by gcongr; linarith
  have leD : D / ‖w‖ ^ 2 ≤ (C + D) / ‖w‖ ^ 2 := by gcongr; linarith
  -- the second column is the same in all sectors
  obtain ⟨k1, k2⟩ := hC w (mem_besselSector_of_re_pos hre) hw1
  have c3 : (2 * w) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℂ) * exp w * (I / π * besselK α w) =
      I * (1 + besselCoeff α / w +
        ((2 * w) ^ (1 / 2 : ℂ) * exp w * besselK α w / (Real.sqrt π : ℝ) -
        (1 + besselCoeff α / w))) := by
    rw [add_sub_cancel, ← hpp]; field_simp
  have c4 : (2 * w) ^ (1 / 2 : ℂ) * exp w * -besselKTheta α w = (Real.sqrt π : ℂ) * w *
      (1 + (besselCoeff α + 1 / 2) / w +
        (-((2 * w) ^ (1 / 2 : ℂ) * exp w * besselKTheta α w / (Real.sqrt π : ℝ)) / w -
          (1 + (besselCoeff α + 1 / 2) / w))) := by
    rw [add_sub_cancel]; field_simp
  -- the first column when `|arg ζ| > 2π/3`
  have col : ∀ t : ℂ, (2 * -w) ^ (1 / 2 : ℂ) = t → -w ∈ besselSector → ∃ e₁ e₂ : ℂ,
      (‖e₁‖ ≤ (C + D) / ‖w‖ ^ 2 ∧ ‖e₂‖ ≤ (C + D) / ‖w‖ ^ 2) ∧
      t * exp (-w) * besselK α (-w) = (Real.sqrt π : ℂ) * (1 - besselCoeff α / w + e₁) ∧
      t * exp (-w) * besselKTheta α (-w) =
        (Real.sqrt π : ℂ) * w * (1 - (besselCoeff α + 1 / 2) / w + e₂) := by
    intro t ht hm
    obtain ⟨j1, j2⟩ := hC (-w) hm (by rwa [norm_neg])
    rw [norm_neg, ht] at j1 j2
    refine ⟨_, _, ⟨j1.trans leC, j2.trans leC⟩, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring
  rcases lt_or_gt_of_ne h3 with h | h
  · have hu := hlo h
    have hm := mem_besselUpper hu
    have ht : (2 * -w) ^ (1 / 2 : ℂ) = I * (2 * w) ^ (1 / 2 : ℂ) := by
      have h4 := sqrt_upper (ζ := 2 * -w) (by
        have := hm.1
        simp at this ⊢; linarith)
      rw [h4]; congr 3; ring
    obtain ⟨e₁, e₂, ⟨n1, n2⟩, q1, q2⟩ := col _ ht hm.2.1
    refine ⟨e₁, e₂, _, _, ⟨n1, n2, k1.trans leC, k2.trans leC⟩, ?_, ?_, ?_, ?_⟩
    · rw [hpsi3 h]
      change _ * (I / π * besselK α (-w)) = _
      have : (Real.sqrt π : ℂ) / π * (Real.sqrt π : ℂ) = 1 := by
        rw [div_mul_eq_mul_div, hpp, div_self hpi]
      linear_combination ((Real.sqrt π : ℂ) / π) * q1 + (1 - besselCoeff α / w + e₁) * this
    · rw [hpsi3 h]
      change _ * -besselKTheta α (-w) = _
      linear_combination I * q2 -
        (2 * w) ^ (1 / 2 : ℂ) * exp (-w) * besselKTheta α (-w) * I_sq
    · rw [hpsi3 h]; exact c3
    · rw [hpsi3 h]; exact c4
  · rcases lt_or_gt_of_ne h1 with h' | h'
    · have hsec : ‖w‖ ≤ 2 * w.re := by
        refine norm_le_two_mul_re ?_
        rw [harg]; exact abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨j1, j2⟩ := hD w hwR hsec
      refine ⟨_, _, _, _, ⟨j1.trans leD, j2.trans leD, k1.trans leC, k2.trans leC⟩,
        ?_, ?_, ?_, ?_⟩
      · rw [hpsi1 ⟨h, h'⟩]
        change _ * besselI α w = _
        ring
      · rw [hpsi1 ⟨h, h'⟩, add_sub_cancel]
        change _ * (π * I * besselITheta α w) = _
        rw [← hpp]; field_simp
      · rw [hpsi1 ⟨h, h'⟩]; exact c3
      · rw [hpsi1 ⟨h, h'⟩]; exact c4
    · have hu := hup h'
      have hm := mem_besselUpper hu
      have ht : (2 * -w) ^ (1 / 2 : ℂ) = -(I * (2 * w) ^ (1 / 2 : ℂ)) := by
        have h4 := sqrt_lower (ζ := 2 * -w) (by
          have := hm.1
          simp at this ⊢; linarith)
        rw [h4]; congr 4; ring
      obtain ⟨e₁, e₂, ⟨n1, n2⟩, q1, q2⟩ := col _ ht hm.2.2
      refine ⟨e₁, e₂, _, _, ⟨n1, n2, k1.trans leC, k2.trans leC⟩, ?_, ?_, ?_, ?_⟩
      · rw [hpsi2 h']
        change _ * -(I / π * besselK α (-w)) = _
        have : (Real.sqrt π : ℂ) / π * (Real.sqrt π : ℂ) = 1 := by
          rw [div_mul_eq_mul_div, hpp, div_self hpi]
        linear_combination ((Real.sqrt π : ℂ) / π) * q1 + (1 - besselCoeff α / w + e₁) * this
      · rw [hpsi2 h']
        change _ * besselKTheta α (-w) = _
        linear_combination I * q2 +
          (2 * w) ^ (1 / 2 : ℂ) * exp (-w) * besselKTheta α (-w) * I_sq
      · rw [hpsi2 h']; exact c3
      · rw [hpsi2 h']; exact c4

/-- The two square roots in the normalization. -/
private theorem left_factor_entries {ζ : ℂ} (h : ζ ≠ 0) :
    (Real.sqrt 2 : ℂ)⁻¹ * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
      (2 * (2 * ζ ^ (1 / 2 : ℂ))) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℂ) / 2 ∧
    (Real.sqrt 2 : ℂ)⁻¹ * (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) =
      (2 * (2 * ζ ^ (1 / 2 : ℂ))) ^ (1 / 2 : ℂ) /
        (2 * (Real.sqrt π : ℂ) * (2 * ζ ^ (1 / 2 : ℂ))) := by
  have hP := half_mul h
  have hw0 := w_ne_zero h
  have hs := sqrt_two_mul_mul_self hw0
  have hreal : ∀ x : ℝ, 0 ≤ x → (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
    intro x hx
    rw [Real.sqrt_eq_rpow, ofReal_cpow hx]; norm_num
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h20 : (Real.sqrt 2 : ℂ) ≠ 0 := by rintro h; simp [h] at h2
  have e1 : (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt π : ℂ) * (2 * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [show 2 * π * ζ ^ (1 / 2 : ℂ) = π * (2 * ζ ^ (1 / 2 : ℂ)) by ring,
      ofReal_mul_cpow' Real.pi_pos.le, hreal _ Real.pi_pos.le]
  have e2 : (2 * (2 * ζ ^ (1 / 2 : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt 2 : ℂ) * (2 * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) := by
    have := ofReal_mul_cpow' (r := 2) (by norm_num) (2 * ζ ^ (1 / 2 : ℂ)) (1 / 2)
    rw [hreal _ (by norm_num)] at this
    rw [← this]; norm_num
  have hsp := sqrt_pi_ne_zero
  rw [e1] at hP ⊢
  rw [e2] at hs ⊢
  generalize (2 * ζ ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = q at *
  generalize (2 * π * ζ ^ (1 / 2 : ℂ)) ^ (-1 / 2 : ℂ) = Pm at *
  generalize 2 * ζ ^ (1 / 2 : ℂ) = w at *
  have hq : q * q = w := by linear_combination hs / 2 - q * q * h2 / 2
  have hq0 : q ≠ 0 := by rintro rfl; apply hw0; rw [← hq]; ring
  constructor
  · field_simp; linear_combination -h2
  · have e3 : Pm = 1 / ((Real.sqrt π : ℂ) * q) := by
      rw [eq_div_iff (mul_ne_zero hsp hq0)]; exact hP
    rw [e3, ← hq]
    field_simp; linear_combination -h2

theorem bessel_isBigO (hα : -1 < α) :
    (fun ζ ↦ (besselLeft ζ)⁻¹ * besselPsi α ζ * (besselRight ζ)⁻¹ -
      (1 + ζ ^ (-1 / 2 : ℂ) • besselPsiOne α)) =O[(besselRHP α).atInfinity]
        fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
  obtain ⟨C, R, hC0, hR, hC⟩ := exists_besselPsi_columns hα
  have hlarge : ∀ᶠ ζ in (besselRHP α).atInfinity, R ≤ ‖2 * ζ ^ (1 / 2 : ℂ)‖ := by
    have h1 : Tendsto (fun ζ : ℂ ↦ 2 * ‖ζ‖ ^ (1 / 2 : ℝ)) (besselRHP α).atInfinity atTop :=
      (((tendsto_rpow_atTop (by norm_num)).comp tendsto_norm_cobounded_atTop).const_mul_atTop
        two_pos).mono_left inf_le_left
    filter_upwards [h1.eventually_ge_atTop R] with ζ h
    rwa [norm_two_sqrt]
  refine isBigO_matrix fun i j ↦ IsBigO.of_bound C ?_
  filter_upwards [hlarge, (mem_inf_of_right (mem_principal_self _) :
    (besselRHP α).contourᶜ ∈ (besselRHP α).atInfinity)] with ζ hζR hζ
  have h0 := (notMem_bessel_contour.1 hζ).1
  have hpos := norm_pos_iff.2 h0
  obtain ⟨e₁, e₂, e₃, e₄, ⟨n1, n2, n3, n4⟩, q1, q2, q3, q4⟩ := hC ζ hζ hζR
  have hδ : C / ‖2 * ζ ^ (1 / 2 : ℂ)‖ ^ 2 ≤ C * ‖(‖ζ‖ ^ (-1 : ℝ) : ℝ)‖ := by
    rw [norm_two_sqrt, Real.norm_of_nonneg (by positivity), Real.rpow_neg_one, mul_pow,
      ← Real.rpow_natCast (‖ζ‖ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hpos.le, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ hpos ?_) hC0
    norm_num; linarith
  generalize C * ‖(‖ζ‖ ^ (-1 : ℝ) : ℝ)‖ = δ at hδ ⊢
  replace n1 := n1.trans hδ
  replace n2 := n2.trans hδ
  replace n3 := n3.trans hδ
  replace n4 := n4.trans hδ
  have half : ∀ a b c : ℂ, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ‖c‖ ≤ 1 / 2 → ‖c * (a + b)‖ ≤ δ := by
    intro a b c ha hb hc
    rw [norm_mul]
    have := norm_add_le a b
    nlinarith [norm_nonneg (a + b), norm_nonneg c]
  obtain ⟨f1, f2⟩ := left_factor_entries h0
  have hw0 := w_ne_zero h0
  have hsp := sqrt_pi_ne_zero
  have hz : ζ ^ (-1 / 2 : ℂ) = 2 / (2 * ζ ^ (1 / 2 : ℂ)) := by
    rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, cpow_neg]
    field_simp
  rw [besselLeft_inv h0, besselRight_inv, f1, f2, hz, besselPsiOne]
  simp only [besselCoeff] at q1 q2 q3 q4
  generalize (2 * (2 * ζ ^ (1 / 2 : ℂ))) ^ (1 / 2 : ℂ) = s at *
  generalize 2 * ζ ^ (1 / 2 : ℂ) = w at *
  generalize besselPsi α ζ = M at *
  generalize exp (-w) = E' at *
  generalize exp w = E at *
  generalize (Real.sqrt π : ℂ) = p at *
  generalize (α : ℂ) = A at *
  have g2 : s / (2 * p * w) * M 1 0 * E' =
      I / 2 * (1 - ((4 * A ^ 2 - 1) / 8 + 1 / 2) / w + e₂) := by
    rw [show s / (2 * p * w) * M 1 0 * E' = s * E' * M 1 0 / (2 * p * w) by ring, q2]
    field_simp
  have g4 : s / (2 * p * w) * M 1 1 * E = 1 / 2 * (1 + ((4 * A ^ 2 - 1) / 8 + 1 / 2) / w + e₄) := by
    rw [show s / (2 * p * w) * M 1 1 * E = s * E * M 1 1 / (2 * p * w) by ring, q4]
    field_simp
  have n4' : ‖-e₄‖ ≤ δ := by rwa [norm_neg]
  have n1' : ‖-e₁‖ ≤ δ := by rwa [norm_neg]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.one_apply_ne, mul_zero, add_zero, zero_add]
  · refine (le_of_eq (congrArg norm ?_)).trans (half e₁ e₂ (1 / 2) n1 n2 (by simp))
    linear_combination (1 / 2 : ℂ) * q1 - I * g2 -
      (1 - ((4 * A ^ 2 - 1) / 8 + 1 / 2) / w + e₂) / 2 * I_sq
  · refine (le_of_eq (congrArg norm ?_)).trans (half e₃ (-e₄) (I / 2) n3 n4' (by simp))
    linear_combination (1 / 2 : ℂ) * q3 - I * g4
  · refine (le_of_eq (congrArg norm ?_)).trans (half e₂ (-e₁) (I / 2) n2 n1' (by simp))
    linear_combination g2 - I / 2 * q1
  · refine (le_of_eq (congrArg norm ?_)).trans (half e₃ e₄ (1 / 2) n3 n4 (by simp))
    linear_combination g4 - I / 2 * q3 - (1 + (4 * A ^ 2 - 1) / 8 / w + e₃) / 2 * I_sq

/-- **Existence.** The explicit Bessel parametrix solves the Bessel model Riemann-Hilbert
problem. -/
theorem besselPsi_isSolution (hα : -1 < α) : (besselRHP α).IsSolution (besselPsi α) where
  differentiableOn := bessel_differentiableOn
  hasJump := bessel_hasJump hα
  localBehavior := bessel_localBehavior hα
  isBigO := bessel_isBigO hα

/-- **Theorem (Chapter 2).** For `α > -1` the Bessel model problem has exactly one solution,
`besselPsi α`, and its determinant is one. -/
theorem bessel_existsUnique (hα : -1 < α) : (besselRHP α).IsSolution (besselPsi α) ∧
    (∀ ζ ∈ (besselRHP α).contourᶜ, (besselPsi α ζ).det = 1) ∧
    ∀ Ψ, (besselRHP α).IsSolution Ψ → ∀ ζ ∈ (besselRHP α).contourᶜ, Ψ ζ = besselPsi α ζ :=
  ⟨besselPsi_isSolution hα, bessel_det_eq_one hα (besselPsi_isSolution hα),
    fun _ h ↦ bessel_unique hα h (besselPsi_isSolution hα)⟩

end RiemannHilbert
