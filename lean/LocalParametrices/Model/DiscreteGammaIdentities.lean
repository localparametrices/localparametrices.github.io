module

public import LocalParametrices.Model.DiscreteGamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# The Gamma function parametrix: coefficients, symmetry, digamma companion

This completes Chapter 14 of the library.

* `dgPsi_expansion_three`: the coefficients `Ψ₁`, `Ψ₂`, `Ψ₃` in terms of Bernoulli polynomials.
* `dgPsi_conj`: the Schwarz symmetry.
* `dgM`, `dgM_hasJump`: the companion matrix with the digamma function, and its jumps.
* `hasDerivAt_dgPsi`: `Ψ' = Ψ ((α - 1/2)/ζ - 2πi M₁₂) σ₃`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

variable {α φ : ℝ} {ζ : ℂ}

/-! ### The first three coefficients -/

theorem _root_.bernoulliFun_three (x : ℝ) : bernoulliFun 3 x = x * (x - 1 / 2) * (x - 1) := by
  simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Nat.choose]
  ring

theorem _root_.bernoulliFun_four (x : ℝ) :
    bernoulliFun 4 x = x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30 := by
  have : _root_.bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]; norm_num
  simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Nat.choose, this]
  ring

/-- `Ψ₁ = -B₂/2 σ₃`. -/
noncomputable def dgPsi₁ (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(bernoulliFun 2 α / 2 : ℂ), 0; 0, (bernoulliFun 2 α / 2 : ℂ)]

/-- `Ψ₂ = B₂²/8 + B₃/6 σ₃`. -/
noncomputable def dgPsi₂ (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(bernoulliFun 2 α : ℂ) ^ 2 / 8 + bernoulliFun 3 α / 6, 0;
    0, (bernoulliFun 2 α : ℂ) ^ 2 / 8 - bernoulliFun 3 α / 6]

/-- `Ψ₃ = -B₂ B₃/12 - (B₄/12 + B₂³/48) σ₃`. -/
noncomputable def dgPsi₃ (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(bernoulliFun 2 α * bernoulliFun 3 α / 12 : ℂ) -
      (bernoulliFun 4 α / 12 + (bernoulliFun 2 α : ℂ) ^ 3 / 48), 0;
    0, -(bernoulliFun 2 α * bernoulliFun 3 α / 12 : ℂ) +
      (bernoulliFun 4 α / 12 + (bernoulliFun 2 α : ℂ) ^ 3 / 48)]

private theorem exp_cubic (a b c : ℂ) : (fun ζ : ℂ ↦ exp (a * ζ⁻¹ + b * ζ⁻¹ ^ 2 + c * ζ⁻¹ ^ 3) -
    (1 + ζ⁻¹ * a + ζ⁻¹ ^ 2 * (a ^ 2 / 2 + b) + ζ⁻¹ ^ 3 * (a * b + c + a ^ 3 / 6)))
      =O[cobounded ℂ] fun ζ ↦ ‖ζ‖ ^ (-4 : ℝ) := by
  have hu := tendsto_inv₀_cobounded (α := ℂ)
  -- the exponent is `u q(u)`
  have hy : (fun ζ : ℂ ↦ a * ζ⁻¹ + b * ζ⁻¹ ^ 2 + c * ζ⁻¹ ^ 3) =O[cobounded ℂ]
      fun ζ ↦ ζ⁻¹ := by
    have h1 : (fun ζ : ℂ ↦ a + b * ζ⁻¹ + c * ζ⁻¹ ^ 2) =O[cobounded ℂ] fun _ ↦ (1 : ℂ) :=
      ((((by fun_prop : Continuous fun u : ℂ ↦ a + b * u + c * u ^ 2).tendsto 0).comp
        hu)).isBigO_one ℂ
    refine (h1.mul (isBigO_refl (fun ζ : ℂ ↦ ζ⁻¹) _)).congr (fun ζ ↦ ?_) fun ζ ↦ one_mul _
    ring
  have hy0 : Tendsto (fun ζ : ℂ ↦ a * ζ⁻¹ + b * ζ⁻¹ ^ 2 + c * ζ⁻¹ ^ 3) (cobounded ℂ) (𝓝 0) := by
    have := ((by fun_prop : Continuous fun u : ℂ ↦ a * u + b * u ^ 2 + c * u ^ 3).tendsto 0).comp hu
    simpa [Function.comp_def] using this
  have h4 : (fun ζ : ℂ ↦ ζ⁻¹ ^ 4) =O[cobounded ℂ] fun ζ ↦ ‖ζ‖ ^ (-4 : ℝ) := by
    refine IsBigO.of_bound 1 (.of_forall fun ζ ↦ ?_)
    rw [one_mul, Real.rpow_neg (norm_nonneg _), norm_pow, norm_inv, inv_pow, norm_inv]
    norm_num
  have h5 : (fun ζ : ℂ ↦ exp (a * ζ⁻¹ + b * ζ⁻¹ ^ 2 + c * ζ⁻¹ ^ 3) -
      ∑ m ∈ Finset.range 4, (a * ζ⁻¹ + b * ζ⁻¹ ^ 2 + c * ζ⁻¹ ^ 3) ^ m / m.factorial)
      =O[cobounded ℂ] fun ζ ↦ ζ⁻¹ ^ 4 := by
    have h6 : (fun ζ : ℂ ↦ exp (a * ζ⁻¹ + b * ζ⁻¹ ^ 2 + c * ζ⁻¹ ^ 3) -
        ∑ m ∈ Finset.range 4, (a * ζ⁻¹ + b * ζ⁻¹ ^ 2 + c * ζ⁻¹ ^ 3) ^ m / m.factorial)
        =O[cobounded ℂ] fun ζ ↦ (a * ζ⁻¹ + b * ζ⁻¹ ^ 2 + c * ζ⁻¹ ^ 3) ^ 4 := by
      refine IsBigO.of_bound (Real.exp 1) ?_
      filter_upwards [hy0.norm.eventually_le_const (by simp : ‖(0 : ℂ)‖ < 1)] with ζ h
      refine (norm_exp_sub_sum_le_norm_mul_exp _ 4).trans ?_
      rw [norm_pow, mul_comm]
      gcongr
    exact h6.trans (hy.pow 4)
  have h7 : (fun ζ : ℂ ↦ ζ⁻¹ ^ 4 * ((b ^ 2 + 2 * a * c + 2 * b * c * ζ⁻¹ + c ^ 2 * ζ⁻¹ ^ 2) / 2 +
      (b + c * ζ⁻¹) * (3 * a ^ 2 + 3 * a * (ζ⁻¹ * (b + c * ζ⁻¹)) +
        (ζ⁻¹ * (b + c * ζ⁻¹)) ^ 2) / 6)) =O[cobounded ℂ] fun ζ ↦ ζ⁻¹ ^ 4 := by
    have h8 := (((by fun_prop : Continuous fun u : ℂ ↦
      (b ^ 2 + 2 * a * c + 2 * b * c * u + c ^ 2 * u ^ 2) / 2 +
      (b + c * u) * (3 * a ^ 2 + 3 * a * (u * (b + c * u)) +
        (u * (b + c * u)) ^ 2) / 6).tendsto 0).comp hu).isBigO_one ℂ
    exact ((isBigO_refl (fun ζ : ℂ ↦ ζ⁻¹ ^ 4) _).mul h8).congr_right fun ζ ↦ mul_one _
  refine ((h5.add h7).trans h4).congr_left fun ζ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

/-- **The coefficients `Ψ₁`, `Ψ₂`, `Ψ₃`**, with an error `O(ζ⁻⁴)` that is uniform in all
directions. -/
theorem dgPsi_expansion_three (h0 : 0 < α) (h1 : α < 1) (hφ : π / 2 < φ) (hφ' : φ < π) :
    (fun ζ ↦ dgPsi α φ ζ - (1 + ζ⁻¹ • dgPsi₁ α + ζ⁻¹ ^ 2 • dgPsi₂ α + ζ⁻¹ ^ 3 • dgPsi₃ α))
      =O[cobounded ℂ] fun ζ ↦ ‖ζ‖ ^ (-4 : ℝ) := by
  have hs : ∀ ζ : ℂ, stirlingSum α 3 ζ = bernoulliFun 2 α / 2 * ζ⁻¹ +
      -(bernoulliFun 3 α / 6) * ζ⁻¹ ^ 2 + bernoulliFun 4 α / 12 * ζ⁻¹ ^ 3 := fun ζ ↦ by
    simp only [stirlingSum, stirlingCoeff, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring_nf
  have h2 := dgPsi_expansion h0 h1 hφ hφ' 3
  have h3 : (fun ζ : ℂ ↦ ‖ζ‖ ^ (-((3 : ℕ) + 1) : ℝ)) = fun ζ ↦ ‖ζ‖ ^ (-4 : ℝ) := by
    ext ζ; congr 1; norm_num
  rw [h3] at h2
  have e1 := exp_cubic (-(bernoulliFun 2 α / 2)) (bernoulliFun 3 α / 6) (-(bernoulliFun 4 α / 12))
  have e2 := exp_cubic (bernoulliFun 2 α / 2) (-(bernoulliFun 3 α / 6)) (bernoulliFun 4 α / 12)
  have h4 : (fun ζ ↦ dgDiag (exp (-stirlingSum α 3 ζ)) -
      (1 + ζ⁻¹ • dgPsi₁ α + ζ⁻¹ ^ 2 • dgPsi₂ α + ζ⁻¹ ^ 3 • dgPsi₃ α))
      =O[cobounded ℂ] fun ζ ↦ ‖ζ‖ ^ (-4 : ℝ) := by
    refine isBigO_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · refine e1.congr_left fun ζ ↦ ?_
      simp [dgDiag, dgPsi₁, dgPsi₂, dgPsi₃, hs]
      ring_nf
    · refine (isBigO_zero _ _).congr_left fun ζ ↦ ?_
      simp [dgDiag, dgPsi₁, dgPsi₂, dgPsi₃]
    · refine (isBigO_zero _ _).congr_left fun ζ ↦ ?_
      simp [dgDiag, dgPsi₁, dgPsi₂, dgPsi₃]
    · refine e2.congr_left fun ζ ↦ ?_
      simp [dgDiag, dgPsi₁, dgPsi₂, dgPsi₃, hs, ← exp_neg]
      ring_nf
  refine (h2.add h4).congr_left fun ζ ↦ ?_
  abel

/-! ### Schwarz symmetry -/

theorem dgD0_conj (α : ℝ) (h : arg ζ ≠ π) : conj (dgD0 α (conj ζ)) = dgD0 α ζ := by
  have h1 : conj (conj ζ ^ (conj ζ + α - 1 / 2 : ℂ)) = ζ ^ (ζ + α - 1 / 2 : ℂ) := by
    rw [conj_cpow _ _ h, conj_conj]
    simp [map_ofNat]
  rw [dgD0, dgD0, map_mul, map_mul, h1, map_div₀, ← Gamma_conj, ← exp_conj]
  simp

/-- **Schwarz symmetry.** -/
theorem dgPsi_conj (hφ : π / 2 < φ) (hφ' : φ < π) (hζ : ζ ∈ (dgRHP α φ).contourᶜ) :
    (dgPsi α φ (conj ζ)).map conj = dgPsi α φ ζ := by
  obtain ⟨h0, h1⟩ := ((dgAngle_isSectorAngles hφ hφ').mem_contour_compl (fun _ ↦ rfl)).1 hζ
  have hπ : arg ζ ≠ π := h1 2
  have harg : |arg (conj ζ)| = |arg ζ| := by rw [arg_conj, ite_eq_right hπ, abs_neg]
  have hd : ∀ d : ℂ, (dgDiag d).map conj = dgDiag (conj d) := fun d ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dgDiag]
  rw [dgPsi, dgPsi, harg]
  split_ifs with h
  · rw [hd, dgD0_conj α hπ]
  · have h2 : arg (-ζ) ≠ π := by
      refine (mem_slitPlane_iff_arg.1 (neg_mem_slitPlane_of_arg fun h3 ↦ h ?_)).1
      rw [h3, abs_zero]; linarith [Real.pi_pos]
    have h3 := dgD0_conj (1 - α) h2
    push_cast at h3
    rw [hd, dgDpm_eq_inv, dgDpm_eq_inv, map_inv₀, ← h3, map_neg]

/-! ### The digamma companion -/

theorem differentiableAt_digamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) : DifferentiableAt ℂ digamma s := by
  have hd := differentiable_one_div_Gamma
  have h1 : Differentiable ℂ (deriv fun s : ℂ ↦ (Gamma s)⁻¹) :=
    (hd.contDiff (n := 2)).differentiable_deriv_two
  have h0 : (Gamma s)⁻¹ ≠ 0 := inv_ne_zero (Gamma_ne_zero hs)
  have h2 : DifferentiableAt ℂ (fun s ↦ -(deriv (fun s : ℂ ↦ (Gamma s)⁻¹) s / (Gamma s)⁻¹)) s :=
    ((h1 s).div (hd s) h0).neg
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(hd s).continuousAt.eventually_ne h0] with z hz
  have hz' : Gamma z ≠ 0 := fun h ↦ hz (by simp [h])
  have hz2 : ∀ m : ℕ, z ≠ -m := fun m h ↦ hz' ((Gamma_eq_zero_iff z).2 ⟨m, h⟩)
  rw [digamma_def, logDeriv_apply, deriv_fun_inv'' (differentiableAt_Gamma z hz2) hz']
  field_simp

/-- The `(1,2)` entry of the companion matrix, times `2πi`. -/
noncomputable def dgLogEntry (α φ : ℝ) (ζ : ℂ) : ℂ :=
  if |arg ζ| < φ then digamma (α + ζ) - log ζ else digamma (1 - α - ζ) - log (-ζ)

/-- An upper triangular matrix with unit diagonal. -/
def dgUpper (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, c; 0, 1]

theorem dgUpper_mul (a b : ℂ) : dgUpper a * dgUpper b = dgUpper (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dgUpper, add_comm]

/-- The companion matrix `M_ψ`. -/
noncomputable def dgM (α φ : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dgUpper (dgLogEntry α φ ζ / (2 * π * I))

/-- The jumps of the companion matrix, for `Σ₃, Σ₁, Σ₂` in this order. -/
noncomputable def dgMJumpData (α φ : ℝ) : JumpData (Fin 2) (Fin 3) where
  ray k := Ray.ofAngle (dgAngle φ k)
  jump := ![fun ζ ↦ dgUpper (-(exp (-(2 * π * I * (α + ζ))) / (1 - exp (-(2 * π * I * (α + ζ)))))),
    fun ζ ↦ dgUpper (-(exp (2 * π * I * (α + ζ)) / (1 - exp (2 * π * I * (α + ζ))))), fun _ ↦ 1]

theorem det_dgM (α φ : ℝ) (ζ : ℂ) : (dgM α φ ζ).det = 1 := by
  simp [dgM, dgUpper, Matrix.det_fin_two]

private noncomputable def dgMSheet (α : ℝ) : Fin 3 → ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  ![fun ζ ↦ dgUpper ((digamma (1 - α - ζ) - log (-ζ)) / (2 * π * I)),
    fun ζ ↦ dgUpper ((digamma (α + ζ) - log ζ) / (2 * π * I)),
    fun ζ ↦ dgUpper ((digamma (1 - α - ζ) - log (-ζ)) / (2 * π * I))]

private theorem dgM_isSectorial (α φ : ℝ) : IsSectorial (dgAngle φ) (dgM α φ) (dgMSheet α) := by
  intro k ζ _ hk
  match k with
  | 0 =>
    have h2 : arg ζ < -φ := hk.2
    rw [dgM, dgLogEntry, ite_eq_right (by rw [not_lt, le_abs]; right; linarith)]; rfl
  | 1 =>
    have h2 : -φ < arg ζ := hk.1
    have h3 : arg ζ < φ := hk.2
    rw [dgM, dgLogEntry, ite_eq_left (abs_lt.2 ⟨h2, h3⟩)]; rfl
  | 2 =>
    have h2 : φ < arg ζ := hk.1
    rw [dgM, dgLogEntry, ite_eq_right (by rw [not_lt, le_abs]; left; linarith)]; rfl

private theorem differentiableAt_dgUpper {c : ℂ → ℂ} (h : DifferentiableAt ℂ c ζ) :
    DifferentiableAt ℂ (fun ζ ↦ dgUpper (c ζ)) ζ := by
  rw [← differentiableWithinAt_univ]
  refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
    DifferentiableAt.differentiableWithinAt ?_
  fin_cases i <;> fin_cases j
  · exact differentiableAt_const _
  · exact h
  · exact differentiableAt_const _
  · exact differentiableAt_const _

private theorem differentiableAt_entry0 (h0 : 0 < α) (hζ : ζ ∈ slitPlane) :
    DifferentiableAt ℂ (fun ζ ↦ dgUpper ((digamma (α + ζ) - log ζ) / (2 * π * I))) ζ := by
  have h1 : DifferentiableAt ℂ (fun ζ : ℂ ↦ digamma (α + ζ)) ζ :=
    (differentiableAt_digamma (gamma_arg_ne h0 hζ)).comp ζ (f := fun ζ : ℂ ↦ (α : ℂ) + ζ)
      (by fun_prop)
  exact differentiableAt_dgUpper ((h1.sub (differentiableAt_log hζ)).div_const _)

private theorem differentiableAt_entryPm (h1 : α < 1) (hζ : -ζ ∈ slitPlane) :
    DifferentiableAt ℂ (fun ζ ↦ dgUpper ((digamma (1 - α - ζ) - log (-ζ)) / (2 * π * I))) ζ := by
  have h2 := differentiableAt_entry0 (α := 1 - α) (by linarith) hζ
  push_cast at h2
  exact h2.comp ζ (f := fun ζ : ℂ ↦ -ζ) (by fun_prop)

theorem digamma_reflection_upper (α : ℝ) (h : 0 < ζ.im) :
    (digamma (1 - α - ζ) - log (-ζ)) / (2 * π * I) = (digamma (α + ζ) - log ζ) / (2 * π * I) +
      -(exp (2 * π * I * (α + ζ)) / (1 - exp (2 * π * I * (α + ζ)))) := by
  have h2 : log (-ζ) = log ζ - π * I := by
    rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h]; push_cast; ring
  have h3 : ∀ n : ℤ, (α : ℂ) + ζ ≠ n := fun n hn ↦ by
    have := congrArg im hn; simp at this; linarith
  have h4 := one_sub_exp_upper_ne_zero α h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [show (1 : ℂ) - α - ζ = 1 - (α + ζ) by ring, digamma_one_sub h3, cot_pi_eq_exp_ratio, h2]
  set e := exp (2 * π * I * (α + ζ))
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem digamma_reflection_lower (α : ℝ) (h : ζ.im < 0) :
    (digamma (α + ζ) - log ζ) / (2 * π * I) = (digamma (1 - α - ζ) - log (-ζ)) / (2 * π * I) +
      -(exp (-(2 * π * I * (α + ζ))) / (1 - exp (-(2 * π * I * (α + ζ))))) := by
  have h2 : log (-ζ) = log ζ + π * I := by
    rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h]; push_cast; ring
  have h3 : ∀ n : ℤ, (α : ℂ) + ζ ≠ n := fun n hn ↦ by
    have := congrArg im hn; simp at this; linarith
  have h4 := one_sub_exp_lower_ne_zero α h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [show (1 : ℂ) - α - ζ = 1 - (α + ζ) by ring, digamma_one_sub h3, cot_pi_eq_exp_ratio, h2]
  rw [exp_neg] at h4 ⊢
  have h5 : exp (2 * π * I * (α + ζ)) ≠ 0 := exp_ne_zero _
  set e := exp (2 * π * I * (α + ζ))
  have h6 : e - 1 ≠ 0 := fun h7 ↦ h4 (by rw [sub_eq_zero.1 h7]; simp)
  have h7 : 1 - e ≠ 0 := fun h8 ↦ h6 (by linear_combination -h8)
  have h8 : e⁻¹ / (1 - e⁻¹) = -(1 / (1 - e)) := by field_simp; ring
  rw [h8]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- **The jumps of the companion matrix.** -/
theorem dgM_hasJump (h0 : 0 < α) (h1 : α < 1) (hφ : π / 2 < φ) (hφ' : φ < π) :
    (dgMJumpData α φ).HasJump (dgM α φ) := by
  have hπ := Real.pi_pos
  refine (dgM_isSectorial α φ).hasJump (dgAngle_isSectorAngles hφ hφ') (fun _ ↦ rfl)
    (fun k z hz hk ↦ ?_) (fun j z hz hj ↦ ?_) (fun z hz ha ↦ ?_) (fun j z hz hj ↦ ?_)
    fun z hz ha ↦ ?_
  · match k with
    | 0 =>
      have h2 : arg z = -φ := hk
      exact (differentiableAt_entryPm h1 (neg_mem_slitPlane_of_arg (by linarith))).continuousAt
    | 1 =>
      have h2 : arg z = φ := hk
      exact (differentiableAt_entry0 h0 (mem_slitPlane_of_arg hz (by linarith))).continuousAt
    | 2 =>
      have h2 : arg z = π := hk
      exact (differentiableAt_entryPm h1 (neg_mem_slitPlane_of_arg (by linarith))).continuousAt
  · match j with
    | 0 =>
      have h2 : arg z = -φ := hj
      exact (differentiableAt_entry0 h0 (mem_slitPlane_of_arg hz (by linarith))).continuousAt
    | 1 =>
      have h2 : arg z = φ := hj
      exact (differentiableAt_entryPm h1 (neg_mem_slitPlane_of_arg (by linarith))).continuousAt
  · exact (differentiableAt_entryPm h1 (neg_mem_slitPlane_of_arg (by linarith))).continuousAt
  · match j with
    | 0 =>
      have h2 : arg z = -φ := hj
      have h3 := im_neg_of_arg hz (by linarith) (by linarith)
      change dgUpper _ = dgUpper _ * dgUpper _
      rw [dgUpper_mul, digamma_reflection_lower α h3]
    | 1 =>
      have h2 : arg z = φ := hj
      have h3 := im_pos_of_arg hz (by linarith) (by linarith)
      change dgUpper _ = dgUpper _ * dgUpper _
      rw [dgUpper_mul, digamma_reflection_upper α h3]
  · exact (Matrix.mul_one _).symm

/-! ### The logarithmic derivative -/

theorem hasDerivAt_dgD0 (h0 : 0 < α) (hζ : ζ ∈ slitPlane) : HasDerivAt (dgD0 α)
    (((α - 1 / 2) / ζ - (digamma (α + ζ) - log ζ)) * dgD0 α ζ) ζ := by
  have hz := slitPlane_ne_zero hζ
  have hs := gamma_arg_ne h0 hζ
  have hG := Gamma_ne_zero hs
  have h1 : HasDerivAt (fun ζ : ℂ ↦ Gamma (α + ζ)) (digamma (α + ζ) * Gamma (α + ζ)) ζ := by
    have h2 := (differentiableAt_Gamma _ hs).hasDerivAt
    have h3 : deriv Gamma (α + ζ) = digamma (α + ζ) * Gamma (α + ζ) := by
      rw [digamma_def, logDeriv_apply]; field_simp
    rw [h3] at h2
    have h4 := h2.comp ζ ((hasDerivAt_id ζ).const_add (α : ℂ))
    rw [mul_one] at h4
    exact h4
  have h2 : HasDerivAt (fun ζ : ℂ ↦ exp (log ζ * (ζ + α - 1 / 2)))
      (exp (log ζ * (ζ + α - 1 / 2)) * (ζ⁻¹ * (ζ + α - 1 / 2) + log ζ * 1)) ζ :=
    ((hasDerivAt_log hζ).mul (((hasDerivAt_id ζ).add_const (α : ℂ)).sub_const (1 / 2))).cexp
  have h3 : HasDerivAt (fun ζ : ℂ ↦ exp (-ζ)) (exp (-ζ) * -1) ζ := (hasDerivAt_id ζ).neg.cexp
  have h4 := (((h1.fun_inv hG).const_mul ((√(2 * π) : ℝ) : ℂ)).mul h2).mul h3
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.mul_apply]
    rw [dgD0, cpow_def_of_ne_zero hz]
    field_simp
    ring
  · filter_upwards [eventually_ne_nhds hz] with z hz'
    rw [dgD0, cpow_def_of_ne_zero hz']; rfl

theorem hasDerivAt_dgDpm (h1 : α < 1) (hζ : -ζ ∈ slitPlane) : HasDerivAt (dgDpm α)
    (((α - 1 / 2) / ζ - (digamma (1 - α - ζ) - log (-ζ))) * dgDpm α ζ) ζ := by
  have hz : ζ ≠ 0 := neg_ne_zero.1 (slitPlane_ne_zero hζ)
  have h2 := hasDerivAt_dgD0 (α := 1 - α) (by linarith) hζ
  have h3 := dgD0_ne_zero (α := 1 - α) (by linarith) hζ
  push_cast at h2 h3
  have h4 := (h2.comp ζ (hasDerivAt_neg ζ)).fun_inv h3
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun z ↦ dgDpm_eq_inv _ z)
  rw [dgDpm_eq_inv, sub_eq_add_neg (1 - (α : ℂ)) ζ]
  simp only [Function.comp_apply]
  field_simp
  ring

/-- **The logarithmic derivative of `Ψ`** in terms of the companion matrix:
`Ψ' = Ψ ((α - 1/2)/ζ - 2πi M₁₂) σ₃`. -/
theorem hasDerivAt_dgPsi (h0 : 0 < α) (h1 : α < 1) (hφ : π / 2 < φ) (hφ' : φ < π)
    (hζ : ζ ∈ (dgRHP α φ).contourᶜ) : HasDerivAt (dgPsi α φ) (dgPsi α φ ζ *
      (((α - 1 / 2) / ζ - 2 * π * I * dgM α φ ζ 0 1) • !![1, 0; 0, -1])) ζ := by
  have hπ := Real.pi_pos
  have hA := dgAngle_isSectorAngles hφ hφ'
  obtain ⟨hz, k, hk⟩ := hA.exists_sector (fun _ ↦ rfl) hζ
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  -- the diagonal matrix
  have key : ∀ (d : ℂ → ℂ) (g : ℂ), HasDerivAt d (g * d ζ) ζ → d ζ ≠ 0 →
      HasDerivAt (fun ζ ↦ dgDiag (d ζ)) (dgDiag (d ζ) * (g • !![1, 0; 0, -1])) ζ := by
    intro d g hd hne
    refine hasDerivAt_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · refine hd.congr_deriv ?_
      simp [dgDiag, Matrix.mul_apply, mul_comm]
    · refine (hasDerivAt_const ζ (0 : ℂ)).congr_deriv ?_
      simp [dgDiag, Matrix.mul_apply]
    · refine (hasDerivAt_const ζ (0 : ℂ)).congr_deriv ?_
      simp [dgDiag, Matrix.mul_apply]
    · refine (hd.fun_inv hne).congr_deriv ?_
      simp [dgDiag, Matrix.mul_apply]
      field_simp
  have hS := dgPsi_isSectorial α φ
  have hev : dgPsi α φ =ᶠ[𝓝 ζ] dgSheet α k := by
    filter_upwards [eventually_arg_mem (hA.mem k).2 hz hk] with w hw using hS k w hw.1 hw.2
  have hM : 2 * π * I * dgM α φ ζ 0 1 = dgLogEntry α φ ζ := by
    simp only [dgM, dgUpper, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
  rw [hM, hS k ζ hz hk]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  match k with
  | 0 =>
    have h2 : arg ζ < -φ := hk.2
    have h3 := neg_mem_slitPlane_of_arg (ζ := ζ) (by linarith)
    rw [dgLogEntry, ite_eq_right (by rw [not_lt, le_abs]; right; linarith)]
    exact key _ _ (hasDerivAt_dgDpm h1 h3) (dgDpm_ne_zero h1 h3)
  | 1 =>
    have h2 : -φ < arg ζ := hk.1
    have h3 : arg ζ < φ := hk.2
    have h4 := mem_slitPlane_of_arg hz (by linarith)
    rw [dgLogEntry, ite_eq_left (abs_lt.2 ⟨h2, h3⟩)]
    exact key _ _ (hasDerivAt_dgD0 h0 h4) (dgD0_ne_zero h0 h4)
  | 2 =>
    have h2 : φ < arg ζ := hk.1
    have h3 := neg_mem_slitPlane_of_arg (ζ := ζ) (by linarith)
    rw [dgLogEntry, ite_eq_right (by rw [not_lt, le_abs]; left; linarith)]
    exact key _ _ (hasDerivAt_dgDpm h1 h3) (dgDpm_ne_zero h1 h3)

end RiemannHilbert
