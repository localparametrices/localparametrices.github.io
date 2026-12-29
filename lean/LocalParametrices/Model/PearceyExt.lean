module

public import LocalParametrices.Model.PearceyAsymptotics
public import LocalParametrices.RiemannHilbert.Gauge

/-!
# Chapter 19 (extensions): weaker-normalization gauge freedom and canonical Pearcey integral

* `pearceyWeakRHP ρ d`: the Pearcey model problem with right-side normalization
  `Ψ = P₀ L̂± (I + O(ζ⁻ᵈ)) D±` (`expansion = 1`, `decay = d`), without `M₁(ρ)`.
* `pearceyRHP_to_weak`, `pearceyPsi_isSolution_weak`: every solution of `pearceyRHP ρ` (in
  particular `pearceyPsi ρ`) solves `pearceyWeakRHP ρ d` for any `d ≤ 2 / 3`.
* `pearceyWeakRHP_leftGauge`, `pearceyWeakRHP_nonunique`: for every `c : ℂ` and `d ≤ 2 / 3`,
  left-multiplication by `I + c E₃₁` preserves solutions of `pearceyWeakRHP ρ d`, breaking
  uniqueness whenever `c ≠ 0`.
* `pearceyPe x y`: the canonical Pearcey integral
  `∫ t : ℝ, exp (I * (t ^ 4 + x * t ^ 2 + y * t))`.
* `pearceyP_zero_eq_pearceyPe`, `pearceyP_zero_eq_pearceyPe_of_pos`:
  `p₀(ζ; ρ) = √2 * exp (-I * π / 8) *`
  `Pe (exp (I * π / 4) * ρ, √2 * exp (-I * π / 8) * ζ)` whenever
  `0 < (exp (I * π / 4) * ρ).im` (in particular for all real `ρ > 0`), and
  `pearceyP_zero_eq_pearceyPeCont` for all `ρ, ζ ∈ ℂ` via the rotated decay contour.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate Real Pointwise

namespace RiemannHilbert

/-! ### Left-gauge freedom `I + c E₃₁` under the weaker normalization -/

/-- The unit lower-triangular gauge matrix `I + c E₃₁`. -/
def pearceyLeftGauge (c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 + c • Matrix.single 2 0 (1 : ℂ)

/-- The piecewise-constant unitary factor `L̂±`
(`L̂₊` on `Im ζ > 0`, `L̂₋` on `Im ζ ≤ 0`). -/
noncomputable def pearceyLpm (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if 0 < ζ.im then pearceyLp else pearceyLm

/-- The piecewise-diagonal exponential factor `D±`. -/
noncomputable def pearceyDpm (ρ ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if 0 < ζ.im then
    Matrix.diagonal ![exp (pearceyPhase 1 ρ ζ), exp (pearceyPhase 2 ρ ζ),
      exp (pearceyPhase 3 ρ ζ)]
  else
    Matrix.diagonal ![exp (pearceyPhase 2 ρ ζ), exp (pearceyPhase 1 ρ ζ),
      exp (pearceyPhase 3 ρ ζ)]

theorem pearceyRight_eq_mul_Dpm (ρ ζ : ℂ) :
    pearceyRight ρ ζ = pearceyP0 ζ * pearceyLpm ζ * pearceyDpm ρ ζ := by
  rw [pearceyRight, pearceyLpm, pearceyDpm]
  split_ifs <;> rfl

/-- The weaker Pearcey model RHP with right-side normalization
`Ψ = P₀ L̂± (I + O(ζ⁻ᵈ)) D±` (`expansion = 1`, `decay = d`), without `M₁(ρ)`. -/
noncomputable def pearceyWeakRHP (ρ : ℂ) (d : ℝ) : ModelRHP (Fin 3) (Fin 6) where
  toJumpData := pearceyJumpData
  localBehavior Ψ := Ψ =O[𝓝[pearceyJumpData.contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor ζ := pearceyP0 ζ * pearceyLpm ζ
  rightFactor := pearceyDpm ρ
  expansion _ := 1
  decay := d

theorem pearceyLeftGauge_det (c : ℂ) : (pearceyLeftGauge c).det = 1 := by
  simp [pearceyLeftGauge, Matrix.det_fin_three]

theorem pearceyLeftGauge_ne_one {c : ℂ} (hc : c ≠ 0) : pearceyLeftGauge c ≠ 1 := by
  intro h
  have := congrFun (congrFun h 2) 0
  simp [pearceyLeftGauge] at this
  exact hc this

theorem pearceyP0_conj_leftGauge (c : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (pearceyP0 ζ)⁻¹ * pearceyLeftGauge c * pearceyP0 ζ =
      1 + (c * (cbrt ζ)⁻¹ ^ 2) • Matrix.single 2 0 (1 : ℂ) := by
  have ht := cbrt_ne_zero hζ
  rw [pearceyP0_inv hζ, pearceyP0, cbrt_inv, ← cbrt]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [pearceyLeftGauge, ht]
  ring

theorem norm_pearceyP0_le {ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ‖pearceyP0 ζ‖ ≤ K * ‖cbrt ζ‖ ∧
      ‖(pearceyP0 ζ)⁻¹‖ ≤ K * ‖cbrt ζ‖ := by
  obtain ⟨K, hK, HK⟩ := exists_norm_matrix_le
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  have ht : 1 ≤ ‖cbrt ζ‖ := le_norm_cbrt (by simpa using hζ)
  refine ⟨K, hK, ?_, ?_⟩
  · refine HK _ _ fun i j ↦ ?_
    rw [pearceyP0, cbrt_inv, ← cbrt, Matrix.diagonal_apply]
    split_ifs with hij
    · fin_cases i
      · simpa using (inv_le_one_of_one_le₀ ht).trans ht
      · simpa using ht
      · simp
    · simp
  · refine HK _ _ fun i j ↦ ?_
    rw [pearceyP0_inv hζ0, Matrix.diagonal_apply]
    split_ifs with hij
    · fin_cases i
      · simp
      · simpa using ht
      · simpa using (inv_le_one_of_one_le₀ ht).trans ht
    · simp

theorem norm_pearceyLpm_le (ζ : ℂ) :
    ‖pearceyLpm ζ‖ ≤ max ‖pearceyLp‖ ‖pearceyLm‖ ∧
    ‖(pearceyLpm ζ)⁻¹‖ ≤ max ‖pearceyLp⁻¹‖ ‖pearceyLm⁻¹‖ := by
  rw [pearceyLpm]
  split_ifs
  · exact ⟨le_max_left _ _, le_max_left _ _⟩
  · exact ⟨le_max_right _ _, le_max_right _ _⟩

theorem pearceyP0_conj_M1_isBigO (ρ : ℂ) (d : ℝ) (hd : d ≤ 2 / 3) :
    (fun ζ ↦ (pearceyP0 ζ)⁻¹ * (ζ⁻¹ • pearceyM1 ρ) * pearceyP0 ζ)
      =O[(pearceyRHP ρ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-d) := by
  obtain ⟨K, hK, HK⟩ := exists_norm_matrix_le
  set M := max (max ‖pearceyM1 ρ 0 1‖ ‖pearceyM1 ρ 1 0‖)
    (max ‖pearceyM1 ρ 1 2‖ ‖pearceyM1 ρ 2 1‖) with hM
  refine .of_bound (K * M) ?_
  filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono inf_le_left]
    with ζ hζ
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  have ht : 1 ≤ ‖cbrt ζ‖ := le_norm_cbrt (by simpa using hζ)
  have ht0 : 0 < ‖cbrt ζ‖ := by linarith
  have h1 : ‖cbrt ζ‖ ^ (-2 : ℝ) = ‖ζ‖ ^ (-(2 / 3) : ℝ) := by
    rw [← norm_cbrt ζ, ← Real.rpow_natCast ‖cbrt ζ‖ 3, ← Real.rpow_mul ht0.le]
    norm_num
  have h2 : (‖cbrt ζ‖ ^ 2)⁻¹ ≤ ‖ζ‖ ^ (-d) := by
    calc (‖cbrt ζ‖ ^ 2)⁻¹ = ‖cbrt ζ‖ ^ (-2 : ℝ) := by
          rw [Real.rpow_neg ht0.le]; norm_cast
      _ = ‖ζ‖ ^ (-(2 / 3) : ℝ) := h1
      _ ≤ ‖ζ‖ ^ (-d) := Real.rpow_le_rpow_of_exponent_le hζ (by linarith)
  have h4 : (‖cbrt ζ‖ ^ 4)⁻¹ ≤ (‖cbrt ζ‖ ^ 2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact pow_le_pow_right₀ ht (by norm_num)
  have hinv : ζ⁻¹ = (cbrt ζ)⁻¹ ^ 3 := by
    conv_lhs => rw [← cbrt_pow_three ζ]
    exact (inv_pow (cbrt ζ) 3).symm
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc K M]
  refine HK _ (M * ‖ζ‖ ^ (-d)) fun i j ↦ ?_
  rw [pearceyP0_inv hζ0, pearceyP0, cbrt_inv, ← cbrt, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul, hinv]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul,
      mul_one]
  · simp [pearceyM1]; positivity
  · have e : cbrt ζ * ((cbrt ζ)⁻¹ ^ 3 * pearceyM1 ρ 0 1) =
        (cbrt ζ)⁻¹ ^ 2 * pearceyM1 ρ 0 1 := by
      have := cbrt_ne_zero hζ0; field_simp
    rw [e, norm_mul, norm_pow, norm_inv, inv_pow, mul_comm]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) h2 (by positivity) (by positivity)
  · simp [pearceyM1]; positivity
  · have e : (cbrt ζ)⁻¹ ^ 3 * pearceyM1 ρ 1 0 * (cbrt ζ)⁻¹ =
        (cbrt ζ)⁻¹ ^ 4 * pearceyM1 ρ 1 0 := by
      ring
    rw [e, norm_mul, norm_pow, norm_inv, inv_pow, mul_comm]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) (h4.trans h2)
      (by positivity) (by positivity)
  · simp [pearceyM1]; positivity
  · have e : (cbrt ζ)⁻¹ ^ 3 * pearceyM1 ρ 1 2 * cbrt ζ =
        (cbrt ζ)⁻¹ ^ 2 * pearceyM1 ρ 1 2 := by
      have := cbrt_ne_zero hζ0; field_simp
    rw [e, norm_mul, norm_pow, norm_inv, inv_pow, mul_comm]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) h2 (by positivity) (by positivity)
  · simp [pearceyM1]; positivity
  · have e : (cbrt ζ)⁻¹ * ((cbrt ζ)⁻¹ ^ 3 * pearceyM1 ρ 2 1) =
        (cbrt ζ)⁻¹ ^ 4 * pearceyM1 ρ 2 1 := by ring
    rw [e, norm_mul, norm_pow, norm_inv, inv_pow, mul_comm]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (h4.trans h2)
      (by positivity) (by positivity)
  · simp [pearceyM1]; positivity

/-- Every solution of the standard Pearcey model RHP solves the weaker right-side RHP
`pearceyWeakRHP ρ d` for every `d ≤ 2 / 3`. -/
theorem pearceyRHP_to_weak {ρ : ℂ} {d : ℝ} (hd : d ≤ 2 / 3)
    {Ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (h : (pearceyRHP ρ).IsSolution Ψ) :
    (pearceyWeakRHP ρ d).IsSolution Ψ := by
  refine ⟨h.differentiableOn, h.hasJump, h.localBehavior, ?_⟩
  have hinf : (pearceyWeakRHP ρ d).atInfinity = (pearceyRHP ρ).atInfinity := rfl
  rw [hinf]
  set Lmax := max ‖pearceyLp‖ ‖pearceyLm‖
  set Limax := max ‖pearceyLp⁻¹‖ ‖pearceyLm⁻¹‖
  obtain ⟨K, hK, HK⟩ := exists_norm_matrix_le
  have hM1 := pearceyP0_conj_M1_isBigO ρ d hd
  have hE2 : (fun ζ ↦ Ψ ζ * (pearceyRight ρ ζ)⁻¹ - (1 + ζ⁻¹ • pearceyM1 ρ))
      =O[(pearceyRHP ρ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
    simpa [pearceyRHP] using h.isBigO
  have hE2_conj : (fun ζ ↦ (pearceyP0 ζ)⁻¹ * (Ψ ζ * (pearceyRight ρ ζ)⁻¹ -
      (1 + ζ⁻¹ • pearceyM1 ρ)) * pearceyP0 ζ) =O[(pearceyRHP ρ).atInfinity]
      fun ζ ↦ ‖ζ‖ ^ (-d) := by
    obtain ⟨C, hC⟩ := hE2.bound
    refine .of_bound (K * K * |C|) ?_
    filter_upwards [hC, (tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono
      inf_le_left] with ζ hζC hζ1
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    have ht : 1 ≤ ‖cbrt ζ‖ := le_norm_cbrt (by simpa using hζ1)
    have ht0 : 0 < ‖cbrt ζ‖ := by linarith
    have hp0 : ‖pearceyP0 ζ‖ ≤ K * ‖cbrt ζ‖ := by
      refine HK _ _ fun i j ↦ ?_
      rw [pearceyP0, cbrt_inv, ← cbrt, Matrix.diagonal_apply]
      split_ifs with hij
      · fin_cases i
        · simpa using (inv_le_one_of_one_le₀ ht).trans ht
        · simpa using ht
        · simp
      · simp
    have hpi : ‖(pearceyP0 ζ)⁻¹‖ ≤ K * ‖cbrt ζ‖ := by
      refine HK _ _ fun i j ↦ ?_
      rw [pearceyP0_inv hζ0, Matrix.diagonal_apply]
      split_ifs with hij
      · fin_cases i
        · simp
        · simpa using ht
        · simpa using (inv_le_one_of_one_le₀ ht).trans ht
      · simp
    have hpow : ‖cbrt ζ‖ * ‖cbrt ζ‖ * ‖ζ‖ ^ (-2 : ℝ) ≤ ‖ζ‖ ^ (-d) := by
      have e1 : ‖cbrt ζ‖ * ‖cbrt ζ‖ = ‖ζ‖ ^ (2 / 3 : ℝ) := by
        rw [← sq, ← norm_cbrt ζ, ← Real.rpow_natCast ‖cbrt ζ‖ 3,
          ← Real.rpow_mul ht0.le]
        norm_num
      rw [e1, ← Real.rpow_add (by linarith : (0 : ℝ) < ‖ζ‖)]
      exact Real.rpow_le_rpow_of_exponent_le hζ1 (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hζC ⊢
    calc _ ≤ ‖(pearceyP0 ζ)⁻¹‖ *
            ‖Ψ ζ * (pearceyRight ρ ζ)⁻¹ - (1 + ζ⁻¹ • pearceyM1 ρ)‖ *
            ‖pearceyP0 ζ‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ (K * ‖cbrt ζ‖) * (|C| * ‖ζ‖ ^ (-2 : ℝ)) * (K * ‖cbrt ζ‖) := by
          gcongr
          exact hζC.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      _ = K * K * |C| * (‖cbrt ζ‖ * ‖cbrt ζ‖ * ‖ζ‖ ^ (-2 : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have hsum := hM1.add hE2_conj
  have hconj : (fun ζ ↦ (pearceyLpm ζ)⁻¹ *
      ((pearceyP0 ζ)⁻¹ * (ζ⁻¹ • pearceyM1 ρ) * pearceyP0 ζ +
        (pearceyP0 ζ)⁻¹ * (Ψ ζ * (pearceyRight ρ ζ)⁻¹ - (1 + ζ⁻¹ • pearceyM1 ρ)) *
          pearceyP0 ζ) *
      pearceyLpm ζ) =O[(pearceyRHP ρ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-d) := by
    have hLimax : 0 ≤ Limax := le_trans (norm_nonneg _) (le_max_left _ _)
    refine (IsBigO.of_bound (Limax * Lmax) (.of_forall fun ζ ↦ ?_)).trans hsum
    obtain ⟨hL, hLi⟩ := norm_pearceyLpm_le ζ
    calc _ ≤ ‖(pearceyLpm ζ)⁻¹‖ * ‖_‖ * ‖pearceyLpm ζ‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ Limax * ‖_‖ * Lmax :=
          mul_le_mul (mul_le_mul_of_nonneg_right hLi (norm_nonneg _)) hL (norm_nonneg _)
            (mul_nonneg hLimax (norm_nonneg _))
      _ = _ := by ring
  refine hconj.congr' ?_ .rfl
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with ζ hζ0
  have hdetL : IsUnit (pearceyLpm ζ).det := by
    rw [pearceyLpm]; split_ifs
    · rw [det_pearceyLp]; exact isUnit_one
    · rw [det_pearceyLm]; exact isUnit_one
  have hdetP : IsUnit (pearceyP0 ζ).det := by
    rw [det_pearceyP0 hζ0]; exact isUnit_one
  change (pearceyLpm ζ)⁻¹ * _ * pearceyLpm ζ =
    (pearceyP0 ζ * pearceyLpm ζ)⁻¹ * Ψ ζ * (pearceyDpm ρ ζ)⁻¹ - 1
  rw [pearceyRight_eq_mul_Dpm, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have e0 : (pearceyP0 ζ)⁻¹ * (ζ⁻¹ • pearceyM1 ρ) * pearceyP0 ζ +
      (pearceyP0 ζ)⁻¹ * (Ψ ζ * ((pearceyDpm ρ ζ)⁻¹ *
        ((pearceyLpm ζ)⁻¹ * (pearceyP0 ζ)⁻¹)) -
        (1 + ζ⁻¹ • pearceyM1 ρ)) * pearceyP0 ζ =
      (pearceyP0 ζ)⁻¹ * (Ψ ζ * ((pearceyDpm ρ ζ)⁻¹ *
        ((pearceyLpm ζ)⁻¹ * (pearceyP0 ζ)⁻¹)) - 1) *
        pearceyP0 ζ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add]; congr 2; abel
  rw [e0, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdetP,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdetL]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (pearceyP0 ζ)⁻¹ (pearceyP0 ζ), Matrix.nonsing_inv_mul _ hdetP,
    Matrix.one_mul, Matrix.nonsing_inv_mul _ hdetL, Matrix.mul_one]

/-- The explicit solution `pearceyPsi ρ` solves `pearceyWeakRHP ρ d` for every `d ≤ 2 / 3`. -/
theorem pearceyPsi_isSolution_weak (ρ : ℂ) {d : ℝ} (hd : d ≤ 2 / 3) :
    (pearceyWeakRHP ρ d).IsSolution (pearceyPsi ρ) :=
  pearceyRHP_to_weak hd (pearceyPsi_isSolution ρ)

/-- **Left-gauge freedom under the weaker normalization:** if `Ψ` solves `pearceyWeakRHP ρ d`
for any `d ≤ 2 / 3` (including `d = 2 / 3` and `d = 1 / 3`), then `(I + c E₃₁) * Ψ` solves it
for every `c : ℂ`. -/
theorem pearceyWeakRHP_leftGauge {ρ : ℂ} {d : ℝ} (hd : d ≤ 2 / 3) (c : ℂ)
    {Ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (h : (pearceyWeakRHP ρ d).IsSolution Ψ) :
    (pearceyWeakRHP ρ d).IsSolution fun ζ ↦ pearceyLeftGauge c * Ψ ζ := by
  refine ⟨(differentiableOn_const _).mul h.differentiableOn, ?_, ?_, ?_⟩
  · intro k z hz hzb
    obtain ⟨A, hR, hL⟩ := h.hasJump k z hz hzb
    refine ⟨pearceyLeftGauge c * A, hR.const_mul _, ?_⟩
    rw [Matrix.mul_assoc]
    exact hL.const_mul _
  · refine (IsBigO.of_bound ‖pearceyLeftGauge c‖ (.of_forall fun z ↦ norm_mul_le _ _)).trans
      h.localBehavior
  · set M : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun ζ ↦
      (pearceyP0 ζ * pearceyLpm ζ)⁻¹ * Ψ ζ * (pearceyDpm ρ ζ)⁻¹
    set E : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun ζ ↦
      (pearceyLpm ζ)⁻¹ *
        ((c * (cbrt ζ)⁻¹ ^ 2) • Matrix.single 2 0 (1 : ℂ)) * pearceyLpm ζ
    have hM : (fun ζ ↦ M ζ - 1) =O[(pearceyWeakRHP ρ d).atInfinity]
        fun ζ ↦ ‖ζ‖ ^ (-d) := h.isBigO
    have hE : E =O[(pearceyWeakRHP ρ d).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-(2 / 3) : ℝ) := by
      set Lmax := max ‖pearceyLp‖ ‖pearceyLm‖
      set Limax := max ‖pearceyLp⁻¹‖ ‖pearceyLm⁻¹‖
      have hLimax : 0 ≤ Limax := le_trans (norm_nonneg _) (le_max_left _ _)
      set E31 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 2 0 (1 : ℂ)
      refine .of_bound (Limax * (‖c‖ * ‖E31‖) * Lmax) ?_
      filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono inf_le_left]
        with ζ hζ
      have ht1 : 1 ≤ ‖cbrt ζ‖ :=
        le_norm_cbrt (by simpa using hζ : (1 : ℝ) ^ 3 ≤ ‖ζ‖)
      have ht0 : 0 < ‖cbrt ζ‖ := by linarith
      have hpow : (‖cbrt ζ‖ ^ 2)⁻¹ = ‖ζ‖ ^ (-(2 / 3) : ℝ) := by
        have h1 : (‖cbrt ζ‖ ^ 2)⁻¹ = ‖cbrt ζ‖ ^ (-2 : ℝ) := by
          rw [Real.rpow_neg ht0.le]; norm_cast
        rw [h1, ← norm_cbrt ζ, ← Real.rpow_natCast ‖cbrt ζ‖ 3, ← Real.rpow_mul ht0.le]
        norm_num
      obtain ⟨hL, hLi⟩ := norm_pearceyLpm_le ζ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc ‖E ζ‖ ≤ ‖(pearceyLpm ζ)⁻¹‖ *
              ‖(c * (cbrt ζ)⁻¹ ^ 2) • E31‖ * ‖pearceyLpm ζ‖ :=
            (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
        _ ≤ Limax * (‖c‖ * (‖cbrt ζ‖ ^ 2)⁻¹ * ‖E31‖) * Lmax := by
            rw [norm_smul, norm_mul, norm_pow, norm_inv, inv_pow]
            gcongr
        _ = _ := by rw [hpow]; ring
    have hEd : E =O[(pearceyWeakRHP ρ d).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-d) := by
      refine hE.trans (.of_bound 1 ?_)
      filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono inf_le_left]
        with ζ hζ
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow_of_exponent_le hζ (by linarith)
    have hE1 : E =O[(pearceyWeakRHP ρ d).atInfinity] fun _ ↦ (1 : ℝ) := by
      refine hE.trans (.of_bound 1 ?_)
      filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono inf_le_left]
        with ζ hζ
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos hζ (by norm_num)
    have hEM : (fun ζ ↦ E ζ * (M ζ - 1)) =O[(pearceyWeakRHP ρ d).atInfinity]
        fun ζ ↦ ‖ζ‖ ^ (-d) := by
      have h1 := hE1.norm_left.mul hM.norm_left
      refine (IsBigO.of_bound 1 (.of_forall fun ζ ↦ ?_)).trans
        (h1.congr_right fun ζ ↦ one_mul _)
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      exact norm_mul_le _ _
    have htot := (hM.add hEd).add hEM
    refine htot.congr' ?_ .rfl
    filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with ζ hζ0
    have hdetL : IsUnit (pearceyLpm ζ).det := by
      rw [pearceyLpm]; split_ifs
      · rw [det_pearceyLp]; exact isUnit_one
      · rw [det_pearceyLm]; exact isUnit_one
    have hdetP : IsUnit (pearceyP0 ζ).det := by
      rw [det_pearceyP0 hζ0]; exact isUnit_one
    have hdetPL : IsUnit (pearceyP0 ζ * pearceyLpm ζ).det := by
      rw [Matrix.det_mul]; exact hdetP.mul hdetL
    have hkey : (pearceyP0 ζ * pearceyLpm ζ)⁻¹ * pearceyLeftGauge c *
        (pearceyP0 ζ * pearceyLpm ζ) = 1 + E ζ := by
      calc (pearceyP0 ζ * pearceyLpm ζ)⁻¹ * pearceyLeftGauge c * (pearceyP0 ζ * pearceyLpm ζ)
          = (pearceyLpm ζ)⁻¹ * ((pearceyP0 ζ)⁻¹ * pearceyLeftGauge c * pearceyP0 ζ) *
              pearceyLpm ζ := by rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
        _ = (pearceyLpm ζ)⁻¹ * (1 + (c * (cbrt ζ)⁻¹ ^ 2) • Matrix.single 2 0 (1 : ℂ)) *
              pearceyLpm ζ := by rw [pearceyP0_conj_leftGauge c hζ0]
        _ = 1 + E ζ := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdetL]
    change (M ζ - 1) + E ζ + E ζ * (M ζ - 1) =
      (pearceyP0 ζ * pearceyLpm ζ)⁻¹ * (pearceyLeftGauge c * Ψ ζ) *
        (pearceyDpm ρ ζ)⁻¹ - 1
    have e1 : (pearceyP0 ζ * pearceyLpm ζ)⁻¹ * (pearceyLeftGauge c * Ψ ζ) *
        (pearceyDpm ρ ζ)⁻¹ =
        ((pearceyP0 ζ * pearceyLpm ζ)⁻¹ * pearceyLeftGauge c *
          (pearceyP0 ζ * pearceyLpm ζ)) * M ζ := by
      calc (pearceyP0 ζ * pearceyLpm ζ)⁻¹ * (pearceyLeftGauge c * Ψ ζ) *
            (pearceyDpm ρ ζ)⁻¹
          = (pearceyP0 ζ * pearceyLpm ζ)⁻¹ * pearceyLeftGauge c *
              ((pearceyP0 ζ * pearceyLpm ζ) * (pearceyP0 ζ * pearceyLpm ζ)⁻¹) *
              Ψ ζ * (pearceyDpm ρ ζ)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hdetPL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [M, Matrix.mul_assoc]
    rw [e1, hkey, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    abel

/-- For every `c ≠ 0`, `(I + c E₃₁) * pearceyPsi ρ` is distinct from `pearceyPsi ρ` at every
point off the contour, demonstrating non-uniqueness under the weaker normalization. -/
theorem pearceyWeakRHP_nonunique (ρ : ℂ) {c : ℂ} (hc : c ≠ 0) {ζ : ℂ}
    (hζ : ζ ∈ (pearceyRHP ρ).contourᶜ) :
    pearceyLeftGauge c * pearceyPsi ρ ζ ≠ pearceyPsi ρ ζ := by
  intro h
  have hdet : IsUnit (pearceyPsi ρ ζ).det := by
    rw [pearcey_det_eq_one ρ ζ hζ]; exact isUnit_one
  have h1 : pearceyLeftGauge c * pearceyPsi ρ ζ * (pearceyPsi ρ ζ)⁻¹ =
      pearceyPsi ρ ζ * (pearceyPsi ρ ζ)⁻¹ := congrArg (· * (pearceyPsi ρ ζ)⁻¹) h
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ hdet, Matrix.mul_nonsing_inv _ hdet] at h1
  exact pearceyLeftGauge_ne_one hc h1

/-! ### Relation to the canonical Pearcey integral `Pe(x, y)` -/

/-- The canonical Pearcey integral `Pe(x, y) = ∫_{-∞}^∞ exp (i (t⁴ + x t² + y t)) dt`. -/
noncomputable def pearceyPe (x y : ℂ) : ℂ :=
  ∫ t : ℝ, exp (I * ((t : ℂ) ^ 4 + x * (t : ℂ) ^ 2 + y * (t : ℂ)))

/-- The analytic continuation of `Pe(x, y)` to all `x, y ∈ ℂ`, obtained by rotating the
integration line to `exp (I * π / 8) * ℝ` (where `Re (i t⁴) = -|t|⁴`). -/
noncomputable def pearceyPeCont (x y : ℂ) : ℂ :=
  exp (I * π / 8) *
    ∫ t : ℝ, exp (I * ((exp (I * π / 8) * t) ^ 4 + x * (exp (I * π / 8) * t) ^ 2 +
      y * (exp (I * π / 8) * t)))

private theorem exp_neg_pi_div_eight_props :
    let u := exp (-(I * π / 8))
    ‖u‖ = 1 ∧ 0 < u.re ∧ u.im = -(√2 - 1) * u.re ∧
      u ^ 2 = exp (-(I * π / 4)) ∧ u ^ 4 = -I := by
  have hπ := Real.pi_pos
  have he : -(I * π / 8) = ((-(π / 8) : ℝ) : ℂ) * I := by push_cast; ring
  have hre : (exp (-(I * π / 8))).re = Real.cos (π / 8) := by
    rw [he, exp_ofReal_mul_I_re, Real.cos_neg]
  have him : (exp (-(I * π / 8))).im = -Real.sin (π / 8) := by
    rw [he, exp_ofReal_mul_I_im, Real.sin_neg]
  have hcos : 0 < Real.cos (π / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 < Real.sin (π / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2 : Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 =
      2 * Real.sin (π / 8) * Real.cos (π / 8) := by
    have c1 := Real.cos_two_mul (π / 8)
    have s1 := Real.sin_two_mul (π / 8)
    have hq : 2 * (π / 8) = π / 4 := by ring
    rw [hq, Real.cos_pi_div_four] at c1
    rw [hq, Real.sin_pi_div_four] at s1
    have hsc := Real.sin_sq_add_cos_sq (π / 8)
    linarith
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hrel : Real.sin (π / 8) = (√2 - 1) * Real.cos (π / 8) := by
    have hfac : (Real.sin (π / 8) - (√2 - 1) * Real.cos (π / 8)) *
        (Real.sin (π / 8) + (√2 + 1) * Real.cos (π / 8)) = 0 := by
      nlinarith
    rcases mul_eq_zero.1 hfac with h | h
    · linarith
    · exfalso; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [he, norm_exp_ofReal_mul_I]
  · rwa [hre]
  · rw [hre, him, hrel]; ring
  · rw [← exp_natCast_mul]; congr 1; push_cast; ring
  · rw [← exp_natCast_mul,
      show ((4 : ℕ) : ℂ) * -(I * π / 8) = -(π / 2 * I) by push_cast; ring,
      exp_neg, exp_pi_div_two_mul_I, inv_I]

/-- The closed convex wedge `{s | 0 ≤ s.re ∧ -(√2 - 1) * s.re ≤ s.im ∧ s.im ≤ 0}`
between the positive real axis and the ray `exp (-I * π / 8) * ℝ₊`. -/
private def pearceyWedge (σ : ℝ) : Set ℂ :=
  {s | 0 ≤ σ * s.re ∧ -(√2 - 1) * (σ * s.re) ≤ σ * s.im ∧ σ * s.im ≤ 0}

private theorem convex_pearceyWedge (σ : ℝ) : Convex ℝ (pearceyWedge σ) := by
  intro x hx y hy a b ha hb _
  simp only [pearceyWedge, mem_ofPred_eq, add_re, add_im, real_smul, re_ofReal_mul,
    im_ofReal_mul] at hx hy ⊢
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private theorem exists_norm_quarticF_le_wedge {ρ ζ : ℂ} (hρ : 0 < (exp (I * π / 4) * ρ).im)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ pearceyWedge σ, ‖quarticF 0 ρ (I * ζ) s‖ ≤ C * Real.exp (-‖s‖) := by
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2 : 1 < √2 := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
    simpa using this
  have hτ : 0 < √2 - 1 := by linarith
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- `S = ρ.re + ρ.im > 0` from `0 < (exp (I * π / 4) * ρ).im`
  have hS : 0 < ρ.re + ρ.im := by
    have he : I * π / 4 = ((π / 4 : ℝ) : ℂ) * I := by push_cast; ring
    rw [he, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at hρ
    have hpos : (0 : ℝ) < √2 / 2 := by positivity
    nlinarith
  set S := ρ.re + ρ.im with hSdef
  set M := |ρ.re| + |ρ.im| + 1 with hMdef
  have hM : 0 < M := by positivity
  set δ := min ((√2 - 1) / 2) ((√2 - 1) * S / (4 * M)) with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ (√2 - 1) / 2 := min_le_left _ _
  have hδ2 : 4 * M * δ ≤ (√2 - 1) * S := by
    have := min_le_right ((√2 - 1) / 2) ((√2 - 1) * S / (4 * M))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  -- constants for the two sub-regions
  set η₁ : ℝ := δ * (√2 - 1) / 8 with hη₁def
  have hη₁ : 0 < η₁ := by positivity
  set η₂ : ℝ := (√2 - 1) * S / 8 with hη₂def
  have hη₂ : 0 < η₂ := by positivity
  set D := ‖ρ‖ + ‖ζ‖ + 2 with hDdef
  set C₁ := Real.exp (D + D ^ 2 / η₁)
  set C₂ := Real.exp ((‖ζ‖ + 1) ^ 2 / (4 * η₂))
  refine ⟨max C₁ C₂, by positivity, fun s hs ↦ ?_⟩
  simp only [pearceyWedge, mem_ofPred_eq] at hs
  set a := σ * s.re
  set t := -(σ * s.im)
  have ha : 0 ≤ a := hs.1
  have ht0 : 0 ≤ t := by linarith [hs.2.2]
  have ht1 : t ≤ (√2 - 1) * a := by linarith [hs.2.1]
  have hn2 : ‖s‖ ^ 2 = a ^ 2 + t ^ 2 := by
    rw [norm_sq_eq]
    have e1 : a ^ 2 = s.re ^ 2 := by rw [show a = σ * s.re from rfl, mul_pow, hσ2, one_mul]
    have e2 : t ^ 2 = s.im ^ 2 := by
      rw [show t = -(σ * s.im) from rfl, neg_sq, mul_pow, hσ2, one_mul]
    linarith
  have ha_ge : ‖s‖ ^ 2 ≤ 2 * a ^ 2 := by
    have htsq : t ^ 2 ≤ (3 - 2 * √2) * a ^ 2 := by
      have := pow_le_pow_left₀ ht0 ht1 2
      nlinarith
    nlinarith
  have h4re : (s ^ 4).re = ((3 - 2 * √2) * a ^ 2 - t ^ 2) * ((3 + 2 * √2) * a ^ 2 - t ^ 2) := by
    rw [re_pow_four]
    have e1 : s.re ^ 2 = a ^ 2 := by rw [show a = σ * s.re from rfl, mul_pow, hσ2, one_mul]
    have e2 : s.im ^ 2 = t ^ 2 := by
      rw [show t = -(σ * s.im) from rfl, neg_sq, mul_pow, hσ2, one_mul]
    have e3 : s.re ^ 4 = (s.re ^ 2) ^ 2 := by ring
    have e4 : s.im ^ 4 = (s.im ^ 2) ^ 2 := by ring
    rw [e3, e4, e1, e2]
    linear_combination 4 * a ^ 4 * hsq2
  have h4nonneg : 0 ≤ (s ^ 4).re := by
    rw [h4re]
    have htsq : t ^ 2 ≤ (3 - 2 * √2) * a ^ 2 := by
      have h1 := pow_le_pow_left₀ ht0 ht1 2
      have h2 : ((√2 - 1) * a) ^ 2 = (3 - 2 * √2) * a ^ 2 := by linear_combination a ^ 2 * hsq2
      linarith
    exact mul_nonneg (by linarith) (by nlinarith [sq_nonneg a])
  have hre_split : (-s ^ 4 / 4 - ρ * s ^ 2 / 2 + I * ζ * s).re =
      -(s ^ 4).re / 4 + (-(ρ * s ^ 2 / 2)).re + (I * ζ * s).re := by
    rw [add_re, sub_eq_add_neg, add_re,
      show -s ^ 4 / 4 = ((-1 / 4 : ℝ) : ℂ) * s ^ 4 by push_cast; ring, re_ofReal_mul]; ring
  have hlin : (I * ζ * s).re ≤ ‖ζ‖ * ‖s‖ := by
    refine (re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_I, one_mul]
  rw [quarticF, pow_zero, one_mul, norm_exp]
  rcases le_or_gt t ((√2 - 1 - δ) * a) with hcase | hcase
  · -- Sub-region 1: away from the boundary ray, quartic term gives `-η₁ ‖s‖⁴`
    have hq1 : (√2 - 1) * δ * a ^ 2 ≤ (3 - 2 * √2) * a ^ 2 - t ^ 2 := by
      have htsq := pow_le_pow_left₀ ht0 hcase 2
      have hexp : (3 - 2 * √2) * a ^ 2 - ((√2 - 1 - δ) * a) ^ 2 =
          δ * (2 * (√2 - 1) - δ) * a ^ 2 := by linear_combination -a ^ 2 * hsq2
      have hcoef : (√2 - 1) * δ ≤ δ * (2 * (√2 - 1) - δ) := by nlinarith [hδ0, hδ1]
      have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg a)
      linarith
    have hq2 : 2 * a ^ 2 ≤ (3 + 2 * √2) * a ^ 2 - t ^ 2 := by
      have htsq : t ^ 2 ≤ (3 - 2 * √2) * a ^ 2 := by
        have h1 := pow_le_pow_left₀ ht0 ht1 2
        have h2 : ((√2 - 1) * a) ^ 2 = (3 - 2 * √2) * a ^ 2 := by
          linear_combination a ^ 2 * hsq2
        linarith
      have h3 : (2 : ℝ) ≤ 4 * √2 := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg a)
      linarith
    have h4lb : 4 * η₁ * ‖s‖ ^ 4 ≤ (s ^ 4).re := by
      have h4a : 2 * (√2 - 1) * δ * a ^ 4 ≤ (s ^ 4).re := by
        rw [h4re]
        have hm := mul_le_mul hq1 hq2 (by positivity) (le_trans (by positivity) hq1)
        linarith [show (√2 - 1) * δ * a ^ 2 * (2 * a ^ 2) = 2 * (√2 - 1) * δ * a ^ 4 by ring]
      have hnorm4 : ‖s‖ ^ 4 ≤ 4 * a ^ 4 := by
        have := pow_le_pow_left₀ (sq_nonneg ‖s‖) ha_ge 2
        linarith [show (‖s‖ ^ 2) ^ 2 = ‖s‖ ^ 4 by ring,
          show (2 * a ^ 2) ^ 2 = 4 * a ^ 4 by ring]
      have hcoef : 0 ≤ 4 * η₁ := by positivity
      have hm := mul_le_mul_of_nonneg_left hnorm4 hcoef
      have heq : 4 * η₁ * (4 * a ^ 4) = 2 * (√2 - 1) * δ * a ^ 4 := by rw [hη₁def]; ring
      linarith
    have hquad : (-(ρ * s ^ 2 / 2)).re ≤ ‖ρ‖ * ‖s‖ ^ 2 := by
      refine (re_le_norm _).trans ?_
      rw [norm_neg, norm_div, norm_mul, norm_pow]
      have : 0 ≤ ‖ρ‖ * ‖s‖ ^ 2 := by positivity
      norm_num; linarith
    have hbound : (-s ^ 4 / 4 - ρ * s ^ 2 / 2 + I * ζ * s).re + ‖s‖ ≤
        D + D ^ 2 / η₁ := by
      rw [hre_split]
      have b1 : ‖s‖ ≤ ‖s‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖s‖ - 1)]
      have b2 : 0 ≤ η₁ * (‖s‖ ^ 2 - D / η₁) ^ 2 := by positivity
      have b3 : η₁ * (‖s‖ ^ 2 - D / η₁) ^ 2 =
          η₁ * ‖s‖ ^ 4 - 2 * D * ‖s‖ ^ 2 + D ^ 2 / η₁ := by
        field_simp; ring
      have b4 : (‖ζ‖ + 1) * ‖s‖ ≤ (‖ζ‖ + 1) * (‖s‖ ^ 2 + 1) := by gcongr
      have b5 : D * ‖s‖ ^ 2 = ‖ρ‖ * ‖s‖ ^ 2 + (‖ζ‖ + 2) * ‖s‖ ^ 2 := by
        rw [hDdef]; ring
      have b6 : 0 ≤ ‖ρ‖ * ‖s‖ ^ 2 := by positivity
      have b7 : 0 ≤ ‖ζ‖ * ‖s‖ ^ 2 := by positivity
      have b8 : 0 ≤ ‖s‖ ^ 2 := sq_nonneg _
      have b9 : 0 ≤ ‖ρ‖ := norm_nonneg _
      have b10 : ‖ζ‖ * ‖s‖ + ‖s‖ = (‖ζ‖ + 1) * ‖s‖ := by ring
      have b11 : (‖ζ‖ + 1) * (‖s‖ ^ 2 + 1) =
          (‖ζ‖ + 1) * ‖s‖ ^ 2 + ‖ζ‖ + 1 := by ring
      linarith
    calc Real.exp (-s ^ 4 / 4 - ρ * s ^ 2 / 2 + I * ζ * s).re
        ≤ C₁ * Real.exp (-‖s‖) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ max C₁ C₂ * Real.exp (-‖s‖) := by gcongr; exact le_max_left _ _
  · -- Sub-region 2: near the boundary ray, quadratic term gives `-η₂ ‖s‖²`
    have hs2re : (s ^ 2).re = a ^ 2 - t ^ 2 := by
      rw [sq, mul_re]
      have e1 : a ^ 2 = s.re ^ 2 := by rw [show a = σ * s.re from rfl, mul_pow, hσ2, one_mul]
      have e2 : t ^ 2 = s.im ^ 2 := by
        rw [show t = -(σ * s.im) from rfl, neg_sq, mul_pow, hσ2, one_mul]
      linarith
    have hs2im : (s ^ 2).im = -(2 * a * t) := by
      rw [sq, mul_im]
      have e : a * t = -(s.re * s.im) := by
        rw [show a = σ * s.re from rfl, show t = -(σ * s.im) from rfl]
        linear_combination -(s.re * s.im) * hσ2
      linarith
    have hqre : (-(ρ * s ^ 2 / 2)).re =
        -(1 / 2) * (ρ.re * (a ^ 2 - t ^ 2) + ρ.im * (2 * a * t)) := by
      rw [show -(ρ * s ^ 2 / 2) = ((-1 / 2 : ℝ) : ℂ) * (ρ * s ^ 2) by push_cast; ring,
        re_ofReal_mul, mul_re, hs2re, hs2im]
      ring
    have herr1 : |(a ^ 2 - t ^ 2) - 2 * (√2 - 1) * a ^ 2| ≤ 2 * δ * a ^ 2 := by
      have e : (a ^ 2 - t ^ 2) - 2 * (√2 - 1) * a ^ 2 =
          ((√2 - 1) * a - t) * ((√2 - 1) * a + t) := by linear_combination -a ^ 2 * hsq2
      have h1 : 0 ≤ (√2 - 1) * a - t := by linarith
      have h2 : 0 ≤ (√2 - 1) * a + t := add_nonneg (mul_nonneg hτ.le ha) ht0
      have h3 : (√2 - 1) * a - t ≤ δ * a := by
        have : (√2 - 1 - δ) * a = (√2 - 1) * a - δ * a := by ring
        linarith
      have h4 : (√2 - 1) * a + t ≤ 2 * a := by
        have hsqrt_le : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        have hm := mul_le_mul_of_nonneg_right (show 2 * (√2 - 1) ≤ 2 by linarith) ha
        linarith
      rw [e, abs_of_nonneg (mul_nonneg h1 h2)]
      have hm := mul_le_mul h3 h4 h2 (mul_nonneg hδ0.le ha)
      linarith [show δ * a * (2 * a) = 2 * δ * a ^ 2 by ring]
    have herr2 : |2 * a * t - 2 * (√2 - 1) * a ^ 2| ≤ 2 * δ * a ^ 2 := by
      have e : 2 * a * t - 2 * (√2 - 1) * a ^ 2 = -(2 * a * ((√2 - 1) * a - t)) := by ring
      have h1 : 0 ≤ (√2 - 1) * a - t := by linarith
      have h3 : (√2 - 1) * a - t ≤ δ * a := by
        have : (√2 - 1 - δ) * a = (√2 - 1) * a - δ * a := by ring
        linarith
      rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) h1)]
      have hm := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * a)
      linarith [show 2 * a * (δ * a) = 2 * δ * a ^ 2 by ring]
    have hquad_le : (-(ρ * s ^ 2 / 2)).re ≤ -η₂ * ‖s‖ ^ 2 := by
      have d1 : -(ρ.re * ((a ^ 2 - t ^ 2) - 2 * (√2 - 1) * a ^ 2)) ≤
          |ρ.re| * (2 * δ * a ^ 2) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left herr1 (abs_nonneg _)
      have d2 : -(ρ.im * (2 * a * t - 2 * (√2 - 1) * a ^ 2)) ≤ |ρ.im| * (2 * δ * a ^ 2) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left herr2 (abs_nonneg _)
      have d3 : (-(ρ * s ^ 2 / 2)).re ≤ -((√2 - 1) * S - M * δ) * a ^ 2 := by
        have hM1 : (|ρ.re| + |ρ.im|) * (δ * a ^ 2) ≤ M * δ * a ^ 2 := by
          have : |ρ.re| + |ρ.im| ≤ M := by rw [hMdef]; linarith
          have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ δ * a ^ 2)
          linarith
        rw [hqre]
        have hsplit_q : -(1 / 2) * (ρ.re * (a ^ 2 - t ^ 2) + ρ.im * (2 * a * t)) =
            -((√2 - 1) * S * a ^ 2) +
              (1 / 2) * (-(ρ.re * ((a ^ 2 - t ^ 2) - 2 * (√2 - 1) * a ^ 2)) +
                -(ρ.im * (2 * a * t - 2 * (√2 - 1) * a ^ 2))) := by
          rw [hSdef]; ring
        linarith
      have d4 : 2 * η₂ ≤ (√2 - 1) * S - M * δ := by rw [hη₂def]; linarith
      have d5 := mul_le_mul_of_nonneg_right d4 (sq_nonneg a)
      have d6 := mul_le_mul_of_nonneg_left ha_ge hη₂.le
      linarith
    have hbound : (-s ^ 4 / 4 - ρ * s ^ 2 / 2 + I * ζ * s).re + ‖s‖ ≤
        (‖ζ‖ + 1) ^ 2 / (4 * η₂) := by
      rw [hre_split]
      have b1 : 0 ≤ η₂ * (‖s‖ - (‖ζ‖ + 1) / (2 * η₂)) ^ 2 := by positivity
      have b2 : η₂ * (‖s‖ - (‖ζ‖ + 1) / (2 * η₂)) ^ 2 =
          η₂ * ‖s‖ ^ 2 - (‖ζ‖ + 1) * ‖s‖ + (‖ζ‖ + 1) ^ 2 / (4 * η₂) := by
        field_simp; ring
      linarith
    calc Real.exp (-s ^ 4 / 4 - ρ * s ^ 2 / 2 + I * ζ * s).re
        ≤ C₂ * Real.exp (-‖s‖) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ max C₁ C₂ * Real.exp (-‖s‖) := by gcongr; exact le_max_right _ _

private theorem rayIntegral_quarticF_rotate {ρ ζ : ℂ} (hρ : 0 < (exp (I * π / 4) * ρ).im)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    rayIntegral (quarticF 0 ρ (I * ζ)) 0 (σ : ℂ) =
      rayIntegral (quarticF 0 ρ (I * ζ)) 0 ((σ : ℂ) * exp (-(I * π / 8))) := by
  obtain ⟨hu1, hure, huim, _, _⟩ := exp_neg_pi_div_eight_props
  set u := exp (-(I * π / 8))
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn : ‖(σ : ℂ)‖ = 1 := by
    rw [norm_real, Real.norm_eq_abs]; rcases hσ with rfl | rfl <;> norm_num
  have hσun : ‖(σ : ℂ) * u‖ = 1 := by rw [norm_mul, hσn, hu1, mul_one]
  obtain ⟨g, hg⟩ := exists_primitive (differentiable_quarticF 0 ρ (I * ζ))
  obtain ⟨C, -, hC⟩ := exists_norm_quarticF_le_wedge (ζ := ζ) hρ hσ
  have hmem1 : ∀ r : ℝ, 0 ≤ r → 0 + (r : ℂ) * (σ : ℂ) ∈ pearceyWedge σ := by
    intro r hr
    simp only [pearceyWedge, mem_ofPred_eq, zero_add, ← ofReal_mul, ofReal_re, ofReal_im,
      mul_zero, le_refl, and_true]
    have e : σ * (r * σ) = r := by linear_combination r * hσ2
    rw [e]
    have hsqrt2 : 1 < √2 := by
      have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
      simpa using this
    exact ⟨hr, by nlinarith⟩
  have hmem2 : ∀ r : ℝ, 0 ≤ r → 0 + (r : ℂ) * ((σ : ℂ) * u) ∈ pearceyWedge σ := by
    intro r hr
    simp only [pearceyWedge, mem_ofPred_eq, zero_add, ← mul_assoc, ← ofReal_mul, re_ofReal_mul,
      im_ofReal_mul]
    have e1 : σ * r * σ * u.re = r * u.re := by linear_combination r * u.re * hσ2
    have e2 : σ * r * σ * u.im = r * u.im := by linear_combination r * u.im * hσ2
    have e3 : -(√2 - 1) * σ * r * σ * u.re = -(√2 - 1) * (r * u.re) := by
      linear_combination -(√2 - 1) * r * u.re * hσ2
    rw [e1, e2, e3, huim]
    have hsqrt2 : 1 < √2 := by
      have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
      simpa using this
    have hneg : r * (-(√2 - 1) * u.re) ≤ 0 := by
      have : 0 ≤ (√2 - 1) * (r * u.re) := mul_nonneg (by linarith) (by positivity)
      linarith
    exact ⟨by positivity, by linarith, hneg⟩
  have hsp1 : 0 < ((σ : ℂ) * conj (σ : ℂ)).re := by
    rw [conj_ofReal, ← ofReal_mul, ofReal_re, ← sq, hσ2]; exact one_pos
  have hsp2 : 0 < (((σ : ℂ) * u) * conj (σ : ℂ)).re := by
    rw [conj_ofReal,
      show (σ : ℂ) * u * (σ : ℂ) = ((σ ^ 2 : ℝ) : ℂ) * u by push_cast; ring,
      hσ2, ofReal_one, one_mul]
    exact hure
  have hi1 : IntegrableOn (fun r : ℝ ↦ quarticF 0 ρ (I * ζ) (0 + r * (σ : ℂ)) * (σ : ℂ))
      (Ioi 0) := by
    refine integrableOn_of_le_exp_neg (C := C)
      (((continuous_quarticF 0 ρ (I * ζ)).comp (by fun_prop)).mul_const _) fun r hr ↦ ?_
    rw [norm_mul, hσn, mul_one]
    refine (hC _ (hmem1 r hr)).trans_eq ?_
    rw [zero_add, norm_mul, hσn, mul_one, norm_real, Real.norm_of_nonneg hr]
  have hi2 : IntegrableOn (fun r : ℝ ↦ quarticF 0 ρ (I * ζ) (0 + r * ((σ : ℂ) * u)) *
      ((σ : ℂ) * u)) (Ioi 0) := by
    refine integrableOn_of_le_exp_neg (C := C)
      (((continuous_quarticF 0 ρ (I * ζ)).comp (by fun_prop)).mul_const _) fun r hr ↦ ?_
    rw [norm_mul, hσun, mul_one]
    refine (hC _ (hmem2 r hr)).trans_eq ?_
    rw [zero_add, norm_mul, hσun, mul_one, norm_real, Real.norm_of_nonneg hr]
  have hdef := rayIntegral_sub_rayIntegral hg (convex_pearceyWedge σ) hC hσn
    ⟨eventually_atTop.2 ⟨0, hmem1⟩, hsp1⟩
    ⟨eventually_atTop.2 ⟨0, hmem2⟩, hsp2⟩ hi1 hi2
  rw [sub_self] at hdef
  exact sub_eq_zero.1 hdef

private theorem pearceyPe_integrand_eq (ρ ζ : ℂ) (t : ℝ) :
    quarticF 0 ρ (I * ζ) (√2 * exp (-(I * π / 8)) * (t : ℂ)) =
      exp (I * ((t : ℂ) ^ 4 + (exp (I * π / 4) * ρ) * (t : ℂ) ^ 2 +
        (√2 * exp (-(I * π / 8)) * ζ) * (t : ℂ))) := by
  obtain ⟨_, _, _, hu2, hu4⟩ := exp_neg_pi_div_eight_props
  have hsq2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4 : ((√2 : ℝ) : ℂ) ^ 4 = 4 := by
    rw [show ((√2 : ℝ) : ℂ) ^ 4 = (((√2 : ℝ) : ℂ) ^ 2) ^ 2 by ring, hsq2]; norm_num
  have hquad : I * exp (I * π / 4) = -exp (-(I * π / 4)) := by
    have e1 : I * exp (I * π / 4) = exp (I * π / 2) * exp (I * π / 4) := by
      rw [show I * π / 2 = π / 2 * I by ring, exp_pi_div_two_mul_I]
    rw [e1, ← exp_add, ← exp_add_pi_mul_I]
    congr 1; ring
  rw [quarticF, pow_zero, one_mul]
  congr 1
  rw [mul_pow, mul_pow, mul_pow, mul_pow, h4, hsq2, hu4, hu2]
  linear_combination -(ρ * (t : ℂ) ^ 2) * hquad

/-- **Relation to the canonical Pearcey integral `Pe(x, y)`** (eq. (19.3.4)):
`p₀(ζ; ρ) = √2 * exp (-I * π / 8) *`
`  Pe (exp (I * π / 4) * ρ, √2 * exp (-I * π / 8) * ζ)`
whenever `0 < (exp (I * π / 4) * ρ).im` (the exact half-plane where the Bochner integral defining
`Pe` converges absolutely). -/
theorem pearceyP_zero_eq_pearceyPe {ρ ζ : ℂ} (hρ : 0 < (exp (I * π / 4) * ρ).im) :
    pearceyP 0 ρ ζ = √2 * exp (-(I * π / 8)) *
      pearceyPe (exp (I * π / 4) * ρ) (√2 * exp (-(I * π / 8)) * ζ) := by
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h1 := rayIntegral_quarticF_rotate (ζ := ζ) hρ (Or.inl rfl)
  have h2 := rayIntegral_quarticF_rotate (ζ := ζ) hρ (Or.inr rfl)
  rw [ofReal_one, one_mul] at h1
  rw [ofReal_neg, ofReal_one, neg_one_mul] at h2
  have hp0 : pearceyP 0 ρ ζ =
      rayIntegral (quarticF 0 ρ (I * ζ)) 0 (exp (-(I * π / 8))) -
      rayIntegral (quarticF 0 ρ (I * ζ)) 0 (-exp (-(I * π / 8))) := by
    change (I ^ 0) * (quarticAxis 0 ρ (I * ζ) 1 - quarticAxis 0 ρ (I * ζ) (-1)) = _
    rw [pow_zero, one_mul, quarticAxis, quarticAxis, h1, h2]
  -- Rescale `r = √2 * t` on `Ioi 0`
  set u := exp (-(I * π / 8))
  set F : ℝ → ℂ := fun t ↦
    exp (I * ((t : ℂ) ^ 4 + (exp (I * π / 4) * ρ) * (t : ℂ) ^ 2 +
      (√2 * u * ζ) * (t : ℂ)))
  have hscale_pos : rayIntegral (quarticF 0 ρ (I * ζ)) 0 u =
      √2 * u * ∫ t in Ioi (0 : ℝ), F t := by
    rw [rayIntegral, ← integral_const_mul]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun r : ℝ ↦ quarticF 0 ρ (I * ζ) (0 + (r : ℂ) * u) * u) 0 hpos
    rw [mul_zero] at hsub
    have hsub' : ∫ r in Ioi (0 : ℝ), quarticF 0 ρ (I * ζ) (0 + (r : ℂ) * u) * u =
        √2 * ∫ t in Ioi (0 : ℝ),
          quarticF 0 ρ (I * ζ) (0 + ((√2 * t : ℝ) : ℂ) * u) * u := by
      have hne : (√2 : ℝ) ≠ 0 := hpos.ne'
      have h2' := congrArg ((√2 : ℝ) • ·) hsub
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul, real_smul] at h2'
      exact h2'.symm
    rw [hsub', ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have e : 0 + ((√2 * t : ℝ) : ℂ) * u = √2 * u * (t : ℂ) := by push_cast; ring
    rw [e, pearceyPe_integrand_eq]; ring
  have hscale_neg : rayIntegral (quarticF 0 ρ (I * ζ)) 0 (-u) =
      -(√2 * u * ∫ t in Iic (0 : ℝ), F t) := by
    rw [rayIntegral]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun r : ℝ ↦ quarticF 0 ρ (I * ζ) (0 + (r : ℂ) * (-u)) * (-u)) 0 hpos
    rw [mul_zero] at hsub
    have hsub' : ∫ r in Ioi (0 : ℝ), quarticF 0 ρ (I * ζ) (0 + (r : ℂ) * (-u)) * (-u) =
        √2 * ∫ t in Ioi (0 : ℝ),
          quarticF 0 ρ (I * ζ) (0 + ((√2 * t : ℝ) : ℂ) * (-u)) * (-u) := by
      have hne : (√2 : ℝ) ≠ 0 := hpos.ne'
      have h2' := congrArg ((√2 : ℝ) • ·) hsub
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul, real_smul] at h2'
      exact h2'.symm
    have hneg := integral_comp_neg_Ioi (0 : ℝ) F
    rw [neg_zero] at hneg
    rw [hsub', ← hneg, ← neg_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have e : 0 + ((√2 * t : ℝ) : ℂ) * (-u) = √2 * u * ((-t : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, pearceyPe_integrand_eq]; ring
  -- Integrability of `F` on `ℝ` (Gaussian decay from `0 < (exp (I * π / 4) * ρ).im`)
  have hFi : Integrable F := by
    set c : ℝ := (exp (I * π / 4) * ρ).im
    set d : ℝ := (√2 * u * ζ).im
    have hc : 0 < c := hρ
    have hbound : ∀ t : ℝ,
        ‖F t‖ ≤ Real.exp (d ^ 2 / (2 * c)) * Real.exp (-(c / 2) * t ^ 2) := by
      intro t
      rw [norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hre : (I * ((t : ℂ) ^ 4 + (exp (I * π / 4) * ρ) * (t : ℂ) ^ 2 +
          (√2 * u * ζ) * (t : ℂ))).re = -(c * t ^ 2 + d * t) := by
        simp only [c, d, mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, add_im,
          ← ofReal_pow, ofReal_im, ofReal_re, mul_zero, add_zero, zero_add]
      rw [hre]
      have hsq : 0 ≤ (c / 2) * (t + d / c) ^ 2 := by positivity
      have heq : (c / 2) * (t + d / c) ^ 2 = (c / 2) * t ^ 2 + d * t + d ^ 2 / (2 * c) := by
        field_simp; ring
      linarith
    refine ((integrable_exp_neg_mul_sq (by linarith : 0 < c / 2)).const_mul
      (Real.exp (d ^ 2 / (2 * c)))).mono' ?_ (.of_forall hbound)
    exact (by unfold F; fun_prop : Continuous F).aestronglyMeasurable
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hFi.integrableOn
    hFi.integrableOn
  rw [hp0, hscale_pos, hscale_neg, pearceyPe, ← hsplit]
  ring

/-- Corollary for all positive real `ρ > 0` and all `ζ ∈ ℂ`. -/
theorem pearceyP_zero_eq_pearceyPe_of_pos {ρ : ℝ} (hρ : 0 < ρ) (ζ : ℂ) :
    pearceyP 0 ρ ζ = √2 * exp (-(I * π / 8)) *
      pearceyPe (exp (I * π / 4) * ρ) (√2 * exp (-(I * π / 8)) * ζ) := by
  refine pearceyP_zero_eq_pearceyPe ?_
  have he : I * π / 4 = ((π / 4 : ℝ) : ℂ) * I := by push_cast; ring
  rw [he, mul_im, ofReal_im, ofReal_re, mul_zero, zero_add, exp_ofReal_mul_I_im,
    Real.sin_pi_div_four]
  positivity

/-- For ALL `ρ, ζ ∈ ℂ`, `p₀(ζ; ρ)` equals `√2 * exp (-I * π / 8)` times the
analytically continued Pearcey integral `pearceyPeCont`. -/
theorem pearceyP_zero_eq_pearceyPeCont (ρ ζ : ℂ) :
    pearceyP 0 ρ ζ = √2 * exp (-(I * π / 8)) *
      pearceyPeCont (exp (I * π / 4) * ρ) (√2 * exp (-(I * π / 8)) * ζ) := by
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hmul : exp (-(I * π / 8)) * exp (I * π / 8) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hquad : I * exp (I * π / 4) * exp (I * π / 8) ^ 2 = -1 := by
    have e1 : exp (I * π / 8) ^ 2 = exp (I * π / 4) := by
      rw [← exp_natCast_mul]; congr 1; push_cast; ring
    have e2 : exp (I * π / 4) * exp (I * π / 4) = I := by
      rw [← exp_add, show I * π / 4 + I * π / 4 = π / 2 * I by ring, exp_pi_div_two_mul_I]
    rw [e1, mul_assoc, e2, I_mul_I]
  have hfour : exp (I * π / 8) ^ 4 = I := by
    rw [← exp_natCast_mul, show ((4 : ℕ) : ℂ) * (I * π / 8) = π / 2 * I by push_cast; ring,
      exp_pi_div_two_mul_I]
  set G : ℝ → ℂ := fun t ↦ exp (I * ((exp (I * π / 8) * t) ^ 4 +
    (exp (I * π / 4) * ρ) * (exp (I * π / 8) * t) ^ 2 +
    (√2 * exp (-(I * π / 8)) * ζ) * (exp (I * π / 8) * t)))
  have hG_eq : ∀ t : ℝ, G t = quarticF 0 ρ (I * ζ) ((√2 * t : ℝ) : ℂ) := by
    intro t
    have hsq2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h4 : ((√2 : ℝ) : ℂ) ^ 4 = 4 := by
      rw [show ((√2 : ℝ) : ℂ) ^ 4 = (((√2 : ℝ) : ℂ) ^ 2) ^ 2 by ring, hsq2]; norm_num
    dsimp only [G]
    rw [quarticF, pow_zero, one_mul]
    congr 1
    push_cast
    rw [mul_pow, mul_pow, mul_pow, mul_pow, h4, hsq2, hfour]
    linear_combination (t : ℂ) ^ 4 * I_sq + ρ * (t : ℂ) ^ 2 * hquad +
      I * √2 * ζ * (t : ℂ) * hmul
  have hGi : Integrable G := by
    obtain ⟨C, hC0, hC⟩ := exists_norm_quarticF_le 0 ρ (I * ζ)
    have hbd : ∀ t : ℝ, ‖G t‖ ≤ C * Real.exp (-|t|) := by
      intro t
      rw [hG_eq]
      rcases le_total 0 t with ht | ht
      · have hm := mul_mem_valleyCone (u := 1) norm_one (by positivity : 0 ≤ √2 * t)
        have h1 := hC 1 (one_pow 4) norm_one _ hm
        simp only [zero_add, mul_one] at h1
        refine h1.trans ?_
        gcongr
        rw [norm_real, Real.norm_of_nonneg (by positivity), abs_of_nonneg ht]
        have : 1 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
        nlinarith
      · have hm := mul_mem_valleyCone (u := -1) (by norm_num)
          (by nlinarith : 0 ≤ -(√2 * t))
        have h1 := hC (-1) (by norm_num) (by simp) _ hm
        have e : (0 : ℂ) + ((-(√2 * t) : ℝ) : ℂ) * (-1) = ((√2 * t : ℝ) : ℂ) := by
          push_cast; ring
        rw [e] at h1
        refine h1.trans ?_
        gcongr
        rw [norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hpos, abs_of_nonpos ht]
        have : 1 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
        nlinarith
    have hint : Integrable fun t : ℝ ↦ C * Real.exp (-|t|) := by
      have hi1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Ioi 0) :=
        (integrableOn_exp_neg_Ioi 0).congr_fun
          (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi
      have hi2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Iic 0) := by
        have hcomp := (integrableOn_exp_neg_Ioi 0).comp_neg
        have hset : -(Ioi (0 : ℝ)) = Iio 0 := by ext x; simp
        rw [hset] at hcomp
        have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (- -t)) (Iic 0) :=
          hcomp.congr_set_ae Iio_ae_eq_Iic.symm
        refine hIic.congr_fun (fun t ht ↦ ?_) measurableSet_Iic
        rw [abs_of_nonpos ht]
      have htot : Integrable fun t : ℝ ↦ Real.exp (-|t|) := by
        rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
        exact hi2.union hi1
      exact htot.const_mul C
    exact hint.mono' (by unfold G; fun_prop : Continuous G).aestronglyMeasurable (.of_forall hbd)
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hGi.integrableOn
    hGi.integrableOn
  have hneg := integral_comp_neg_Ioi (0 : ℝ) G
  rw [neg_zero] at hneg
  have h1 : quarticAxis 0 ρ (I * ζ) 1 = √2 * ∫ t in Ioi (0 : ℝ), G t := by
    rw [quarticAxis, rayIntegral]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun r : ℝ ↦ quarticF 0 ρ (I * ζ) (0 + (r : ℂ) * 1) * 1) 0 hpos
    rw [mul_zero] at hsub
    have hne : (√2 : ℝ) ≠ 0 := hpos.ne'
    have hsub' := congrArg ((√2 : ℝ) • ·) hsub
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul, real_smul] at hsub'
    rw [← hsub']
    congr 1
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [hG_eq, zero_add, mul_one, mul_one]
  have h2 : quarticAxis 0 ρ (I * ζ) (-1) = -(√2 * ∫ t in Iic (0 : ℝ), G t) := by
    rw [quarticAxis, rayIntegral]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun r : ℝ ↦ quarticF 0 ρ (I * ζ) (0 + (r : ℂ) * (-1)) * (-1)) 0 hpos
    rw [mul_zero] at hsub
    have hne : (√2 : ℝ) ≠ 0 := hpos.ne'
    have hsub' := congrArg ((√2 : ℝ) • ·) hsub
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul, real_smul] at hsub'
    rw [← hsub', ← hneg, ← mul_neg, ← integral_neg]
    congr 1
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [hG_eq]
    have e : 0 + ((√2 * t : ℝ) : ℂ) * (-1) = ((√2 * -t : ℝ) : ℂ) := by push_cast; ring
    rw [e]; ring
  have hp0 : pearceyP 0 ρ ζ = quarticAxis 0 ρ (I * ζ) 1 - quarticAxis 0 ρ (I * ζ) (-1) := by
    change (I ^ 0) * (quarticAxis 0 ρ (I * ζ) 1 - quarticAxis 0 ρ (I * ζ) (-1)) = _
    rw [pow_zero, one_mul]
  rw [hp0, h1, h2, pearceyPeCont, ← hsplit]
  linear_combination
    (-(√2 * ((∫ t in Iic (0 : ℝ), G t) + ∫ t in Ioi (0 : ℝ), G t))) * hmul

/-- On the half-plane `0 < x.im`, `pearceyPeCont x y` agrees with the Bochner integral
`pearceyPe x y`. -/
theorem pearceyPeCont_eq_pearceyPe {x y : ℂ} (hx : 0 < x.im) :
    pearceyPeCont x y = pearceyPe x y := by
  set ρ : ℂ := exp (-(I * π / 4)) * x
  set ζ : ℂ := (√2)⁻¹ * exp (I * π / 8) * y
  have h1 : exp (I * π / 4) * ρ = x := by
    simp only [ρ, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have h2 : √2 * exp (-(I * π / 8)) * ζ = y := by
    have hsq : (√2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    have he : exp (-(I * π / 8)) * exp (I * π / 8) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    simp only [ζ]
    push_cast
    linear_combination (exp (-(I * π / 8)) * exp (I * π / 8) * y) * (mul_inv_cancel₀ hsq) +
      y * he
  have hA := pearceyP_zero_eq_pearceyPe (ρ := ρ) (ζ := ζ) (by rwa [h1])
  have hB := pearceyP_zero_eq_pearceyPeCont ρ ζ
  rw [h1, h2] at hA hB
  have hne : (√2 : ℂ) * exp (-(I * π / 8)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne')
      (exp_ne_zero _)
  exact mul_left_cancel₀ hne (hB.symm.trans hA)

end RiemannHilbert
