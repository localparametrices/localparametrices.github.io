module

public import LocalParametrices.Model.ConfluentCH

/-!
# The confluent hypergeometric parametrix: behaviour at the origin

* `chPsi_eq_kummer`: outside the lenses the first column is given by Kummer's function.
* `chPsi_origin`: the behaviour at the origin, for every `α` with `Re α > -1/2`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {α β ζ L : ℂ}

/-! ### Bounds at the origin -/

private theorem norm_exp_le (α : ℂ) {Λ : ℂ} (h1 : Λ.re ≤ -1) (h2 : |Λ.im| ≤ 3 * π) :
    ‖exp (α * Λ)‖ ≤ Real.exp (3 * π * |α.im|) * Real.exp (-|α.re| * Λ.re) := by
  rw [norm_exp, ← Real.exp_add, mul_re]
  refine Real.exp_le_exp.2 ?_
  have h3 : α.re * Λ.re ≤ -|α.re| * Λ.re := by
    nlinarith [neg_abs_le α.re]
  have h4 : -(α.im * Λ.im) ≤ 3 * π * |α.im| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, mul_comm]
    gcongr
  linarith

private theorem norm_chWeight (α : ℂ) (x : ℝ) : ‖chWeight α (Real.exp x)‖ =
    if α = 0 then |x| else Real.exp (-|α.re| * x) := by
  unfold chWeight
  split_ifs
  · rw [Real.log_exp, Real.norm_eq_abs]
  · rw [← Real.exp_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]

/-- The building blocks at the origin. For `2α ∈ ℤ` there is a logarithm, which only shows for
`α = 0`. -/
theorem exists_norm_exp_mul_tricomi_le (hα : -(1 / 2) < α.re) (a : ℂ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ Λ : ℂ, Λ.re ≤ -1 → |Λ.im| ≤ 3 * π →
      ‖exp (α * Λ) * tricomi a (1 + 2 * α) Λ‖ ≤ C * ‖chWeight α (Real.exp Λ.re)‖ := by
  have hπ := Real.pi_pos
  set K := Real.exp (3 * π * |α.im|)
  by_cases hs : sin (π * (1 + 2 * α)) = 0
  · obtain ⟨n, hn⟩ : (1 + 2 * α : ℂ) ∈ range ((↑) : ℤ → ℂ) := by
      by_contra h; exact sin_pi_ne_zero_iff.2 h hs
    have h1 : (n : ℝ) = 1 + 2 * α.re := by
      have := congrArg re hn
      simpa using this
    have h2 : 0 < n := by
      have : (0 : ℝ) < n := by linarith
      exact_mod_cast this
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.sub_nonneg_of_le (Int.add_one_le_of_lt h2))
    have h3 : 2 * α = m := by
      have : (n : ℂ) = m + 1 := by exact_mod_cast (by omega : n = m + 1)
      linear_combination -hn + this
    obtain ⟨C, hC, hC'⟩ := exists_norm_tricomi_nat_le a m
    refine ⟨K * (C * (3 + 3 * π)), by positivity, fun Λ hΛ hΛ' ↦ ?_⟩
    have h4 := hC' Λ (by linarith)
    have h5 : exp (α * Λ) * tricomi a (1 + 2 * α) Λ =
        exp (-α * Λ) * (exp (m * Λ) * tricomi a (1 + m) Λ) := by
      rw [h3, ← mul_assoc, ← exp_add]
      congr 2
      linear_combination -Λ * -h3
    have h6 := norm_exp_le (-α) hΛ hΛ'
    rw [neg_im, neg_re, abs_neg, abs_neg] at h6
    have h7 : ‖Λ‖ ≤ |Λ.re| + 3 * π := (norm_le_abs_re_add_abs_im Λ).trans (by linarith)
    have hx : |Λ.re| = -Λ.re := abs_of_nonpos (by linarith)
    rw [h5, norm_mul, norm_chWeight]
    split_ifs with h0
    · have hm0 : (m : ℂ) = 0 := by rw [← h3, h0, mul_zero]
      rw [hm0, zero_mul, exp_zero, norm_one, mul_one] at h4
      rw [h0, neg_zero, zero_mul, exp_zero, norm_one, one_mul, hm0, zero_mul, exp_zero]
      have hK : K = 1 := by simp [K, h0]
      rw [hK, one_mul, mul_assoc]
      rw [one_mul] at h4
      have h9 : 1 + ‖Λ‖ ≤ (3 + 3 * π) * |Λ.re| := by
        rw [hx] at h7 ⊢
        nlinarith
      have h10 := mul_le_mul_of_nonneg_left h9 hC
      linarith
    · have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · exact absurd (by rw [h] at h3; simpa using h3) h0
        · exact h
      have h8 : ‖Λ‖ * ‖exp (m * Λ)‖ ≤ 1 + 3 * π := by
        have h9 : ‖exp (m * Λ)‖ ≤ Real.exp Λ.re := by
          rw [norm_exp]
          refine Real.exp_le_exp.2 ?_
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          simp
          nlinarith
        have h10 : |Λ.re| * Real.exp Λ.re ≤ 1 := by
          have h11 := Real.add_one_le_exp (-Λ.re)
          rw [Real.exp_neg] at h11
          rw [hx, ← le_div_iff₀ (Real.exp_pos _), one_div]
          linarith
        have h12 : Real.exp Λ.re ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        calc _ ≤ (|Λ.re| + 3 * π) * Real.exp Λ.re := by gcongr
          _ = |Λ.re| * Real.exp Λ.re + 3 * π * Real.exp Λ.re := by ring
          _ ≤ 1 + 3 * π * 1 := by gcongr
          _ = _ := by ring
      calc _ ≤ K * Real.exp (-|α.re| * Λ.re) * (C * (3 + 3 * π)) := by
            gcongr
            exact h4.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
        _ = _ := by ring
  · have h0 : α ≠ 0 := by
      rintro rfl
      apply hs
      simp
    obtain ⟨C, hC, hC'⟩ := exists_norm_tricomi_le hs a
    refine ⟨C * (2 * K), by positivity, fun Λ hΛ hΛ' ↦ ?_⟩
    have h4 := hC' Λ (by linarith)
    have h5 := norm_exp_le α hΛ hΛ'
    have h6 := norm_exp_le (-α) hΛ hΛ'
    rw [neg_im, neg_re, abs_neg, abs_neg] at h6
    have h7 : ‖exp (α * Λ)‖ * ‖exp ((1 - (1 + 2 * α)) * Λ)‖ = ‖exp (-α * Λ)‖ := by
      rw [← norm_mul, ← exp_add]; congr 2; ring
    rw [norm_mul, norm_chWeight, ite_eq_right h0]
    calc _ ≤ ‖exp (α * Λ)‖ * (C * (1 + ‖exp ((1 - (1 + 2 * α)) * Λ)‖)) := by gcongr
      _ = C * (‖exp (α * Λ)‖ + ‖exp (-α * Λ)‖) := by rw [← h7]; ring
      _ ≤ C * (K * Real.exp (-|α.re| * Λ.re) + K * Real.exp (-|α.re| * Λ.re)) := by gcongr
      _ = _ := by ring

private theorem exists_colA_le (hα : -(1 / 2) < α.re) (κ b : ℂ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ Λ : ℂ, Λ.re ≤ -1 → |Λ.im| ≤ 3 * π → ∀ i,
      ‖endpointColA κ α b Λ i‖ ≤ C * ‖chWeight α (Real.exp Λ.re)‖ := by
  obtain ⟨C₁, h1, h2⟩ := exists_norm_exp_mul_tricomi_le hα (α + κ)
  obtain ⟨C₂, h3, h4⟩ := exists_norm_exp_mul_tricomi_le hα (α + κ + 1)
  set p := ‖exp (π * I * κ / 2)‖
  refine ⟨p * C₁ + ‖b‖ * (p * C₂), by positivity, fun Λ hΛ hΛ' i ↦ ?_⟩
  set w := ‖chWeight α (Real.exp Λ.re)‖
  have hw : 0 ≤ w := norm_nonneg _
  have k1 : 0 ≤ p * C₁ * w := by positivity
  have k2 : 0 ≤ ‖b‖ * (p * C₂) * w := by positivity
  match i with
  | 0 =>
    simp only [endpointColA, Matrix.cons_val_zero]
    rw [norm_mul]
    calc _ ≤ p * (C₁ * w) := by gcongr; exact h2 Λ hΛ hΛ'
      _ ≤ _ := by linarith
  | 1 =>
    simp only [endpointColA, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [norm_mul, norm_mul, norm_neg]
    calc _ ≤ ‖b‖ * (p * (C₂ * w)) := by gcongr; exact h4 Λ hΛ hΛ'
      _ ≤ _ := by linarith

/-- Near the origin, all entries of the chapter 9 solution are bounded by the weight. -/
theorem endpointSol_isBigO_chWeight (hα : -(1 / 2) < α.re) (κ a b : ℂ) (Γ : Set ℂ) (hΓ : 0 ∈ Γ) :
    endpointSol κ α a b =O[𝓝[Γᶜ] 0] fun ζ ↦ chWeight α ‖ζ‖ := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, h1, h2⟩ := exists_colA_le hα κ b
  obtain ⟨C₂, h3, h4⟩ := exists_colA_le hα (-κ) a
  set q := ‖exp (-(2 * π * I * κ))‖
  set q' := ‖exp (π * I * κ)‖
  refine isBigO_matrix fun i j ↦ IsBigO.of_bound ((1 + q) * (C₁ + q' * C₂)) ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-1))),
    self_mem_nhdsWithin] with z hz hzc
  have h0 : z ≠ 0 := fun h ↦ hzc (h ▸ hΓ)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hre : (log z).re ≤ -1 := by
    rw [log_re, Real.log_le_iff_le_exp hn]
    exact (mem_ball_zero_iff.1 hz).le
  have him : |(log z).im| ≤ π := by rw [log_im]; exact abs_arg_le_pi z
  have hw : Real.exp (log z).re = ‖z‖ := by rw [log_re, Real.exp_log hn]
  set w := ‖chWeight α ‖z‖‖
  have hw0 : 0 ≤ w := norm_nonneg _
  have key : ∀ (d : ℂ), d.re = 0 → |d.im| ≤ 2 * π →
      ‖endpointColA κ α b (log z + d) i‖ ≤ (C₁ + q' * C₂) * w ∧
      ‖endpointColB κ α a (log z + d) i‖ ≤ (C₁ + q' * C₂) * w := by
    intro d hd hd'
    have r1 : (log z + d).re = (log z).re := by rw [add_re, hd, add_zero]
    have r2 : |(log z + d).im| ≤ 3 * π := by
      rw [add_im]; exact (abs_add_le _ _).trans (by linarith)
    have k1 := h2 (log z + d) (by rw [r1]; exact hre) r2 i
    have k2 := h4 (log z + d) (by rw [r1]; exact hre) r2 (1 - i)
    rw [r1, hw] at k1 k2
    have e1 : 0 ≤ q' * C₂ * w := by positivity
    have e2 : 0 ≤ C₁ * w := by positivity
    refine ⟨k1.trans (by linarith), ?_⟩
    rw [endpointColB_eq, norm_mul]
    calc _ ≤ q' * (C₂ * w) := by gcongr
      _ ≤ _ := by linarith
  have r1 : (π * I / 2 : ℂ).re = 0 ∧ (π * I / 2 : ℂ).im = π / 2 := by
    rw [show (π * I / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring]; simp
  have r2 : (3 * π * I / 2 : ℂ).re = 0 ∧ (3 * π * I / 2 : ℂ).im = 3 * π / 2 := by
    rw [show (3 * π * I / 2 : ℂ) = ((3 * π / 2 : ℝ) : ℂ) * I by push_cast; ring]; simp
  have a1 := key (π * I / 2) r1.1 (by rw [r1.2, abs_of_pos] <;> linarith)
  have a2 := key (-(π * I / 2)) (by rw [neg_re, r1.1, neg_zero])
    (by rw [neg_im, r1.2, abs_neg, abs_of_pos] <;> linarith)
  have a3 := key (3 * π * I / 2) r2.1 (by rw [r2.2, abs_of_pos] <;> linarith)
  have a4 := key (-(3 * π * I / 2)) (by rw [neg_re, r2.1, neg_zero])
    (by rw [neg_im, r2.2, abs_neg, abs_of_pos] <;> linarith)
  rw [← sub_eq_add_neg] at a2 a4
  set D := C₁ + q' * C₂
  have hD : 0 ≤ D * w := by positivity
  have hq : 0 ≤ q := norm_nonneg _
  have c1 : ∀ x : ℂ, ‖x‖ ≤ D * w → ‖x‖ ≤ (1 + q) * D * w := fun x hx ↦ by nlinarith
  have c2 : ∀ x : ℂ, ‖x‖ ≤ D * w → ‖exp (-(2 * π * I * κ)) * x‖ ≤ (1 + q) * D * w := fun x hx ↦ by
    rw [norm_mul]
    calc _ ≤ q * (D * w) := by gcongr
      _ ≤ _ := by linarith
  unfold endpointSol
  split_ifs
  · match j with
    | 0 => exact c1 _ a1.1
    | 1 => exact c2 _ a3.2
  · match j with
    | 0 => exact c1 _ a1.1
    | 1 => exact c1 _ a2.2
  · match j with
    | 0 => exact c2 _ a4.1
    | 1 => exact c1 _ a2.2

/-! ### The first column outside the lenses -/

/-- The entire vector function in the first column outside the lenses. -/
noncomputable def chK (α β z : ℂ) : Fin 2 → ℂ :=
  ![Gamma (1 + α - β) * regularizedHGFun {α + β} {1 + 2 * α} z,
    Gamma (1 + α + β) * regularizedHGFun {1 + α + β} {1 + 2 * α} z]

private theorem kummer_col (h : CHParam α β) (Λ : ℂ) (i : Fin 2) :
    exp (π * I * (α + β) / 2) * exp (-(exp Λ / 2)) * endpointColA β α (-chC₂₁ α β) Λ i +
      exp (π * I * (β - α) / 2) * exp (exp Λ / 2) *
        endpointColB β α (-chC₁₂ α β) (Λ - π * I) i =
    exp (-(π * I * α / 2)) * exp (α * Λ) * exp (-(exp Λ / 2)) * chK α β (exp Λ) i := by
  have h1 := mul_inv_cancel₀ (Gamma_ne_zero h.add_ne)
  have h2 := mul_inv_cancel₀ (Gamma_ne_zero h.sub_ne)
  have e1 : exp (π * I * (α + β) / 2) * exp (π * I * β / 2) =
      exp (-(π * I * α / 2)) * exp (π * (α + β) * I) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have e2 : exp (exp Λ / 2) = exp (-(exp Λ / 2)) * exp (exp Λ) := by
    rw [← exp_add]; congr 1; ring
  have e3 : exp (α * (Λ - π * I)) = exp (α * Λ) * exp (-(π * I * α)) := by
    rw [← exp_add]; congr 1; ring
  have e4 : exp (π * I * (β - α) / 2) * exp (π * I * β / 2) * exp (-(π * I * α)) =
      exp (-(π * I * α / 2)) * exp (-(π * (α - β) * I)) := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
  match i with
  | 0 =>
    have k := kummer_eq_tricomi (α + β) (1 + 2 * α) Λ
    have e5 : exp (-(π * (1 + 2 * α - (α + β)) * I)) = -exp (-(π * (α - β) * I)) := by
      rw [show -(π * (1 + 2 * α - (α + β)) * I) = -(π * (α - β) * I) - π * I by ring, exp_sub,
        exp_pi_mul_I]; ring
    rw [e5, show 1 + 2 * α - (α + β) = 1 + α - β by ring] at k
    simp only [endpointColA, endpointColB, endpointF, endpointG, chK, Matrix.cons_val_zero]
    rw [k, e2, e3, show α + -β + 1 = 1 + α - β by ring, neg_neg, chC₁₂]
    linear_combination exp (-(exp Λ / 2)) * exp (α * Λ) * tricomi (α + β) (1 + 2 * α) Λ *
      (e1 - exp (-(π * I * α / 2)) * exp (π * (α + β) * I) * h2) -
      Gamma (1 + α - β) * (Gamma (α + β))⁻¹ * exp (-(exp Λ / 2)) * exp (exp Λ) * exp (α * Λ) *
        tricomi (1 + α - β) (1 + 2 * α) (Λ - π * I) * e4
  | 1 =>
    have k := kummer_eq_tricomi (1 + α + β) (1 + 2 * α) Λ
    have e5 : exp (π * (1 + α + β) * I) = -exp (π * (α + β) * I) := by
      rw [show π * (1 + α + β) * I = π * (α + β) * I + π * I by ring, exp_add, exp_pi_mul_I]; ring
    rw [e5, show 1 + 2 * α - (1 + α + β) = α - β by ring] at k
    simp only [endpointColA, endpointColB, endpointF, endpointG, chK, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [k, e2, e3, show α + β + 1 = 1 + α + β by ring, show α + -β = α - β by ring, neg_neg, chC₂₁]
    linear_combination -(Gamma (1 + α + β) * (Gamma (α - β))⁻¹) * exp (-(exp Λ / 2)) *
      exp (α * Λ) * tricomi (1 + α + β) (1 + 2 * α) Λ * e1 +
      exp (-(exp Λ / 2)) * exp (exp Λ) * exp (α * Λ) *
        tricomi (α - β) (1 + 2 * α) (Λ - π * I) *
          (e4 - exp (-(π * I * α / 2)) * exp (-(π * (α - β) * I)) * h1)

/-- `|Re ζ| < |Im ζ|` in terms of the argument. -/
theorem arg_of_mem_chOuter (h : ζ ∈ chOuter) : π / 4 < |arg ζ| ∧ |arg ζ| < 3 * π / 4 := by
  have hπ := Real.pi_pos
  have h : |ζ.re| < |ζ.im| := h
  have h0 : 0 < ‖ζ‖ := norm_pos_iff.2 (by rintro rfl; simp at h)
  have hle := abs_arg_le_pi ζ
  have h1 : ζ.re = ‖ζ‖ * Real.cos |arg ζ| := by rw [Real.cos_abs, norm_mul_cos_arg]
  have h2 : |ζ.im| = ‖ζ‖ * Real.sin |arg ζ| := by
    rw [← norm_mul_sin_arg ζ, abs_mul, abs_norm, Real.abs_sin_eq_sin_abs_of_abs_le_pi hle]
  rw [h1, h2, abs_mul, abs_norm, mul_lt_mul_iff_right₀ h0] at h
  have h3 := abs_lt.1 h
  constructor
  · by_contra! hc
    have : Real.cos (π / 2 - |arg ζ|) ≤ Real.cos |arg ζ| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [abs_nonneg (arg ζ)])
        (by linarith)
    rw [Real.cos_pi_div_two_sub] at this
    linarith
  · by_contra! hc
    have : Real.cos (|arg ζ| - π / 2) ≤ Real.cos (π - |arg ζ|) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [Real.cos_pi_sub, Real.cos_sub_pi_div_two] at this
    linarith

/-- The factor in front of the entire function: `ζ ^ α` for `Re ζ > 0` and `(-ζ) ^ α` for
`Re ζ < 0`. -/
noncomputable def chH (α ζ : ℂ) : ℂ := if 0 < ζ.re then ζ ^ α else (-ζ) ^ α

/-- **The first column outside the lenses** is given by Kummer's function. -/
theorem chPsi_eq_kummer (h : CHParam α β) (hζ : ζ ∈ (chJumpData α β).contourᶜ ∩ chOuter)
    (i : Fin 2) : chPsi α β ζ i 0 = chH α ζ * exp (-(I * ζ / 2)) * chK α β (I * ζ) i := by
  have hπ := Real.pi_pos
  have hA := chAngle_isSectorAngles
  obtain ⟨h0, k, hk⟩ := hA.exists_sector (fun _ ↦ rfl) hζ.1
  obtain ⟨o1, o2⟩ := arg_of_mem_chOuter hζ.2
  have hS := chPsi_isSectorial α β k ζ h0 hk
  have hlog : endpointLog (chIdx k) ζ = log ζ := endpointLog_eq _ h0
    ⟨(chIdx_lo k).trans hk.1.le, hk.2.le.trans (chIdx_hi k)⟩
  dsimp only [chSheet] at hS
  rw [hlog] at hS
  have hcol := kummer_col h (log ζ + π * I / 2) i
  rw [exp_add_pi_div_two, exp_log h0, show log ζ + π * I / 2 - π * I = log ζ - π * I / 2 by ring]
    at hcol
  have e1 : exp (-(π * I * α / 2)) * exp (α * (log ζ + π * I / 2)) = ζ ^ α := by
    rw [cpow_def_of_ne_zero h0, ← exp_add]; congr 1; ring
  rw [e1] at hcol
  -- the reference matrix
  have hE : ∀ N : Matrix (Fin 2) (Fin 2) ℂ, (endpointMid β α (-chC₁₂ α β) (-chC₂₁ α β) (log ζ) *
      endpointExp (-ζ) * N) i 0 =
      N 0 0 * exp (-(I * ζ / 2)) * endpointColA β α (-chC₂₁ α β) (log ζ + π * I / 2) i +
        N 1 0 * exp (I * ζ / 2) * endpointColB β α (-chC₁₂ α β) (log ζ - π * I / 2) i := by
    intro N
    rw [endpointExp_neg_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two, endpointMid]
    ring
  have e2 : exp (-(π * I * (α + β) / 2)) * exp (π * I * β) = exp (π * I * (β - α) / 2) := by
    rw [← exp_add]; congr 1; ring
  have e3 : exp (-(π * I * (β - α) / 2)) * exp (π * I * β) = exp (π * I * (α + β) / 2) := by
    rw [← exp_add]; congr 1; ring
  have m5 : (endpointMid β α (-chC₁₂ α β) (-chC₂₁ α β) (log ζ) * endpointExp (-ζ) *
      chConst α β 5) i 0 = ζ ^ α * exp (-(I * ζ / 2)) * chK α β (I * ζ) i := by
    rw [hE, ← hcol]
    congr 3 <;> simp [chConst, chE, chL, e2]
  have m2 : (endpointMid β α (-chC₁₂ α β) (-chC₂₁ α β) (log ζ) * endpointExp (-ζ) *
      chConst α β 2) i 0 = ζ ^ α * exp (-(I * ζ / 2)) * chK α β (I * ζ) i := by
    rw [hE, ← hcol]
    congr 3 <;> simp [chConst, chR, chE, chL, e3]
  have hJ : ∀ N : Matrix (Fin 2) (Fin 2) ℂ,
      (N * !![exp (-(π * I * α)), 0; 0, exp (π * I * α)]) i 0 = N i 0 * exp (-(π * I * α)) :=
    fun N ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hreal := norm_mul_cos_arg ζ
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  have hpos : -(π / 2) < arg ζ → arg ζ < π / 2 → chH α ζ = ζ ^ α := fun h1 h2 ↦ by
    rw [chH, ite_eq_left]
    rw [← hreal]
    exact mul_pos hn (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩)
  have hneg : π / 2 < |arg ζ| → chH α ζ = (-ζ) ^ α := fun h1 ↦ by
    rw [chH, ite_eq_right]
    rw [← hreal, ← Real.cos_abs, not_lt]
    exact mul_nonpos_of_nonneg_of_nonpos hn.le (Real.cos_nonpos_of_pi_div_two_le_of_le h1.le
      (by linarith [abs_arg_le_pi ζ]))
  have hneg0 : -ζ ≠ 0 := neg_ne_zero.2 h0
  match k with
  | 0 =>
    have h2 : arg ζ < -(3 * π / 4) := hk.2
    rw [abs_of_neg (by linarith)] at o2; linarith
  | 1 =>
    have h1 : -(3 * π / 4) < arg ζ := hk.1
    have h2 : arg ζ < -(π / 2) := hk.2
    have u := endpointMid_eq (ch_conn h) (log ζ)
    rw [exp_log h0] at u
    have v := m2
    rw [u, Matrix.mul_assoc (endpointLow _ _ _ _ _), ch_conj_lower, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (chConst α β 2), ch_const_lower, ← Matrix.mul_assoc] at v
    rw [show chJump α β 1 = !![exp (-(π * I * α)), 0; 0, exp (π * I * α)] from rfl, hJ] at v
    change _ = endpointLow _ _ _ _ _ * _ * chConst α β 1 at hS
    rw [hS, hneg (by rw [abs_of_neg (by linarith)]; linarith)]
    have e4 : exp (-(π * I * α)) * exp (π * I * α) = 1 := by rw [← exp_add]; simp
    have e5 : (-ζ) ^ α = ζ ^ α * exp (π * I * α) := by
      have : log (-ζ) = log ζ + π * I := by
        rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg (arg_neg_iff.1 (by linarith))]
        push_cast; ring
      rw [cpow_def_of_ne_zero hneg0, cpow_def_of_ne_zero h0, this, ← exp_add]; congr 1; ring
    rw [e5]
    linear_combination exp (π * I * α) * v - (endpointLow β α (-chC₁₂ α β) (-chC₂₁ α β) (log ζ) *
      endpointExp (-ζ) * chConst α β 1) i 0 * e4
  | 2 =>
    have h1 : -(π / 2) < arg ζ := hk.1
    have h2 : arg ζ < -(π / 4) := hk.2
    rw [hS, hpos h1 (by linarith)]
    exact m2
  | 3 =>
    have h1 : -(π / 4) < arg ζ := hk.1
    have h2 : arg ζ < 0 := hk.2
    rw [abs_of_neg h2] at o1; linarith
  | 4 =>
    have h1 : 0 < arg ζ := hk.1
    have h2 : arg ζ < π / 4 := hk.2
    rw [abs_of_pos h1] at o1; linarith
  | 5 =>
    have h1 : π / 4 < arg ζ := hk.1
    have h2 : arg ζ < π / 2 := hk.2
    rw [hS, hpos (by linarith) h2]
    exact m5
  | 6 =>
    have h1 : π / 2 < arg ζ := hk.1
    have h2 : arg ζ < 3 * π / 4 := hk.2
    have u := endpointUp_eq (ch_conn h) (log ζ)
    rw [exp_log h0] at u
    change _ = endpointUp _ _ _ _ _ * _ * chConst α β 6 at hS
    rw [hS, u, Matrix.mul_assoc (endpointMid _ _ _ _ _), ch_conj_upper, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (chConst α β 6), ch_const_upper, ← Matrix.mul_assoc]
    rw [show chJump α β 5 = !![exp (-(π * I * α)), 0; 0, exp (π * I * α)] from rfl, hJ, m5,
      hneg (by rw [abs_of_pos (by linarith)]; linarith)]
    have e5 : (-ζ) ^ α = ζ ^ α * exp (-(π * I * α)) := by
      have : log (-ζ) = log ζ - π * I := by
        rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos]
        · push_cast; ring
        · rw [← norm_mul_sin_arg ζ]
          exact mul_pos hn (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      rw [cpow_def_of_ne_zero hneg0, cpow_def_of_ne_zero h0, this, ← exp_add]; congr 1; ring
    rw [e5]; ring
  | 7 =>
    have h1 : 3 * π / 4 < arg ζ := hk.1
    rw [abs_of_pos (by linarith)] at o2; linarith

theorem zero_mem_contour (α β : ℂ) : (0 : ℂ) ∈ (chJumpData α β).contour := by
  by_contra h
  exact ((chAngle_isSectorAngles.mem_contour_compl (D := chJumpData α β) (fun _ ↦ rfl)).1 h).1 rfl

/-- The behaviour at the origin. -/
theorem chPsi_origin (h : CHParam α β) : CHOrigin α β (chPsi α β) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · have h1 := endpointSol_isBigO_chWeight h.re_pos β (-chC₁₂ α β) (-chC₂₁ α β) _
      (zero_mem_contour α β)
    have h2 : (fun ζ ↦ endpointExp (-ζ)) =O[𝓝[(chJumpData α β).contourᶜ] 0] fun _ ↦ (1 : ℝ) :=
      ((differentiable_endpointExp.continuous.comp continuous_neg).tendsto 0 |>.isBigO_one ℝ).mono
        nhdsWithin_le_nhds
    have h3 : (fun ζ ↦ chConst α β (chSector ζ)) =O[𝓝[(chJumpData α β).contourᶜ] 0]
        fun _ ↦ (1 : ℝ) := by
      refine IsBigO.of_bound (∑ k, ‖chConst α β k‖) (.of_forall fun ζ ↦ ?_)
      rw [norm_one, mul_one]
      exact Finset.single_le_sum (f := fun k ↦ ‖chConst α β k‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ _)
    have h4 := (h1.mul h2).mul h3
    simp only [mul_one] at h4
    exact h4
  · have hc : Continuous fun ζ ↦ exp (-(I * ζ / 2)) * chK α β (I * ζ) i := by
      have hk : ∀ a b : ℂ, Continuous fun ζ ↦ regularizedHGFun {a} {b} (I * ζ) := fun a b ↦
        continuous_kummer.comp (f := fun ζ : ℂ ↦ (a, b, I * ζ)) (by fun_prop)
      refine (by fun_prop : Continuous fun ζ : ℂ ↦ exp (-(I * ζ / 2))).mul ?_
      match i with
      | 0 => exact continuous_const.mul (hk _ _)
      | 1 => exact continuous_const.mul (hk _ _)
    have h1 : (fun ζ ↦ exp (-(I * ζ / 2)) * chK α β (I * ζ) i)
        =O[𝓝[(chJumpData α β).contourᶜ ∩ chOuter] 0] fun _ ↦ (1 : ℝ) :=
      ((hc.tendsto 0).isBigO_one ℝ).mono nhdsWithin_le_nhds
    have h2 : (chH α) =O[𝓝[(chJumpData α β).contourᶜ ∩ chOuter] 0] fun ζ ↦ ‖ζ‖ ^ α.re := by
      refine IsBigO.of_bound (Real.exp (π * |α.im|)) ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      have h0 : ζ ≠ 0 := fun h ↦ hζ.1 (h ▸ zero_mem_contour α β)
      rw [Real.norm_of_nonneg (by positivity), chH, mul_comm]
      split_ifs
      · exact norm_cpow_le_of_ne_zero h0 α
      · have := norm_cpow_le_of_ne_zero (neg_ne_zero.2 h0) α
        rwa [norm_neg] at this
    have h3 := h2.mul h1
    simp only [mul_one] at h3
    refine h3.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [chPsi_eq_kummer h hζ, mul_assoc]

end RiemannHilbert
