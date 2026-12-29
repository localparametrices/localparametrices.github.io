module

public import LocalParametrices.Model.ConfluentCHSolution
public import LocalParametrices.RiemannHilbert.Gauge

/-!
# Chapter 4 extensions: involution symmetry and 6-ray reductions

Additional structural results for the confluent hypergeometric parametrix (Chapter 4):

* `chJump_involution`, `chPsi₁_involution`, `chPsi_neg`: the involution symmetry
  `Ψ(-ζ; α, β) = σ₁ Ψ(ζ; α, -β) σ₃` (Remark 4.2(i)).
* `chJump_zero_alpha`: for `α = 0`, the imaginary-axis jumps `J₂` and `J₆` collapse to `1`.
* `chHatPsi`, `chHatPsi_hasJump`: the 6-ray reduction removing the jumps on `±i ℝ₊`
  (Remark 4.4(i)).
* `chSixPsi`, `chSixPsi_hasJump`: the 6-ray reduction removing the jumps on `ℝ_±`
  (Remark 4.4(ii)).
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {α β ζ : ℂ}

/-! ### Pauli matrices and involution indices -/

/-- The Pauli matrix `σ₁`. -/
def chSigma1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σ₃`. -/
def chSigma3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Ray permutation `k ↦ k + 4 (mod 8)` induced by `ζ ↦ -ζ`. -/
def chNegIdx : Fin 8 → Fin 8 := ![4, 5, 6, 7, 0, 1, 2, 3]

theorem chSigma1_sq : chSigma1 * chSigma1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chSigma1]

theorem chSigma3_sq : chSigma3 * chSigma3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chSigma3]

theorem chNegIdx_involutive : Function.Involutive chNegIdx := by
  intro k; fin_cases k <;> rfl

theorem chNegIdx_surjective : Function.Surjective chNegIdx :=
  chNegIdx_involutive.surjective

theorem CHParam.neg_beta (h : CHParam α β) : CHParam α (-β) where
  re_pos := h.re_pos
  add_ne n := by simpa [sub_eq_add_neg] using h.sub_ne n
  sub_ne n := by simpa [sub_neg_eq_add] using h.add_ne n

/-! ### Involution symmetry `ζ ↦ -ζ` (Remark 4.2(i)) -/

/-- Conjugating the jumps at `(α, -β)` by `σ₃` shifts the ray index by `4 (mod 8)`. -/
theorem chJump_involution (α β : ℂ) (k : Fin 8) :
    chSigma3 * chJump α (-β) (chNegIdx k) * chSigma3 = chJump α β k := by
  fin_cases k <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [chSigma3, chJump, chNegIdx, chL, Matrix.mul_apply, Fin.sum_univ_two])

/-- `σ₁ Ψ₁(α, -β) σ₁ = -Ψ₁(α, β)`. -/
theorem chPsi₁_involution (α β : ℂ) :
    chSigma1 * chPsi₁ α (-β) * chSigma1 = -chPsi₁ α β := by
  have h1 : chC₁₂ α (-β) = chC₂₁ α β := by
    simp [chC₁₂, chC₂₁, sub_eq_add_neg]
  have h2 : chC₂₁ α (-β) = chC₁₂ α β := by
    simp [chC₁₂, chC₂₁, sub_eq_add_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chSigma1, chPsi₁, h1, h2, Matrix.mul_apply, Fin.sum_univ_two]

private theorem chAngle_neg_dir (k : Fin 8) :
    (Ray.ofAngle (chAngle (chNegIdx k))).dir = -(Ray.ofAngle (chAngle k)).dir := by
  have hpi : exp ((π : ℂ) * I) = -1 := exp_pi_mul_I
  have hpi' : exp (-(π : ℂ) * I) = -1 := by rw [neg_mul, exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  have step : ∀ a b : ℝ, a = b + π ∨ a = b - π →
      exp ((a : ℂ) * I) = -exp ((b : ℂ) * I) := by
    rintro a b (rfl | rfl)
    · push_cast; rw [add_mul, exp_add, hpi, mul_neg_one]
    · push_cast; rw [sub_eq_add_neg, add_mul, exp_add, hpi', mul_neg_one]
  fin_cases k
  · exact step _ _ (Or.inl (by simp [chNegIdx, chAngle]; ring))
  · exact step _ _ (Or.inl (by simp [chNegIdx, chAngle]; ring))
  · exact step _ _ (Or.inl (by simp [chNegIdx, chAngle]; ring))
  · exact step _ _ (Or.inl (by simp [chNegIdx, chAngle]))
  · exact step _ _ (Or.inr (by simp [chNegIdx, chAngle]; ring))
  · exact step _ _ (Or.inr (by simp [chNegIdx, chAngle]; ring))
  · exact step _ _ (Or.inr (by simp [chNegIdx, chAngle]; ring))
  · exact step _ _ (Or.inr (by simp [chNegIdx, chAngle]))

private theorem arg_neg_sector {ζ : ℂ} (h0 : ζ ≠ 0) (k : Fin 8)
    (hk : arg ζ ∈ Ioo (sectorLo chAngle k) (chAngle k)) :
    arg (-ζ) ∈ Ioo (sectorLo chAngle (chNegIdx k)) (chAngle (chNegIdx k)) := by
  have hπ := Real.pi_pos
  have him_neg : arg ζ < 0 → ζ.im < 0 := fun h ↦ by
    rw [← norm_mul_sin_arg ζ]
    exact mul_neg_of_pos_of_neg (norm_pos_iff.2 h0)
      (Real.sin_neg_of_neg_of_neg_pi_lt h (neg_pi_lt_arg ζ))
  have him_pos : 0 < arg ζ → arg ζ < π → 0 < ζ.im := fun h1 h2 ↦ by
    rw [← norm_mul_sin_arg ζ]
    exact mul_pos (norm_pos_iff.2 h0) (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  fin_cases k
  · have h1 : -π < arg ζ := hk.1
    have h2 : arg ζ < -(3 * π / 4) := hk.2
    rw [arg_neg_eq_arg_add_pi_of_im_neg (him_neg (by linarith))]
    exact ⟨by change 0 < arg ζ + π; linarith, by change arg ζ + π < π / 4; linarith⟩
  · have h1 : -(3 * π / 4) < arg ζ := hk.1
    have h2 : arg ζ < -(π / 2) := hk.2
    rw [arg_neg_eq_arg_add_pi_of_im_neg (him_neg (by linarith))]
    exact ⟨by change π / 4 < arg ζ + π; linarith, by change arg ζ + π < π / 2; linarith⟩
  · have h1 : -(π / 2) < arg ζ := hk.1
    have h2 : arg ζ < -(π / 4) := hk.2
    rw [arg_neg_eq_arg_add_pi_of_im_neg (him_neg (by linarith))]
    exact ⟨by change π / 2 < arg ζ + π; linarith, by change arg ζ + π < 3 * π / 4; linarith⟩
  · have h1 : -(π / 4) < arg ζ := hk.1
    have h2 : arg ζ < 0 := hk.2
    rw [arg_neg_eq_arg_add_pi_of_im_neg (him_neg h2)]
    exact ⟨by change 3 * π / 4 < arg ζ + π; linarith, by change arg ζ + π < π; linarith⟩
  · have h1 : 0 < arg ζ := hk.1
    have h2 : arg ζ < π / 4 := hk.2
    rw [arg_neg_eq_arg_sub_pi_of_im_pos (him_pos h1 (by linarith))]
    exact ⟨by change -π < arg ζ - π; linarith, by change arg ζ - π < -(3 * π / 4); linarith⟩
  · have h1 : π / 4 < arg ζ := hk.1
    have h2 : arg ζ < π / 2 := hk.2
    rw [arg_neg_eq_arg_sub_pi_of_im_pos (him_pos (by linarith) (by linarith))]
    exact ⟨by change -(3 * π / 4) < arg ζ - π; linarith,
      by change arg ζ - π < -(π / 2); linarith⟩
  · have h1 : π / 2 < arg ζ := hk.1
    have h2 : arg ζ < 3 * π / 4 := hk.2
    rw [arg_neg_eq_arg_sub_pi_of_im_pos (him_pos (by linarith) (by linarith))]
    exact ⟨by change -(π / 2) < arg ζ - π; linarith,
      by change arg ζ - π < -(π / 4); linarith⟩
  · have h1 : 3 * π / 4 < arg ζ := hk.1
    have h2 : arg ζ < π := hk.2
    rw [arg_neg_eq_arg_sub_pi_of_im_pos (him_pos (by linarith) h2)]
    exact ⟨by change -(π / 4) < arg ζ - π; linarith, by change arg ζ - π < 0; linarith⟩

private theorem neg_mem_chContour_compl {β' : ℂ} {ζ : ℂ} (hζ : ζ ∈ (chRHP α β).contourᶜ) :
    -ζ ∈ (chRHP α β').contourᶜ := by
  have hA := chAngle_isSectorAngles
  obtain ⟨h0, k, hk⟩ := hA.exists_sector (fun _ ↦ rfl) hζ
  have harg := arg_neg_sector h0 k hk
  refine (hA.mem_contour_compl (fun _ ↦ rfl)).2 ⟨neg_ne_zero.2 h0, fun j hjeq ↦ ?_⟩
  rw [hjeq] at harg
  rcases lt_or_ge j (chNegIdx k) with hlt | hge
  · have hle : chAngle j ≤ sectorLo chAngle (chNegIdx k) := by
      cases hnk : chNegIdx k using Fin.cases with
      | zero => exact absurd (hnk ▸ hlt) (Fin.not_lt_zero j)
      | succ l =>
        rw [sectorLo_succ]
        exact hA.strictMono.monotone (Fin.le_castSucc_iff.2 (hnk ▸ hlt))
    linarith [harg.1]
  · have hle : chAngle (chNegIdx k) ≤ chAngle j := hA.strictMono.monotone hge
    linarith [harg.2]

private theorem chRight_involution {ζ : ℂ} (hζ : ζ ∈ (chRHP α β).contourᶜ) :
    chSigma1 * chRight α (-β) (-ζ) * chSigma3 = chRight α β ζ := by
  have hA := chAngle_isSectorAngles
  obtain ⟨h0, k, hk⟩ := hA.exists_sector (fun _ ↦ rfl) hζ
  have hπ := Real.pi_pos
  have hsec : chSector ζ = k := chSector_eq k hk
  have hneg_sec : chSector (-ζ) = chNegIdx k := chSector_eq _ (arg_neg_sector h0 k hk)
  have hneg0 : -ζ ≠ 0 := neg_ne_zero.2 h0
  have him_neg : arg ζ < 0 → ζ.im < 0 := fun h ↦ by
    rw [← norm_mul_sin_arg ζ]
    exact mul_neg_of_pos_of_neg (norm_pos_iff.2 h0)
      (Real.sin_neg_of_neg_of_neg_pi_lt h (neg_pi_lt_arg ζ))
  have him_pos : 0 < arg ζ → arg ζ < π → 0 < ζ.im := fun h1 h2 ↦ by
    rw [← norm_mul_sin_arg ζ]
    exact mul_pos (norm_pos_iff.2 h0) (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hlog_neg : ζ.im < 0 →
      (-ζ) ^ β = ζ ^ β * exp (π * I * β) ∧ (-ζ) ^ (-β) = ζ ^ (-β) * exp (-(π * I * β)) := fun h ↦ by
    have hl : log (-ζ) = log ζ + π * I := by
      rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h]; push_cast; ring
    constructor
    · rw [cpow_def_of_ne_zero hneg0, cpow_def_of_ne_zero h0, hl, ← exp_add]; congr 1; ring
    · rw [cpow_def_of_ne_zero hneg0, cpow_def_of_ne_zero h0, hl, ← exp_add]; congr 1; ring
  have hlog_pos : 0 < ζ.im →
      (-ζ) ^ β = ζ ^ β * exp (-(π * I * β)) ∧ (-ζ) ^ (-β) = ζ ^ (-β) * exp (π * I * β) := fun h ↦ by
    have hl : log (-ζ) = log ζ - π * I := by
      rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h]; push_cast; ring
    constructor
    · rw [cpow_def_of_ne_zero hneg0, cpow_def_of_ne_zero h0, hl, ← exp_add]; congr 1; ring
    · rw [cpow_def_of_ne_zero hneg0, cpow_def_of_ne_zero h0, hl, ← exp_add]; congr 1; ring
  have hstep_low : ∀ (a c : ℂ) (_ : ζ.im < 0), a = c + 2 * β →
      chSigma1 * (endpointRight (-β) (-ζ) * endpointExp (- -ζ) * chE c) * chSigma3 =
        endpointRight β ζ * endpointExp (-ζ) * (chR * chE a) := by
    intro a c him ha
    obtain ⟨p1, p2⟩ := hlog_neg him
    rw [neg_neg, endpointRight, endpointRight, endpointExp, endpointExp_neg_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [chSigma1, chSigma3, chR, chE, p1, p2, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [mul_assoc (ζ ^ (-β)), mul_assoc (ζ ^ (-β)), ← exp_add, ← exp_add,
        mul_assoc (ζ ^ (-β)), ← exp_add]
      congr 2; rw [ha]; ring
    · rw [mul_assoc (ζ ^ β), mul_assoc (ζ ^ β), ← exp_add, ← exp_add,
        mul_assoc (ζ ^ β), ← exp_add]
      congr 2; rw [ha]; ring
  have hstep_high : ∀ (a c : ℂ) (_ : 0 < ζ.im), a = c + 2 * β →
      chSigma1 * (endpointRight (-β) (-ζ) * endpointExp (- -ζ) * (chR * chE c)) * chSigma3 =
        endpointRight β ζ * endpointExp (-ζ) * chE a := by
    intro a c him ha
    obtain ⟨p1, p2⟩ := hlog_pos him
    rw [neg_neg, endpointRight, endpointRight, endpointExp, endpointExp_neg_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [chSigma1, chSigma3, chR, chE, p1, p2, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [mul_assoc (ζ ^ (-β)), mul_assoc (ζ ^ (-β)), ← exp_add, ← exp_add,
        mul_assoc (ζ ^ (-β)), ← exp_add]
      congr 2; rw [ha]; ring
    · rw [mul_assoc (ζ ^ β), mul_assoc (ζ ^ β), ← exp_add, ← exp_add,
        mul_assoc (ζ ^ β), ← exp_add]
      congr 2; rw [ha]; ring
  rw [chRight, chRight, hsec, hneg_sec]
  fin_cases k
  · have h2 : arg ζ < -(3 * π / 4) := hk.2
    exact hstep_low (α + β) (α + -β) (him_neg (by linarith)) (by ring)
  · have h2 : arg ζ < -(π / 2) := hk.2
    exact hstep_low (α + β) (α + -β) (him_neg (by linarith)) (by ring)
  · have h2 : arg ζ < -(π / 4) := hk.2
    exact hstep_low (β - α) (-β - α) (him_neg (by linarith)) (by ring)
  · have h2 : arg ζ < 0 := hk.2
    exact hstep_low (β - α) (-β - α) (him_neg h2) (by ring)
  · have h1 : 0 < arg ζ := hk.1; have h2 : arg ζ < π / 4 := hk.2
    exact hstep_high (α + β) (α + -β) (him_pos h1 (by linarith)) (by ring)
  · have h1 : π / 4 < arg ζ := hk.1; have h2 : arg ζ < π / 2 := hk.2
    exact hstep_high (α + β) (α + -β) (him_pos (by linarith) (by linarith)) (by ring)
  · have h1 : π / 2 < arg ζ := hk.1; have h2 : arg ζ < 3 * π / 4 := hk.2
    exact hstep_high (β - α) (-β - α) (him_pos (by linarith) (by linarith)) (by ring)
  · have h1 : 3 * π / 4 < arg ζ := hk.1; have h2 : arg ζ < π := hk.2
    exact hstep_high (β - α) (-β - α) (him_pos (by linarith) h2) (by ring)

private theorem chOrigin_involution (h : CHParam α β) :
    CHOrigin α β fun ζ ↦ chSigma1 * chPsi α (-β) (-ζ) * chSigma3 := by
  obtain ⟨ho1, ho2⟩ := chPsi_origin h.neg_beta
  have hneg0 : Tendsto (fun z : ℂ ↦ -z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℂ)).tendsto (0 : ℂ)
  have htn : Tendsto (fun z : ℂ ↦ -z) (𝓝[(chJumpData α β).contourᶜ] 0)
      (𝓝[(chJumpData α (-β)).contourᶜ] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hneg0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz ↦ neg_mem_chContour_compl hz⟩
  have hto : Tendsto (fun z : ℂ ↦ -z) (𝓝[(chJumpData α β).contourᶜ ∩ chOuter] 0)
      (𝓝[(chJumpData α (-β)).contourᶜ ∩ chOuter] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hneg0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz ↦
        ⟨neg_mem_chContour_compl hz.1, by simpa [chOuter] using hz.2⟩⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · have h1 := isBigO_const_mul_right (L := chSigma1) (R := chSigma3) (ho1.comp_tendsto htn)
    simpa [Function.comp_def, norm_neg] using h1
  · have hcol : ∀ z, (chSigma1 * chPsi α (-β) (-z) * chSigma3) i 0 =
        chPsi α (-β) (-z) (1 - i) 0 := fun z ↦ by
      fin_cases i <;>
        simp [chSigma1, chSigma3, Matrix.mul_apply, Fin.sum_univ_two, -Matrix.cons_mul]
    have h2 := (ho2 (1 - i)).comp_tendsto hto
    simpa [Function.comp_def, norm_neg, hcol] using h2

/-- **Involution symmetry** (Remark 4.2(i)):
`Ψ(-ζ; α, β) = σ₁ Ψ(ζ; α, -β) σ₃` off the eight-ray contour. -/
theorem chPsi_neg (h : CHParam α β) {ζ : ℂ} (hζ : ζ ∈ (chRHP α β).contourᶜ) :
    chPsi α β (-ζ) = chSigma1 * chPsi α (-β) ζ * chSigma3 := by
  have hsol : (chRHP α β).IsSolution fun z ↦ chSigma1 * chPsi α (-β) (-z) * chSigma3 := by
    have hneg := chPsi_isSolution h.neg_beta
    refine ⟨?_, ?_, chOrigin_involution h, ?_⟩
    · exact ((hneg.differentiableOn.comp differentiable_neg.differentiableOn
        fun z hz ↦ neg_mem_chContour_compl hz).const_mul chSigma1).mul_const chSigma3
    · have hj : (chJumpData α β).HasJump fun z ↦ chSigma1 * chPsi α (-β) (-z) * chSigma3 := by
        have h1 := hneg.hasJump.comp_affine (D' := chJumpData α β) (c := -1) (d := 0)
          (by norm_num) chNegIdx chNegIdx_surjective
          (fun k ↦ by simp [chRHP, chJumpData, Ray.ofAngle])
          (fun k ↦ by
            change (Ray.ofAngle (chAngle (chNegIdx k))).dir = (-1 / ‖(-1 : ℂ)‖) *
              (Ray.ofAngle (chAngle k)).dir
            simpa using chAngle_neg_dir k)
          chSigma1 chSigma3 chSigma3 chSigma3_sq
          (fun k z ↦ (chJump_involution α β k).symm)
        simpa using h1
      exact hj
    · have ht : Tendsto (fun z : ℂ ↦ -z) (chRHP α β).atInfinity (chRHP α (-β)).atInfinity :=
        Filter.tendsto_neg_cobounded.inf
          (tendsto_principal_principal.2 fun z hz ↦ neg_mem_chContour_compl hz)
      have h1 := isBigO_const_mul_right (L := chSigma1) (R := chSigma1)
        (hneg.isBigO.comp_tendsto ht)
      refine h1.congr' ?_ (.of_forall fun z ↦ by simp [chRHP])
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      have hR : (chRight α β z)⁻¹ = chSigma3 * (chRight α (-β) (-z))⁻¹ * chSigma1 := by
        rw [← chRight_involution hz, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
          Matrix.inv_eq_right_inv chSigma1_sq, Matrix.inv_eq_right_inv chSigma3_sq,
          Matrix.mul_assoc]
      change chSigma1 * ((1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * chPsi α (-β) (-z) *
          (chRight α (-β) (-z))⁻¹ - 1) * chSigma1 =
        (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (chSigma1 * chPsi α (-β) (-z) * chSigma3) *
          (chRight α β z)⁻¹ - 1
      rw [inv_one, Matrix.one_mul, Matrix.one_mul, hR, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, chSigma1_sq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc chSigma3 chSigma3, chSigma3_sq, Matrix.one_mul]
  have heq := (ch_existsUnique h).2 _ hsol (-ζ) (neg_mem_chContour_compl (β' := β) hζ)
  rw [neg_neg] at heq
  exact heq.symm

/-! ### Special cases and 6-ray reductions (Remarks 4.4 and 4.7) -/

/-- When `α = 0` (pure jump, Remark 4.4(i) / Remark 4.7), the jumps on `Σ₆` (`k = 1`) and
`Σ₂` (`k = 5`) collapse to the identity matrix, reducing the 8-ray contour to 6 rays. -/
theorem chJump_zero_alpha (β : ℂ) : chJump 0 β 1 = 1 ∧ chJump 0 β 5 = 1 := by
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [chJump])

/-- When `α = β = 0` (Remark 4.7), the leading asymptotic matrix `Ψ₁(0, 0)` vanishes. -/
theorem chPsi₁_zero_zero : chPsi₁ 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chPsi₁, chC₁₂, chC₂₁, Gamma_zero]

/-- For `β = 0` (pure root, Remark 4.7), `c₁₂(α, 0) = c₂₁(α, 0) = -α` whenever
`1 + α ∉ {0, -1, …}`. -/
theorem chC_zero_beta (h : ∀ n : ℕ, 1 + α ≠ -n) :
    chC₁₂ α 0 = -α ∧ chC₂₁ α 0 = -α := by
  have hG : Gamma (1 + α) ≠ 0 := Gamma_ne_zero h
  have h1 : Gamma (1 + α) * (Gamma α)⁻¹ = α := by
    rw [inv_Gamma_eq α, show α + 1 = 1 + α by ring]
    field_simp [hG]
  simp [chC₁₂, chC₂₁, h1]

/-- Right-multiplication factor for Remark 4.4(i), removing the jumps on `±i ℝ₊`. -/
noncomputable def chHatRight (α : ℂ) : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![chE (-α), chE (-α), chE α, chE α, chE (-α), chE (-α), chE α, chE α]

/-- The 6-ray modified solution `Ψ̂` of Remark 4.4(i) (no jumps on `Σ₂, Σ₆`). -/
noncomputable def chHatPsi (α β ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  chPsi α β ζ * chHatRight α (chSector ζ)

/-- The jump matrices of `Ψ̂` (Remark 4.4(i)): `J₂ = J₆ = 1`. -/
noncomputable def chHatJump (α β : ℂ) : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![chL (-exp (-(π * I * (α + β)))), 1, chL (exp (π * I * (α + β))),
    !![0, exp (-(π * I * β)); -exp (π * I * β), 0],
    chL (exp (-(π * I * (α - β)))), 1, chL (-exp (π * I * (α - β))),
    !![0, -exp (π * I * β); exp (-(π * I * β)), 0]]

/-- The jump data of `Ψ̂` (Remark 4.4(i)). -/
noncomputable def chHatJumpData (α β : ℂ) : JumpData (Fin 2) (Fin 8) where
  ray k := Ray.ofAngle (chAngle k)
  jump k _ := chHatJump α β k

theorem chHatJump_imag_eq_one (α β : ℂ) : chHatJump α β 1 = 1 ∧ chHatJump α β 5 = 1 :=
  ⟨rfl, rfl⟩

theorem chHatPsi_zero_alpha (β ζ : ℂ) : chHatPsi 0 β ζ = chPsi 0 β ζ := by
  have h1 : chE (0 : ℂ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chE]
  have h2 : ∀ k, chHatRight 0 k = 1 := fun k ↦ by fin_cases k <;> simp [chHatRight, h1]
  simp [chHatPsi, h2]

/-- Sectorwise boundary-value helper for right multiplication by a piecewise-constant matrix. -/
private theorem hasJump_mul_sectorConst {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {D D' : JumpData (Fin 2) (Fin 8)} (h : D.HasJump Ψ)
    (hr : ∀ k, D.ray k = Ray.ofAngle (chAngle k))
    (hr' : ∀ k, D'.ray k = Ray.ofAngle (chAngle k))
    (H Hinv : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ)
    (hHH : ∀ k, H k * Hinv k = 1)
    (hJ : ∀ (j : Fin 7) z, D'.jump j.castSucc z =
      Hinv j.castSucc * D.jump j.castSucc z * H j.succ)
    (hJlast : ∀ z, D'.jump (Fin.last 7) z =
      Hinv (Fin.last 7) * D.jump (Fin.last 7) z * H 0) :
    D'.HasJump fun z ↦ Ψ z * H (chSector z) := by
  have hA := chAngle_isSectorAngles
  have hray : D'.ray = D.ray := funext fun k ↦ (hr' k).trans (hr k).symm
  refine h.mul_right_holo hray fun k z hz _ ↦ ?_
  rw [hr] at hz ⊢
  induction k using Fin.lastCases with
  | last =>
    have h1 := hA.sectorLo_lt (Fin.last 7)
    rw [hA.last] at hz h1 ⊢
    refine ⟨H (Fin.last 7), Hinv (Fin.last 7), H 0, hHH _, ?_, ?_, hJlast z⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ray.eventually_right_pi (sub_pos.2 h1) hz] with w hw
      rw [chSector_eq (Fin.last 7) (by rw [hA.last]; simpa using hw.2)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ray.eventually_left_pi (sub_pos.2 hA.neg_pi_lt) hz] with w hw
      rw [chSector_eq 0 (by simpa using hw.2)]
  | cast j =>
    have hθ : chAngle j.castSucc ∈ Ioo (-π) π := ⟨(hA.mem _).1, hA.lt_pi j⟩
    refine ⟨H j.castSucc, Hinv j.castSucc, H j.succ, hHH _, ?_, ?_, hJ j z⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ray.eventually_right_ofAngle hθ
        (sub_pos.2 (hA.sectorLo_lt j.castSucc)) hz] with w hw
      rw [chSector_eq j.castSucc (by simpa using hw.2)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ray.eventually_left_ofAngle hθ
        (sub_pos.2 (hA.strictMono j.castSucc_lt_succ)) hz] with w hw
      rw [chSector_eq j.succ (by simpa using hw.2)]

private theorem chE_mul_neg (a : ℂ) : chE a * chE (-a) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chE, Matrix.mul_apply, Fin.sum_univ_two, ← exp_add]
  · rw [show π * I * a / 2 + -(π * I * a) / 2 = 0 by ring, exp_zero]
  · rw [show -(π * I * a / 2) + -(-(π * I * a) / 2) = 0 by ring, exp_zero]

private theorem exp_eq_one_of_zero {z : ℂ} (h : z = 0) : 1 = exp z := by rw [h, exp_zero]

private theorem exp_eq_exp_of_eq {a b : ℂ} (h : a = b) : exp a = exp b := congrArg exp h

/-- **6-ray reduction without imaginary-axis jumps** (Remark 4.4(i)):
`Ψ̂` satisfies `chHatJumpData α β`, whose jumps on `Σ₂` (`k = 5`) and `Σ₆` (`k = 1`) are `1`. -/
theorem chHatPsi_hasJump (h : CHParam α β) : (chHatJumpData α β).HasJump (chHatPsi α β) := by
  refine hasJump_mul_sectorConst (chPsi_hasJump h) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (chHatRight α) (chHatRight (-α)) (fun k ↦ ?_) (fun j _ ↦ ?_) (fun _ ↦ ?_)
  · fin_cases k <;> simp [chHatRight, chE_mul_neg]
    all_goals simpa using chE_mul_neg (-α)
  · fin_cases j <;>
      (ext i l; fin_cases i <;> fin_cases l <;>
        simp [chHatJumpData, chHatJump, chJumpData, chJump, chHatRight, chE, chL,
          Matrix.mul_apply, Fin.sum_univ_two, ← exp_add]) <;>
      first
      | exact exp_eq_one_of_zero (by ring)
      | exact exp_eq_exp_of_eq (by ring)
  · ext i l; fin_cases i <;> fin_cases l <;>
      simp [chHatJumpData, chHatJump, chJumpData, chJump, chHatRight, chE,
        Matrix.mul_apply, Fin.sum_univ_two, ← exp_add]

/-- Combined right-multiplication factor for Remark 4.4(ii), removing the jumps on `ℝ_±`. -/
noncomputable def chSixRight (α β : ℂ) : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![chE (β - α) * (-chR), chE (β - α) * (-chR), chE (α - β) * (-chR), chE (α - β) * (-chR),
    chE (-(α + β)), chE (-(α + β)), chE (α + β), chE (α + β)]

/-- Inverse of `chSixRight α β`. -/
noncomputable def chSixRightInv (α β : ℂ) : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![chR * chE (α - β), chR * chE (α - β), chR * chE (β - α), chR * chE (β - α),
    chE (α + β), chE (α + β), chE (-(α + β)), chE (-(α + β))]

/-- The 6-ray modified solution `Ψ₆` of Remark 4.4(ii) (no jumps on `Σ₄, Σ₈`). -/
noncomputable def chSixPsi (α β ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  chPsi α β ζ * chSixRight α β (chSector ζ)

/-- The jump matrices of `Ψ₆` (Remark 4.4(ii)): `J₄ = J₈ = 1`. -/
noncomputable def chSixJump (α β : ℂ) : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, exp (-(π * I * α)); 0, 1],
    !![exp (π * I * β), 0; 0, exp (-(π * I * β))],
    !![1, -exp (π * I * α); 0, 1],
    1,
    chL (exp (-(π * I * α))),
    !![exp (π * I * β), 0; 0, exp (-(π * I * β))],
    chL (-exp (π * I * α)),
    1]

/-- The jump data of `Ψ₆` (Remark 4.4(ii)). -/
noncomputable def chSixJumpData (α β : ℂ) : JumpData (Fin 2) (Fin 8) where
  ray k := Ray.ofAngle (chAngle k)
  jump k _ := chSixJump α β k

theorem chSixJump_real_eq_one (α β : ℂ) : chSixJump α β 3 = 1 ∧ chSixJump α β 7 = 1 :=
  ⟨rfl, rfl⟩

/-- **6-ray reduction without real-axis jumps** (Remark 4.4(ii)):
`Ψ₆` satisfies `chSixJumpData α β`, whose jumps on `Σ₈` (`k = 3`, `ℝ₊`) and `Σ₄` (`k = 7`, `ℝ₋`)
are `1`. -/
theorem chSixPsi_hasJump (h : CHParam α β) : (chSixJumpData α β).HasJump (chSixPsi α β) := by
  have hRinv : (-chR) * chR = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chR]
  refine hasJump_mul_sectorConst (chPsi_hasJump h) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (chSixRight α β) (chSixRightInv α β) (fun k ↦ ?_) (fun j _ ↦ ?_) (fun _ ↦ ?_)
  · fin_cases k <;>
      (dsimp [chSixRight, chSixRightInv]
       first
       | (rw [Matrix.mul_assoc, ← Matrix.mul_assoc (-chR), hRinv, Matrix.one_mul,
            show β - α = -(α - β) by ring, chE_mul_neg])
       | (rw [Matrix.mul_assoc, ← Matrix.mul_assoc (-chR), hRinv, Matrix.one_mul,
            show α - β = -(β - α) by ring, chE_mul_neg])
       | (simpa using chE_mul_neg (-(α + β)))
       | exact chE_mul_neg (α + β))
  · fin_cases j <;>
      (ext i l; fin_cases i <;> fin_cases l <;>
        simp [chSixJumpData, chSixJump, chJumpData, chJump, chSixRight, chSixRightInv,
          chE, chR, chL, Matrix.mul_apply, Fin.sum_univ_two, ← exp_add]) <;>
      first
      | exact exp_eq_one_of_zero (by ring)
      | exact exp_eq_exp_of_eq (by ring)
  · ext i l; fin_cases i <;> fin_cases l <;>
      simp [chSixJumpData, chSixJump, chJumpData, chJump, chSixRight, chSixRightInv,
        chE, chR, Matrix.mul_apply, Fin.sum_univ_two, ← exp_add] <;>
      exact exp_eq_one_of_zero (by ring)

end RiemannHilbert
