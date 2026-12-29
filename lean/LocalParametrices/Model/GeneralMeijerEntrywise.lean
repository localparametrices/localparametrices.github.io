module

public import LocalParametrices.Model.GeneralMeijerTheorem

/-!
# Chapter 16: the entrywise condition at the origin

If the parameters differ by less than one, the condition on the columns of `Ψ R_k` can be replaced
by one bound for all entries of `Ψ`.

* `meijerEntryRHP`: the model problem with the entrywise condition.
* `meijerPsi_isSolution_entry`, `meijer_unique_entry`: its only solution is the same matrix.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {r : ℕ}

/-- The model problem with an entrywise bound at the origin. The number `meijerBeta b 0` is the
smallest one of the parameters. -/
noncomputable def meijerEntryRHP (φ : ℝ) (b : Fin (r + 1) → ℝ) (n : ℕ) :
    ModelRHP (Fin (r + 1)) (Fin 3) where
  toJumpData := meijerJumpData φ b
  localBehavior Ψ := ∀ i m : Fin (r + 1),
    (fun ζ ↦ Ψ ζ i m) =O[𝓝[(meijerJumpData φ b).contourᶜ] 0]
      fun ζ ↦ ‖ζ‖ ^ (meijerSigma b + meijerBeta b 0) * (1 + |Real.log ‖ζ‖|) ^ n
  leftFactor _ := 1
  rightFactor := meijerRight r
  expansion ζ := 1 + ζ⁻¹ • meijerM1 b
  decay := 2

theorem IsSectorAngles.le_sectorLo {n : ℕ} {θ : Fin (n + 1) → ℝ} (h : IsSectorAngles θ)
    {j k : Fin (n + 1)} (hjk : j < k) : θ j ≤ sectorLo θ k := by
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjk)
  rw [sectorLo_succ]
  exact h.strictMono.monotone (Fin.le_castSucc_iff.2 hjk)

theorem isBigO_power_log {l : Filter ℂ} (hl : l ≤ 𝓝[≠] 0) {s t : ℝ} {m n : ℕ}
    (h : s < t ∨ s = t ∧ m ≤ n) : (fun ζ : ℂ ↦ ‖ζ‖ ^ t * (1 + |Real.log ‖ζ‖|) ^ m) =O[l]
      fun ζ ↦ ‖ζ‖ ^ s * (1 + |Real.log ‖ζ‖|) ^ n := by
  have h2 : ∀ x : ℝ, (1 : ℝ) ≤ 1 + |x| := fun x ↦ by linarith [abs_nonneg x]
  rcases h with h | ⟨rfl, h⟩
  · have h1 : IsAlmostO l t fun ζ : ℂ ↦ ((‖ζ‖ ^ t * (1 + |Real.log ‖ζ‖|) ^ m : ℝ) : ℂ) := by
      refine isAlmostO_of_isBigO hl (n := m) (.of_bound 1 (.of_forall fun ζ ↦ ?_))
      rw [norm_real, one_mul]
    have h3 := h1 (t - s) (by linarith)
    rw [sub_sub_cancel] at h3
    refine (IsBigO.of_norm_left ((h3.norm_left).congr_left fun ζ ↦ norm_real _)).trans
      (.of_bound 1 (.of_forall fun ζ ↦ ?_))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (h2 _))
  · refine .of_bound 1 (.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h2 _) h) (by positivity)

theorem meijerBeta_zero_le {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b) (m : Fin (r + 1)) :
    meijerBeta b 0 ≤ meijerBeta b m :=
  le_min (min_le_left _ _) (meijerBeta_le hb 0 _ (mem_tailSet_compl.2 (by
    rw [Fin.rev_zero]; exact Fin.le_last _)))

theorem meijerMult_le_zero {b : Fin (r + 1) → ℝ} {m : Fin (r + 1)}
    (h : meijerBeta b 0 = meijerBeta b m) : meijerMult b m ≤ meijerMult b 0 := by
  refine Nat.sub_le_sub_right (Finset.card_le_card fun j hj ↦ ?_) 1
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, by rw [Fin.rev_zero]; exact Fin.le_last _, hj.2.2.trans h.symm⟩

/-- The bound for all entries of the explicit solution. -/
theorem meijerPsi_isBigO_entry {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) {b : Fin (r + 1) → ℝ}
    (hb : IsMeijerParam b) {n : ℕ} (hn : meijerMult b 0 ≤ n) :
    (meijerEntryRHP φ b n).localBehavior (meijerPsi φ b) := by
  intro i m
  -- it is enough to consider one sector
  have key : ∀ k : Fin 3, (fun ζ ↦ meijerPsi φ b ζ i m)
      =O[𝓝[sector (sectorLo (meijerAngle φ) k) (meijerAngle φ k)] 0]
        fun ζ ↦ ‖ζ‖ ^ (meijerSigma b + meijerBeta b 0) * (1 + |Real.log ‖ζ‖|) ^ n := by
    intro k
    have hl := nhdsWithin_sector_le (sectorLo (meijerAngle φ) k) (meijerAngle φ k)
    have h2 := meijerPsi_localBehavior (μ := meijerMult b) h0 hb (fun _ ↦ le_rfl) k i
    have h3 : (fun ζ ↦ meijerPsi φ b ζ i m) = fun ζ ↦
        ∑ l, (meijerR b k)⁻¹ l m * (meijerPsi φ b ζ * meijerR b k) i l := by
      funext ζ
      rw [Finset.sum_congr rfl fun l _ ↦ mul_comm _ _, ← Matrix.mul_apply,
        Matrix.mul_nonsing_inv_cancel_right]
      rw [det_meijerR]; exact isUnit_one
    rw [h3]
    refine .fun_sum fun l _ ↦ ?_
    refine ((h2 l).trans (isBigO_power_log hl ?_)).const_mul_left _
    rcases (meijerBeta_zero_le hb l).lt_or_eq with h4 | h4
    · exact .inl (by linarith)
    · exact .inr ⟨by rw [h4], (meijerMult_le_zero h4).trans hn⟩
  choose c hc using fun k ↦ (key k).bound
  refine .of_bound (∑ k, |c k|) ?_
  have h2 := eventually_all.2 fun k ↦ eventually_nhdsWithin_iff.1 (hc k)
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [h2] with z hz hzc
  obtain ⟨h3, k, h4⟩ := (meijerAngle_isSectorAngles h0 h1).exists_sector
    (D := meijerJumpData φ b) (fun _ ↦ rfl) hzc
  refine (hz k ⟨h3, h4⟩).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k ↦ |c k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))

/-- **Existence** for the entrywise condition. -/
theorem meijerPsi_isSolution_entry {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (hr : 0 < r)
    {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b) {n : ℕ} (hn : meijerMult b 0 ≤ n) :
    (meijerEntryRHP φ b n).IsSolution (meijerPsi φ b) :=
  have h := meijerPsi_isSolution h0 h1 hr hb (fun _ ↦ le_rfl)
  ⟨h.differentiableOn, h.hasJump, meijerPsi_isBigO_entry h0 h1 hb hn, h.isBigO⟩

theorem meijer_weak_mul_adjugate_entry {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) {b : Fin (r + 1) → ℝ}
    (hb : IsMeijerParam b) (hd : ∀ i j, b i < b j + 1) (n : ℕ)
    {Ψ : ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hΨ : (meijerEntryRHP φ b n).localBehavior Ψ) :
    ∀ s ∈ (meijerEntryRHP φ b n).basePoints, HasWeakSingularity
      (fun z ↦ Ψ z * (meijerPsi φ b z).adjugate) (meijerEntryRHP φ b n).contour s := by
  rw [show (meijerEntryRHP φ b n).basePoints = {0} from meijer_basePoints φ b 0]
  rintro _ rfl
  have : (𝓝[(meijerEntryRHP φ b n).contourᶜ] (0 : ℂ)).NeBot := neBot_meijer_contour h0 h1 b 0
  refine .of_isLittleO ?_
  simp only [sub_zero]
  refine meijer_isLittleO_of_sectors h0 h1 b 0 fun k ↦ ?_
  obtain ⟨a, -, ha⟩ := exists_meijer_columns h0 hb
  have hl := nhdsWithin_sector_le (sectorLo (meijerAngle φ) k) (meijerAngle φ k)
  have hθ := meijerAngle_isSectorAngles h0 h1
  have hle : 𝓝[sector (sectorLo (meijerAngle φ) k) (meijerAngle φ k)] (0 : ℂ) ≤
      𝓝[(meijerJumpData φ b).contourᶜ] 0 := by
    refine nhdsWithin_mono _ fun z hz ↦ ?_
    refine (hθ.mem_contour_compl (D := meijerJumpData φ b) (fun _ ↦ rfl)).2 ⟨hz.1, fun j hj ↦ ?_⟩
    obtain ⟨h2, h3⟩ := hz.2
    rcases lt_or_ge j k with h | h
    · exact absurd (h2.trans_eq hj) (not_lt.2 (hθ.le_sectorLo h))
    · exact absurd (hj ▸ h3) (not_lt.2 (hθ.strictMono.monotone h))
  have h2 : ∀ i m, IsAlmostO (𝓝[sector (sectorLo (meijerAngle φ) k) (meijerAngle φ k)] 0)
      (meijerSigma b + meijerBeta b 0)
      fun ζ ↦ (Ψ ζ * (meijerR b k * lastColMatrix a)) i m := by
    intro i m
    simp only [Matrix.mul_apply (M := Ψ _)]
    refine .sum fun l _ ↦ ?_
    refine ((isAlmostO_of_isBigO hl ((hΨ i l).mono hle)).const_mul
      ((meijerR b k * lastColMatrix a) l m)).congr' (.of_forall fun ζ ↦ mul_comm _ _)
  have h3 := IsAlmostO.adjugate hl (ha k)
  rw [sum_meijerSigma_rev] at h3
  have h4 : (fun z ↦ Ψ z * (meijerPsi φ b z).adjugate) = fun z ↦
      Ψ z * (meijerR b k * lastColMatrix a) *
        (meijerPsi φ b z * (meijerR b k * lastColMatrix a)).adjugate := by
    funext z
    rw [mul_adjugate_eq]
    rw [Matrix.det_mul, det_meijerR, det_lastColMatrix, one_mul]
  rw [h4]
  refine isLittleO_matrix fun i j ↦ ?_
  simp only [Matrix.mul_apply (M := Ψ _ * _)]
  refine .fun_sum fun m _ ↦ ((h2 i m).mul hl (h3 m j)).isLittleO_inv hl ?_
  have h5 := hd m.rev 0
  have h6 := hd m.rev (Fin.rev 0)
  rcases min_cases (b 0) (b (Fin.rev 0)) with ⟨h7, -⟩ | ⟨h7, -⟩ <;> rw [meijerBeta, h7] <;> linarith

/-- **Uniqueness** for the entrywise condition, if the parameters differ by less than one. -/
theorem meijer_unique_entry {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (hr : 0 < r) {b : Fin (r + 1) → ℝ}
    (hb : IsMeijerParam b) (hd : ∀ i j, b i < b j + 1) {n : ℕ}
    {Ψ : ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (h : (meijerEntryRHP φ b n).IsSolution Ψ) :
    ∀ z ∈ (meijerEntryRHP φ b n).contourᶜ, Ψ z = meijerPsi φ b z := by
  have h' : (meijerEntryRHP φ b (max n (meijerMult b 0))).IsSolution Ψ := by
    refine ⟨h.differentiableOn, h.hasJump, fun i m ↦ (h.localBehavior i m).trans ?_, h.isBigO⟩
    refine .of_bound 1 (.of_forall fun z ↦ ?_)
    have h2 : (1 : ℝ) ≤ 1 + |Real.log ‖z‖| := by linarith [abs_nonneg (Real.log ‖z‖)]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2 (le_max_left _ _)) (by positivity)
  have hu := meijer_isUnimodular h0 h1 hr b 0
  exact h'.eq_of_weak (meijerPsi_isSolution_entry h0 h1 hr hb (le_max_right _ _))
    ⟨hu.isPiecewiseLinear, hu.det_jump, hu.leftFactor, hu.det_rightFactor, hu.tendsto_expansion,
      hu.decay_pos⟩ (meijerPsi_det h0 h1 hr hb 0)
    (meijer_weak_mul_adjugate_entry h0 h1 hb hd _ h'.localBehavior)

end RiemannHilbert
