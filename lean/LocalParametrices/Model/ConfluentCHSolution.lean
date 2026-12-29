module

public import LocalParametrices.Model.ConfluentCHOrigin

/-!
# The confluent hypergeometric parametrix: existence and uniqueness

* `chPsi_expansion`: two terms of the expansion at infinity, with the matrix `Ψ₁`.
* `ch_existsUnique`, `ch_det_eq_one`: existence and uniqueness, `det Ψ = 1`.
* `hasDerivAt_chPsi`: the differential equation.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {α β ζ L : ℂ}

/-! ### The behaviour at infinity -/

theorem det_chE (c : ℂ) : (chE c).det = 1 := by
  rw [chE, Matrix.det_fin_two_of, ← exp_add]; simp

theorem det_chM (α β : ℂ) (k : Fin 8) : (chM α β k).det = 1 := by
  have h : chR.det = 1 := by simp [chR]
  fin_cases k <;> simp [chM, Matrix.det_mul, det_chE, h]

theorem det_chRight (α β : ℂ) (h0 : ζ ≠ 0) : (chRight α β ζ).det = 1 := by
  rw [chRight, Matrix.det_mul, Matrix.det_mul, det_endpointRight h0, det_endpointExp, det_chM,
    one_mul, one_mul]

/-- The complement of the eight rays lies in the complement of the three rays of chapter 9. -/
theorem contour_compl_subset (α β κ sp sm : ℂ) :
    (chJumpData α β).contourᶜ ⊆ (endpointJumpData κ sp sm).contourᶜ := by
  intro z hz
  obtain ⟨h0, h1⟩ := (chAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).1 hz
  refine (endpointAngle_isSectorAngles.mem_contour_compl (fun _ ↦ rfl)).2 ⟨h0, fun k ↦ ?_⟩
  match k with
  | 0 => exact h1 1
  | 1 => exact h1 5
  | 2 => exact h1 7

private theorem exists_exp_decay (c s : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ w : ℂ, 1 ≤ ‖ζ‖ →
    w.re ≤ -(‖ζ‖ / 2) → ‖c * (ζ ^ s) ^ 2 * exp w‖ ≤ C * ‖‖ζ‖ ^ (-2 : ℝ)‖ := by
  set B := |2 * s.re + 2|
  obtain ⟨C, hC, h⟩ := exists_one_add_rpow_le_exp B (δ := 1 / 2) (by norm_num)
  set K := Real.exp (π * |s.im|)
  refine ⟨‖c‖ * K ^ 2 * C, by positivity, fun ζ w h1 hw ↦ ?_⟩
  have hn : 0 < ‖ζ‖ := by linarith
  have h2 := norm_cpow_le_of_ne_zero (norm_pos_iff.1 hn) s
  have h3 : ‖exp w‖ ≤ Real.exp (-(1 / 2 * ‖ζ‖)) := by
    rw [norm_exp]; exact Real.exp_le_exp.2 (by linarith)
  have h4 : (‖ζ‖ ^ s.re) ^ 2 * ‖ζ‖ ^ (2 : ℝ) ≤ C * Real.exp (1 / 2 * ‖ζ‖) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    refine (Real.rpow_le_rpow_of_exponent_le h1 ?_).trans
      ((Real.rpow_le_rpow hn.le (by linarith) (abs_nonneg _)).trans (h ‖ζ‖ hn.le))
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    push_cast; ring
  have h5 : ‖ζ‖ ^ (2 : ℝ) * ‖ζ‖ ^ (-2 : ℝ) = 1 := by rw [← Real.rpow_add hn]; simp
  have h6 : Real.exp (1 / 2 * ‖ζ‖) * Real.exp (-(1 / 2 * ‖ζ‖)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity : 0 ≤ ‖ζ‖ ^ (-2 : ℝ))]
  calc _ ≤ ‖c‖ * (‖ζ‖ ^ s.re * K) ^ 2 * Real.exp (-(1 / 2 * ‖ζ‖)) := by gcongr
    _ = ‖c‖ * K ^ 2 * ((‖ζ‖ ^ s.re) ^ 2 * ‖ζ‖ ^ (2 : ℝ)) * Real.exp (-(1 / 2 * ‖ζ‖)) *
        ‖ζ‖ ^ (-2 : ℝ) := by
      linear_combination -(‖c‖ * K ^ 2 * (‖ζ‖ ^ s.re) ^ 2 * Real.exp (-(1 / 2 * ‖ζ‖))) * h5
    _ ≤ ‖c‖ * K ^ 2 * (C * Real.exp (1 / 2 * ‖ζ‖)) * Real.exp (-(1 / 2 * ‖ζ‖)) *
        ‖ζ‖ ^ (-2 : ℝ) := by gcongr
    _ = _ := by linear_combination ‖c‖ * K ^ 2 * C * ‖ζ‖ ^ (-2 : ℝ) * h6

/-- In the upper lens-free sectors the triangular factor is moved to the left. -/
private theorem move_lower (a c β : ℂ) (h0 : ζ ≠ 0) :
    endpointRight β ζ * endpointExp (-ζ) * (chE a * chL c) =
      !![1, 0; c * exp (-(π * I * a / 2)) ^ 2 * (ζ ^ β) ^ 2 * exp (I * ζ), 1] *
        (endpointRight β ζ * endpointExp (-ζ) * chE a) := by
  have e1 : ζ ^ β * ζ ^ (-β) = 1 := by rw [← cpow_add _ _ h0]; simp
  have e2 : exp (I * ζ) * exp (-(I * ζ / 2)) = exp (I * ζ / 2) := by rw [← exp_add]; ring_nf
  have e3 : exp (-(π * I * a / 2)) * exp (π * I * a / 2) = 1 := by rw [← exp_add]; simp
  rw [endpointExp_neg_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [endpointRight, chE, chL]
  linear_combination -c * exp (-(π * I * a / 2)) * ζ ^ β * (exp (I * ζ / 2) * e3 +
    exp (-(π * I * a / 2)) * exp (π * I * a / 2) * (exp (I * ζ / 2) * e1 +
      ζ ^ β * ζ ^ (-β) * e2))

/-- In the lower lens-free sectors the triangular factor is moved to the left. -/
private theorem move_upper (a c β : ℂ) (h0 : ζ ≠ 0) :
    endpointRight β ζ * endpointExp (-ζ) * (chR * chE a * chL c) =
      !![1, -c * exp (-(π * I * a / 2)) ^ 2 * (ζ ^ (-β)) ^ 2 * exp (-(I * ζ)); 0, 1] *
        (endpointRight β ζ * endpointExp (-ζ) * (chR * chE a)) := by
  have e1 : ζ ^ β * ζ ^ (-β) = 1 := by rw [← cpow_add _ _ h0]; simp
  have e2 : exp (-(I * ζ)) * exp (I * ζ / 2) = exp (-(I * ζ / 2)) := by
    rw [← exp_add]; ring_nf
  have e3 : exp (-(π * I * a / 2)) * exp (π * I * a / 2) = 1 := by rw [← exp_add]; simp
  rw [endpointExp_neg_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [endpointRight, chR, chE, chL]
  linear_combination -c * exp (-(π * I * a / 2)) * ζ ^ (-β) * (exp (-(I * ζ / 2)) * e3 +
    exp (-(π * I * a / 2)) * exp (π * I * a / 2) * (exp (-(I * ζ / 2)) * e1 +
      ζ ^ β * ζ ^ (-β) * e2))

/-- The factor by which the triangular matrices outside the lenses change the behaviour at
infinity. It is `1` up to an exponentially small term. -/
private noncomputable def chCorr (α β ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  endpointRight β ζ * endpointExp (-ζ) * chConst α β (chSector ζ) * (chRight α β ζ)⁻¹

private theorem half_le_sin {θ : ℝ} (h1 : π / 4 < θ) (h2 : θ < 3 * π / 4) :
    1 / 2 ≤ Real.sin θ := by
  have hπ := Real.pi_pos
  rw [← Real.cos_sub_pi_div_two, ← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩)

private theorem sector_bounds {x : ℝ} :
    (x ∈ Ioo (sectorLo chAngle 1) (chAngle 1) → -(3 * π / 4) < x ∧ x < -(π / 2)) ∧
    (x ∈ Ioo (sectorLo chAngle 2) (chAngle 2) → -(π / 2) < x ∧ x < -(π / 4)) ∧
    (x ∈ Ioo (sectorLo chAngle 5) (chAngle 5) → π / 4 < x ∧ x < π / 2) ∧
    (x ∈ Ioo (sectorLo chAngle 6) (chAngle 6) → π / 2 < x ∧ x < 3 * π / 4) :=
  ⟨id, id, id, id⟩

/-- The bound for the correction in the `k`-th sector. -/
private def CorrBound (α β : ℂ) (k : Fin 8) : Prop :=
  ∃ C : ℝ, ∀ z, 1 ≤ ‖z‖ → arg z ∈ Ioo (sectorLo chAngle k) (chAngle k) →
    ‖chCorr α β z - 1‖ ≤ C * ‖‖z‖ ^ (-2 : ℝ)‖

/-- From an identity `R N = X R'` to the bound for the correction. -/
private theorem corr_key (α β : ℂ) (k : Fin 8) (X : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (C : ℝ)
    (h : ∀ ζ, 1 ≤ ‖ζ‖ → arg ζ ∈ Ioo (sectorLo chAngle k) (chAngle k) →
      endpointRight β ζ * endpointExp (-ζ) * chConst α β k =
        X ζ * (endpointRight β ζ * endpointExp (-ζ) * chM α β k) ∧
      ‖X ζ - 1‖ ≤ C * ‖‖ζ‖ ^ (-2 : ℝ)‖) : CorrBound α β k := by
  refine ⟨C, fun z hz hk ↦ ?_⟩
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  obtain ⟨h1, h2⟩ := h z hz hk
  have h3 : chCorr α β z = X z := by
    have h4 : IsUnit (chRight α β z).det := by rw [det_chRight α β h0]; exact isUnit_one
    rw [chCorr, chSector_eq k hk, h1, ← chSector_eq k hk, ← chRight, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ h4, Matrix.mul_one]
  rw [h3]; exact h2

private theorem corr_triv (α β : ℂ) (k : Fin 8) (h : chConst α β k = chM α β k) :
    CorrBound α β k :=
  corr_key α β k (fun _ ↦ 1) 0 fun ζ _ _ ↦ ⟨by rw [h, Matrix.one_mul], by simp⟩

private theorem norm_lower_sub_one (x : ℂ) :
    ‖!![1, 0; x, 1] - (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
      ‖Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ)‖ * ‖x‖ := by
  rw [show !![1, 0; x, 1] - (1 : Matrix (Fin 2) (Fin 2) ℂ) =
    x • Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp, norm_smul, mul_comm]

private theorem norm_upper_sub_one (x : ℂ) :
    ‖!![1, x; 0, 1] - (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
      ‖Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)‖ * ‖x‖ := by
  rw [show !![1, x; 0, 1] - (1 : Matrix (Fin 2) (Fin 2) ℂ) =
    x • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp, norm_smul, mul_comm]

private theorem corr_lower (α β : ℂ) (k : Fin 8) (a c : ℂ)
    (h1 : chConst α β k = chE a * chL c) (h2 : chM α β k = chE a)
    (h3 : ∀ x, x ∈ Ioo (sectorLo chAngle k) (chAngle k) → π / 4 < x ∧ x < 3 * π / 4) :
    CorrBound α β k := by
  obtain ⟨C, hC, h⟩ := exists_exp_decay (c * exp (-(π * I * a / 2)) ^ 2) β
  refine corr_key α β k _ _ fun ζ hζ hk ↦ ⟨?_, (norm_lower_sub_one _).trans
    ((mul_le_mul_of_nonneg_left (h ζ (I * ζ) hζ ?_) (norm_nonneg _)).trans
      (mul_assoc _ _ _).ge)⟩
  · rw [h1, h2]; exact move_lower a c β (by rintro rfl; norm_num at hζ)
  · obtain ⟨h4, h5⟩ := h3 _ hk
    have := half_le_sin h4 h5
    rw [I_mul_re, ← norm_mul_sin_arg ζ]
    nlinarith [norm_nonneg ζ]

private theorem corr_upper (α β : ℂ) (k : Fin 8) (a c : ℂ)
    (h1 : chConst α β k = chR * chE a * chL c) (h2 : chM α β k = chR * chE a)
    (h3 : ∀ x, x ∈ Ioo (sectorLo chAngle k) (chAngle k) → π / 4 < -x ∧ -x < 3 * π / 4) :
    CorrBound α β k := by
  obtain ⟨C, hC, h⟩ := exists_exp_decay (-c * exp (-(π * I * a / 2)) ^ 2) (-β)
  refine corr_key α β k _ _ fun ζ hζ hk ↦ ⟨?_, (norm_upper_sub_one _).trans
    ((mul_le_mul_of_nonneg_left (h ζ (-(I * ζ)) hζ ?_) (norm_nonneg _)).trans
      (mul_assoc _ _ _).ge)⟩
  · rw [h1, h2]; exact move_upper a c β (by rintro rfl; norm_num at hζ)
  · obtain ⟨h4, h5⟩ := h3 _ hk
    have := half_le_sin h4 h5
    rw [Real.sin_neg] at this
    rw [neg_re, I_mul_re, ← norm_mul_sin_arg ζ]
    nlinarith [norm_nonneg ζ]

private theorem corrBound (α β : ℂ) (k : Fin 8) : CorrBound α β k := by
  have hπ := Real.pi_pos
  match k with
  | 0 => exact corr_triv α β 0 (by simp [chConst, chM])
  | 1 =>
    refine corr_upper α β 1 (α + β) (-exp (-(π * I * β))) (by simp [chConst])
      (by simp [chM]) fun x hx ↦ ?_
    obtain ⟨h1, h2⟩ := sector_bounds.1 hx
    constructor <;> linarith
  | 2 =>
    refine corr_upper α β 2 (β - α) (-exp (π * I * β)) (by simp [chConst])
      (by simp [chM]) fun x hx ↦ ?_
    obtain ⟨h1, h2⟩ := sector_bounds.2.1 hx
    constructor <;> linarith
  | 3 => exact corr_triv α β 3 (by simp [chConst, chM])
  | 4 => exact corr_triv α β 4 (by simp [chConst, chM])
  | 5 =>
    refine corr_lower α β 5 (α + β) (exp (π * I * β)) (by simp [chConst])
      (by simp [chM]) fun x hx ↦ ?_
    obtain ⟨h1, h2⟩ := sector_bounds.2.2.1 hx
    constructor <;> linarith
  | 6 =>
    refine corr_lower α β 6 (β - α) (exp (-(π * I * β))) (by simp [chConst])
      (by simp [chM]) fun x hx ↦ ?_
    obtain ⟨h1, h2⟩ := sector_bounds.2.2.2 hx
    constructor <;> linarith
  | 7 => exact corr_triv α β 7 (by simp [chConst, chM])

private theorem chCorr_isBigO (α β : ℂ) : (fun ζ ↦ chCorr α β ζ - 1)
    =O[(chRHP α β).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) :=
  chAngle_isSectorAngles.isBigO_atInfinity (fun _ ↦ rfl) (corrBound α β)

/-- The coefficient `Ψ₁`. -/
noncomputable def chPsi₁ (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(I * (α ^ 2 - β ^ 2)), I * chC₁₂ α β; -(I * chC₂₁ α β), I * (α ^ 2 - β ^ 2)]

/-- **The expansion at infinity**, with the coefficient `Ψ₁` and an error `O(ζ⁻²)`. -/
theorem chPsi_expansion (α β : ℂ) : (fun ζ ↦ chPsi α β ζ * (chRight α β ζ)⁻¹ -
    (1 + ζ⁻¹ • chPsi₁ α β)) =O[(chRHP α β).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
  have hl : (chRHP α β).atInfinity ≤ cobounded ℂ := inf_le_left
  have hP : endpointP₁ β α (-chC₁₂ α β) (-chC₂₁ α β) = chPsi₁ α β := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [endpointP₁, chPsi₁]; ring
  have h1 : (fun ζ ↦ endpointSol β α (-chC₁₂ α β) (-chC₂₁ α β) ζ * (endpointRight β ζ)⁻¹ -
      (1 + ζ⁻¹ • chPsi₁ α β)) =O[(chRHP α β).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
    have h := endpointSol_expansion β α 0 0 (-chC₁₂ α β) (-chC₂₁ α β)
    rw [hP] at h
    exact h.mono (inf_le_inf_left _ (principal_mono.2 (contour_compl_subset α β _ _ _)))
  have h2 : (fun ζ : ℂ ↦ 1 + ζ⁻¹ • chPsi₁ α β) =O[(chRHP α β).atInfinity] fun _ ↦ (1 : ℝ) := by
    have h3 : Tendsto (fun ζ : ℂ ↦ 1 + ζ⁻¹ • chPsi₁ α β) (chRHP α β).atInfinity
        (𝓝 (1 + (0 : ℂ) • chPsi₁ α β)) :=
      ((tendsto_inv₀_cobounded.mono_left hl).smul_const _).const_add _
    exact h3.isBigO_one ℝ
  have h4 : (fun ζ : ℂ ↦ ‖ζ‖ ^ (-2 : ℝ)) =O[(chRHP α β).atInfinity] fun _ ↦ (1 : ℝ) := by
    have := (isLittleO_norm_rpow (a := -2) (b := 0) (by norm_num) hl).isBigO
    simpa using this
  have h5 := ((h1.trans h4).add h2).mul (chCorr_isBigO α β)
  simp only [one_mul] at h5
  refine (h1.add h5).congr' ?_ .rfl
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono hl] with ζ h0
  have hR : IsUnit (endpointRight β ζ).det := by rw [det_endpointRight h0]; exact isUnit_one
  have h6 : chPsi α β ζ * (chRight α β ζ)⁻¹ =
      endpointSol β α (-chC₁₂ α β) (-chC₂₁ α β) ζ * (endpointRight β ζ)⁻¹ * chCorr α β ζ := by
    rw [chCorr, chPsi]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (endpointRight β ζ)⁻¹, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul]
  rw [h6, sub_add_cancel, Matrix.mul_sub, Matrix.mul_one]
  abel

/-! ### Uniqueness -/

private theorem neBot_outer (α β : ℂ) :
    IsPiecewiseLinear (chJumpData α β).contour (chJumpData α β).basePoints ∧
    (𝓝[(chJumpData α β).contourᶜ ∩ chOuter] (0 : ℂ)).NeBot := by
  have hd := (chJumpData α β).isPiecewiseLinear chAngle_isSectorAngles.disjoint
  refine ⟨hd, mem_closure_iff_nhdsWithin_neBot.1 ?_⟩
  have ho : IsOpen chOuter := isOpen_lt (by fun_prop) (by fun_prop)
  have h1 : (0 : ℂ) ∈ closure chOuter := by
    refine mem_closure_of_tendsto (f := fun t : ℝ ↦ (t : ℂ) * I) (b := 𝓝[>] 0) ?_ ?_
    · have : Tendsto (fun t : ℝ ↦ (t : ℂ) * I) (𝓝 0) (𝓝 ((0 : ℝ) * I)) :=
        (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I).tendsto 0
      rw [ofReal_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      simp [chOuter, ht.ne']
  have h2 := hd.dense_compl.open_subset_closure_inter ho
  rw [inter_comm] at h2
  exact closure_minimal h2 isClosed_closure h1

private theorem chWeight_sq_isBigO (α : ℂ) {l : Filter ℂ} (hl : l ≤ 𝓝[≠] 0) : ∃ N : ℕ,
    (fun ζ : ℂ ↦ chWeight α ‖ζ‖ * chWeight α ‖ζ‖) =O[l] fun ζ ↦ ((ζ - 0) ^ N)⁻¹ := by
  obtain ⟨M, hM⟩ := exists_nat_ge (|α.re| + 1)
  refine ⟨M + M, ?_⟩
  have h : (fun ζ : ℂ ↦ chWeight α ‖ζ‖) =O[l] fun ζ ↦ (ζ ^ M)⁻¹ := by
    refine IsBigO.of_bound 1 (hl ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)]
      with ζ h0 h1
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h0
    have h1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 h1
    have h2 : ‖(ζ ^ M)⁻¹‖ = ‖ζ‖ ^ (-(M : ℝ)) := by
      rw [norm_inv, norm_pow, Real.rpow_neg hn.le, Real.rpow_natCast]
    have hM' : 1 ≤ (M : ℝ) := by linarith [abs_nonneg α.re]
    rw [one_mul, h2, chWeight]
    split_ifs
    · have h3 := Real.abs_log_mul_self_lt ‖ζ‖ hn h1.le
      have h4 : |Real.log ‖ζ‖| ≤ ‖ζ‖ ^ (-1 : ℝ) := by
        rw [abs_mul, abs_of_pos hn] at h3
        rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ hn]; exact h3.le
      exact h4.trans (Real.rpow_le_rpow_of_exponent_ge hn h1.le (by linarith))
    · rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_ge hn h1.le (by linarith)
  refine (h.mul h).congr_right fun ζ ↦ ?_
  rw [sub_zero, pow_add, mul_inv]

private theorem tendsto_norm_punctured {l : Filter ℂ} (hl : l ≤ 𝓝[≠] 0) :
    Tendsto (fun ζ : ℂ ↦ ‖ζ‖) l (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hl ?_⟩
  · have : Tendsto (fun ζ : ℂ ↦ ‖ζ‖) (𝓝 0) (𝓝 0) := by simpa using continuous_norm.tendsto (0 : ℂ)
    exact this.mono_left (hl.trans nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with ζ h0 using norm_pos_iff.2 h0

private theorem isLittleO_inv {E : Type*} [NormedAddCommGroup E] {F : ℂ → E} {g : ℝ → ℝ}
    {l : Filter ℂ} (hl : l ≤ 𝓝[≠] 0) (hF : F =O[l] fun ζ ↦ g ‖ζ‖)
    (hg : Tendsto (fun r ↦ g r * r) (𝓝[>] 0) (𝓝 0)) : F =o[l] fun ζ ↦ (ζ - 0)⁻¹ := by
  refine hF.trans_isLittleO (IsLittleO.of_norm_right ?_)
  have h0 : ∀ᶠ ζ : ℂ in l, ζ ≠ 0 := hl self_mem_nhdsWithin
  refine (isLittleO_iff_tendsto' ?_).2 ((hg.comp (tendsto_norm_punctured hl)).congr' ?_)
  · filter_upwards [h0] with ζ h h'
    simp [h] at h'
  · filter_upwards [h0] with ζ h
    simp

/-- The two growth conditions make products harmless at the origin. -/
private theorem hasWeakSingularity_of_growth {E : Type*} [NormedAddCommGroup E]
    (hα : -(1 / 2) < α.re) {F : ℂ → E}
    (h1 : F =O[𝓝[(chJumpData α β).contourᶜ] 0] fun ζ ↦ chWeight α ‖ζ‖ * chWeight α ‖ζ‖)
    (h2 : 0 < α.re → F =O[𝓝[(chJumpData α β).contourᶜ ∩ chOuter] 0] fun _ ↦ (1 : ℝ)) :
    HasWeakSingularity F (chJumpData α β).contour 0 := by
  obtain ⟨-, hn⟩ := neBot_outer α β
  have hl : 𝓝[(chJumpData α β).contourᶜ] (0 : ℂ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun w hw h ↦ hw (h ▸ zero_mem_contour α β)
  have hsub : 𝓝[(chJumpData α β).contourᶜ ∩ chOuter] (0 : ℂ) ≤ 𝓝[(chJumpData α β).contourᶜ] 0 :=
    nhdsWithin_mono _ inter_subset_left
  obtain ⟨N, hN⟩ := chWeight_sq_isBigO α hl
  refine ⟨N, h1.trans hN, _, hn, hsub, ?_⟩
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  rcases lt_or_ge 0 α.re with h | h
  · exact isLittleO_inv (g := fun _ ↦ 1) (hsub.trans hl) (h2 h) (by simpa using hid)
  · refine isLittleO_inv (g := fun r ↦ chWeight α r * chWeight α r) (hsub.trans hl)
      (h1.mono hsub) ?_
    by_cases h0 : α = 0
    · have h3 := tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)
      have h4 := h3.mul h3
      rw [mul_zero] at h4
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : 0 < r := hr
      have h5 : r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) = r := by
        rw [← Real.rpow_add hr]; norm_num
      simp only [chWeight, h0, ite_true]
      linear_combination Real.log r * Real.log r * h5
    · have hp : 0 < 1 - 2 * |α.re| := by rw [abs_of_nonpos h]; linarith
      have h3 := ((Real.continuousAt_rpow_const 0 (1 - 2 * |α.re|)
        (Or.inr hp.le)).tendsto).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rw [Real.zero_rpow hp.ne'] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : 0 < r := hr
      simp only [chWeight, h0, ite_false]
      rw [← Real.rpow_add hr, ← Real.rpow_add_one hr.ne']
      congr 1; ring

private theorem growth_bilinear {x₀ x₁ y₀ y₁ : ℂ → ℂ} {s : Set ℂ}
    (hx₀ : x₀ =O[𝓝[s ∩ chOuter] 0] fun ζ ↦ ‖ζ‖ ^ α.re)
    (hy₀ : y₀ =O[𝓝[s ∩ chOuter] 0] fun ζ ↦ ‖ζ‖ ^ α.re)
    (hx₁ : x₁ =O[𝓝[s] 0] fun ζ ↦ chWeight α ‖ζ‖) (hy₁ : y₁ =O[𝓝[s] 0] fun ζ ↦ chWeight α ‖ζ‖)
    (hs : 0 ∉ s) (h : 0 < α.re) :
    (fun ζ ↦ x₀ ζ * y₁ ζ - x₁ ζ * y₀ ζ) =O[𝓝[s ∩ chOuter] 0] fun _ ↦ (1 : ℝ) := by
  have hsub : 𝓝[s ∩ chOuter] (0 : ℂ) ≤ 𝓝[s] 0 := nhdsWithin_mono _ inter_subset_left
  have h1 := hx₀.mul (hy₁.mono hsub)
  have h2 := (hx₁.mono hsub).mul hy₀
  have e : ∀ᶠ ζ : ℂ in 𝓝[s ∩ chOuter] 0, ‖ζ‖ ^ α.re * chWeight α ‖ζ‖ = 1 := by
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have h0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun h ↦ hs (h ▸ hζ.1)
    have hα : α ≠ 0 := by rintro rfl; simp at h
    rw [chWeight, ite_eq_right hα, abs_of_pos h, ← Real.rpow_add h0]; simp
  refine (h1.congr' .rfl e).sub (h2.congr' .rfl ?_)
  filter_upwards [e] with ζ hζ
  rw [mul_comm]; exact hζ

/-- The problem has at most one solution, and solutions have determinant one. -/
theorem chRHP_admissible (hα : -(1 / 2) < α.re) (β : ℂ) : (chRHP α β).Admissible where
  disjoint := chAngle_isSectorAngles.disjoint
  det_jump := by
    intro j z _
    change (chJump α β j).det = 1
    fin_cases j <;> simp [chJump, chL, Matrix.det_fin_two, ← exp_add]
  det_factor := by
    filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).det * (chRight α β z).det = 1
    rw [det_chRight α β hz, Matrix.det_one, one_mul]
  tendsto_expansion := tendsto_const_nhds
  decay_pos := one_pos
  isLittleO_leftFactor := by
    have h1 := isLittleO_norm_rpow (a := 0) (b := 1) one_pos
      (l := (chRHP α β).atInfinity) inf_le_left
    simp only [Real.rpow_zero] at h1
    refine IsBigO.trans_isLittleO (g := fun _ ↦ (1 : ℝ)) ?_ h1
    exact isBigO_const_const (‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹‖) one_ne_zero _
  weak_det := by
    rintro Ψ ⟨h1, h2⟩ _ ⟨k, rfl⟩
    change HasWeakSingularity _ (chJumpData α β).contour (0 : ℂ)
    have e := isBigO_entry h1
    simp only [Matrix.det_fin_two]
    refine hasWeakSingularity_of_growth hα (((e 0 0).mul (e 1 1)).sub ((e 0 1).mul (e 1 0)))
      fun h ↦ ?_
    exact growth_bilinear (h2 0) (h2 1) (e 0 1) (e 1 1) (fun h ↦ h (zero_mem_contour α β)) h
  weak_mul_adjugate := by
    rintro Ψ Ψ' ⟨h1, h2⟩ ⟨h1', h2'⟩ _ ⟨k, rfl⟩
    change HasWeakSingularity _ (chJumpData α β).contour (0 : ℂ)
    have e := isBigO_entry h1
    have e' := isBigO_entry h1'
    have hm : ∀ z i, (Ψ z * (Ψ' z).adjugate) i 0 = Ψ z i 0 * Ψ' z 1 1 - Ψ z i 1 * Ψ' z 1 0 ∧
        (Ψ z * (Ψ' z).adjugate) i 1 = -(Ψ z i 0 * Ψ' z 0 1 - Ψ z i 1 * Ψ' z 0 0) := fun z i ↦ by
      rw [Matrix.adjugate_fin_two]
      constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    refine hasWeakSingularity_of_growth hα (isBigO_matrix fun i j ↦ ?_)
      fun h ↦ isBigO_matrix fun i j ↦ ?_
    · match j with
      | 0 =>
        simp only [(hm _ i).1]
        exact ((e i 0).mul (e' 1 1)).sub ((e i 1).mul (e' 1 0))
      | 1 =>
        simp only [(hm _ i).2]
        exact (((e i 0).mul (e' 0 1)).sub ((e i 1).mul (e' 0 0))).neg_left
    · have h0 : (0 : ℂ) ∉ (chJumpData α β).contourᶜ := fun h ↦ h (zero_mem_contour α β)
      match j with
      | 0 =>
        simp only [(hm _ i).1]
        exact growth_bilinear (h2 i) (h2' 1) (e i 1) (e' 1 1) h0 h
      | 1 =>
        simp only [(hm _ i).2]
        exact (growth_bilinear (h2 i) (h2' 0) (e i 1) (e' 0 1) h0 h).neg_left

/-! ### The main theorem -/

theorem chPsi_isSolution (h : CHParam α β) : (chRHP α β).IsSolution (chPsi α β) where
  differentiableOn := (chPsi_isSectorial α β).differentiableOn chAngle_isSectorAngles
    (fun _ ↦ rfl) fun k _ h0 hz ↦
      differentiableAt_chSheet _ _ k h0 (Or.inl (Ioo_subset_Icc_self hz))
  hasJump := chPsi_hasJump h
  localBehavior := chPsi_origin h
  isBigO := by
    have hl : (chRHP α β).atInfinity ≤ cobounded ℂ := inf_le_left
    have hA : (fun z : ℂ ↦ z⁻¹ • chPsi₁ α β) =O[(chRHP α β).atInfinity]
        fun z ↦ ‖z‖ ^ (-1 : ℝ) := by
      refine IsBigO.of_bound ‖chPsi₁ α β‖ (.of_forall fun z ↦ ?_)
      rw [norm_smul, norm_inv, Real.rpow_neg_one, norm_inv, norm_norm, mul_comm]
    refine (((chPsi_expansion α β).trans
      (isLittleO_norm_rpow (by norm_num) hl).isBigO).add hA).congr_left fun z ↦ ?_
    simp only [chRHP, inv_one, Matrix.one_mul]
    abel

/-- **Existence and uniqueness**, for `Re α > -1/2` and `α ± β ∉ {-1, -2, …}`. -/
theorem ch_existsUnique (h : CHParam α β) : (chRHP α β).IsSolution (chPsi α β) ∧
    ∀ Ψ, (chRHP α β).IsSolution Ψ → ∀ ζ ∈ (chRHP α β).contourᶜ, Ψ ζ = chPsi α β ζ :=
  ⟨chPsi_isSolution h, fun _ hΨ ↦
    (chRHP_admissible h.re_pos β).unique hΨ (chPsi_isSolution h)⟩

/-- Every solution has determinant one. -/
theorem ch_det_eq_one (hα : -(1 / 2) < α.re) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (chRHP α β).IsSolution Ψ) : ∀ ζ ∈ (chRHP α β).contourᶜ, (Ψ ζ).det = 1 :=
  (chRHP_admissible hα β).det_eq_one hΨ

/-- The coefficient matrix `-(i/2) σ₃ + A₀ / ζ`, with
`A₀ = !![-β, -c₁₂; -c₂₁, β]`. -/
noncomputable def chA (α β ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(I / 2) - β / ζ, -chC₁₂ α β / ζ; -chC₂₁ α β / ζ, I / 2 + β / ζ]

/-- **The differential equation** `Ψ' = (-(i/2) σ₃ + A₀ / ζ) Ψ`. -/
theorem hasDerivAt_chPsi (h : CHParam α β) (hζ : ζ ∈ (chRHP α β).contourᶜ) :
    HasDerivAt (chPsi α β) (chA α β ζ * chPsi α β ζ) ζ := by
  have hA := chAngle_isSectorAngles
  obtain ⟨h0, k, hk⟩ := hA.exists_sector (fun _ ↦ rfl) hζ
  have h1 := hasDerivAt_endpointSol (κ := β) (ν := α) (sp := 0) (sm := 0)
    (ch_conn h).alpha_mul_beta (contour_compl_subset α β _ _ _ hζ)
  have h2 := h1.mul_const (chConst α β k)
  have h3 : chPsi α β ζ = endpointSol β α (-chC₁₂ α β) (-chC₂₁ α β) ζ * endpointExp (-ζ) *
      chConst α β k := by rw [chPsi, chSector_eq k hk]
  rw [h3, ← Matrix.mul_assoc]
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [eventually_arg_mem (hA.mem k).2 h0 hk] with z hz
  rw [chPsi, chSector_eq k hz.2]

end RiemannHilbert
