module

public import LocalParametrices.SpecialFunctions.HardEdgePearceySystem

/-!
# Solutions of the hard-edge Pearcey system at infinity

A solution of the system which tends to the constant `c` along the positive axis is asymptotic to
`c` times the formal solution, uniformly in the half plane `0 < re t`: see
`IsHepSystem.exists_norm_sub_le`. In the plane of `w = t ^ 2` we integrate the system backwards
along segments: first along the positive axis, then from the right half plane to the positive axis
in the direction `exp (∓ i π / 6)`, and finally from the left half plane to the imaginary axis in
the direction `exp (± i π / 6)`. All modes are bounded in these directions.
-/

@[expose] public section

open Filter Topology Set Complex
open scoped Matrix Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The square root along a segment -/

/-- The path `t = √(w + r d)`. -/
noncomputable def hepPath (w d : ℂ) (r : ℝ) : ℂ := (w + r * d) ^ (1 / 2 : ℂ)

theorem cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [← cpow_nat_mul]; norm_num

theorem cpow_half_re_pos {w : ℂ} (hw : w ∈ slitPlane) : 0 < (w ^ (1 / 2 : ℂ)).re := by
  have h0 : w ≠ 0 := slitPlane_ne_zero hw
  obtain ⟨h1, h2⟩ := (mem_slitPlane_iff_arg.1 hw)
  have h3 := neg_pi_lt_arg w
  have h4 := lt_of_le_of_ne (arg_le_pi w) h1
  have h5 : (log w * (1 / 2)).im = arg w / 2 := by
    rw [show (log w * (1 / 2) : ℂ) = ((1 / 2 : ℝ) : ℂ) * log w by push_cast; ring, im_ofReal_mul,
      log_im]; ring
  rw [cpow_def_of_ne_zero h0, exp_re, h5]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

theorem cpow_half_of_re_pos {t : ℂ} (ht : 0 < t.re) : (t ^ 2) ^ (1 / 2 : ℂ) = t := by
  have h0 : t ≠ 0 := by rintro rfl; simp at ht
  have h1 := abs_arg_lt_pi_div_two_iff.2 (Or.inl ht)
  rw [abs_lt] at h1
  have h2 : log (t ^ 2) = 2 * log t := by
    have h3 : ((2 : ℂ) * log t).im = 2 * arg t := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, im_ofReal_mul, log_im]
    rw [← log_exp (x := 2 * log t) (by rw [h3]; linarith) (by rw [h3]; linarith), two_mul,
      exp_add, exp_log h0, sq]
  rw [cpow_def_of_ne_zero (pow_ne_zero 2 h0), h2, mul_right_comm]
  norm_num [exp_log h0]

theorem hasDerivAt_hepPath {w d : ℂ} {r : ℝ} (h : w + r * d ∈ slitPlane) :
    HasDerivAt (hepPath w d) (d / (2 * hepPath w d r)) r := by
  have h1 : HasDerivAt (fun r : ℝ ↦ w + r * d) d r := by
    simpa using ((hasDerivAt_id r).ofReal_comp.mul_const d).const_add w
  have h2 := (hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) h).hasDerivAt.scomp r h1
  refine h2.congr_deriv ?_
  have h0 : w + r * d ≠ 0 := slitPlane_ne_zero h
  have h3 : hepPath w d r ≠ 0 := by
    intro h4; have := cpow_half_re_pos h; rw [hepPath] at h4; rw [h4] at this; simp at this
  have h5 : hepPath w d r ^ 2 = w + r * d := cpow_half_sq _
  rw [cpow_sub _ _ h0, cpow_one, smul_eq_mul]
  change d * (1 / 2 * (hepPath w d r / (w + r * d))) = _
  rw [← h5]; field_simp

/-! ### One segment -/

variable {σ α : ℂ} {S : Polynomial ℂ} {q : ℕ → ℂ → ℂ}

theorem exists_hepCoord_segment (hS : IsHepSeries σ α 8 S) (hq : IsHepSystem σ α q slitPlane) :
    ∃ C T : ℝ, 0 ≤ C ∧ 1 ≤ T ∧ ∀ (w d c : ℂ) (R ρ δ : ℝ), T ≤ ρ → 0 ≤ R → ‖d‖ = 1 →
      (∀ k ≠ 0, 1 ≤ (3 / 2 * (1 - hepRoot k) * d).re) →
      (∀ r ∈ Icc 0 R, w + r * d ∈ slitPlane ∧ (ρ + r) / 4 ≤ ‖w + r * d‖) →
      (∀ k, ‖hepCoord σ α S q (hepPath w d R) k - Pi.single (M := fun _ ↦ ℂ) 0 c k‖ ≤ δ) →
      ∀ k, ‖hepCoord σ α S q (hepPath w d 0) k - Pi.single (M := fun _ ↦ ℂ) 0 c k‖ ≤
        δ + C * (‖c‖ + δ) / ρ ^ 3 := by
  obtain ⟨K, T, hK, hT, hb⟩ := exists_hepBounds hS
  set K₀ := 1152 * K ^ 2
  have hK₀ : 0 ≤ K₀ := by positivity
  refine ⟨K₀, 4 * T ^ 2 + 4 * ‖σ‖ ^ 2 + K₀ + 1, hK₀, by nlinarith [sq_nonneg ‖σ‖], ?_⟩
  intro w d c R ρ δ hρ hR hd hdir hseg hend k
  have hρ1 : 1 ≤ ρ := by nlinarith [sq_nonneg ‖σ‖]
  have hρK : K₀ ≤ ρ := by nlinarith [sq_nonneg ‖σ‖]
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hend k)
  set t := hepPath w d
  have ht2 : ∀ r, t r ^ 2 = w + r * d := fun r ↦ cpow_half_sq _
  have hre : ∀ r ∈ Icc 0 R, 0 < (t r).re := fun r hr ↦ cpow_half_re_pos (hseg r hr).1
  have ht0 : ∀ r ∈ Icc 0 R, t r ≠ 0 := fun r hr h ↦ by
    have := hre r hr; rw [h] at this; simp at this
  have hn2 : ∀ r ∈ Icc 0 R, (ρ + r) / 4 ≤ ‖t r‖ ^ 2 := fun r hr ↦ by
    rw [← norm_pow, ht2]; exact (hseg r hr).2
  have hnT : ∀ r ∈ Icc 0 R, T ≤ ‖t r‖ := fun r hr ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [hn2 r hr, hr.1, sq_nonneg ‖σ‖]
  have hnσ : ∀ r ∈ Icc 0 R, ‖σ‖ ≤ ‖t r‖ := fun r hr ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [hn2 r hr, hr.1, sq_nonneg T]
  set e : Fin 3 → ℝ → ℂ := fun k r ↦ 3 / 2 * (1 - hepRoot k) * d +
    σ * (hepRoot k ^ 2 - 1) * (d / (2 * t r))
  have hbd : ∀ r ∈ Icc 0 R, 0 < ρ + r := fun r hr ↦ by linarith [hr.1]
  have main := norm_sub_le_of_segment (κ := Fin 3) (R := R) hR
    (f := fun k r ↦ hepCoord σ α S q (t r) k) (e := e)
    (g := fun k r ↦ 3 / 2 * d * (hepG0 σ α S (t r)⁻¹)⁻¹ k 2 *
        ∑ m, (hepOp σ α S).eval (hepRoot m * (t r)⁻¹) * hepCoord σ α S q (t r) m)
    (E := fun k r ↦ 3 / 2 * (1 - hepRoot k) * (w + r * d) + σ * (hepRoot k ^ 2 - 1) * t r)
    (B := fun r ↦ K₀ / 3 * ((ρ + r) ^ 3)⁻¹) (B' := fun r ↦ -(K₀ * ((ρ + r) ^ 4)⁻¹))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (v := Pi.single 0 c) ?_ (V := ‖c‖) (δ := δ) ?_ hend k
  · refine main.trans ?_
    have h1 : K₀ / 3 * ((ρ + 0) ^ 3)⁻¹ - K₀ / 3 * ((ρ + R) ^ 3)⁻¹ ≤ K₀ / 2 * (ρ ^ 3)⁻¹ := by
      have h2 : 0 ≤ K₀ / 3 * ((ρ + R) ^ 3)⁻¹ := by positivity
      have h3 : 0 ≤ K₀ * (ρ ^ 3)⁻¹ := by positivity
      rw [add_zero]; linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (‖c‖ + δ))
    have h5 : 2 * (‖c‖ + δ) * (K₀ / 2 * (ρ ^ 3)⁻¹) = K₀ * (‖c‖ + δ) / ρ ^ 3 := by
      rw [div_eq_mul_inv]; ring
    change δ + 2 * (‖c‖ + δ) * (K₀ / 3 * ((ρ + 0) ^ 3)⁻¹ - K₀ / 3 * ((ρ + R) ^ 3)⁻¹) ≤ _
    linarith
  · intro k r hr
    have h1 := (hq.hasDerivAt_coord (S := S) (t := t r) (Or.inl (hre r hr)) (ht0 r hr)
      (hb _ (hnT r hr)).det_ne k).scomp r (hasDerivAt_hepPath (hseg r hr).1)
    refine h1.congr_deriv ?_
    have := ht0 r hr
    simp only [e, hepMu, smul_eq_mul]
    change d / (2 * t r) * _ = _
    field_simp
  · intro k r hr
    have h1 : HasDerivAt (fun r : ℝ ↦ w + r * d) d r := by
      simpa using ((hasDerivAt_id r).ofReal_comp.mul_const d).const_add w
    exact (h1.const_mul _).add ((hasDerivAt_hepPath (hseg r hr).1).const_mul _)
  · intro k r hr
    by_cases hk : k = 0
    · have : hepRoot 0 = 1 := rfl
      simp [e, hk, this]
    · have h1 := hdir k hk
      have h2 : ‖σ * (hepRoot k ^ 2 - 1) * (d / (2 * t r))‖ ≤ 1 := by
        have h3 : ‖hepRoot k ^ 2 - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_pow, norm_hepRoot, norm_one]; norm_num
        have h4 : 0 < ‖t r‖ := norm_pos_iff.2 (ht0 r hr)
        rw [norm_mul, norm_mul, norm_div, norm_mul, hd, norm_ofNat]
        calc _ ≤ ‖t r‖ * 2 * (1 / (2 * ‖t r‖)) := by gcongr; exact hnσ r hr
          _ = 1 := by field_simp
      have h5 := (abs_le.1 ((abs_re_le_norm _).trans h2)).1
      simp only [e, add_re]
      linarith
  · intro r hr
    have h1 := (hbd r hr).ne'
    refine ((((hasDerivAt_id r).const_add ρ).pow 3).inv (pow_ne_zero 3 h1)
      |>.const_mul (K₀ / 3)).congr_deriv ?_
    simp only [id]
    field_simp
    norm_num
    ring
  · intro r hr
    have := hbd r hr
    have : 0 ≤ K₀ * ((ρ + r) ^ 4)⁻¹ := by positivity
    linarith
  · intro r hr S₀ hS₀ k
    have hb' := hb _ (hnT r hr)
    have h0 : 0 ≤ S₀ := (norm_nonneg _).trans (hS₀ k)
    have h4 : 0 < ‖t r‖ := norm_pos_iff.2 (ht0 r hr)
    have h1 : ‖∑ m, (hepOp σ α S).eval (hepRoot m * (t r)⁻¹) * hepCoord σ α S q (t r) m‖ ≤
        3 * (K * (‖t r‖⁻¹) ^ 8 * S₀) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ m ∈ Finset.univ, ‖(hepOp σ α S).eval (hepRoot m * (t r)⁻¹) *
          hepCoord σ α S q (t r) m‖ ≤ K * (‖t r‖⁻¹) ^ 8 * S₀ := fun m _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (hb'.norm_op_le m) (hS₀ m) (norm_nonneg _) (by positivity)
      refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
      simp
    have h2 : (‖t r‖⁻¹) ^ 8 ≤ 256 * ((ρ + r) ^ 4)⁻¹ := by
      have h3 := pow_le_pow_left₀ (by linarith [hbd r hr] : 0 ≤ (ρ + r) / 4) (hn2 r hr) 4
      have h5 : 0 < (ρ + r) ^ 4 := pow_pos (hbd r hr) 4
      rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) h5]
      calc _ = 256 * ((ρ + r) / 4) ^ 4 := by ring
        _ ≤ 256 * (‖t r‖ ^ 2) ^ 4 := by gcongr
        _ = _ := by ring
    rw [neg_neg, norm_mul, norm_mul, norm_mul, hd]
    calc _ ≤ ‖(3 / 2 : ℂ)‖ * 1 * K * (3 * (K * (‖t r‖⁻¹) ^ 8 * S₀)) := by
          gcongr; exact hb'.norm_inv_le k 2
      _ ≤ 3 / 2 * 1 * K * (3 * (K * (256 * ((ρ + r) ^ 4)⁻¹) * S₀)) := by
          rw [show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]; gcongr
      _ = _ := by simp only [K₀]; ring
  · have h1 : K₀ / 3 * ((ρ + 0) ^ 3)⁻¹ ≤ 1 / 2 := by
      have h2 : ρ ≤ ρ ^ 3 := le_self_pow₀ hρ1 (by norm_num)
      rw [add_zero, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have h2 : 0 ≤ K₀ / 3 * ((ρ + R) ^ 3)⁻¹ := by positivity
    linarith
  · intro k r
    by_cases hk : k = 0
    · have : hepRoot 0 = 1 := rfl
      simp [e, hk, this]
    · simp [hk]
  · intro k
    by_cases hk : k = 0 <;> simp [hk]

/-! ### The directions of the segments -/

theorem sqrt_three_bounds : √3 ^ 2 = 3 ∧ 1.7 ≤ √3 ∧ √3 ≤ 1.74 :=
  ⟨Real.sq_sqrt (by norm_num), Real.le_sqrt_of_sq_le (by norm_num),
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

theorem hepRoot_re_im : ((hepRoot 1).re = -(1 / 2) ∧ (hepRoot 1).im = -(√3 / 2)) ∧
    (hepRoot 2).re = -(1 / 2) ∧ (hepRoot 2).im = √3 / 2 := by
  have h2 : hepRoot 2 = ⟨-(1 / 2), √3 / 2⟩ := by
    change hepOmega = _
    rw [hepOmega_eq]; apply Complex.ext <;> simp
  have h1 : hepRoot 1 = ⟨-(1 / 2), -(√3 / 2)⟩ := by
    change hepOmega ^ 2 = _
    have h3 : hepOmega = ⟨-(1 / 2), √3 / 2⟩ := h2
    rw [show hepOmega ^ 2 = -1 - hepOmega by linear_combination hepOmega_sum, h3]
    apply Complex.ext <;> simp
    norm_num
  rw [h1, h2]; simp

theorem hep_direction {a b : ℝ} (h : |b| ≤ 1 / 2) (ha : √3 / 2 ≤ a) (k : Fin 3) (hk : k ≠ 0) :
    1 ≤ (3 / 2 * (1 - hepRoot k) * (⟨a, b⟩ : ℂ)).re := by
  obtain ⟨s1, s2, s3⟩ := sqrt_three_bounds
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hepRoot_re_im
  have hb := abs_le.1 h
  have e : (3 / 2 * (1 - hepRoot k) * (⟨a, b⟩ : ℂ)).re =
      3 / 2 * ((1 - (hepRoot k).re) * a + (hepRoot k).im * b) := by
    rw [mul_assoc, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul, mul_re]
    simp
  rw [e]
  fin_cases k
  · exact absurd rfl hk
  · change 1 ≤ 3 / 2 * ((1 - (hepRoot 1).re) * a + (hepRoot 1).im * b)
    rw [h1, h2]; nlinarith
  · change 1 ≤ 3 / 2 * ((1 - (hepRoot 2).re) * a + (hepRoot 2).im * b)
    rw [h3, h4]; nlinarith

/-- The distance to the origin along a segment. -/
theorem hep_distance {x y a b r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (h : x ^ 2 + y ^ 2 = ρ ^ 2)
    (hab : a ^ 2 + b ^ 2 = 1) (hin : -(√3 * ρ) ≤ 2 * (x * a + y * b)) :
    (ρ + r) / 4 ≤ ‖(⟨x, y⟩ : ℂ) + r * (⟨a, b⟩ : ℂ)‖ := by
  obtain ⟨s1, s2, s3⟩ := sqrt_three_bounds
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have e : ‖(⟨x, y⟩ : ℂ) + r * (⟨a, b⟩ : ℂ)‖ ^ 2 = ρ ^ 2 + r ^ 2 + 2 * r * (x * a + y * b) := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul]
    linear_combination h + r ^ 2 * hab
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hin hr
  have h2 : r * ρ * √3 ≤ r * ρ * 1.74 := by gcongr
  nlinarith [sq_nonneg (ρ - r), mul_nonneg hr hρ]

/-! ### The estimate in the half plane -/

theorem tendsto_hepCoord (hS : S.coeff 0 = 1) {c : ℂ} {l : Filter ℝ} {f : ℝ → ℂ}
    (hf : Tendsto (fun x ↦ (f x)⁻¹) l (𝓝 0)) (hc : ∀ j : ℕ, Tendsto (fun x ↦ q j (f x)) l (𝓝 c)) :
    Tendsto (fun x ↦ hepCoord σ α S q (f x)) l (𝓝 (Pi.single 0 c)) := by
  have h1 := (continuousAt_inv_hepG0 (σ := σ) (α := α) hS).tendsto.comp hf
  have h2 : Tendsto (fun x ↦ fun j : Fin 3 ↦ q j (f x)) l (𝓝 fun _ ↦ c) :=
    tendsto_pi_nhds.2 fun j ↦ hc j
  have h3 := ((Continuous.matrix_mulVec continuous_fst continuous_snd :
    Continuous fun p : Matrix (Fin 3) (Fin 3) ℂ × (Fin 3 → ℂ) ↦ p.1 *ᵥ p.2).tendsto
      ((hepG0 σ α S 0)⁻¹, fun _ ↦ c)).comp (h1.prodMk_nhds h2)
  have h4 : (hepG0 σ α S 0)⁻¹ *ᵥ (fun _ ↦ c) = Pi.single 0 c := by
    have h5 : hepG0 σ α S 0 *ᵥ Pi.single 0 c = fun _ ↦ c := by
      ext j
      rw [Matrix.mulVec_single]
      change (1 : ℂ) ^ (j : ℕ) * (hepS σ α S j).eval (1 * 0) * c = c
      rw [mul_zero, hepS_eval_zero, hS, one_pow, one_mul, one_mul]
    rw [← h5, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.2 (isUnit_det_hepG0 hS)), Matrix.one_mulVec]
  simp only [h4] at h3
  exact h3

theorem exists_hepCoord_le (hS : IsHepSeries σ α 8 S) (hq : IsHepSystem σ α q slitPlane) {c : ℂ}
    (hc : ∀ j : ℕ, Tendsto (fun x : ℝ ↦ q j x) atTop (𝓝 c)) : ∃ C T : ℝ, 0 ≤ C ∧ 1 ≤ T ∧
    ∀ t : ℂ, 0 < t.re → T ≤ ‖t‖ → ∀ k,
      ‖hepCoord σ α S q t k - Pi.single (M := fun _ ↦ ℂ) 0 c k‖ ≤ C / ‖t‖ ^ 6 := by
  obtain ⟨C, T, hC, hT, hseg⟩ := exists_hepCoord_segment hS hq
  obtain ⟨s1, s2, s3⟩ := sqrt_three_bounds
  have hp0 : ∀ w d : ℂ, hepPath w d 0 = w ^ (1 / 2 : ℂ) := fun w d ↦ by simp [hepPath]
  -- the positive axis
  have stepA : ∀ x : ℝ, T ≤ x → ∀ k, ‖hepCoord σ α S q ((x : ℂ) ^ (1 / 2 : ℂ)) k -
      Pi.single (M := fun _ ↦ ℂ) 0 c k‖ ≤ C * ‖c‖ / x ^ 3 := by
    intro x hx k
    have hx0 : 0 < x := by linarith
    have hpath : ∀ R : ℝ, 0 ≤ R → hepPath x 1 R = ((√(x + R) : ℝ) : ℂ) := fun R hR ↦ by
      rw [hepPath, mul_one, ← ofReal_add, Real.sqrt_eq_rpow, ofReal_cpow (by linarith)]
      push_cast; rfl
    have h1 : Tendsto (fun R : ℝ ↦ √(x + R)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    have h2 := tendsto_hepCoord (σ := σ) (α := α) (q := q) (S := S) hS.zero (c := c)
      (f := fun R : ℝ ↦ ((√(x + R) : ℝ) : ℂ)) (l := atTop)
      (by
        have := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp h1)
        simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using this)
      fun j ↦ (hc j).comp h1
    have h3 : Tendsto (fun R : ℝ ↦ ‖hepCoord σ α S q ((√(x + R) : ℝ) : ℂ) - Pi.single 0 c‖) atTop
        (𝓝 0) := by
      have := (h2.sub_const (Pi.single 0 c)).norm
      simpa using this
    have h4 := (h3.add (((h3.const_add ‖c‖).const_mul C).div_const (x ^ 3)))
    rw [add_zero, zero_add] at h4
    refine ge_of_tendsto h4 ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    have h5 := hseg x 1 c R x
      ‖hepCoord σ α S q ((√(x + R) : ℝ) : ℂ) - Pi.single 0 c‖ hx hR norm_one
      (hep_direction (a := 1) (b := 0) (by simp)
      (by linarith)) (fun r hr ↦ ?_) (fun k ↦ ?_) k
    · rwa [hp0] at h5
    · have h6 : 0 < x + r := by linarith [hr.1]
      rw [mul_one, ← ofReal_add]
      refine ⟨ofReal_mem_slitPlane.2 h6, ?_⟩
      rw [norm_real, Real.norm_of_nonneg h6.le]; linarith
    · rw [hpath R hR]
      exact norm_le_pi_norm (hepCoord σ α S q ((√(x + R) : ℝ) : ℂ) - Pi.single 0 c) k
  -- one segment
  have step : ∀ (w d : ℂ) (R ρ D : ℝ), T ≤ ρ → 0 ≤ D → 0 ≤ R → ‖d‖ = 1 →
      (∀ k ≠ 0, 1 ≤ (3 / 2 * (1 - hepRoot k) * d).re) →
      (∀ r ∈ Icc 0 R, w + r * d ∈ slitPlane ∧ (ρ + r) / 4 ≤ ‖w + r * d‖) →
      (∀ k, ‖hepCoord σ α S q ((w + R * d) ^ (1 / 2 : ℂ)) k -
        Pi.single (M := fun _ ↦ ℂ) 0 c k‖ ≤ D / ρ ^ 3) →
      ∀ k, ‖hepCoord σ α S q (w ^ (1 / 2 : ℂ)) k - Pi.single (M := fun _ ↦ ℂ) 0 c k‖ ≤
        (D + C * (‖c‖ + D)) / ρ ^ 3 := by
    intro w d R ρ D hρ hD hR hd hdir hs hend k
    have h1 := hseg w d c R ρ (D / ρ ^ 3) hρ hR hd hdir hs hend k
    rw [hp0] at h1
    refine h1.trans ?_
    have h2 : 1 ≤ ρ ^ 3 := one_le_pow₀ (hT.trans hρ)
    have h3 : D / ρ ^ 3 ≤ D := div_le_self hD h2
    rw [add_div]
    gcongr
  set C₁ := C * ‖c‖
  have hC₁ : 0 ≤ C₁ := by positivity
  set C₂ := C₁ + C * (‖c‖ + C₁)
  have hC₂ : 0 ≤ C₂ := by positivity
  -- the right half plane
  have stepB : ∀ x y : ℝ, 0 ≤ x → T ≤ ‖(⟨x, y⟩ : ℂ)‖ → ∀ k,
      ‖hepCoord σ α S q ((⟨x, y⟩ : ℂ) ^ (1 / 2 : ℂ)) k - Pi.single (M := fun _ ↦ ℂ) 0 c k‖ ≤
        C₂ / ‖(⟨x, y⟩ : ℂ)‖ ^ 3 := by
    intro x y hx hw
    set ρ := ‖(⟨x, y⟩ : ℂ)‖
    have hρ0 : 0 < ρ := by linarith
    have hρ2 : x ^ 2 + y ^ 2 = ρ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_mk]; ring
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ : ∃ b : ℝ, b ^ 2 = 1 / 4 ∧ y * b = -(|y| / 2) ∧
        y + 2 * |y| * b = 0 ∧ |b| ≤ 1 / 2 := by
      rcases le_total 0 y with h | h
      · refine ⟨-(1 / 2), by norm_num, ?_, ?_, by rw [abs_neg]; norm_num⟩ <;>
          rw [abs_of_nonneg h] <;> ring
      · refine ⟨1 / 2, by norm_num, ?_, ?_, by norm_num⟩ <;> rw [abs_of_nonpos h] <;> ring
    have hy0 := abs_nonneg y
    have hyρ : |y| ≤ ρ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x]) hρ0.le
    have hd : (√3 / 2) ^ 2 + b ^ 2 = 1 := by rw [hb1, div_pow, s1]; norm_num
    have hd1 : ‖(⟨√3 / 2, b⟩ : ℂ)‖ = 1 := by
      have : ‖(⟨√3 / 2, b⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [← normSq_eq_norm_sq, normSq_mk]; linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    refine step _ ⟨√3 / 2, b⟩ (2 * |y|) ρ C₁ hw hC₁ (by positivity) hd1
      (hep_direction hb4 le_rfl) (fun r hr ↦ ⟨?_, ?_⟩) ?_
    · rw [mem_slitPlane_iff]
      simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul]
      rcases hx.lt_or_eq with h | h
      · left; have := hr.1; positivity
      · rcases hr.1.lt_or_eq with h' | h'
        · left; positivity
        · right
          rw [← h', zero_mul, add_zero]
          rintro rfl
          rw [← h] at hρ2
          have := pow_pos hρ0 2
          linarith
    · refine hep_distance hr.1 hρ0.le hρ2 hd ?_
      rw [hb2]; nlinarith
    · have e : (⟨x, y⟩ : ℂ) + ((2 * |y| : ℝ) : ℂ) * ⟨√3 / 2, b⟩ = ((x + √3 * |y| : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [add_re, re_ofReal_mul, ofReal_re]; ring
        · rw [add_im, im_ofReal_mul, ofReal_im]; exact hb3
      have h1 : ρ ≤ x + √3 * |y| := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [← hρ2, ← sq_abs y]
        nlinarith [mul_nonneg hx (mul_nonneg (Real.sqrt_nonneg 3) hy0), sq_nonneg |y|]
      rw [e]
      intro k
      refine (stepA _ (hw.trans h1) k).trans ?_
      gcongr
  set C₃ := 64 * C₂ + C * (‖c‖ + 64 * C₂)
  have hC₃ : 0 ≤ C₃ := by positivity
  -- the left half plane
  have stepC : ∀ x y : ℝ, x < 0 → y ≠ 0 → 4 * T ≤ ‖(⟨x, y⟩ : ℂ)‖ → ∀ k,
      ‖hepCoord σ α S q ((⟨x, y⟩ : ℂ) ^ (1 / 2 : ℂ)) k - Pi.single (M := fun _ ↦ ℂ) 0 c k‖ ≤
        C₃ / ‖(⟨x, y⟩ : ℂ)‖ ^ 3 := by
    intro x y hx hy hw
    set ρ := ‖(⟨x, y⟩ : ℂ)‖
    have hρ0 : 0 < ρ := by linarith
    have hρ2 : x ^ 2 + y ^ 2 = ρ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_mk]; ring
    obtain ⟨b, hb1, hb2, hb4⟩ : ∃ b : ℝ, b ^ 2 = 1 / 4 ∧ y * b = |y| / 2 ∧ |b| ≤ 1 / 2 := by
      rcases le_total 0 y with h | h
      · refine ⟨1 / 2, by norm_num, ?_, by norm_num⟩
        rw [abs_of_nonneg h]; ring
      · refine ⟨-(1 / 2), by norm_num, ?_, by rw [abs_neg]; norm_num⟩
        rw [abs_of_nonpos h]; ring
    have hy0 := abs_pos.2 hy
    have hxρ : -ρ ≤ x := (abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) hρ0.le)).1
    have hd : (√3 / 2) ^ 2 + b ^ 2 = 1 := by rw [hb1, div_pow, s1]; norm_num
    have hd1 : ‖(⟨√3 / 2, b⟩ : ℂ)‖ = 1 := by
      have : ‖(⟨√3 / 2, b⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [← normSq_eq_norm_sq, normSq_mk]; linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    have h3 : (0 : ℝ) < √3 := by linarith
    set R := -(2 * x) / √3
    have hR : 0 ≤ R := div_nonneg (by linarith) h3.le
    have hdist : ∀ r : ℝ, 0 ≤ r →
        (ρ + r) / 4 ≤ ‖(⟨x, y⟩ : ℂ) + r * (⟨√3 / 2, b⟩ : ℂ)‖ := fun r hr ↦ by
      refine hep_distance hr hρ0.le hρ2 hd ?_
      rw [hb2]; nlinarith
    refine step _ ⟨√3 / 2, b⟩ R ρ (64 * C₂) (by linarith) (by positivity) hR hd1
      (hep_direction hb4 le_rfl) (fun r hr ↦ ⟨?_, hdist r hr.1⟩) ?_
    · rw [mem_slitPlane_iff]
      right
      rw [add_im, im_ofReal_mul]
      intro h
      have h4 : y * (y + r * b) = y ^ 2 + r * (|y| / 2) := by rw [← hb2]; ring
      have h5 : 0 < y ^ 2 := by positivity
      have h6 : 0 ≤ r * (|y| / 2) := mul_nonneg hr.1 (by positivity)
      change y + r * b = 0 at h
      rw [h, mul_zero] at h4
      linarith
    · have e : (⟨x, y⟩ : ℂ) + (R : ℂ) * ⟨√3 / 2, b⟩ = ⟨0, y + R * b⟩ := by
        apply Complex.ext
        · rw [add_re, re_ofReal_mul]
          change x + R * (√3 / 2) = 0
          simp only [R]; field_simp; ring
        · rw [add_im, im_ofReal_mul]
      have h1 := hdist R hR
      rw [e] at h1 ⊢
      have h2 : ρ / 4 ≤ ‖(⟨0, y + R * b⟩ : ℂ)‖ := by linarith
      intro k
      refine (stepB 0 _ le_rfl (by linarith) k).trans ?_
      calc _ ≤ C₂ / (ρ / 4) ^ 3 := by gcongr
        _ = _ := by field_simp; norm_num
  have hC₂₃ : C₂ ≤ C₃ := by
    have : 0 ≤ C * (‖c‖ + 64 * C₂) := by positivity
    simp only [C₃]; linarith
  refine ⟨C₃, 4 * T, hC₃, by linarith, fun t ht htn k ↦ ?_⟩
  have h1 := cpow_half_of_re_pos ht
  have h2 : ‖t ^ 2‖ = ‖t‖ ^ 2 := norm_pow t 2
  have h3 : 4 * T ≤ ‖t ^ 2‖ := by rw [h2]; nlinarith
  have h4 : t ^ 2 = ⟨(t ^ 2).re, (t ^ 2).im⟩ := rfl
  have h5 : C₃ / ‖t‖ ^ 6 = C₃ / ‖t ^ 2‖ ^ 3 := by rw [h2]; ring
  rw [h5]
  rcases le_or_gt 0 (t ^ 2).re with h6 | h6
  · have h7 := stepB _ (t ^ 2).im h6 (by rw [← h4]; linarith) k
    rw [← h4, h1] at h7
    exact h7.trans (by gcongr)
  · have h8 : (t ^ 2).im ≠ 0 := by
      intro h9
      have h10 : t.im = 0 := by
        have : (t ^ 2).im = 2 * t.re * t.im := by rw [sq, mul_im]; ring
        rw [this] at h9
        rcases mul_eq_zero.1 h9 with h | h
        · linarith
        · exact h
      have h11 : (t ^ 2).re = t.re ^ 2 - t.im ^ 2 := by rw [sq, mul_re]; ring
      rw [h10] at h11; nlinarith [sq_nonneg t.re]
    have h7 := stepC _ _ h6 h8 (by rw [← h4]; exact h3) k
    rwa [← h4, h1] at h7

/-- **The expansion of a solution in the half plane.** -/
theorem IsHepSystem.exists_norm_sub_le (hS : IsHepSeries σ α 8 S)
    (hq : IsHepSystem σ α q slitPlane) {c : ℂ}
    (hc : ∀ j : ℕ, Tendsto (fun x : ℝ ↦ q j x) atTop (𝓝 c)) : ∃ C T : ℝ, 0 ≤ C ∧ 1 ≤ T ∧
    ∀ t : ℂ, 0 < t.re → T ≤ ‖t‖ → ∀ j : Fin 3,
      ‖q j t - c * (hepS σ α S j).eval t⁻¹‖ ≤ C / ‖t‖ ^ 6 := by
  obtain ⟨C, T, hC, hT, h⟩ := exists_hepCoord_le hS hq hc
  obtain ⟨K, T', hK, hT', hb⟩ := exists_hepBounds hS
  refine ⟨3 * (K * C), max T T', by positivity, hT.trans (le_max_left _ _), fun t ht htn j ↦ ?_⟩
  have h1 := h t ht ((le_max_left _ _).trans htn)
  have h2 := hb t ((le_max_right _ _).trans htn)
  have h3 := hepG0_mulVec_coord (q := q) h2.det_ne j
  have h4 : q j t - c * (hepS σ α S j).eval t⁻¹ = ∑ k, hepG0 σ α S t⁻¹ j k *
      (hepCoord σ α S q t k - Pi.single (M := fun _ ↦ ℂ) 0 c k) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← h3]
    congr 1
    rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (by simp), Pi.single_eq_same]
    change _ = (1 : ℂ) ^ (j : ℕ) * (hepS σ α S j).eval (1 * t⁻¹) * c
    rw [one_pow, one_mul, one_mul, mul_comm]
  rw [h4]
  refine (norm_sum_le _ _).trans ?_
  have h5 : ∀ k ∈ Finset.univ, ‖hepG0 σ α S t⁻¹ j k *
      (hepCoord σ α S q t k - Pi.single (M := fun _ ↦ ℂ) 0 c k)‖ ≤ K * (C / ‖t‖ ^ 6) :=
    fun k _ ↦ by
      rw [norm_mul]
      exact mul_le_mul (h2.norm_le j k) (h1 k) (norm_nonneg _) hK
  refine (Finset.sum_le_card_nsmul _ _ _ h5).trans (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end RiemannHilbert
