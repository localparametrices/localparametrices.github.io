module

public import Mathlib.Analysis.Analytic.Binomial
public import LocalParametrices.RiemannHilbert.LaxFamily

/-!
# Expansions under a shift of the variable

If `W ξ * ξ ^ κ` has an expansion at infinity, slightly beyond a sector, then so has
`W (ξ + s) * ξ ^ κ` in the sector, locally uniformly in `s` (`isBigO_shift`). The power is written
with an arbitrary logarithm of `ξ`, so that the cut plays no role.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics

namespace RiemannHilbert

/-- The binomial expansion with three terms. -/
theorem one_add_cpow_isBigO (a : ℂ) :
    (fun y : ℂ ↦ (1 + y) ^ a - (1 + a * y + a * (a - 1) / 2 * y ^ 2)) =O[𝓝 0] fun y ↦ y ^ 3 := by
  have h := (one_add_cpow_hasFPowerSeriesAt_zero (a := a)).isBigO_sub_partialSum_pow 3
  refine IsBigO.of_norm_right (h.congr (fun y ↦ ?_) fun y ↦ (norm_pow _ _).symm)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose a 2
  simp only [descPochhammer_succ_right, descPochhammer_zero, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, Polynomial.smeval_one]
    at h2
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, binomialSeries] at h2 ⊢
  linear_combination -(y ^ 2 / 2) * h2

theorem one_add_cpow_isBigO_two (a : ℂ) :
    (fun y : ℂ ↦ (1 + y) ^ a - (1 + a * y)) =O[𝓝 0] fun y ↦ y ^ 2 := by
  have h1 : (fun y : ℂ ↦ y ^ 3) =O[𝓝 0] fun y ↦ y ^ 2 :=
    (isLittleO_pow_pow (by norm_num : 2 < 3)).isBigO
  refine (((one_add_cpow_isBigO a).trans h1).add
    ((isBigO_refl (fun y : ℂ ↦ y ^ 2) _).const_mul_left (a * (a - 1) / 2))).congr_left fun y ↦ ?_
  ring

theorem one_add_cpow_isBigO_one (a : ℂ) :
    (fun y : ℂ ↦ (1 + y) ^ a - 1) =O[𝓝 0] fun y ↦ y := by
  have h1 : (fun y : ℂ ↦ y ^ 2) =O[𝓝 0] fun y ↦ y := by
    simpa using (isLittleO_pow_pow (𝕜 := ℂ) (by norm_num : 1 < 2)).isBigO
  refine (((one_add_cpow_isBigO_two a).trans h1).add
    ((isBigO_refl (fun y : ℂ ↦ y) _).const_mul_left a)).congr_left fun y ↦ ?_
  ring

variable {W : ℂ → ℂ} {κ A₀ A₁ A₂ : ℂ} {γ b δ C : ℝ}

/-- **Expansion of a shifted function.** -/
theorem isBigO_shift (hδ : 0 < δ) (h : ∀ ξ ℓ : ℂ, exp ℓ = ξ → 1 ≤ ‖ξ‖ → |γ + ℓ.im| ≤ b + δ →
      ‖W ξ * exp (ℓ * κ) - (A₀ + A₁ * ξ⁻¹ + A₂ * (ξ ^ 2)⁻¹)‖ ≤ C * (‖ξ‖ ^ 3)⁻¹)
    {S : Set ℂ} (hS : ∀ z ∈ S, |γ + arg z| ≤ b) (s₀ : ℂ) :
    (fun q : ℂ × ℂ ↦ W (q.2 + q.1) * exp (log q.2 * κ) - (A₀ + (A₁ - κ * q.1 * A₀) * q.2⁻¹ +
      (A₂ - (κ + 1) * q.1 * A₁ + κ * (κ + 1) / 2 * q.1 ^ 2 * A₀) * (q.2 ^ 2)⁻¹))
      =O[𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 S)] fun q ↦ (‖q.2‖ ^ 3)⁻¹ := by
  set F := 𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 S)
  have hξ : Tendsto (fun q : ℂ × ℂ ↦ q.2) F (cobounded ℂ) := tendsto_snd.mono_right inf_le_left
  have hs : Tendsto (fun q : ℂ × ℂ ↦ q.1) F (𝓝 s₀) := tendsto_fst
  have hx : Tendsto (fun q : ℂ × ℂ ↦ q.2⁻¹) F (𝓝 0) := tendsto_inv₀_cobounded.comp hξ
  have hy : Tendsto (fun q : ℂ × ℂ ↦ q.1 * q.2⁻¹) F (𝓝 0) := by simpa using hs.mul hx
  have hyx : (fun q : ℂ × ℂ ↦ q.1 * q.2⁻¹) =O[F] fun q ↦ q.2⁻¹ := by
    simpa using (hs.isBigO_one ℂ).mul (isBigO_refl (fun q : ℂ × ℂ ↦ q.2⁻¹) F)
  have hxr : (fun q : ℂ × ℂ ↦ q.2⁻¹) =O[F] fun q ↦ q.2⁻¹ := isBigO_refl _ _
  -- the three expansions of the powers of `1 + y`
  have t0 : (fun q : ℂ × ℂ ↦ (1 + q.1 * q.2⁻¹) ^ (-κ) - (1 + -κ * (q.1 * q.2⁻¹) +
      -κ * (-κ - 1) / 2 * (q.1 * q.2⁻¹) ^ 2)) =O[F] fun q ↦ q.2⁻¹ ^ 3 :=
    ((one_add_cpow_isBigO (-κ)).comp_tendsto hy).trans (hyx.pow 3)
  have t1 : (fun q : ℂ × ℂ ↦ (1 + q.1 * q.2⁻¹) ^ (-κ - 1) - (1 + (-κ - 1) * (q.1 * q.2⁻¹)))
      =O[F] fun q ↦ q.2⁻¹ ^ 2 :=
    ((one_add_cpow_isBigO_two (-κ - 1)).comp_tendsto hy).trans (hyx.pow 2)
  have t2 : (fun q : ℂ × ℂ ↦ (1 + q.1 * q.2⁻¹) ^ (-κ - 2) - 1) =O[F] fun q ↦ q.2⁻¹ :=
    ((one_add_cpow_isBigO_one (-κ - 2)).comp_tendsto hy).trans hyx
  have t3 : (fun q : ℂ × ℂ ↦ (1 + q.1 * q.2⁻¹) ^ (-κ)) =O[F] fun _ ↦ (1 : ℂ) := by
    have h1 : Tendsto (fun q : ℂ × ℂ ↦ (1 + q.1 * q.2⁻¹) ^ (-κ)) F (𝓝 1) := by
      have h2 : Tendsto (fun q : ℂ × ℂ ↦ 1 + q.1 * q.2⁻¹) F (𝓝 1) := by simpa using hy.const_add 1
      simpa using h2.cpow (tendsto_const_nhds (x := -κ)) (Or.inl (by simp))
    exact h1.isBigO_one ℂ
  -- the error term
  have harg : ∀ᶠ q in F, |arg (1 + q.1 * q.2⁻¹)| ≤ δ := by
    have h2 : Tendsto (fun q : ℂ × ℂ ↦ 1 + q.1 * q.2⁻¹) F (𝓝 1) := by simpa using hy.const_add 1
    have h3 := ((continuousAt_arg one_mem_slitPlane).tendsto.comp h2).abs
    rw [arg_one, abs_zero] at h3
    exact (h3.eventually (gt_mem_nhds hδ)).mono fun q hq ↦ le_of_lt hq
  have hbig : ∀ᶠ q in F, 2 ≤ ‖q.2‖ :=
    (tendsto_norm_cobounded_atTop.comp hξ).eventually_ge_atTop 2
  have hyn : ∀ᶠ q in F, ‖q.1 * q.2⁻¹‖ < 1 / 2 := by
    have := hy.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hSe : ∀ᶠ q : ℂ × ℂ in F, q.2 ∈ S :=
    (tendsto_snd.mono_right inf_le_right).eventually (mem_principal_self S)
  have hrel : ∀ᶠ q in F, q.2 ≠ 0 ∧ 1 + q.1 * q.2⁻¹ ≠ 0 ∧
      q.2 + q.1 = q.2 * (1 + q.1 * q.2⁻¹) := by
    filter_upwards [hbig, hyn] with q h1 h2
    have h0 : q.2 ≠ 0 := norm_pos_iff.1 (by linarith)
    refine ⟨h0, fun h3 ↦ ?_, by field_simp⟩
    have h4 : q.1 * q.2⁻¹ = -1 := by linear_combination h3
    rw [h4] at h2; norm_num at h2
  let ℓ : ℂ × ℂ → ℂ := fun q ↦ log q.2 + log (1 + q.1 * q.2⁻¹)
  have he : (fun q : ℂ × ℂ ↦ W (q.2 + q.1) * exp (ℓ q * κ) -
      (A₀ + A₁ * (q.2 + q.1)⁻¹ + A₂ * ((q.2 + q.1) ^ 2)⁻¹)) =O[F] fun q ↦ q.2⁻¹ ^ 3 := by
    refine .of_bound (|C| * 8) ?_
    filter_upwards [harg, hbig, hyn, hSe, hrel] with q h1 h2 h3 h4 ⟨h5, h6, h7⟩
    have h8 : ‖q.2‖ / 2 ≤ ‖q.2 + q.1‖ := by
      rw [h7, norm_mul]
      have h9 : 1 / 2 ≤ ‖1 + q.1 * q.2⁻¹‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-(q.1 * q.2⁻¹))
        rw [norm_one, norm_neg, sub_neg_eq_add] at this
        linarith
      nlinarith [norm_nonneg q.2]
    have h10 : exp (ℓ q) = q.2 + q.1 := by rw [exp_add, exp_log h5, exp_log h6, h7]
    have h11 : |γ + (ℓ q).im| ≤ b + δ := by
      have h12 := hS _ h4
      have e : γ + (ℓ q).im = (γ + arg q.2) + arg (1 + q.1 * q.2⁻¹) := by
        change γ + (log q.2 + log (1 + q.1 * q.2⁻¹)).im = _
        rw [add_im, log_im, log_im]; ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add h12 h1)
    refine (h _ _ h10 (by linarith) h11).trans ?_
    have h13 : (‖q.2 + q.1‖ ^ 3)⁻¹ ≤ 8 * ‖q.2⁻¹ ^ 3‖ := by
      rw [norm_pow, norm_inv]
      calc _ ≤ ((‖q.2‖ / 2) ^ 3)⁻¹ := by
            have : 0 < ‖q.2‖ / 2 := by linarith
            gcongr
        _ = _ := by field_simp; norm_num
    calc _ ≤ |C| * (‖q.2 + q.1‖ ^ 3)⁻¹ := by gcongr; exact le_abs_self C
      _ ≤ _ := by rw [mul_assoc]; gcongr
  -- the sum
  have hsum := ((t0.const_mul_left A₀).add (((hxr.mul t1).congr_right fun q ↦
    (pow_succ' _ _).symm).const_mul_left A₁)).add ((((hxr.pow 2).mul t2).congr_right fun q ↦
    (pow_succ _ _).symm).const_mul_left A₂) |>.add ((he.mul t3).congr_right fun q ↦ mul_one _)
  refine IsBigO.trans (hsum.congr' ?_ .rfl) (.of_bound 1 (.of_forall fun q ↦ by
    rw [norm_pow, norm_inv, one_mul, norm_inv, norm_pow, norm_norm, inv_pow]))
  filter_upwards [hrel] with q ⟨h5, h6, h7⟩
  have e1 : exp (ℓ q * κ) * (1 + q.1 * q.2⁻¹) ^ (-κ) = exp (log q.2 * κ) := by
    rw [cpow_def_of_ne_zero h6, ← exp_add]; congr 1; ring
  have e2 : (1 + q.1 * q.2⁻¹) ^ (-κ - 1) = (1 + q.1 * q.2⁻¹) ^ (-κ) * (1 + q.1 * q.2⁻¹)⁻¹ := by
    rw [cpow_sub _ _ h6, cpow_one, div_eq_mul_inv]
  have e3 : (1 + q.1 * q.2⁻¹) ^ (-κ - 2) =
      (1 + q.1 * q.2⁻¹) ^ (-κ) * ((1 + q.1 * q.2⁻¹) ^ 2)⁻¹ := by
    rw [cpow_sub _ _ h6, cpow_ofNat, div_eq_mul_inv]
  have e4 : (q.2 + q.1)⁻¹ = q.2⁻¹ * (1 + q.1 * q.2⁻¹)⁻¹ := by rw [h7, mul_inv]
  have e5 : ((q.2 + q.1) ^ 2)⁻¹ = q.2⁻¹ ^ 2 * ((1 + q.1 * q.2⁻¹) ^ 2)⁻¹ := by
    rw [h7, mul_pow, mul_inv, inv_pow]
  rw [e2, e3, e4, e5, ← e1, ← inv_pow]
  ring

/-- Bounds which hold in each of finitely many sets hold in their union. -/
theorem isBigO_of_cover {α E : Type*} [NormedAddCommGroup E] {ι : Type*} [Finite ι]
    {F : Filter α} {f : α → E} {g : α → ℝ} {S : ι → Set α} (h : ∀ k, f =O[F ⊓ 𝓟 (S k)] g)
    (hc : ∀ᶠ x in F, ∃ k, x ∈ S k) : f =O[F] g := by
  have := Fintype.ofFinite ι
  choose C hC using fun k ↦ (h k).bound
  refine .of_bound (∑ k, |C k|) ?_
  have h1 := eventually_all.2 fun k ↦ eventually_inf_principal.1 (hC k)
  filter_upwards [h1, hc] with x hx ⟨k, hk⟩
  refine (hx k hk).trans ?_
  gcongr
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |C k|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))

end RiemannHilbert
