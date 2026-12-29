module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Decay of the solutions of a linear system along a ray

A solution of a linear system on a half line, with growing modes `u k` and one neutral mode `a`,
whose coupling is small at infinity, is as small as the inhomogeneous term as soon as it tends to
zero. No solution has to be constructed: this is an a priori estimate.

* `norm_le_of_tail`: a function which tends to zero is bounded by the tail of its derivative.
* `exists_tail_estimate`: the estimate for the system.
-/

@[expose] public section

open Filter Topology Set

namespace RiemannHilbert

theorem norm_le_of_tail {f f' : ℝ → ℂ} {B B' : ℝ → ℝ} {r₀ : ℝ}
    (hf : ∀ r, r₀ ≤ r → HasDerivAt f (f' r) r) (hB : ∀ r, r₀ ≤ r → HasDerivAt B (B' r) r)
    (hb : ∀ r, r₀ ≤ r → ‖f' r‖ ≤ -B' r) (hf0 : Tendsto f atTop (𝓝 0))
    (hB0 : Tendsto B atTop (𝓝 0)) : ‖f r₀‖ ≤ B r₀ := by
  have h1 : ∀ x, r₀ ≤ x → ‖f x - f r₀‖ ≤ B r₀ - B x := fun x hx ↦
    image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun x ↦ f x - f r₀) (f' := f')
      (B := fun x ↦ B r₀ - B x) (B' := fun x ↦ -B' x) (a := r₀) (b := x)
      (fun y hy ↦ ((hf y hy.1).sub_const _).continuousAt.continuousWithinAt)
      (fun y hy ↦ ((hf y hy.1).sub_const _).hasDerivWithinAt) (by simp)
      (fun y hy ↦ ((hB y hy.1).const_sub _).continuousAt.continuousWithinAt)
      (fun y hy ↦ ((hB y hy.1).const_sub _).hasDerivWithinAt) (fun y hy ↦ hb y hy.1) ⟨hx, le_rfl⟩
  have h2 := le_of_tendsto_of_tendsto ((hf0.sub_const (f r₀)).norm) (hB0.const_sub (B r₀))
    (by filter_upwards [eventually_ge_atTop r₀] with x hx using h1 x hx)
  simpa using h2

variable {κ : Type*}

/-- One step of the estimate: a bound `S` on the half line improves to `c (S / T + T ^ (-N))`. -/
private theorem tail_step {β K η : ℝ} (hβ : 0 ≤ β) (hK : 0 ≤ K) (hη : 0 < η) {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 1 ≤ T) {a a' : ℝ → ℂ} {u g : κ → ℝ → ℂ} {μ : κ → ℂ} (hμ : ∀ k, η ≤ (μ k).re)
    (ha : ∀ r, 0 ≤ r → HasDerivAt a (a' r) r)
    (hu : ∀ k r, 0 ≤ r → HasDerivAt (u k) (μ k * u k r + g k r) r)
    (hg : ∀ r, 0 ≤ r → ∀ S, ‖a r‖ ≤ S → (∀ k, ‖u k r‖ ≤ S) → ∀ k,
      ‖g k r‖ ≤ β / (T + r) * S + K / (T + r) ^ (N + 1))
    (ha' : ∀ r, 0 ≤ r → ∀ S U, ‖a r‖ ≤ S → (∀ k, ‖u k r‖ ≤ U) → U ≤ S →
      ‖a' r‖ ≤ β / (T + r) * U + β / (T + r) ^ 2 * S + K / (T + r) ^ (N + 1))
    (ha0 : Tendsto a atTop (𝓝 0)) (hu0 : ∀ k, Tendsto (u k) atTop (𝓝 0)) {S : ℝ}
    (h1 : ∀ r, 0 ≤ r → ‖a r‖ ≤ S) (h2 : ∀ r, 0 ≤ r → ∀ k, ‖u k r‖ ≤ S) :
    ∀ r, 0 ≤ r → ‖a r‖ ≤ (β + K) * (1 + (β + K) / η + 1 / η) * (S / T + 1 / T ^ N) ∧
      ∀ k, ‖u k r‖ ≤ (β + K) * (1 + (β + K) / η + 1 / η) * (S / T + 1 / T ^ N) := by
  have hS : 0 ≤ S := (norm_nonneg _).trans (h1 0 le_rfl)
  -- the growing modes
  have h3 : ∀ r, 0 ≤ r → ∀ k,
      ‖u k r‖ ≤ (β / (T + r) * S + K / (T + r) ^ (N + 1)) / η := by
    intro r₀ hr₀ k
    set G := β / (T + r₀) * S + K / (T + r₀) ^ (N + 1)
    have hG : 0 ≤ G := by positivity
    set m := (μ k).re
    have hm : 0 < m := hη.trans_le (hμ k)
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-(m * r))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hm)
    have hn : ∀ r : ℝ, ‖Complex.exp (-(μ k * r))‖ = Real.exp (-(m * r)) := fun r ↦ by
      rw [Complex.norm_exp]; simp [m]
    have h4 := norm_le_of_tail (r₀ := r₀) (f := fun r : ℝ ↦ Complex.exp (-(μ k * r)) * u k r)
      (f' := fun r ↦ Complex.exp (-(μ k * r)) * g k r)
      (B := fun r ↦ G / m * Real.exp (-(m * r))) (B' := fun r ↦ -(G * Real.exp (-(m * r))))
      (fun r hr ↦ ?_) (fun r _ ↦ ?_) (fun r hr ↦ ?_) ?_ (by simpa using hexp.const_mul (G / m))
    · rw [norm_mul, hn, mul_comm] at h4
      have h5 := le_of_mul_le_mul_right h4 (Real.exp_pos _)
      exact h5.trans (div_le_div_of_nonneg_left hG hη (hμ k))
    · have h5 := ((((hasDerivAt_id r).ofReal_comp).const_mul (μ k)).neg.cexp).mul
        (hu k r (hr₀.trans hr))
      refine h5.congr_deriv ?_
      simp only [id, Pi.neg_apply, Complex.ofReal_one]; ring
    · have h5 := (((hasDerivAt_id r).const_mul m).neg.exp).const_mul (G / m)
      refine h5.congr_deriv ?_
      simp only [id, Pi.neg_apply]; field_simp
    · rw [norm_mul, hn, neg_neg, mul_comm]
      have hr' := hr₀.trans hr
      refine mul_le_mul_of_nonneg_right ((hg r hr' S (h1 r hr') (h2 r hr') k).trans ?_)
        (Real.exp_nonneg _)
      have : 0 < T + r₀ := by linarith
      simp only [G]
      gcongr
    · refine squeeze_zero_norm' (a := fun r ↦ ‖u k r‖) ?_ (by simpa using (hu0 k).norm)
      filter_upwards [eventually_ge_atTop 0] with r hr
      rw [norm_mul, hn]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))
  -- the neutral mode
  set c := (β + K) * (1 + (β + K) / η + 1 / η)
  have hc : 0 ≤ c := by positivity
  have hc1 : β * (β / η) + β ≤ c := by
    have : c = β * (β / η) + β + (K + (β * K + K * β + K * K) / η + (β + K) / η) := by
      simp only [c]; ring
    rw [this]; exact le_add_of_nonneg_right (by positivity)
  have hc2 : β * (K / η) + K ≤ c := by
    have : c = β * (K / η) + K + (β + (β * β + K * β + K * K) / η + (β + K) / η) := by
      simp only [c]; ring
    rw [this]; exact le_add_of_nonneg_right (by positivity)
  have hc3 : (β + K) / η ≤ c := by
    have : c = (β + K) / η + (β + K) * (1 + (β + K) / η) := by simp only [c]; ring
    rw [this]; exact le_add_of_nonneg_right (by positivity)
  have hshift : Tendsto (fun r : ℝ ↦ T + r) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have h4 : ∀ r, 0 ≤ r → ‖a r‖ ≤ c * (S / (T + r) + 1 / (T + r) ^ N) := by
    intro r₀ hr₀
    have h5 := norm_le_of_tail (r₀ := r₀) (f := a) (f' := a')
      (B := fun r ↦ c * (S * (T + r)⁻¹ + ((T + r) ^ N)⁻¹))
      (B' := fun r ↦ c * (S * (-1 / (T + r) ^ 2) +
        -(N * (T + r) ^ (N - 1)) / ((T + r) ^ N) ^ 2))
      (fun r hr ↦ ha r (hr₀.trans hr)) (fun r hr ↦ ?_) (fun r hr ↦ ?_) ha0 ?_
    · simpa [div_eq_mul_inv] using h5
    · have hp : 0 < T + r := by linarith
      have h6 := (hasDerivAt_id r).const_add T
      have h7 := ((h6.inv hp.ne').const_mul S).add ((h6.pow N).inv (pow_pos hp N).ne')
      refine (h7.const_mul c).congr_deriv ?_
      simp
    · have hr' := hr₀.trans hr
      have hp : 1 ≤ T + r := by linarith
      have hp0 : 0 < T + r := by linarith
      set P := (β / (T + r) * S + K / (T + r) ^ (N + 1)) / η
      have h6 := ha' r hr' S (min S P) (h1 r hr') (fun k ↦ le_min (h2 r hr' k) (h3 r hr' k))
        (min_le_left _ _)
      have h7 : β / (T + r) * min S P ≤ β / (T + r) * P := by
        gcongr; exact min_le_right _ _
      refine (h6.trans (add_le_add_left (add_le_add_left h7 _) _)).trans ?_
      have h8 : (N * (T + r) ^ (N - 1)) / ((T + r) ^ N) ^ 2 = N / (T + r) ^ (N + 1) := by
        obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
        rw [Nat.succ_sub_one]
        generalize T + r = p at hp0
        rw [div_eq_div_iff (by positivity) (by positivity), Nat.succ_eq_add_one]
        ring
      have h9 : β / (T + r) * P + β / (T + r) ^ 2 * S + K / (T + r) ^ (N + 1) ≤
          (β * (β / η) + β) * (S / (T + r) ^ 2) + (β * (K / η) + K) * (1 / (T + r) ^ (N + 1)) := by
        have h10 : β / (T + r) * P = β * (β / η) * (S / (T + r) ^ 2) +
            β * (K / η) * (1 / (T + r) ^ (N + 1)) * (1 / (T + r)) := by
          simp only [P]; field_simp
        have h11 : 1 / (T + r) ≤ 1 := by rw [div_le_one hp0]; exact hp
        have h12 := mul_le_of_le_one_right
          (show 0 ≤ β * (K / η) * (1 / (T + r) ^ (N + 1)) by positivity) h11
        rw [h10]
        have h13 : β / (T + r) ^ 2 * S = β * (S / (T + r) ^ 2) := by ring
        have h14 : K / (T + r) ^ (N + 1) = K * (1 / (T + r) ^ (N + 1)) := by ring
        rw [h13, h14]
        linarith
      refine h9.trans ?_
      rw [neg_div (((T + r) ^ N) ^ 2) (N * (T + r) ^ (N - 1)), h8]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      calc _ ≤ c * (S / (T + r) ^ 2) + c * (N / (T + r) ^ (N + 1)) := by gcongr
        _ = _ := by ring
    · have h6 : Tendsto (fun r ↦ (T + r)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hshift
      have h7 : Tendsto (fun r ↦ ((T + r) ^ N)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hN.ne').comp hshift)
      simpa using ((h6.const_mul S).add h7).const_mul c
  have h5 : ∀ r, 0 ≤ r → S / (T + r) + 1 / (T + r) ^ N ≤ S / T + 1 / T ^ N := fun r hr ↦ by
    have : 0 < T := by linarith
    gcongr <;> linarith
  refine fun r hr ↦ ⟨(h4 r hr).trans (mul_le_mul_of_nonneg_left (h5 r hr) hc), fun k ↦
    (h3 r hr k).trans ?_⟩
  have hp : 1 ≤ T + r := by linarith
  have hp0 : 0 < T + r := by linarith
  have h6 : K / (T + r) ^ (N + 1) ≤ K * (1 / (T + r) ^ N) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left hK (by positivity) (pow_le_pow_right₀ hp N.le_succ)
  calc _ ≤ (β * (S / (T + r)) + K * (1 / (T + r) ^ N)) / η := by
        refine div_le_div_of_nonneg_right (add_le_add (le_of_eq (by ring)) h6) hη.le
    _ ≤ ((β + K) * (S / (T + r) + 1 / (T + r) ^ N)) / η := by
        gcongr
        have h7 : 0 ≤ β * (1 / (T + r) ^ N) := by positivity
        have h8 : 0 ≤ K * (S / (T + r)) := by positivity
        linarith
    _ = (β + K) / η * (S / (T + r) + 1 / (T + r) ^ N) := by ring
    _ ≤ c * (S / T + 1 / T ^ N) :=
        mul_le_mul hc3 (h5 r hr) (by positivity) hc

/-- **The a priori estimate.** The solutions of the system which tend to zero are `O (T ^ (-N))`,
with a constant which only depends on the bounds of the coefficients. -/
theorem exists_tail_estimate [Finite κ] {β K η : ℝ} (hβ : 0 ≤ β) (hK : 0 ≤ K) (hη : 0 < η) {N : ℕ}
    (hN : 0 < N) : ∃ C T₀ : ℝ, 0 ≤ C ∧ 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    ∀ (a a' : ℝ → ℂ) (u g : κ → ℝ → ℂ) (μ : κ → ℂ), (∀ k, η ≤ (μ k).re) →
    (∀ r, 0 ≤ r → HasDerivAt a (a' r) r) →
    (∀ k r, 0 ≤ r → HasDerivAt (u k) (μ k * u k r + g k r) r) →
    (∀ r, 0 ≤ r → ∀ S, ‖a r‖ ≤ S → (∀ k, ‖u k r‖ ≤ S) → ∀ k,
      ‖g k r‖ ≤ β / (T + r) * S + K / (T + r) ^ (N + 1)) →
    (∀ r, 0 ≤ r → ∀ S U, ‖a r‖ ≤ S → (∀ k, ‖u k r‖ ≤ U) → U ≤ S →
      ‖a' r‖ ≤ β / (T + r) * U + β / (T + r) ^ 2 * S + K / (T + r) ^ (N + 1)) →
    Tendsto a atTop (𝓝 0) → (∀ k, Tendsto (u k) atTop (𝓝 0)) →
    ‖a 0‖ ≤ C / T ^ N ∧ ∀ k, ‖u k 0‖ ≤ C / T ^ N := by
  have := Fintype.ofFinite κ
  set c := (β + K) * (1 + (β + K) / η + 1 / η)
  have hc : 0 ≤ c := by positivity
  refine ⟨2 * c, max 1 (2 * c), by positivity, le_max_left _ _, ?_⟩
  intro T hT a a' u g μ hμ ha hu hg ha' ha0 hu0
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT2 : 2 * c ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  -- a first bound
  have hbd : ∀ f : ℝ → ℂ, (∀ r, 0 ≤ r → ContinuousAt f r) → Tendsto f atTop (𝓝 0) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r, 0 ≤ r → ‖f r‖ ≤ M := by
    intro f hf hf0
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hf0.norm.eventually (ge_mem_nhds
      (by simp : ‖(0 : ℂ)‖ < 1)))
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
      fun r hr ↦ (hf r hr.1).continuousWithinAt
    refine ⟨|M| + 1, by positivity, fun r hr ↦ ?_⟩
    rcases le_total R r with h | h
    · linarith [hR r h, abs_nonneg M]
    · linarith [hM r ⟨hr, h⟩, le_abs_self M]
  obtain ⟨M, hM, hM1⟩ := hbd a (fun r hr ↦ (ha r hr).continuousAt) ha0
  choose M' hM' hM1' using fun k ↦ hbd (u k) (fun r hr ↦ (hu k r hr).continuousAt) (hu0 k)
  set S := M + ∑ k, M' k
  have hS : 0 ≤ S := add_nonneg hM (Finset.sum_nonneg fun k _ ↦ hM' k)
  have key : ∀ n : ℕ, ∀ r, 0 ≤ r → ‖a r‖ ≤ S * (1 / 2) ^ n + 2 * c / T ^ N ∧
      ∀ k, ‖u k r‖ ≤ S * (1 / 2) ^ n + 2 * c / T ^ N := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have h0 : 0 ≤ 2 * c / T ^ N := by positivity
      rw [pow_zero, mul_one]
      refine ⟨?_, fun k ↦ ?_⟩
      · have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hM' k
        linarith [hM1 r hr]
      · have := Finset.single_le_sum (fun k _ ↦ hM' k) (Finset.mem_univ k)
        linarith [hM1' k r hr]
    | succ n ih =>
      have h1 := tail_step hβ hK hη hN hT1 hμ ha hu hg ha' ha0 hu0 (fun r hr ↦ (ih r hr).1)
        fun r hr ↦ (ih r hr).2
      have h2 : c * ((S * (1 / 2) ^ n + 2 * c / T ^ N) / T + 1 / T ^ N) ≤
          S * (1 / 2) ^ (n + 1) + 2 * c / T ^ N := by
        have h3 : c / T ≤ 1 / 2 := by rw [div_le_iff₀ hT0]; linarith
        calc _ = c / T * (S * (1 / 2) ^ n + 2 * c / T ^ N) + c / T ^ N := by ring
          _ ≤ 1 / 2 * (S * (1 / 2) ^ n + 2 * c / T ^ N) + c / T ^ N := by gcongr
          _ = _ := by rw [pow_succ]; ring
      exact fun r hr ↦ ⟨(h1 r hr).1.trans h2, fun k ↦ ((h1 r hr).2 k).trans h2⟩
  have hlim : Tendsto (fun n : ℕ ↦ S * (1 / 2) ^ n + 2 * c / T ^ N) atTop
      (𝓝 (2 * c / T ^ N)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul S).add_const (2 * c / T ^ N)
  exact ⟨ge_of_tendsto' hlim fun n ↦ (key n 0 le_rfl).1,
    fun k ↦ ge_of_tendsto' hlim fun n ↦ (key n 0 le_rfl).2 k⟩

end RiemannHilbert
