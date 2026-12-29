module

public import LocalParametrices.SpecialFunctions.CyclicSystem
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Solutions of the cyclic system at infinity

Let `X` be a solution of the cyclic system in the plane cut along the negative axis which tends to
a constant `c` along the positive axis. Then `X` is asymptotic to `c` times the formal solution,
uniformly in the *whole* cut plane: `IsCyclicSolution.exists_norm_sub_le_slitPlane`.

The proof has three steps.

* The limit is the same along every line parallel to the positive axis (Gronwall's inequality).
* The estimate along rays, in the direction of the positive axis, gives the expansion in the right
  half plane.
* The same estimate, along rays of direction `exp (± i π / (2 (r + 1)))`, extends it to the upper
  and to the lower half plane.
-/

@[expose] public section

open Filter Topology Complex Set
open scoped Real

namespace RiemannHilbert

variable {r : ℕ} {g : ℂ} {e : ℕ → ℂ} {U : Set ℂ} {X : ℕ → ℂ → ℂ}

/-! ### Bounded displacements -/

/-- A bounded displacement does not change the limit of a solution. -/
theorem IsCyclicSolution.tendsto_add_const (hX : IsCyclicSolution r g e U X) {l : Filter ℝ}
    {f : ℝ → ℂ} {c w : ℂ} (hf : Tendsto (fun x ↦ ‖f x‖) l atTop)
    (hU : ∀ᶠ x in l, ∀ s ∈ Icc (0 : ℝ) 1, f x + s * w ∈ U)
    (h : ∀ j ≤ r, Tendsto (fun x ↦ X j (f x)) l (𝓝 c)) {j : ℕ} (hj : j ≤ r) :
    Tendsto (fun x ↦ X j (f x + w)) l (𝓝 c) := by
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  set E := ∑ m ∈ Finset.range (r + 1), ‖e m‖
  have hE : 0 ≤ E := by positivity
  set B := (r + 1) * E + (‖g‖ + r)
  have hB : 0 ≤ B := by positivity
  set K := (2 * (r + 1) + B) * ‖w‖ + 1
  have hK : 0 < K := by positivity
  set v : ℝ → Fin (r + 1) → ℂ := fun x j ↦ X j (f x) - c
  have hv : Tendsto (fun x ↦ ‖v x‖) l (𝓝 0) := by
    have : Tendsto v l (𝓝 0) := tendsto_pi_nhds.2 fun j ↦ by
      simpa [v] using (h j (Nat.lt_succ_iff.1 j.isLt)).sub_const c
    simpa using this.norm
  have hlim : Tendsto (fun x ↦ gronwallBound ‖v x‖ K (B * ‖c‖ * ‖w‖ * (‖f x‖ - ‖w‖)⁻¹) 1) l
      (𝓝 0) := by
    simp only [gronwallBound_of_K_ne_0 hK.ne']
    have h1 : Tendsto (fun x ↦ (‖f x‖ - ‖w‖)⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ hf)
    simpa using (hv.mul_const (Real.exp (K * 1))).add
      (((h1.const_mul (B * ‖c‖ * ‖w‖)).div_const K).mul_const (Real.exp (K * 1) - 1))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hU, hf.eventually_ge_atTop (1 + ‖w‖)] with x hx1 hx2
  set γ : ℝ → ℂ := fun s ↦ f x + s * w
  have hγ : ∀ s, HasDerivAt γ w s := fun s ↦ by
    have h3 := (((hasDerivAt_id s).ofReal_comp).mul_const w).const_add (f x)
    simp only [ofReal_one, one_mul, id] at h3
    exact h3
  have hγn : ∀ s ∈ Icc (0 : ℝ) 1, ‖f x‖ - ‖w‖ ≤ ‖γ s‖ := fun s hs ↦ by
    have h3 : ‖f x‖ ≤ ‖γ s‖ + ‖(s : ℂ) * w‖ := by
      simpa [γ] using norm_sub_le (γ s) (s * w)
    have h4 : ‖(s : ℂ) * w‖ ≤ ‖w‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    linarith
  set V : ℝ → Fin (r + 1) → ℂ := fun s j ↦ X j (γ s) - c
  set V' : ℝ → Fin (r + 1) → ℂ := fun s j ↦
    w * ((r + 1) * (X j (γ s) - X (j + 1) (γ s)) - (g + j) / γ s * X j (γ s))
  have hV : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt V (V' s) s := fun s hs ↦
    hasDerivAt_pi.2 fun j ↦
      ((hX.hasDerivAt _ (hx1 s hs) j (Nat.lt_succ_iff.1 j.isLt)).scomp s (hγ s)).sub_const c
  have hV' : ∀ s ∈ Icc (0 : ℝ) 1, ‖V' s‖ ≤ K * ‖V s‖ + B * ‖c‖ * ‖w‖ * (‖f x‖ - ‖w‖)⁻¹ := by
    intro s hs
    have h0 : 0 < ‖f x‖ - ‖w‖ := by linarith
    have h1 : 1 ≤ ‖γ s‖ := le_trans (by linarith) (hγn s hs)
    have h2 : ‖γ s‖⁻¹ ≤ (‖f x‖ - ‖w‖)⁻¹ := inv_anti₀ h0 (hγn s hs)
    have h2' : ‖γ s‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    set S := ‖V s‖
    have hS : 0 ≤ S := norm_nonneg _
    have h3 : ∀ j ≤ r, ‖X j (γ s) - c‖ ≤ S := fun j hj ↦
      norm_le_pi_norm (V s) ⟨j, Nat.lt_succ_iff.2 hj⟩
    have h4 : ∀ j ≤ r, ‖X j (γ s)‖ ≤ S + ‖c‖ := fun j hj ↦ by
      have := norm_add_le (X j (γ s) - c) c
      rw [sub_add_cancel] at this
      linarith [h3 j hj]
    have h5 : ‖X (r + 1) (γ s) - X 0 (γ s)‖ ≤ E * ‖γ s‖⁻¹ * (S + ‖c‖) := by
      rw [hX.closing _ (hx1 s hs), sub_sub_cancel_left, norm_neg, Finset.sum_mul, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hm' : m ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [norm_mul, norm_mul, norm_pow, norm_inv, norm_neg]
      gcongr
      · exact pow_le_of_le_one (by positivity) h2' (by omega)
      · exact h4 m hm'
    have h6 : ∀ j ≤ r, ‖X j (γ s) - X (j + 1) (γ s)‖ ≤ 2 * S + E * ‖γ s‖⁻¹ * (S + ‖c‖) := by
      intro j hj
      have h7 : 0 ≤ E * ‖γ s‖⁻¹ * (S + ‖c‖) := by positivity
      rcases hj.lt_or_eq with hj' | rfl
      · have h8 := norm_sub_le (X j (γ s) - c) (X (j + 1) (γ s) - c)
        rw [sub_sub_sub_cancel_right] at h8
        linarith [h3 j hj, h3 (j + 1) hj']
      · have h8 := norm_sub_le (X j (γ s) - c) (X 0 (γ s) - c)
        have h9 := norm_sub_le (X j (γ s) - X 0 (γ s)) (X (j + 1) (γ s) - X 0 (γ s))
        rw [sub_sub_sub_cancel_right] at h8 h9
        linarith [h3 j le_rfl, h3 0 j.zero_le]
    have hbd : ∀ a : Fin (r + 1), ‖V' s a‖ ≤
        (2 * (r + 1) + B) * ‖w‖ * S + B * ‖c‖ * ‖w‖ * ‖γ s‖⁻¹ := by
      intro a
      have ha : (a : ℕ) ≤ r := Nat.lt_succ_iff.1 a.isLt
      simp only [V']
      rw [norm_mul]
      have h7 : ‖((r : ℂ) + 1) * (X a (γ s) - X (a + 1) (γ s)) - (g + a) / γ s * X a (γ s)‖ ≤
          (r + 1) * (2 * S + E * ‖γ s‖⁻¹ * (S + ‖c‖)) + (‖g‖ + r) / ‖γ s‖ * (S + ‖c‖) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_natCast_add_one]
          gcongr
          exact h6 a ha
        · rw [norm_mul]
          exact mul_le_mul (norm_coeff_le g ha _) (h4 a ha) (norm_nonneg _) (by positivity)
      calc _ ≤ ‖w‖ * ((r + 1) * (2 * S + E * ‖γ s‖⁻¹ * (S + ‖c‖)) +
            (‖g‖ + r) / ‖γ s‖ * (S + ‖c‖)) := by gcongr
        _ = 2 * (r + 1) * ‖w‖ * S + B * ‖w‖ * S * ‖γ s‖⁻¹ + B * ‖c‖ * ‖w‖ * ‖γ s‖⁻¹ := by
          simp only [B]; ring
        _ ≤ 2 * (r + 1) * ‖w‖ * S + B * ‖w‖ * S * 1 + B * ‖c‖ * ‖w‖ * ‖γ s‖⁻¹ := by gcongr
        _ = _ := by ring
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ (hbd a).trans ?_
    have : K * S = (2 * (r + 1) + B) * ‖w‖ * S + S := by simp only [K]; ring
    rw [this]
    have : B * ‖c‖ * ‖w‖ * ‖γ s‖⁻¹ ≤ B * ‖c‖ * ‖w‖ * (‖f x‖ - ‖w‖)⁻¹ := by gcongr
    linarith
  have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := V) (f' := V') (δ := ‖v x‖)
    (K := K) (ε := B * ‖c‖ * ‖w‖ * (‖f x‖ - ‖w‖)⁻¹) (a := 0) (b := 1)
    (fun s hs ↦ (hV s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hV s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (by simp [V, v, γ])
    (fun s hs ↦ hV' s ⟨hs.1, hs.2.le⟩) 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_zero] at h1
  have h2 := (norm_le_pi_norm (V 1) ⟨j, Nat.lt_succ_iff.2 hj⟩).trans h1
  simpa [V, γ] using h2

/-! ### Rays -/

theorem norm_add_mul_ge {t d : ℂ} {a ρ : ℝ} (hd : ‖d‖ = 1) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hρ : 0 ≤ ρ)
    (h : -a * ‖t‖ ≤ (t * (starRingEnd ℂ) d).re) :
    (1 - a) / 2 * (‖t‖ + ρ) ≤ ‖t + ρ * d‖ := by
  have h1 : ‖t + ρ * d‖ ^ 2 = ‖t‖ ^ 2 + ρ ^ 2 + 2 * ρ * (t * (starRingEnd ℂ) d).re := by
    have hd2 : d.re * d.re + d.im * d.im = 1 := by
      have := Complex.normSq_eq_norm_sq d
      rw [hd, Complex.normSq_apply] at this; linarith
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    linear_combination ρ ^ 2 * hd2
  have ht := norm_nonneg t
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1]
  have h2 : 2 * ρ * (-a * ‖t‖) ≤ 2 * ρ * (t * (starRingEnd ℂ) d).re := by gcongr
  have h3 : ((1 - a) / 2) ^ 2 ≤ (1 - a) / 2 := by nlinarith
  have h4 : ((1 - a) / 2 * (‖t‖ + ρ)) ^ 2 ≤ (1 - a) / 2 * (‖t‖ + ρ) ^ 2 := by
    rw [mul_pow]; gcongr
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + a) (sq_nonneg (‖t‖ - ρ))]

/-- The other modes grow in the directions `exp (i θ)`, `|θ| < π / (r + 1)`. -/
theorem re_mode_pos {θ : ℝ} (hθ : |θ| < π / (r + 1)) {k : ℕ} (hk : k < r) :
    0 < (exp (θ * I) * ((r + 1) * (1 - (cyclicRoot r ^ (k + 1))⁻¹))).re := by
  have hr1 : (0 : ℝ) < r + 1 := by positivity
  have hkr : (k : ℝ) + 1 ≤ r := by exact_mod_cast hk
  set α : ℝ := π * (k + 1) / (r + 1)
  have h1 : (cyclicRoot r ^ (k + 1))⁻¹ = exp (-(2 * α * I)) := by
    rw [cyclicRoot, ← exp_natCast_mul, ← exp_neg]
    congr 1
    simp only [α]; push_cast; ring
  have h2 : exp (θ * I) * ((r + 1) * (1 - (cyclicRoot r ^ (k + 1))⁻¹)) =
      ((r + 1 : ℝ) : ℂ) * (exp (θ * I) - exp ((θ - 2 * α : ℝ) * I)) := by
    rw [h1]
    have : exp ((θ - 2 * α : ℝ) * I) = exp (θ * I) * exp (-(2 * α * I)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [this]; push_cast; ring
  rw [h2, re_ofReal_mul, sub_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, Real.cos_sub_cos]
  have h3 : π / (r + 1) ≤ α := by
    simp only [α]; gcongr
    exact le_mul_of_one_le_right Real.pi_pos.le (by linarith [k.cast_nonneg (α := ℝ)])
  have h4 : α ≤ π - π / (r + 1) := by
    have : π - π / (r + 1) = π * r / (r + 1) := by field_simp; ring
    rw [this]; simp only [α]; gcongr
  have h5 := abs_lt.1 hθ
  have h6 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi
    (lt_of_lt_of_le (by positivity) h3) (by linarith [div_pos Real.pi_pos hr1])
  have h7 : 0 < Real.sin (α - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h8 : (θ + (θ - 2 * α)) / 2 = -(α - θ) := by ring
  have h9 : (θ - (θ - 2 * α)) / 2 = α := by ring
  rw [h8, h9, Real.sin_neg]
  have := mul_pos hr1 (mul_pos h7 h6)
  linarith

theorem exists_mode_bound {θ : ℝ} (hθ : |θ| < π / (r + 1)) : ∃ η : ℝ, 0 < η ∧ ∀ k < r,
    η ≤ (exp (θ * I) * ((r + 1) * (1 - (cyclicRoot r ^ (k + 1))⁻¹))).re := by
  rcases r.eq_zero_or_pos with rfl | hr
  · exact ⟨1, one_pos, fun k hk ↦ absurd hk k.not_lt_zero⟩
  · obtain ⟨k₀, hk₀, h⟩ := (Finset.range r).exists_min_image
      (fun k ↦ (exp (θ * I) * ((r + 1) * (1 - (cyclicRoot r ^ (k + 1))⁻¹))).re)
      ⟨0, Finset.mem_range.2 hr⟩
    exact ⟨_, re_mode_pos hθ (Finset.mem_range.1 hk₀), fun k hk ↦ h k (Finset.mem_range.2 hk)⟩

/-! ### The expansion -/

theorem IsCyclicSolution.exists_norm_sub_le_right (hX : IsCyclicSolution r g e slitPlane X)
    (hr : 0 < r) (hg : g = -e r - r / 2) {c : ℂ}
    (h : ∀ j ≤ r, Tendsto (fun x : ℝ ↦ X j x) atTop (𝓝 c)) {N : ℕ} (hN : 0 < N) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ t : ℂ, R ≤ ‖t‖ → 0 < t.re → ∀ j ≤ r,
      ‖X j t - c * cyclicSum r g e N j t‖ ≤ C / ‖t‖ ^ N := by
  obtain ⟨η, hη, h1⟩ := exists_mode_bound (r := r) (θ := 0) (by rw [abs_zero]; positivity)
  rw [ofReal_zero, zero_mul, exp_zero] at h1
  obtain ⟨C, R, hC, h2⟩ := hX.exists_norm_sub_le hr hg c norm_one hη (κ := (1 - 0) / 2)
    (by norm_num) (by norm_num) h1 hN
  refine ⟨C, R, hC, fun t ht ht0 ↦ h2 t ht (fun ρ hρ ↦ ⟨?_, ?_⟩) fun j hj ↦ ?_⟩
  · rw [mem_slitPlane_iff]; left; simp; linarith
  · exact norm_add_mul_ge norm_one le_rfl zero_le_one hρ (by simpa using ht0.le)
  · have h3 : Tendsto (fun ρ : ℝ ↦ t.re + ρ) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    have h4 := hX.tendsto_add_const (l := atTop) (f := fun ρ ↦ ((t.re + ρ : ℝ) : ℂ))
      (w := t.im * I) (c := c) ?_ ?_ (fun j hj ↦ (h j hj).comp h3) hj
    · refine h4.congr fun ρ ↦ ?_
      congr 1
      conv_rhs => rw [← re_add_im t]
      push_cast; ring
    · simp only [norm_real]
      exact tendsto_norm_atTop_atTop.comp h3
    · filter_upwards [eventually_ge_atTop 0] with ρ hρ s _
      rw [mem_slitPlane_iff]; left; simp; linarith

theorem IsCyclicSolution.exists_norm_sub_le_half (hX : IsCyclicSolution r g e slitPlane X)
    (hr : 0 < r) (hg : g = -e r - r / 2) {c : ℂ}
    (h : ∀ j ≤ r, Tendsto (fun x : ℝ ↦ X j x) atTop (𝓝 c)) {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hε : |ε| = 1) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ t ∈ slitPlane, R ≤ ‖t‖ → 0 ≤ ε * t.im → ∀ j ≤ r,
      ‖X j t - c * cyclicSum r g e N j t‖ ≤ C / ‖t‖ ^ N := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set θ : ℝ := π / (2 * (r + 1))
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < π / (r + 1) := by simp only [θ]; gcongr; linarith
  have hθ2 : θ < π / 2 := by simp only [θ]; gcongr; linarith
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcos1 : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hεθ : |ε * θ| < π / (r + 1) := by rw [abs_mul, hε, one_mul, abs_of_pos hθ0]; exact hθ1
  have hcε : Real.cos (ε * θ) = Real.cos θ := by
    rcases eq_or_eq_neg_of_abs_eq hε with h | h <;> simp [h]
  have hsε : Real.sin (ε * θ) = ε * Real.sin θ := by
    rcases eq_or_eq_neg_of_abs_eq hε with h | h <;> simp [h]
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  obtain ⟨η, hη, h1⟩ := exists_mode_bound (r := r) hεθ
  set d := exp ((ε * θ : ℝ) * I)
  have hdre : d.re = Real.cos θ := by rw [exp_ofReal_mul_I_re, hcε]
  have hdim : d.im = ε * Real.sin θ := by rw [exp_ofReal_mul_I_im, hsε]
  have hd : ‖d‖ = 1 := norm_exp_ofReal_mul_I _
  obtain ⟨C, R, hC, h2⟩ := hX.exists_norm_sub_le hr hg c hd hη
    (κ := (1 - Real.cos θ) / 2) (by linarith) (by linarith) h1 hN
  refine ⟨C, max R 1, hC, fun t ht htR hti ↦ h2 t ((le_max_left _ _).trans htR)
    (fun ρ hρ ↦ ⟨?_, ?_⟩) fun j hj ↦ ?_⟩
  · rcases hρ.eq_or_lt with rfl | hρ
    · simpa using ht
    · rw [mem_slitPlane_iff]; right
      intro h3
      have h4 : ε * t.im + ρ * Real.sin θ = 0 := by
        have h5 : t.im + ρ * d.im = 0 := by simpa using h3
        rw [hdim] at h5
        linear_combination ε * h5 - ρ * Real.sin θ * hεε
      linarith [mul_pos hρ hsin]
  · refine norm_add_mul_ge hd hcos.le hcos1.le hρ ?_
    have h3 : (t * (starRingEnd ℂ) d).re = t.re * Real.cos θ + ε * t.im * Real.sin θ := by
      simp [hdre, hdim]; ring
    rw [h3]
    have h4 := mul_nonneg hti hsin.le
    have h5 := mul_le_mul_of_nonneg_right (abs_le.1 (abs_re_le_norm t)).1 hcos.le
    linarith
  · -- the ray enters the right half plane
    obtain ⟨C', R', hC', h3⟩ := hX.exists_norm_sub_le_right hr hg h (N := 1) one_pos
    have h4 : Tendsto (fun ρ : ℝ ↦ (t + ρ * d).re) atTop atTop := by
      have : (fun ρ : ℝ ↦ (t + ρ * d).re) = fun ρ ↦ t.re + ρ * Real.cos θ := by
        funext ρ; simp [hdre]
      rw [this]
      exact tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hcos)
    have h5 : Tendsto (fun ρ : ℝ ↦ ‖t + ρ * d‖) atTop atTop :=
      tendsto_atTop_mono (fun ρ ↦ re_le_norm _) h4
    have h6 : Tendsto (fun ρ : ℝ ↦ X j (t + ρ * d) - c * cyclicSum r g e 1 j (t + ρ * d)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ρ : ℝ ↦ C' / ‖t + ρ * d‖ ^ 1) ?_ ?_
      · filter_upwards [h4.eventually_gt_atTop 0, h5.eventually_ge_atTop R'] with ρ h7 h8
        exact h3 _ h8 h7 j hj
      · simpa only [pow_one] using h5.const_div_atTop C'
    have h7 := h6.add ((tendsto_cyclicSum (r := r) (g := g) (e := e) h5 0 j).const_mul c)
    simpa using h7

/-- **The expansion of a solution of the cyclic system**, uniform in the whole plane cut along the
negative axis. -/
theorem IsCyclicSolution.exists_norm_sub_le_slitPlane (hX : IsCyclicSolution r g e slitPlane X)
    (hr : 0 < r) (hg : g = -e r - r / 2) {c : ℂ}
    (h : ∀ j ≤ r, Tendsto (fun x : ℝ ↦ X j x) atTop (𝓝 c)) {N : ℕ} (hN : 0 < N) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ t ∈ slitPlane, R ≤ ‖t‖ → ∀ j ≤ r,
      ‖X j t - c * cyclicSum r g e N j t‖ ≤ C / ‖t‖ ^ N := by
  obtain ⟨C₁, R₁, hC₁, h1⟩ := hX.exists_norm_sub_le_half hr hg h hN (ε := 1) (by simp)
  obtain ⟨C₂, R₂, hC₂, h2⟩ := hX.exists_norm_sub_le_half hr hg h hN (ε := -1) (by simp)
  refine ⟨max C₁ C₂, max R₁ R₂, hC₁.trans (le_max_left _ _), fun t ht hR j hj ↦ ?_⟩
  rcases le_total 0 t.im with h3 | h3
  · refine (h1 t ht ((le_max_left _ _).trans hR) (by linarith) j hj).trans ?_
    gcongr; exact le_max_left _ _
  · refine (h2 t ht ((le_max_right _ _).trans hR) (by linarith) j hj).trans ?_
    gcongr; exact le_max_right _ _

end RiemannHilbert
