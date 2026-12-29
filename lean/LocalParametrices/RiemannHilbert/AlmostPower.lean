module

public import LocalParametrices.RiemannHilbert.Basic

/-!
# Powers up to logarithms

`IsAlmostO l s F` means that `F = O (‖z‖ ^ (s - ε))` along the filter `l`, for every `ε > 0`. This
is a convenient way to forget powers of the logarithm. The exponents add up under multiplication.

* `isAlmostO_of_isBigO`: a power times a power of the logarithm.
* `IsAlmostO.det`, `IsAlmostO.adjugate`: matrices whose columns have different exponents.
-/

@[expose] public section

open Filter Topology Asymptotics Set

namespace RiemannHilbert

/-- `F = O (‖z‖ ^ (s - ε))` for every `ε > 0`. -/
def IsAlmostO (l : Filter ℂ) (s : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → F =O[l] fun z ↦ ‖z‖ ^ (s - ε)

theorem exists_one_add_pow_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u → (1 + u) ^ n ≤ K * Real.exp (δ * u) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 1 / δ).trans hm
  have h1 : 1 ≤ δ * m := by rw [div_lt_iff₀ hδ] at hm; linarith
  refine ⟨Real.exp δ * (n * m + 1 : ℝ) ^ n, by positivity, fun u hu ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_mul, zero_add]
    rw [← Real.exp_add]; exact Real.one_le_exp (by positivity)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : (1 + u) ≤ (n * m + 1) * Real.exp (u / (n * m)) := by
      have h3 := Real.add_one_le_exp (u / (n * m))
      have h4 : 1 + u ≤ (n * m + 1) * (u / (n * m) + 1) := by
        have : (n * m + 1 : ℝ) * (u / (n * m) + 1) = n * m + u + (u / (n * m) + 1) := by
          field_simp; ring
        rw [this]
        have : 0 ≤ u / (n * m : ℝ) := by positivity
        have : (0 : ℝ) ≤ n * m := by positivity
        linarith
      exact h4.trans (by gcongr)
    calc (1 + u) ^ n ≤ ((n * m + 1) * Real.exp (u / (n * m))) ^ n := by gcongr
      _ = (n * m + 1 : ℝ) ^ n * Real.exp (u / m) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; field_simp
      _ ≤ (n * m + 1 : ℝ) ^ n * (Real.exp δ * Real.exp (δ * u)) := by
        gcongr
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [div_le_iff₀ hm0]
        nlinarith [mul_le_mul_of_nonneg_left h1 hu, mul_pos hδ hm0]
      _ = _ := by ring

variable {l : Filter ℂ} {s t : ℝ} {F G : ℂ → ℂ}

theorem eventually_norm_pos (hl : l ≤ 𝓝[≠] 0) : ∀ᶠ z in l, 0 < ‖z‖ :=
  hl (by filter_upwards [self_mem_nhdsWithin] with z hz using norm_pos_iff.2 hz)

theorem eventually_norm_le_one (hl : l ≤ 𝓝[≠] 0) : ∀ᶠ z in l, ‖z‖ ≤ 1 :=
  hl (nhdsWithin_le_nhds (by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
    simpa using hz))

/-- A power of the logarithm is smaller than every power. -/
theorem isAlmostO_of_isBigO (hl : l ≤ 𝓝[≠] 0) {n : ℕ}
    (h : F =O[l] fun z ↦ ‖z‖ ^ s * (1 + |Real.log ‖z‖|) ^ n) : IsAlmostO l s F := by
  intro ε hε
  obtain ⟨K, hK, h1⟩ := exists_one_add_pow_le hε n
  refine h.trans (.of_bound K ?_)
  filter_upwards [eventually_norm_pos hl, eventually_norm_le_one hl] with z hz hz1
  have h2 : Real.exp (ε * |Real.log ‖z‖|) = ‖z‖ ^ (-ε) := by
    rw [abs_of_nonpos (Real.log_nonpos hz.le hz1), Real.rpow_def_of_pos hz]
    congr 1; ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sub_eq_add_neg,
    Real.rpow_add hz, ← h2]
  calc _ ≤ ‖z‖ ^ s * (K * Real.exp (ε * |Real.log ‖z‖|)) := by
        gcongr; exact h1 _ (abs_nonneg _)
    _ = _ := by ring

namespace IsAlmostO

theorem mono (hl : l ≤ 𝓝[≠] 0) (h : IsAlmostO l s F) (hst : t ≤ s) : IsAlmostO l t F := by
  intro ε hε
  refine (h ε hε).trans (.of_bound 1 ?_)
  filter_upwards [eventually_norm_pos hl, eventually_norm_le_one hl] with z hz hz1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge hz hz1 (by linarith)

theorem mul (hl : l ≤ 𝓝[≠] 0) (h : IsAlmostO l s F) (h' : IsAlmostO l t G) :
    IsAlmostO l (s + t) fun z ↦ F z * G z := by
  intro ε hε
  refine ((h _ (half_pos hε)).mul (h' _ (half_pos hε))).congr' .rfl ?_
  filter_upwards [eventually_norm_pos hl] with z hz
  rw [← Real.rpow_add hz]; congr 1; ring

theorem add (h : IsAlmostO l s F) (h' : IsAlmostO l s G) : IsAlmostO l s fun z ↦ F z + G z :=
  fun ε hε ↦ (h ε hε).add (h' ε hε)

theorem const_mul (h : IsAlmostO l s F) (k : ℂ) : IsAlmostO l s fun z ↦ k * F z :=
  fun ε hε ↦ (h ε hε).const_mul_left k

theorem sum {ι : Type*} {S : Finset ι} {F : ι → ℂ → ℂ} (h : ∀ i ∈ S, IsAlmostO l s (F i)) :
    IsAlmostO l s fun z ↦ ∑ i ∈ S, F i z :=
  fun ε hε ↦ .fun_sum fun i hi ↦ h i hi ε hε

theorem zero : IsAlmostO l s fun _ ↦ 0 := fun _ _ ↦ isBigO_zero _ _

theorem congr' (h : IsAlmostO l s F) (hFG : F =ᶠ[l] G) : IsAlmostO l s G :=
  fun ε hε ↦ (h ε hε).congr' hFG .rfl

theorem one (hl : l ≤ 𝓝[≠] 0) : IsAlmostO l 0 fun _ ↦ 1 := by
  refine isAlmostO_of_isBigO hl (n := 0) ?_
  simp only [Real.rpow_zero, pow_zero, mul_one]
  exact isBigO_const_const _ one_ne_zero _

theorem prod {ι : Type*} (hl : l ≤ 𝓝[≠] 0) {S : Finset ι} {s : ι → ℝ} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ S, IsAlmostO l (s i) (F i)) :
    IsAlmostO l (∑ i ∈ S, s i) fun z ↦ ∏ i ∈ S, F i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one hl
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul hl
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Exponents larger than `-1` give a removable singularity. -/
theorem isLittleO_inv (hl : l ≤ 𝓝[≠] 0) (h : IsAlmostO l s F) (hs : -1 < s) :
    F =o[l] fun z ↦ z⁻¹ := by
  refine (h ((s + 1) / 2) (by linarith)).trans_isLittleO ?_
  have h1 : Tendsto (fun z : ℂ ↦ ‖z‖ ^ ((s + 1) / 2)) l (𝓝 0) := by
    have h2 : Tendsto (fun z : ℂ ↦ ‖z‖) l (𝓝 0) := by
      have := (continuous_norm (E := ℂ)).tendsto 0
      rw [norm_zero] at this
      exact this.mono_left (hl.trans nhdsWithin_le_nhds)
    have h3 := h2.rpow_const (p := (s + 1) / 2) (Or.inr (by linarith))
    rwa [Real.zero_rpow (by linarith)] at h3
  have h4 : (fun z : ℂ ↦ ‖z‖ ^ (s - (s + 1) / 2)) =o[l] fun z ↦ ‖z‖ ^ (-1 : ℝ) := by
    refine isLittleO_of_tendsto' ?_ (h1.congr' ?_)
    · filter_upwards [eventually_norm_pos hl] with z hz h0
      exact absurd h0 (Real.rpow_pos_of_pos hz _).ne'
    · filter_upwards [eventually_norm_pos hl] with z hz
      rw [← Real.rpow_sub hz]; congr 1; ring
  refine (h4.congr_right fun z ↦ ?_).of_norm_right
  rw [norm_inv, Real.rpow_neg_one]

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {Z : ℂ → Matrix n n ℂ} {s : n → ℝ}

theorem det (hl : l ≤ 𝓝[≠] 0) (h : ∀ i m, IsAlmostO l (s m) fun z ↦ Z z i m) :
    IsAlmostO l (∑ m, s m) fun z ↦ (Z z).det := by
  simp only [Matrix.det_apply']
  exact sum fun σ _ ↦ (prod hl fun m _ ↦ h (σ m) m).const_mul _

theorem adjugate (hl : l ≤ 𝓝[≠] 0) (h : ∀ i m, IsAlmostO l (s m) fun z ↦ Z z i m) (m i : n) :
    IsAlmostO l (∑ c, s c - s m) fun z ↦ (Z z).adjugate m i := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply']
  refine sum fun σ _ ↦ IsAlmostO.const_mul ?_ _
  have h1 : ∑ c, s c - s m = ∑ c ∈ Finset.univ.erase m, s c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]; ring
  rw [h1]
  by_cases hσ : σ m = i
  · refine (prod hl (F := fun c z ↦ Z z (σ c) c) (S := Finset.univ.erase m)
      fun c _ ↦ h (σ c) c).congr' (.of_forall fun z ↦ ?_)
    beta_reduce
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m), hσ, Matrix.updateRow_self,
      Pi.single_eq_same, one_mul]
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    rw [Matrix.updateRow_ne]
    exact fun h2 ↦ Finset.ne_of_mem_erase hc (σ.injective (h2.trans hσ.symm))
  · refine zero.congr' (.of_forall fun z ↦
      (Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) ?_).symm)
    rw [Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne]
    exact fun h2 ↦ hσ (by rw [← h2, Equiv.apply_symm_apply])

end Matrix

end IsAlmostO

end RiemannHilbert
