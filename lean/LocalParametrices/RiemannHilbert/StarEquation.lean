module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Linear equations on star-shaped domains

* `hasDerivAt_starPrimitive`: a holomorphic function on a star-shaped open set has a primitive.
* `exists_hasDerivAt_mul`: the equation `Y' = A Y` with holomorphic `A` has a solution on the whole
  star-shaped open set, with `Y z₀ = 1` at the center. It is given by the Picard iterations.
-/

@[expose] public section

open Filter Topology Set Metric Complex intervalIntegral
open MeasureTheory (volume)
open scoped Interval

namespace RiemannHilbert

section Primitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℂ → E} {U : Set ℂ} {z₀ : ℂ}

/-- The integral of `f` along the segment from `z₀` to `z`. -/
noncomputable def starPrimitive (z₀ : ℂ) (f : ℂ → E) (z : ℂ) : E :=
  ∫ t in (0 : ℝ)..1, (z - z₀) • f (z₀ + t * (z - z₀))

omit [CompleteSpace E] in
@[simp] theorem starPrimitive_self (f : ℂ → E) : starPrimitive z₀ f z₀ = 0 := by
  simp [starPrimitive]

theorem star_mem (hs : StarConvex ℝ z₀ U) {z : ℂ} (hz : z ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    z₀ + t * (z - z₀) ∈ U := by
  have := hs.add_smul_sub_mem hz ht.1 ht.2
  simpa using this

/-- Continuous functions are bounded on the segments which end near a point of the domain. -/
theorem exists_star_bound (hU : IsOpen U) (hs : StarConvex ℝ z₀ U) {F : Type*}
    [SeminormedAddCommGroup F] {f : ℂ → F} (hf : ContinuousOn f U) {z : ℂ} (hz : z ∈ U) :
    ∃ r > 0, ∃ M, 0 ≤ M ∧ closedBall z r ⊆ U ∧
      ∀ w ∈ closedBall z r, ∀ t ∈ Icc (0 : ℝ) 1, ‖f (z₀ + t * (w - z₀))‖ ≤ M := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  have hc : IsCompact ((fun p : ℂ × ℝ ↦ z₀ + p.2 * (p.1 - z₀)) ''
      (closedBall z r ×ˢ Icc (0 : ℝ) 1)) :=
    ((isCompact_closedBall z r).prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn (hf.mono (by
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    exact star_mem hs (hrU hw) ht))
  exact ⟨r, hr, max M 0, le_max_right _ _, hrU, fun w hw t ht ↦
    (hM _ ⟨(w, t), ⟨hw, ht⟩, rfl⟩).trans (le_max_left _ _)⟩

/-- **A holomorphic function on a star-shaped open set has a primitive.** -/
theorem hasDerivAt_starPrimitive (hU : IsOpen U) (hs : StarConvex ℝ z₀ U)
    (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (starPrimitive z₀ f) (f z) z := by
  have hf' := (hf.deriv hU).continuousOn
  obtain ⟨r₁, hr₁, M₁, hM₁, hrU, h1⟩ := exists_star_bound hU hs hf.continuousOn hz
  obtain ⟨r₂, hr₂, M₂, hM₂, -, h2⟩ := exists_star_bound hU hs hf' hz
  have hp : ∀ (w : ℂ) (t : ℝ), HasDerivAt (fun w ↦ z₀ + t * (w - z₀)) (t : ℂ) w := fun w t ↦ by
    simpa using (((hasDerivAt_id w).sub_const z₀).const_mul (t : ℂ)).const_add z₀
  have hp' : ∀ (w : ℂ) (t : ℝ), HasDerivAt (fun t : ℝ ↦ z₀ + t * (w - z₀)) (w - z₀) t :=
    fun w t ↦ by simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (w - z₀)).const_add z₀
  have hcp : ∀ w : ℂ, Continuous fun t : ℝ ↦ z₀ + t * (w - z₀) := fun w ↦ by fun_prop
  have hI : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hball : ball z (min r₁ r₂) ⊆ U := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (min_le_left _ _))).trans hrU
  have hcf : ∀ w ∈ U, ContinuousOn (fun t : ℝ ↦ f (z₀ + t * (w - z₀))) (Icc 0 1) := fun w hw ↦
    hf.continuousOn.comp (hcp w).continuousOn fun t ht ↦ star_mem hs hw ht
  have hcf' : ∀ w ∈ U, ContinuousOn (fun t : ℝ ↦ deriv f (z₀ + t * (w - z₀))) (Icc 0 1) :=
    fun w hw ↦ hf'.comp (hcp w).continuousOn fun t ht ↦ star_mem hs hw ht
  have hc1 : ∀ w ∈ U, ContinuousOn (fun t : ℝ ↦ (w - z₀) • f (z₀ + t * (w - z₀))) (Icc 0 1) :=
    fun w hw ↦ (hcf w hw).const_smul _
  have hc2 : ContinuousOn (fun t : ℝ ↦ f (z₀ + t * (z - z₀)) +
      (z - z₀) • ((t : ℂ) • deriv f (z₀ + t * (z - z₀)))) (Icc 0 1) :=
    (hcf z hz).add ((continuous_ofReal.continuousOn.smul (hcf' z hz)).const_smul _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
    (F := fun w (t : ℝ) ↦ (w - z₀) • f (z₀ + t * (w - z₀)))
    (F' := fun w (t : ℝ) ↦ f (z₀ + t * (w - z₀)) +
      (w - z₀) • ((t : ℂ) • deriv f (z₀ + t * (w - z₀))))
    (bound := fun _ ↦ M₁ + (‖z - z₀‖ + r₁) * M₂) (x₀ := z) (s := ball z (min r₁ r₂))
    (ball_mem_nhds z (lt_min hr₁ hr₂)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · refine key.2.congr_deriv ?_
    have h3 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (t : ℂ) • f (z₀ + t * (z - z₀)))
        (f (z₀ + t * (z - z₀)) + (z - z₀) • ((t : ℂ) • deriv f (z₀ + t * (z - z₀)))) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have h4 := ((hf.differentiableAt (hU.mem_nhds (star_mem hs hz ht))).hasDerivAt.scomp t
        (hp' z t))
      refine ((hasDerivAt_id t).ofReal_comp.smul h4).congr_deriv ?_
      simp only [Function.comp, id, ofReal_one, one_smul]
      rw [add_comm, smul_comm]
    rw [integral_eq_sub_of_hasDerivAt h3 ((uIcc_of_le (zero_le_one (α := ℝ)) ▸
      hc2).intervalIntegrable)]
    simp
  · filter_upwards [ball_mem_nhds z (lt_min hr₁ hr₂)] with w hw
    exact ((hc1 w (hball hw)).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hc1 z hz).intervalIntegrable
  · exact (hc2.mono hI).aestronglyMeasurable measurableSet_uIoc
  · refine .of_forall fun t ht w hw ↦ ?_
    have ht' := hI ht
    have hw1 : w ∈ closedBall z r₁ :=
      closedBall_subset_closedBall (min_le_left _ _) (ball_subset_closedBall hw)
    have hw2 : w ∈ closedBall z r₂ :=
      closedBall_subset_closedBall (min_le_right _ _) (ball_subset_closedBall hw)
    have h5 : ‖w - z₀‖ ≤ ‖z - z₀‖ + r₁ := by
      have h6 : ‖w - z‖ ≤ r₁ := by simpa [dist_eq_norm] using hw1
      calc ‖w - z₀‖ = ‖(z - z₀) + (w - z)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
    have h7 : ‖(t : ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]; exact ht'.2
    refine (norm_add_le _ _).trans (add_le_add (h1 w hw1 t ht') ?_)
    rw [norm_smul, norm_smul]
    have h8 : ‖(t : ℂ)‖ * ‖deriv f (z₀ + t * (w - z₀))‖ ≤ M₂ :=
      (mul_le_of_le_one_left (norm_nonneg _) h7).trans (h2 w hw2 t ht')
    gcongr
  · refine .of_forall fun t ht w hw ↦ ?_
    have h4 := (hf.differentiableAt (hU.mem_nhds
      (star_mem hs (hball hw) (hI ht)))).hasDerivAt.scomp w (hp w t)
    refine (((hasDerivAt_id w).sub_const z₀).smul h4).congr_deriv ?_
    simp only [Function.comp, id, one_smul]
    rw [add_comm]

end Primitive

section Equation

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {A : ℂ → 𝔸} {U : Set ℂ}
  {z₀ : ℂ}

/-- The terms of the Picard series. -/
noncomputable def picardTerm (z₀ : ℂ) (A : ℂ → 𝔸) : ℕ → ℂ → 𝔸
  | 0 => fun _ ↦ 1
  | n + 1 => starPrimitive z₀ fun z ↦ A z * picardTerm z₀ A n z

theorem picardTerm_differentiableOn (hU : IsOpen U) (hs : StarConvex ℝ z₀ U)
    (hA : DifferentiableOn ℂ A U) (n : ℕ) : DifferentiableOn ℂ (picardTerm z₀ A n) U := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih => exact fun z hz ↦
      (hasDerivAt_starPrimitive hU hs (hA.mul ih) hz).differentiableAt.differentiableWithinAt

omit [CompleteSpace 𝔸] in
theorem norm_picardTerm_le {z : ℂ} {M R : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (z₀ + t * (z - z₀))‖ ≤ M) (h2 : ‖z - z₀‖ ≤ R) (n : ℕ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖picardTerm z₀ A n (z₀ + t * (z - z₀))‖ ≤
      ‖(1 : 𝔸)‖ * ((M * R) ^ n / n.factorial) * t ^ n := by
  have hR : 0 ≤ R := (norm_nonneg _).trans h2
  induction n with
  | zero => intro t _; simp [picardTerm]
  | succ n ih =>
    intro t ht
    set K := ‖(1 : 𝔸)‖ * ((M * R) ^ n / n.factorial) with hK
    have hK0 : 0 ≤ K := by positivity
    have h3 : ∀ s ∈ Ioc (0 : ℝ) 1, ‖(z₀ + t * (z - z₀) - z₀) •
        (A (z₀ + s * (z₀ + t * (z - z₀) - z₀)) *
          picardTerm z₀ A n (z₀ + s * (z₀ + t * (z - z₀) - z₀)))‖ ≤
        M * R * K * t ^ (n + 1) * s ^ n := fun s hs ↦ by
      have hst : s * t ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hs.1.le ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
      have e : z₀ + s * (z₀ + t * (z - z₀) - z₀) = z₀ + ((s * t : ℝ) : ℂ) * (z - z₀) := by
        push_cast; ring
      rw [e, add_sub_cancel_left, norm_smul, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      have h4 := ih _ hst
      have h5 := h1 _ hst
      calc _ ≤ t * R * (M * (K * (s * t) ^ n)) := by
            have ht0 := ht.1
            refine mul_le_mul (by gcongr) ((norm_mul_le _ _).trans (by gcongr))
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h6 := norm_integral_le_of_norm_le (μ := volume) (zero_le_one (α := ℝ))
      (.of_forall h3) ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 1)
    refine h6.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_pow, hK, Nat.factorial_succ]
    push_cast
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- **Existence on star-shaped domains.** The equation `Y' = A Y` with holomorphic `A` has a
holomorphic solution on the whole domain, with `Y z₀ = 1`. -/
theorem exists_hasDerivAt_mul (hU : IsOpen U) (hs : StarConvex ℝ z₀ U)
    (hA : DifferentiableOn ℂ A U) :
    ∃ Y : ℂ → 𝔸, Y z₀ = 1 ∧ ∀ z ∈ U, HasDerivAt Y (A z * Y z) z := by
  refine ⟨fun z ↦ ∑' n, picardTerm z₀ A n z, ?_, fun z hz ↦ ?_⟩
  · beta_reduce
    rw [tsum_eq_single 0]
    · rfl
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact starPrimitive_self _
  obtain ⟨r, hr, M, hM, hrU, h1⟩ := exists_star_bound hU hs hA.continuousOn hz
  set R := ‖z - z₀‖ + r with hR
  have hb : ∀ n, ∀ w ∈ ball z r, ‖picardTerm z₀ A n w‖ ≤
      ‖(1 : 𝔸)‖ * ((M * R) ^ n / n.factorial) := fun n w hw ↦ by
    have h2 : ‖w - z₀‖ ≤ R := by
      have h6 : ‖w - z‖ ≤ r := by
        simpa [dist_eq_norm] using ball_subset_closedBall hw
      calc ‖w - z₀‖ = ‖(z - z₀) + (w - z)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by rw [hR]; gcongr)
    have h3 := norm_picardTerm_le hM (h1 w (ball_subset_closedBall hw)) h2 n 1
      (right_mem_Icc.2 zero_le_one)
    simpa using h3
  have hsum : Summable fun n : ℕ ↦ ‖(1 : 𝔸)‖ * ((M * R) ^ n / n.factorial) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hsum' : ∀ w ∈ ball z r, Summable fun n ↦ picardTerm z₀ A n w := fun w hw ↦
    Summable.of_norm_bounded hsum fun n ↦ hb n w hw
  let g' : ℕ → ℂ → 𝔸 := fun n ↦ Nat.casesOn n (fun _ ↦ 0) fun n w ↦ A w * picardTerm z₀ A n w
  let u : ℕ → ℝ := fun n ↦ Nat.casesOn n 0 fun n ↦ M * (‖(1 : 𝔸)‖ * ((M * R) ^ n / n.factorial))
  have hu : Summable u := (summable_nat_add_iff 1).1 (hsum.mul_left M)
  have hzr := mem_ball_self (x := z) hr
  have key := hasDerivAt_tsum_of_isPreconnected (g := picardTerm z₀ A) (g' := g') (u := u) hu
    isOpen_ball (convex_ball z r).isPreconnected (fun n w hw ↦ ?_) (fun n w hw ↦ ?_) hzr
    (hsum' z hzr) hzr
  · refine key.congr_deriv ?_
    have h4 : Summable fun n ↦ g' n z := (summable_nat_add_iff 1).1 ((hsum' z hzr).mul_left (A z))
    rw [h4.tsum_eq_zero_add]
    change 0 + ∑' n, A z * picardTerm z₀ A n z = _
    rw [zero_add, (hsum' z hzr).tsum_mul_left]
  · cases n with
    | zero => exact hasDerivAt_const _ _
    | succ n =>
      exact hasDerivAt_starPrimitive (f := fun z ↦ A z * picardTerm z₀ A n z) hU hs
        (hA.mul (picardTerm_differentiableOn hU hs hA n)) (hrU (ball_subset_closedBall hw))
  · cases n with
    | zero => simp [g', u]
    | succ n =>
      have h5 := h1 w (ball_subset_closedBall hw) 1 (right_mem_Icc.2 zero_le_one)
      simp only [ofReal_one, one_mul, add_sub_cancel] at h5
      exact (norm_mul_le _ _).trans (mul_le_mul h5 (hb n w hw) (norm_nonneg _) hM)

end Equation

end RiemannHilbert
