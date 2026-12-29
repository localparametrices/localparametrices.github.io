module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Topology.ExtendFrom

/-!
# Gluing holomorphic functions across a contour

The analytic heart of every uniqueness proof for a Riemann-Hilbert problem.

* `differentiableOn_of_continuousOn_of_line`: a continuous function which is holomorphic off a line
  is holomorphic (Morera's theorem).
* `exists_entire_of_noJump`: a function without jumps and with removable singularities is entire.
* `eq_const_of_noJump`: a function which is holomorphic off a contour, has no jump across it,
  has at most removable singularities at finitely many exceptional points, and tends to `a` at
  infinity, is identically `a`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Interval ComplexConjugate

namespace RiemannHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A continuous function which is holomorphic off a horizontal line is holomorphic. -/
theorem differentiableOn_of_continuousOn_of_im_ne {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} {c : ℝ}
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U, z.im ≠ c → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1 ⟨fun z w hzw ↦ ?_, hc⟩
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  have key : ∀ a b : ℝ, [[a, b]] ⊆ [[z.im, w.im]] → c ∉ Ioo (min a b) (max a b) →
      (∫ x : ℝ in z.re..w.re, f (x + a * I)) - (∫ x : ℝ in z.re..w.re, f (x + b * I)) +
      I • (∫ y : ℝ in a..b, f (w.re + y * I)) - I • (∫ y : ℝ in a..b, f (z.re + y * I)) = 0 := by
    intro a b hab hcab
    have := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
      (z.re + a * I) (w.re + b * I) (hc.mono fun u hu ↦ hzw ?_) fun u hu ↦ ?_
    · simpa using this
    · simp only [mem_reProdIm] at hu
      simp only [Rectangle, mem_reProdIm]
      exact ⟨by simpa using hu.1, hab (by simpa using hu.2)⟩
    · simp only [mem_reProdIm] at hu
      refine (hd u (hzw ?_) fun h ↦ hcab ?_).differentiableWithinAt
      · simp only [Rectangle, mem_reProdIm]
        exact ⟨Ioo_subset_Icc_self (by simpa using hu.1),
          hab (Ioo_subset_Icc_self (by simpa using hu.2))⟩
      · simpa [h] using hu.2
  by_cases h : c ∈ [[z.im, w.im]]
  · have h1 := key z.im c (uIcc_subset_uIcc_left h) (by
      rcases le_total z.im c with h' | h' <;> simp [h'])
    have h2 := key c w.im (uIcc_subset_uIcc_right h) (by
      rcases le_total c w.im with h' | h' <;> simp [h'])
    have hint : ∀ r ∈ [[z.re, w.re]], ∀ a b : ℝ, [[a, b]] ⊆ [[z.im, w.im]] →
        IntervalIntegrable (fun y : ℝ ↦ f (r + y * I)) MeasureTheory.volume a b := by
      intro r hr a b hab
      refine ContinuousOn.intervalIntegrable (hc.comp (by fun_prop) fun y hy ↦ hzw ?_)
      simp only [Rectangle, mem_reProdIm]
      exact ⟨by simpa using hr, by simpa using hab hy⟩
    have e : ∀ r ∈ [[z.re, w.re]], (∫ y : ℝ in z.im..w.im, f (r + y * I)) =
        (∫ y : ℝ in z.im..c, f (r + y * I)) + ∫ y : ℝ in c..w.im, f (r + y * I) := fun r hr ↦
      (intervalIntegral.integral_add_adjacent_intervals (hint r hr _ _ (uIcc_subset_uIcc_left h))
        (hint r hr _ _ (uIcc_subset_uIcc_right h))).symm
    rw [e _ right_mem_uIcc, e _ left_mem_uIcc, smul_add, smul_add]
    have h12 := congrArg₂ (· + ·) h1 h2
    simp only [add_zero] at h12
    rw [← h12]
    abel
  · exact key _ _ subset_rfl fun h' ↦ h (Ioo_subset_Icc_self h')

/-- A continuous function which is holomorphic off the line through `p` with direction `d` is
holomorphic. -/
theorem differentiableOn_of_continuousOn_of_line {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} {p d : ℂ}
    (hd0 : d ≠ 0) (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, ((z - p) * conj d).im ≠ 0 → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  have hnn : (Complex.normSq d) ≠ 0 := by simpa using hd0
  have hg : Continuous fun w : ℂ ↦ p + d * w := by fun_prop
  have h1 : DifferentiableOn ℂ (fun w ↦ f (p + d * w)) ((fun w ↦ p + d * w) ⁻¹' U) := by
    refine differentiableOn_of_continuousOn_of_im_ne (c := 0) (hU.preimage hg)
      (hc.comp hg.continuousOn fun _ h ↦ h) fun w hw hne ↦ ?_
    refine (hd _ hw ?_).comp (𝕜 := ℂ) w (by fun_prop)
    have : (p + d * w - p) * conj d = (Complex.normSq d : ℂ) * w := by
      rw [← Complex.mul_conj]; ring
    rw [this, Complex.im_ofReal_mul]
    exact mul_ne_zero hnn hne
  intro z hz
  have e : p + d * ((z - p) / d) = z := by field_simp; ring
  have h2 : DifferentiableAt ℂ (fun w ↦ f (p + d * w)) ((z - p) / d) :=
    h1.differentiableAt ((hU.preimage hg).mem_nhds (by simpa [e] using hz))
  have h3 : DifferentiableAt ℂ (fun z ↦ f (p + d * ((z - p) / d))) z :=
    DifferentiableAt.comp (𝕜 := ℂ) (g := fun w ↦ f (p + d * w)) (f := fun z ↦ (z - p) / d) z h2
      (by fun_prop)
  have : (fun z ↦ f (p + d * ((z - p) / d))) = f := by
    funext z; congr 1; field_simp; ring
  rw [this] at h3
  exact h3.differentiableWithinAt

/-- If `F` is holomorphic near `s` except at `s`, has at most a pole there, and is `o((z - s)⁻¹)`
along *some* nontrivial filter converging to `s` (for instance inside one sector), then `F` is
bounded near `s`. -/
theorem isBigO_one_of_isLittleO_of_le {F : ℂ → E} {s : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] s, DifferentiableAt ℂ F z) (N : ℕ)
    (hO : F =O[𝓝[≠] s] fun z ↦ ((z - s) ^ N)⁻¹) {l : Filter ℂ} [l.NeBot] (hl : l ≤ 𝓝[≠] s)
    (ho : F =o[l] fun z ↦ (z - s)⁻¹) : F =O[𝓝[≠] s] fun _ ↦ (1 : ℂ) := by
  have hne : ∀ᶠ z in 𝓝[≠] s, z - s ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.2 hz
  have hsub : Tendsto (fun z ↦ z - s) (𝓝[≠] s) (𝓝 0) := by
    have : Tendsto (fun z ↦ z - s) (𝓝 s) (𝓝 (s - s)) :=
      (continuous_id.sub continuous_const).tendsto s
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  induction N with
  | zero => simpa using hO
  | succ N ih =>
    refine ih ?_
    set H : ℂ → E := fun z ↦ (z - s) ^ (N + 1) • F z with hH
    have hHd : ∀ᶠ z in 𝓝[≠] s, DifferentiableAt ℂ H z := by
      filter_upwards [hd] with z hz
      exact ((differentiableAt_id.sub_const s).pow _).smul hz
    have hHO : H =O[𝓝[≠] s] fun _ ↦ (1 : ℂ) := by
      refine ((isBigO_refl (fun z ↦ (z - s) ^ (N + 1)) _).smul hO).congr' .rfl ?_
      filter_upwards [hne] with z hz
      simp [hz]
    have hHb : IsBoundedUnder (· ≤ ·) (𝓝[≠] s) fun z ↦ ‖H z - H s‖ := by
      have : (fun z ↦ H z - H s) =O[𝓝[≠] s] fun _ ↦ (1 : ℂ) :=
        hHO.sub (isBigO_const_const _ one_ne_zero _)
      exact (isBigO_const_iff.1 this).2
    have hHt := tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hHd hHb
    have hH0 : Tendsto H l (𝓝 0) := by
      have h1 : (fun z ↦ (z - s) • F z) =o[l] fun _ ↦ (1 : ℂ) := by
        refine ((isBigO_refl (fun z ↦ z - s) _).smul_isLittleO ho).congr' .rfl ?_
        filter_upwards [hl hne] with z hz
        simp [hz]
      have h2 : Tendsto (fun z ↦ (z - s) ^ N) l (𝓝 (0 ^ N)) := (hsub.mono_left hl).pow N
      have h3 := h2.smul ((isLittleO_one_iff ℂ).1 h1)
      rw [smul_zero] at h3
      refine h3.congr fun z ↦ ?_
      simp only [hH, smul_smul, pow_succ]
    rw [tendsto_nhds_unique (hHt.mono_left hl) hH0] at hHt
    have hupd : ∀ᶠ z in 𝓝[≠] s, Function.update H s 0 z = H z := by
      filter_upwards [self_mem_nhdsWithin] with z hz using Function.update_of_ne hz _ _
    have hA : AnalyticAt ℂ (Function.update H s 0) s := by
      refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (continuousAt_update_same.2 hHt)
      filter_upwards [hHd, self_mem_nhdsWithin] with z hz hzs
      refine hz.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hzs] with w hw using Function.update_of_ne hw _ _
    have hHO' : H =O[𝓝[≠] s] fun z ↦ z - s := by
      refine (hA.differentiableAt.isBigO_sub.mono nhdsWithin_le_nhds).congr' ?_ .rfl
      filter_upwards [hupd] with z hz
      simp [hz]
    refine ((isBigO_refl (fun z ↦ ((z - s) ^ (N + 1))⁻¹) _).smul hHO').congr' ?_ ?_
    · filter_upwards [hne] with z hz
      rw [hH, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hz), one_smul]
    · filter_upwards [hne] with z hz
      simp only [smul_eq_mul]
      field_simp
      ring

/-- `Φ` has at most a removable singularity at `s`, seen from the complement of the contour `Γ`:
it grows at most like a power, and is `o((z - s)⁻¹)` along some nontrivial filter, for instance
inside one sector. If `Φ = o((z - s)⁻¹)` in all directions, see `HasWeakSingularity.of_isLittleO`.
-/
def HasWeakSingularity (Φ : ℂ → E) (Γ : Set ℂ) (s : ℂ) : Prop :=
  ∃ N : ℕ, (Φ =O[𝓝[Γᶜ] s] fun z ↦ ((z - s) ^ N)⁻¹) ∧
    ∃ l : Filter ℂ, l.NeBot ∧ l ≤ 𝓝[Γᶜ] s ∧ Φ =o[l] fun z ↦ (z - s)⁻¹

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem HasWeakSingularity.of_isLittleO {Φ : ℂ → E} {Γ : Set ℂ} {s : ℂ} [(𝓝[Γᶜ] s).NeBot]
    (h : Φ =o[𝓝[Γᶜ] s] fun z ↦ (z - s)⁻¹) : HasWeakSingularity Φ Γ s :=
  ⟨1, by simpa using h.isBigO, _, ‹_›, le_rfl, h⟩

/-- `Γ` is a contour with finite exceptional set `S`: a closed set which, near each of its points
outside `S`, is contained in a line. -/
structure IsPiecewiseLinear (Γ S : Set ℂ) : Prop where
  isClosed : IsClosed Γ
  finite : S.Finite
  subset : S ⊆ Γ
  line : ∀ z ∈ Γ \ S, ∃ d : ℂ, d ≠ 0 ∧ ∀ᶠ w in 𝓝 z, w ∈ Γ → ((w - z) * conj d).im = 0

theorem IsPiecewiseLinear.dense_compl {Γ S : Set ℂ} (h : IsPiecewiseLinear Γ S) : Dense Γᶜ := by
  rw [← interior_eq_empty_iff_dense_compl, Set.eq_empty_iff_forall_notMem]
  have key : ∀ z ∈ interior Γ, z ∈ S := by
    intro z hz
    by_contra hzS
    obtain ⟨d, hd, hl⟩ := h.line z ⟨interior_subset hz, hzS⟩
    have h1 : ∀ᶠ w in 𝓝 z, ((w - z) * conj d).im = 0 := by
      filter_upwards [hl, isOpen_interior.mem_nhds hz] with w hw hw' using hw (interior_subset hw')
    have h2 : Tendsto (fun t : ℝ ↦ z + t * (I * d)) (𝓝[≠] 0) (𝓝 z) := by
      have : Continuous fun t : ℝ ↦ z + t * (I * d) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
    have e : (z + t * (I * d) - z) * conj d = ((t * Complex.normSq d : ℝ) : ℂ) * I := by
      push_cast
      rw [← Complex.mul_conj]; ring
    rw [e] at ht
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at ht
    exact (mul_ne_zero ht0 (by simpa using hd)) ht
  intro z hz
  have : (𝓝[≠] z).NeBot := inferInstance
  have hfin : (interior Γ).Finite := h.finite.subset key
  have : ∀ᶠ w in 𝓝[≠] z, w ∈ interior Γ :=
    nhdsWithin_le_nhds (isOpen_interior.mem_nhds hz)
  have h3 : ∀ᶠ w in 𝓝[≠] z, w ∉ interior Γ := by
    have := (hfin.subset (sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds
      (show z ∈ (interior Γ \ {z})ᶜ by simp)
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w hw hwz hwi
    exact hw ⟨hwi, hwz⟩
  obtain ⟨w, hw, hw'⟩ := (this.and h3).exists
  exact hw' hw

/-- **Gluing principle, away from the exceptional points.** If `Φ` is holomorphic off a contour `Γ`
and has no jump at the regular points of `Γ`, then it extends to the complement of `S`. -/
theorem differentiableAt_extendFrom_of_noJump {Γ S : Set ℂ} (hΓ : IsPiecewiseLinear Γ S)
    {Φ : ℂ → E} (hd : DifferentiableOn ℂ Φ Γᶜ)
    (hj : ∀ z ∈ Γ \ S, ∃ b, Tendsto Φ (𝓝[Γᶜ] z) (𝓝 b)) :
    (∀ z ∈ Sᶜ, DifferentiableAt ℂ (extendFrom Γᶜ Φ) z) ∧ ∀ z ∈ Γᶜ, extendFrom Γᶜ Φ z = Φ z := by
  have hdense := hΓ.dense_compl
  have hopen : IsOpen Γᶜ := hΓ.isClosed.isOpen_compl
  have hSo : IsOpen Sᶜ := hΓ.finite.isClosed.isOpen_compl
  set F : ℂ → E := extendFrom Γᶜ Φ with hF
  have hFe : ∀ z ∈ Γᶜ, F z = Φ z := extendFrom_extends hd.continuousOn
  have hcont : ContinuousOn F Sᶜ := by
    refine continuousOn_extendFrom (fun z _ ↦ hdense z) fun z hz ↦ ?_
    by_cases hzΓ : z ∈ Γ
    · exact hj z ⟨hzΓ, hz⟩
    · exact ⟨_, hd.continuousOn z hzΓ⟩
  have hFd : ∀ z ∈ Γᶜ, DifferentiableAt ℂ F z := fun z hz ↦
    (hd.differentiableAt (hopen.mem_nhds hz)).congr_of_eventuallyEq
      (by filter_upwards [hopen.mem_nhds hz] with w hw using hFe w hw)
  refine ⟨fun z hz ↦ ?_, hFe⟩
  by_cases hzΓ : z ∈ Γ
  · obtain ⟨d, hd0, hl⟩ := hΓ.line z ⟨hzΓ, hz⟩
    obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 (hl.and (hSo.mem_nhds hz))
    refine (differentiableOn_of_continuousOn_of_line (p := z) hVo hd0
      (hcont.mono fun w hw ↦ (hV w hw).2) fun w hw hne ↦ ?_).differentiableAt (hVo.mem_nhds hzV)
    exact hFd w fun hwΓ ↦ hne ((hV w hw).1 hwΓ)
  · exact hFd z hzΓ

/-- **Gluing principle.** Let `Φ` be holomorphic off a contour `Γ`. If `Φ` has no jump at the
regular points of `Γ` and at most removable singularities at the exceptional points, then `Φ`
extends to an entire function. -/
theorem exists_entire_of_noJump {Γ S : Set ℂ} (hΓ : IsPiecewiseLinear Γ S) {Φ : ℂ → E}
    (hd : DifferentiableOn ℂ Φ Γᶜ)
    (hj : ∀ z ∈ Γ \ S, ∃ b, Tendsto Φ (𝓝[Γᶜ] z) (𝓝 b))
    (hs : ∀ s ∈ S, HasWeakSingularity Φ Γ s) :
    ∃ F : ℂ → E, Differentiable ℂ F ∧ ∀ z ∈ Γᶜ, F z = Φ z := by
  have hdense := hΓ.dense_compl
  obtain ⟨hFd', hFe⟩ := differentiableAt_extendFrom_of_noJump hΓ hd hj
  set F : ℂ → E := extendFrom Γᶜ Φ with hF
  have hFs : ∀ s ∈ S, DifferentiableAt ℂ F s := by
    intro s hsS
    obtain ⟨N, hO, l, hl0, hl, ho⟩ := hs s hsS
    have hle : 𝓝[Γᶜ] s ≤ 𝓝[≠] s := nhdsWithin_mono _ fun w hw h ↦ hw (h ▸ hΓ.subset hsS)
    have hS' : ∀ᶠ z in 𝓝[≠] s, z ∈ Sᶜ := by
      have := (hΓ.finite.subset (sdiff_subset (t := {s}))).isClosed.isOpen_compl.mem_nhds
        (show s ∈ (S \ {s})ᶜ by simp)
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w hw hwz hwi
      exact hw ⟨hwi, hwz⟩
    have hd1 : ∀ᶠ z in 𝓝[≠] s, DifferentiableAt ℂ F z := hS'.mono hFd'
    have hO1 : F =O[𝓝[≠] s] fun z ↦ ((z - s) ^ N)⁻¹ := by
      obtain ⟨C, hC⟩ := hO.bound
      refine IsBigO.of_bound C ?_
      rw [eventually_nhdsWithin_iff] at hC
      obtain ⟨V, hV, hVo, hsV⟩ := eventually_nhds_iff.1 hC
      filter_upwards [hS', nhdsWithin_le_nhds (hVo.mem_nhds hsV), self_mem_nhdsWithin]
        with z hzS hzV hzs
      have : (𝓝[Γᶜ] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense z)
      have h1 : Tendsto F (𝓝[Γᶜ] z) (𝓝 (F z)) :=
        (hFd' z hzS).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : ContinuousAt (fun z ↦ C * ‖((z - s) ^ N)⁻¹‖) z := by
        have : (z - s) ^ N ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hzs)
        fun_prop (disch := assumption)
      refine le_of_tendsto_of_tendsto h1.norm (h2.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hzV), self_mem_nhdsWithin] with w hw hwΓ
      rw [hFe w hwΓ]
      exact hV w hw hwΓ
    have ho1 : F =o[l] fun z ↦ (z - s)⁻¹ :=
      ho.congr' (by filter_upwards [hl self_mem_nhdsWithin] with w hw using (hFe w hw).symm) .rfl
    have hb := isBigO_one_of_isLittleO_of_le hd1 N hO1 (hl.trans hle) ho1
    have hb' : IsBoundedUnder (· ≤ ·) (𝓝[≠] s) fun z ↦ ‖F z - F s‖ :=
      (isBigO_const_iff.1 (hb.sub (isBigO_const_const (F s) one_ne_zero _))).2
    have ht := tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd1 hb'
    have hFs' : F s = limUnder (𝓝[≠] s) F := by
      refine extendFrom_eq (hdense s) ((ht.mono_left hle).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with w hw using hFe w hw
    rw [← hFs'] at ht
    exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd1
      (continuousAt_iff_punctured_nhds.2 ht)).differentiableAt
  refine ⟨F, fun z ↦ ?_, hFe⟩
  by_cases hz : z ∈ S
  exacts [hFs z hz, hFd' z hz]

/-- **Gluing principle and Liouville's theorem.** Let `Φ` be holomorphic off a contour `Γ`. If `Φ`
has no jump at the regular points of `Γ`, at most removable singularities at the exceptional points,
and tends to `a` at infinity, then `Φ` is identically `a` off `Γ`. -/
theorem eq_const_of_noJump {Γ S : Set ℂ} (hΓ : IsPiecewiseLinear Γ S) {Φ : ℂ → E} {a : E}
    (hd : DifferentiableOn ℂ Φ Γᶜ)
    (hj : ∀ z ∈ Γ \ S, ∃ b, Tendsto Φ (𝓝[Γᶜ] z) (𝓝 b))
    (hs : ∀ s ∈ S, HasWeakSingularity Φ Γ s)
    (hinf : Tendsto Φ (cobounded ℂ ⊓ 𝓟 Γᶜ) (𝓝 a)) : ∀ z ∈ Γᶜ, Φ z = a := by
  have hdense := hΓ.dense_compl
  obtain ⟨F, hFD, hFe⟩ := exists_entire_of_noJump hΓ hd hj hs
  have hFi : Tendsto F (cocompact ℂ) (𝓝 a) := by
    rw [← Metric.cobounded_eq_cocompact, (Metric.nhds_basis_closedBall).tendsto_right_iff]
    intro ε hε
    have h1 := hinf.eventually (Metric.closedBall_mem_nhds a hε)
    rw [eventually_inf_principal, (hasBasis_cobounded_norm).eventually_iff] at h1
    obtain ⟨R, -, hR⟩ := h1
    filter_upwards [(hasBasis_cobounded_norm).mem_of_mem (i := R + 1) trivial] with z hz
    have hcl : IsClosed (F ⁻¹' Metric.closedBall a ε) :=
      Metric.isClosed_closedBall.preimage hFD.continuous
    have hW : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hz' : z ∈ closure ({w : ℂ | R < ‖w‖} ∩ Γᶜ) :=
      hdense.open_subset_closure_inter hW (lt_of_lt_of_le (by linarith) hz)
    refine closure_minimal (fun w hw ↦ ?_) hcl hz'
    rw [mem_preimage, hFe w hw.2]
    exact hR (show R ≤ ‖w‖ from le_of_lt hw.1) hw.2
  intro z hz
  rw [← hFe z hz]
  exact hFD.apply_eq_of_tendsto_cocompact z hFi

end RiemannHilbert
