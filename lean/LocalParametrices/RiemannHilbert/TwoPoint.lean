module

public import LocalParametrices.RiemannHilbert.LaxFamily
public import LocalParametrices.RiemannHilbert.Symmetry
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Linear equations for problems with essential singularities at zero and at infinity

All rays leave the origin and all jumps are constant. The solution `Ψ` may have essential
singularities at infinity and at the origin, which may also depend on the parameter `s`. The
logarithmic derivatives of `Ψ` are then holomorphic away from the origin.

* `hasDerivAt_of_smul`: if `z (Ψ' Ψ⁻¹ - P)` is bounded at the origin and tends to zero at infinity,
  then `Ψ' = P Ψ`.
* `hasDerivAt_param_of_smul`: if `z (∂_s Ψ) Ψ⁻¹` is bounded at the origin and tends to `X` at
  infinity, then `∂_s Ψ = z⁻¹ X Ψ`.
* `isBigO_deriv_at_zero`: if `Ψ F⁻¹ = Q + O(z)` at the origin, then `(Ψ F⁻¹)' = O(1/z)`. The proof
  uses `z ↦ 1 / conj z`, which preserves the rays and their sides, and the result at infinity.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-! ### Derivatives in a parameter -/

section Parameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Let `W s` extend to a holomorphic function away from the origin for every `s` near `s₀`, let `W`
be holomorphic in `s`, and bounded locally uniformly in `s` on large and on small annuli. Then the
derivative of `W` in `s` extends to a holomorphic function away from the origin. -/
theorem exists_punctured_hasDerivAt {Γ : Set ℂ} (hdense : Dense Γᶜ) {W : ℂ → ℂ → E} {s₀ : ℂ}
    (he : ∀ᶠ s in 𝓝 s₀, ∃ F : ℂ → E, (∀ z ≠ 0, DifferentiableAt ℂ F z) ∧ ∀ z ∈ Γᶜ, F z = W s z)
    (hd : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Γᶜ, DifferentiableAt ℂ (fun t ↦ W t z) s)
    (hb : ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Γᶜ, r < ‖z‖ → ‖z‖ < r + 1 → ‖W s z‖ ≤ C)
    (hb0 : ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Γᶜ, r < ‖z‖⁻¹ → ‖z‖⁻¹ < r + 1 →
      ‖W s z‖ ≤ C) :
    ∃ B : ℂ → E, (∀ z ≠ 0, DifferentiableAt ℂ B z) ∧
      ∀ z ∈ Γᶜ, HasDerivAt (fun s ↦ W s z) (B z) s₀ := by
  classical
  have he' : ∀ s, ∃ F : ℂ → E, (∀ z ≠ 0, DifferentiableAt ℂ F z) ∧
      ((∃ F : ℂ → E, (∀ z ≠ 0, DifferentiableAt ℂ F z) ∧ ∀ z ∈ Γᶜ, F z = W s z) →
        ∀ z ∈ Γᶜ, F z = W s z) := by
    intro s
    by_cases h : ∃ F : ℂ → E, (∀ z ≠ 0, DifferentiableAt ℂ F z) ∧ ∀ z ∈ Γᶜ, F z = W s z
    · obtain ⟨F, h1, h2⟩ := h; exact ⟨F, h1, fun _ ↦ h2⟩
    · exact ⟨0, fun _ _ ↦ differentiableAt_const 0, fun h' ↦ absurd h' h⟩
  choose F hFd hF using he'
  replace hF : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Γᶜ, F s z = W s z := he.mono hF
  have hF0 := hF.self_of_nhds
  set q : ℂ → ℂ → E := fun s z ↦ (s - s₀)⁻¹ • (F s z - F s₀ z)
  have hqd : ∀ s, ∀ z ≠ 0, DifferentiableAt ℂ (q s) z := fun s z hz ↦
    ((hFd s z hz).sub (hFd s₀ z hz)).const_smul _
  -- the annuli
  set A : ℝ → Set ℂ := fun r ↦ {z | r⁻¹ < ‖z‖ ∧ ‖z‖ < r}
  have hAo : ∀ r, IsOpen (A r) := fun r ↦
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA0 : ∀ r, 0 < r → ∀ z ∈ closure (A r), z ≠ 0 := by
    intro r hr z hz h0
    have h1 : closure (A r) ⊆ {z | r⁻¹ ≤ ‖z‖} := closure_minimal (fun w hw ↦ hw.1.le)
      (isClosed_le continuous_const continuous_norm)
    have h2 : r⁻¹ ≤ ‖z‖ := h1 hz
    rw [h0, norm_zero] at h2
    exact (inv_pos.2 hr).not_ge h2
  have hC : ∀ᶠ r : ℝ in atTop, UniformCauchySeqOn q (𝓝[≠] s₀) (A r) := by
    filter_upwards [hb, hb0, eventually_gt_atTop 0] with r ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ hr
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 ((hC₁.and hC₂).and (hd.and hF))
    set C' := max (max C₁ C₂) 0
    set K := 4 * C' / δ / δ
    have hK : 0 ≤ K := by positivity
    set T : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + 1} ∪ {z | r < ‖z‖⁻¹ ∧ ‖z‖⁻¹ < r + 1}
    have h1 : ∀ s ∈ ball s₀ δ \ {s₀}, ∀ z ∈ Γᶜ, z ∈ T →
        ‖q s z - deriv (fun t ↦ W t z) s₀‖ ≤ K * dist s s₀ := by
      intro s hs z hz hzT
      have h2 := norm_dslope_sub_deriv_le (g := fun t ↦ W t z) (C := C')
        (fun t ht ↦ ((hδ' t ht).2.1 z hz).differentiableWithinAt)
        (fun t ht ↦ by
          rcases hzT with h | h
          · exact ((hδ' t ht).1.1 z hz h.1 h.2).trans
              ((le_max_left _ _).trans (le_max_left _ _))
          · exact ((hδ' t ht).1.2 z hz h.1 h.2).trans
              ((le_max_right _ _).trans (le_max_left _ _))) hs.1
      rwa [dslope_of_ne _ hs.2, slope_def_module, ← (hδ' s hs.1).2.2 z hz, ← hF0 z hz] at h2
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    have h2 : ∀ᶠ s in 𝓝[≠] s₀, s ∈ ball s₀ δ \ {s₀} ∧ K * dist s s₀ < ε / 3 := by
      have h3 : Tendsto (fun s ↦ K * dist s s₀) (𝓝 s₀) (𝓝 (K * dist s₀ s₀)) := by
        have : Continuous fun s ↦ K * dist s s₀ := by fun_prop
        exact this.tendsto _
      rw [dist_self, mul_zero] at h3
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds s₀ hδ),
        nhdsWithin_le_nhds (h3.eventually_lt_const (show 0 < ε / 3 by positivity))] with s i1 i2 i3
        using ⟨⟨i2, i1⟩, i3⟩
    filter_upwards [h2.prod_mk h2] with ⟨s, t⟩ ⟨hs, ht⟩ z hz
    refine hεu ?_
    have h3 : ∀ z ∈ Γᶜ, z ∈ T → ‖q s z - q t z‖ ≤ 2 * ε / 3 := by
      intro z hz hzT
      have i1 := h1 s hs.1 z hz hzT
      have i2 := h1 t ht.1 z hz hzT
      have := norm_sub_le (q s z - deriv (fun t ↦ W t z) s₀) (q t z - deriv (fun t ↦ W t z) s₀)
      rw [sub_sub_sub_cancel_right] at this
      linarith [hs.2, ht.2]
    have hqc : ∀ z ≠ 0, DifferentiableAt ℂ (fun z ↦ q s z - q t z) z := fun z hz ↦
      (hqd s z hz).sub (hqd t z hz)
    have hTo : IsOpen (T ∩ {0}ᶜ) := by
      have e : T ∩ {0}ᶜ = ({z | r < ‖z‖ ∧ ‖z‖ < r + 1} ∪
          {z : ℂ | r * ‖z‖ < 1 ∧ 1 < (r + 1) * ‖z‖}) ∩ {0}ᶜ := by
        ext z
        simp only [T, mem_inter_iff, mem_union, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
        refine and_congr_left fun h0 ↦ or_congr_right ?_
        have hz : 0 < ‖z‖ := norm_pos_iff.2 h0
        rw [← one_div, lt_div_iff₀ hz, div_lt_iff₀ hz]
      rw [e]
      refine IsOpen.inter (.union ?_ ?_) isOpen_compl_singleton
      · exact (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      · exact (isOpen_lt (continuous_const.mul continuous_norm) continuous_const).inter
          (isOpen_lt continuous_const (continuous_const.mul continuous_norm))
    have h4 : ∀ z ∈ T, z ≠ 0 → ‖q s z - q t z‖ ≤ 2 * ε / 3 := by
      intro z hz h0
      have hz' : z ∈ closure ((T ∩ {0}ᶜ) ∩ Γᶜ) :=
        hdense.open_subset_closure_inter hTo ⟨hz, h0⟩
      have hne : (𝓝[(T ∩ {0}ᶜ) ∩ Γᶜ] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz'
      refine le_of_tendsto (x := 𝓝[(T ∩ {0}ᶜ) ∩ Γᶜ] z)
        ((hqc z h0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using h3 w hw.2 hw.1.1
    have hr' : 0 < r + 1 / 2 := by positivity
    have hsub : A r ⊆ A (r + 1 / 2) := fun w hw ↦
      ⟨(inv_strictAnti₀ hr (by linarith)).trans hw.1, hw.2.trans (by linarith)⟩
    have h5 := norm_le_of_forall_mem_frontier_norm_le (U := A (r + 1 / 2))
      (f := fun z ↦ q s z - q t z) (C := 2 * ε / 3)
      (isBounded_ball.subset fun w hw ↦ mem_ball_zero_iff.2 hw.2)
      ⟨fun w hw ↦ (hqc w (hA0 _ hr' w (subset_closure hw))).differentiableWithinAt,
        fun w hw ↦ (hqc w (hA0 _ hr' w hw)).continuousAt.continuousWithinAt⟩ (fun w hw ↦ ?_)
      (subset_closure (hsub hz))
    · rw [dist_eq_norm]
      linarith
    · have hw0 := hA0 _ hr' w (frontier_subset_closure hw)
      have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
      refine h4 w ?_ hw0
      rw [(hAo _).frontier_eq] at hw
      have h6 : (r + 1 / 2)⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ r + 1 / 2 :=
        closure_minimal (s := A (r + 1 / 2))
          (t := {z : ℂ | (r + 1 / 2)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r + 1 / 2})
          (fun w hw ↦ ⟨hw.1.le, hw.2.le⟩) ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)) hw.1
      by_cases h7 : ‖w‖ < r + 1 / 2
      · have h8 : ‖w‖ = (r + 1 / 2)⁻¹ :=
          le_antisymm (not_lt.1 fun h ↦ hw.2 ⟨h, h7⟩) h6.1
        right
        change r < ‖w‖⁻¹ ∧ ‖w‖⁻¹ < r + 1
        rw [h8, inv_inv]
        constructor <;> linarith
      · have h8 : ‖w‖ = r + 1 / 2 := le_antisymm h6.2 (not_lt.1 h7)
        left
        change r < ‖w‖ ∧ ‖w‖ < r + 1
        rw [h8]
        constructor <;> linarith
  have hmem : ∀ z : ℂ, z ≠ 0 → ∀ᶠ r : ℝ in atTop, z ∈ A r := by
    intro z hz
    have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
    filter_upwards [eventually_gt_atTop ‖z‖, eventually_gt_atTop ‖z‖⁻¹] with r h1 h2
    exact ⟨inv_lt_of_inv_lt₀ hp h2, h1⟩
  have hlim : ∀ z, ∃ b, z ≠ 0 → Tendsto (fun s ↦ q s z) (𝓝[≠] s₀) (𝓝 b) := by
    intro z
    by_cases hz : z = 0
    · exact ⟨0, fun h ↦ absurd hz h⟩
    obtain ⟨r, hr, hzr⟩ := (hC.and (hmem z hz)).exists
    obtain ⟨b, hb⟩ := CompleteSpace.complete (hr.cauchy_map hzr)
    exact ⟨b, fun _ ↦ hb⟩
  choose B hB using hlim
  have hne : ∀ z ∈ Γᶜ, z ≠ 0 → HasDerivAt (fun s ↦ W s z) (B z) s₀ := by
    intro z hz h0
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hB z h0).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hF] with s hs
    rw [slope_def_module, ← hs z hz, ← hF0 z hz]
  refine ⟨Function.update B 0 (deriv (fun s ↦ W s 0) s₀), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨r, hr, hzr⟩ := (hC.and (hmem z hz)).exists
    have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr.2
    have h1 := (hr.tendstoUniformlyOn_of_tendsto fun w hw ↦
      hB w (hA0 r hr0 w (subset_closure hw))).tendstoLocallyUniformlyOn
    refine ((h1.differentiableOn (.of_forall fun s w hw ↦
      (hqd s w (hA0 r hr0 w (subset_closure hw))).differentiableWithinAt) (hAo r)).differentiableAt
        ((hAo r).mem_nhds hzr)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using Function.update_of_ne hw _ _
  · by_cases h0 : z = 0
    · subst h0
      rw [Function.update_self]
      exact (hd.self_of_nhds 0 hz).hasDerivAt
    · rw [Function.update_of_ne h0]
      exact hne z hz h0

end Parameter

/-! ### The linear equations -/

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Finite ι] {D : JumpData n ι}

/-- A function without jumps, holomorphic off rays from the origin, bounded at the origin and with
the limit `a` at infinity is constant. -/
theorem JumpData.eq_const_of_isBigO_one
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (hb : D.basePoints = {0}) {Φ : ℂ → Matrix n n ℂ} {a : Matrix n n ℂ}
    (hd : DifferentiableOn ℂ Φ D.contourᶜ)
    (hj : ∀ z ∈ D.contour \ D.basePoints, ∃ b, Tendsto Φ (𝓝[D.contourᶜ] z) (𝓝 b))
    (h0 : Φ =O[𝓝[D.contourᶜ] 0] fun _ ↦ (1 : ℝ))
    (hinf : Tendsto Φ (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (𝓝 a)) : ∀ z ∈ D.contourᶜ, Φ z = a := by
  have hΓ := D.isPiecewiseLinear hdisj
  refine eq_const_of_noJump hΓ hd hj (fun w hw ↦ ?_) hinf
  have hw' : w = 0 := by rwa [hb] at hw
  subst hw'
  have : (𝓝[D.contourᶜ] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hΓ.dense_compl 0)
  exact .of_isBigO_one (hΓ.subset hw) h0

/-- **The equation in `z`**, with poles at the origin. -/
theorem hasDerivAt_of_smul {Ψ P : ℂ → Matrix n n ℂ} {J : ι → Matrix n n ℂ}
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (hb : D.basePoints = {0}) (hJ : ∀ k z, D.jump k z = J k) (hJ1 : ∀ k, (J k).det = 1)
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ) (h1 : ∀ z ∈ D.contourᶜ, (Ψ z).det = 1)
    (hP : ∀ z ≠ 0, DifferentiableAt ℂ P z)
    (h0 : (fun z ↦ z • (deriv Ψ z * (Ψ z)⁻¹ - P z)) =O[𝓝[D.contourᶜ] 0] fun _ ↦ (1 : ℝ))
    (hinf : Tendsto (fun z ↦ z • (deriv Ψ z * (Ψ z)⁻¹ - P z)) (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (𝓝 0)) :
    ∀ z ∈ D.contourᶜ, HasDerivAt Ψ (P z * Ψ z) z := by
  have hΓ := D.isPiecewiseLinear hdisj
  have hΓo : IsOpen D.contourᶜ := hΓ.isClosed.isOpen_compl
  have hne : ∀ z ∈ D.contourᶜ, z ≠ 0 := fun z hz h ↦ hz (hΓ.subset (by rw [hb]; exact h))
  have key := JumpData.eq_const_of_isBigO_one hdisj hb
    (Φ := fun z ↦ z • (deriv Ψ z * (Ψ z)⁻¹ - P z)) (a := 0) (fun z hz ↦ ?_) (fun z hz ↦ ?_) h0 hinf
  · intro z hz
    have h2 : deriv Ψ z * (Ψ z)⁻¹ = P z :=
      sub_eq_zero.1 ((smul_eq_zero.1 (key z hz)).resolve_left (hne z hz))
    have hu : IsUnit (Ψ z).det := by rw [h1 z hz]; exact isUnit_one
    rw [← h2, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    exact (hd.differentiableAt (hΓo.mem_nhds hz)).hasDerivAt
  · refine DifferentiableAt.differentiableWithinAt (differentiableAt_id.smul (((hd.deriv
      hΓo).differentiableAt (hΓo.mem_nhds hz) |>.mul (DifferentiableAt.matrix_inv
        (hd.differentiableAt (hΓo.mem_nhds hz)) ?_)).sub (hP z (hne z hz))))
    filter_upwards [hΓo.mem_nhds hz] with w hw using h1 w hw
  · obtain ⟨b, hb'⟩ := exists_tendsto_logDeriv hdisj (.of_const hJ hJ1) hd hj h1 hz
    have hz0 : z ≠ 0 := fun h ↦ hz.2 (by rw [hb]; exact h)
    exact ⟨_, (tendsto_id.mono_left nhdsWithin_le_nhds).smul
      (hb'.sub ((hP z hz0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))⟩

/-- **The equation in the parameter**, with a simple pole at the origin. -/
theorem hasDerivAt_param_of_smul {Ψ : ℂ → ℂ → Matrix n n ℂ} {s₀ : ℂ} {X : Matrix n n ℂ}
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (hb : D.basePoints = {0}) (hJ1 : ∀ k z, (D.jump k z).det = 1)
    (hsol : ∀ᶠ s in 𝓝 s₀, DifferentiableOn ℂ (Ψ s) D.contourᶜ ∧ D.HasJump (Ψ s))
    (h1 : ∀ z ∈ D.contourᶜ, (Ψ s₀ z).det = 1)
    (hd : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ D.contourᶜ, DifferentiableAt ℂ (fun t ↦ Ψ t z) s)
    (hbd : ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ D.contourᶜ, r < ‖z‖ → ‖z‖ < r + 1 →
      ‖Ψ s z * (Ψ s₀ z)⁻¹‖ ≤ C)
    (hbd0 : ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ D.contourᶜ, r < ‖z‖⁻¹ → ‖z‖⁻¹ < r + 1 →
      ‖Ψ s z * (Ψ s₀ z)⁻¹‖ ≤ C)
    (h0 : (fun z ↦ z • (deriv (fun s ↦ Ψ s z) s₀ * (Ψ s₀ z)⁻¹))
      =O[𝓝[D.contourᶜ] 0] fun _ ↦ (1 : ℝ))
    (hinf : Tendsto (fun z ↦ z • (deriv (fun s ↦ Ψ s z) s₀ * (Ψ s₀ z)⁻¹))
      (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (𝓝 X)) :
    ∀ z ∈ D.contourᶜ, HasDerivAt (fun s ↦ Ψ s z) (z⁻¹ • X * Ψ s₀ z) s₀ := by
  have hΓ := D.isPiecewiseLinear hdisj
  have hne : ∀ z ∈ D.contourᶜ, z ≠ 0 := fun z hz h ↦ hz (hΓ.subset (by rw [hb]; exact h))
  obtain ⟨B, hB, hB'⟩ := exists_punctured_hasDerivAt hΓ.dense_compl
    (W := fun s z ↦ Ψ s z * (Ψ s₀ z)⁻¹) (s₀ := s₀) (by
      filter_upwards [hsol] with s hs
      obtain ⟨i1, i2⟩ := differentiableAt_extendFrom_of_noJump hΓ
        (hs.1.mul (ModelRHP.differentiable_adjugate.comp_differentiableOn hsol.self_of_nhds.1))
        fun _ ↦ exists_tendsto_mul_adjugate hJ1 hs.2 hsol.self_of_nhds.2
      refine ⟨_, fun z hz ↦ i1 z (by rw [hb]; exact hz), fun z hz ↦ ?_⟩
      rw [i2 z hz, Matrix.inv_def, h1 z hz, Ring.inverse_one, one_smul]; rfl)
    (hd.mono fun s hs z hz ↦ (hs z hz).mul_const _) hbd hbd0
  have hBd : ∀ z ∈ D.contourᶜ, deriv (fun s ↦ Ψ s z) s₀ * (Ψ s₀ z)⁻¹ = B z := fun z hz ↦
    ((hd.self_of_nhds z hz).hasDerivAt.mul_const _).unique (hB' z hz)
  have hc : ∀ z ≠ 0, DifferentiableAt ℂ (fun z ↦ z • B z) z := fun z hz ↦
    differentiableAt_id.smul (hB z hz)
  have key := JumpData.eq_const_of_isBigO_one hdisj hb (Φ := fun z ↦ z • B z) (a := X)
    (fun z hz ↦ (hc z (hne z hz)).differentiableWithinAt)
    (fun z hz ↦ ⟨_, (hc z fun h ↦ hz.2 (by rw [hb]; exact h)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds⟩) (h0.congr' ?_ .rfl) (hinf.congr' ?_)
  · intro z hz
    have h2 : deriv (fun s ↦ Ψ s z) s₀ * (Ψ s₀ z)⁻¹ = z⁻¹ • X := by
      rw [hBd z hz, ← key z hz, smul_smul, inv_mul_cancel₀ (hne z hz), one_smul]
    have hu : IsUnit (Ψ s₀ z).det := by rw [h1 z hz]; exact isUnit_one
    rw [← h2, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    exact (hd.self_of_nhds z hz).hasDerivAt
  · filter_upwards [self_mem_nhdsWithin] with z hz using by rw [hBd z hz]
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using by rw [hBd z hz]

/-! ### Inversion -/

/-- `F` in the variable `1 / conj w`, with conjugated entries. -/
noncomputable def conjInv (F : ℂ → Matrix n n ℂ) (w : ℂ) : Matrix n n ℂ := (F (conj w⁻¹)).map conj

omit [Fintype n] [DecidableEq n] in
theorem conjInv_conjInv (F : ℂ → Matrix n n ℂ) (z : ℂ) : (conjInv F (conj z⁻¹)).map conj = F z := by
  ext i j; simp [conjInv]

set_option linter.unusedDecidableInType false in
theorem isBigO_map_conj {F : ℂ → Matrix n n ℂ} {l : Filter ℂ} {g : ℂ → ℝ} (h : F =O[l] g) :
    (fun z ↦ (F z).map conj) =O[l] g :=
  isBigO_matrix fun i j ↦ (isBigO_entry h i j).norm_left.congr_left (fun _ ↦ (norm_conj _).symm)
    |>.of_norm_left

/-- `w ↦ 1 / conj w` exchanges the origin and infinity. -/
theorem tendsto_conj_inv_zero {S : Set ℂ} (hS : ∀ z ∈ S, conj z⁻¹ ∈ S) :
    Tendsto (fun z : ℂ ↦ conj z⁻¹) (𝓝[≠] 0 ⊓ 𝓟 S) (cobounded ℂ ⊓ 𝓟 S) :=
  (tendsto_conj_cobounded.comp tendsto_inv₀_nhdsNE_zero).inf (tendsto_principal_principal.2 hS)

theorem tendsto_conj_inv_infinity {S : Set ℂ} (hS : ∀ z ∈ S, conj z⁻¹ ∈ S) :
    Tendsto (fun z : ℂ ↦ conj z⁻¹) (cobounded ℂ ⊓ 𝓟 S) (𝓝 0 ⊓ 𝓟 S) := by
  refine Tendsto.inf ?_ (tendsto_principal_principal.2 hS)
  have h := (continuous_conj.tendsto (0 : ℂ)).comp (tendsto_inv₀_cobounded (α := ℂ))
  rwa [map_zero] at h

/-- The rays from the origin and their sides are invariant. -/
theorem Ray.conj_inv_mul {γ : Ray} (h0 : γ.base = 0) {z : ℂ} (hz : z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (conj z⁻¹ - γ.base) * conj γ.dir = r * ((z - γ.base) * conj γ.dir) := by
  refine ⟨(normSq z)⁻¹, inv_pos.2 (normSq_pos.2 hz), ?_⟩
  have h1 : conj z⁻¹ = ((normSq z)⁻¹ : ℝ) * z := by
    rw [inv_def, map_mul, conj_conj, conj_ofReal, mul_comm]
  rw [h0, sub_zero, sub_zero, h1]; ring

theorem Ray.conj_inv_mem {γ : Ray} (h0 : γ.base = 0) {z : ℂ} (hz : z ≠ 0) :
    (conj z⁻¹ ∈ γ.carrier ↔ z ∈ γ.carrier) ∧ (conj z⁻¹ ∈ γ.left ↔ z ∈ γ.left) ∧
      (conj z⁻¹ ∈ γ.right ↔ z ∈ γ.right) ∧ (conj z⁻¹ ∈ γ.closedCarrier ↔ z ∈ γ.closedCarrier) := by
  obtain ⟨r, hr, h⟩ := γ.conj_inv_mul h0 hz
  have h1 : ((conj z⁻¹ - γ.base) * conj γ.dir).re = r * ((z - γ.base) * conj γ.dir).re := by
    rw [h, re_ofReal_mul]
  have h2 : ((conj z⁻¹ - γ.base) * conj γ.dir).im = r * ((z - γ.base) * conj γ.dir).im := by
    rw [h, im_ofReal_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [γ.mem_carrier_iff, γ.mem_carrier_iff, h1, h2, mul_pos_iff_of_pos_left hr,
      mul_eq_zero_iff_left hr.ne']
  · change 0 < _ ↔ 0 < _
    rw [h2, mul_pos_iff_of_pos_left hr]
  · change _ < 0 ↔ _ < 0
    rw [h2, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hr, neg_pos]
  · change _ ∧ _ ↔ _ ∧ _
    rw [h1, h2, mul_nonneg_iff_of_pos_left hr, mul_eq_zero_iff_left hr.ne']

omit [Fintype n] [DecidableEq n] [Finite ι] in
theorem JumpData.conj_inv_mem_compl (h0 : ∀ k, (D.ray k).base = 0) {z : ℂ}
    (hz : z ∈ D.contourᶜ) : conj z⁻¹ ∈ D.contourᶜ := by
  by_cases h : z = 0
  · subst h; simpa using hz
  intro h1
  obtain ⟨k, hk⟩ := mem_iUnion.1 h1
  exact hz (mem_iUnion.2 ⟨k, (Ray.conj_inv_mem (h0 k) h).2.2.2.1 hk⟩)

/-- The rays with the conjugated jumps. -/
noncomputable def conjJumpData (D : JumpData n ι) : JumpData n ι where
  ray := D.ray
  jump k z := (D.jump k (conj z⁻¹)).map conj

omit [Finite ι] [DecidableEq n] in
theorem hasJump_conjInv (h0 : ∀ k, (D.ray k).base = 0) {Ψ : ℂ → Matrix n n ℂ} (hj : D.HasJump Ψ) :
    (conjJumpData D).HasJump (conjInv Ψ) := by
  intro k z hz _
  have hz0 : z ≠ 0 := fun h ↦ (D.ray k).base_notMem_carrier (by rw [h0 k, ← h]; exact hz)
  obtain ⟨A, hA, hA'⟩ := hj k _ ((Ray.conj_inv_mem (h0 k) hz0).1.2 hz)
    (D.notMem_basePoints h0 ((Ray.conj_inv_mem (h0 k) hz0).1.2 hz))
  have hc : ContinuousAt (fun w : ℂ ↦ conj w⁻¹) z :=
    continuous_conj.continuousAt.comp (continuousAt_inv₀ hz0)
  have hm : Continuous fun M : Matrix n n ℂ ↦ M.map conj :=
    Continuous.matrix_map continuous_id continuous_conj
  have hside : ∀ S : Set ℂ, (∀ w ≠ 0, w ∈ S → conj w⁻¹ ∈ S) →
      Tendsto (fun w : ℂ ↦ conj w⁻¹) (𝓝[S] z) (𝓝[S] (conj z⁻¹)) := by
    intro S hS
    refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)] with w hw hw0
      using hS w hw0 hw
  refine ⟨A.map conj, (hm.tendsto A).comp (hA.comp (hside _ fun w hw h ↦
    (Ray.conj_inv_mem (h0 k) hw).2.2.1.2 h)), ?_⟩
  have h1 := (hm.tendsto _).comp (hA'.comp (hside _ fun w hw h ↦
    (Ray.conj_inv_mem (h0 k) hw).2.1.2 h))
  rwa [Matrix.map_mul] at h1

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
theorem hasDerivAt_conjInv {F : ℂ → Matrix n n ℂ} {w : ℂ} (hw : w ≠ 0)
    (h : DifferentiableAt ℂ F (conj w⁻¹)) :
    HasDerivAt (conjInv F) (-(w ^ 2)⁻¹ • (deriv F (conj w⁻¹)).map conj) w := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  have h1 := hasDerivAt_entry h.hasDerivAt i j
  have h2 : HasDerivAt (fun x ↦ conj (F (conj x) i j)) (conj (deriv F (conj w⁻¹) i j)) w⁻¹ :=
    by
    have h3 := (show HasDerivAt (fun x ↦ F x i j) _ (conj w⁻¹) from h1).conj_conj
    rwa [conj_conj] at h3
  exact (h2.comp w (hasDerivAt_inv hw)).congr_deriv (mul_comm _ _)

/-- **Differentiating the behaviour at the origin.** Let `Ψ` have constant jumps on rays from the
origin. If `Ψ F⁻¹ = Q + O(z)` at the origin, uniformly off the contour, then
`(Ψ F⁻¹)' = O(1/z)` there. The condition on `F` near the rays is stated in the variable
`1 / conj z`. -/
theorem isBigO_deriv_at_zero {Ψ F : ℂ → Matrix n n ℂ} {J : ι → Matrix n n ℂ} {Q : Matrix n n ℂ}
    (h0 : ∀ k, (D.ray k).base = 0)
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (h0Γ : (0 : ℂ) ∈ D.contour) (hJ : ∀ k z, D.jump k z = J k) (hJ1 : ∀ k, (J k).det = 1)
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ)
    (hg : ∀ k, ∃ Rr Rl, RayGauge (D.ray k) (conjInv F) ((J k).map conj) 1 1 Rr Rl)
    (hF : ∀ᶠ z in 𝓝[D.contourᶜ] 0, DifferentiableAt ℂ F z ∧ (F z).det = 1)
    (hQ : (fun z ↦ Ψ z * (F z)⁻¹ - Q) =O[𝓝[D.contourᶜ] 0] fun z ↦ ‖z‖) :
    (deriv fun z ↦ Ψ z * (F z)⁻¹) =O[𝓝[D.contourᶜ] 0] fun z ↦ ‖z‖⁻¹ := by
  have hΓo : IsOpen D.contourᶜ := (D.isPiecewiseLinear hdisj).isClosed.isOpen_compl
  have hS : ∀ z ∈ D.contourᶜ, conj z⁻¹ ∈ D.contourᶜ := fun z ↦ D.conj_inv_mem_compl h0
  have hne : ∀ z ∈ D.contourᶜ, z ≠ 0 := fun z hz h ↦ hz (h ▸ h0Γ)
  have hinf := tendsto_conj_inv_infinity hS
  rw [← nhdsWithin] at hinf
  have hzero : Tendsto (fun z : ℂ ↦ conj z⁻¹) (𝓝[D.contourᶜ] 0) (cobounded ℂ ⊓ 𝓟 D.contourᶜ) := by
    refine (tendsto_conj_inv_zero hS).mono_left ?_
    exact le_inf (nhdsWithin_mono _ fun z hz ↦ hne z hz) inf_le_right
  have hmapinv : ∀ M : Matrix n n ℂ, (M.map conj)⁻¹ = M⁻¹.map conj := fun M ↦ by
    have e : ∀ A : Matrix n n ℂ, A.map conj = A.conjTranspose.transpose := fun A ↦ by ext; rfl
    rw [e, e, Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]
  have hmapdet : ∀ M : Matrix n n ℂ, (M.map conj).det = conj M.det := fun M ↦
    ((starRingEnd ℂ).map_det M).symm
  have e1 : ∀ w, conjInv Ψ w * (conjInv F w)⁻¹ = conjInv (fun z ↦ Ψ z * (F z)⁻¹) w := fun w ↦ by
    rw [conjInv, conjInv, conjInv, hmapinv, Matrix.map_mul]
  have key := isBigO_deriv_of_gauge (D := conjJumpData D) (Ψ := conjInv Ψ) (R := conjInv F)
    (E := fun _ ↦ Q.map conj) (J := fun k ↦ (J k).map conj) one_pos zero_le_one hdisj
    (.of_const (fun k z ↦ by simp only [conjJumpData, hJ]) fun k ↦ by rw [hmapdet, hJ1, map_one])
    (fun w hw ↦ ?_) (hasJump_conjInv h0 hj) (JumpData.separated_of_base_zero h0 hdisj 1) hg ?_
    (.of_forall fun _ ↦ differentiableAt_const _) (isBigO_const_const _ one_ne_zero _) ?_
  · have hc : ∀ x, deriv (fun _ : ℂ ↦ Q.map conj) x = 0 := fun x ↦ (hasDerivAt_const x _).deriv
    simp only [e1, hc, sub_zero] at key
    have hdiff : ∀ᶠ z in 𝓝[D.contourᶜ] 0, DifferentiableAt ℂ (fun z ↦ Ψ z * (F z)⁻¹) z := by
      filter_upwards [hF, self_mem_nhdsWithin] with z hz hzΓ
      exact (hd.differentiableAt (hΓo.mem_nhds hzΓ)).mul
        (hz.1.matrix_inv_of_ne (by rw [hz.2]; exact one_ne_zero))
    have h3 : (fun z : ℂ ↦ (conj z⁻¹ ^ 2)) =O[𝓝[D.contourᶜ] 0] fun z ↦ ‖z‖⁻¹ ^ 2 :=
      .of_bound 1 (.of_forall fun z ↦ by simp)
    have h4 := (isBigO_map_conj (h3.smul (key.comp_tendsto hzero))).neg_left
    refine h4.congr' ?_ ?_
    · filter_upwards [hdiff, self_mem_nhdsWithin] with z hz hzΓ
      have hz0 := hne z hzΓ
      have hw : conj z⁻¹ ≠ 0 := by simpa using hz0
      have e2 : conj (conj z⁻¹)⁻¹ = z := by simp
      have h5 := hasDerivAt_conjInv (F := fun z ↦ Ψ z * (F z)⁻¹) hw (by rwa [e2])
      rw [Function.comp_apply, h5.deriv, e2, neg_smul, smul_neg,
        smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hw), one_smul]
      ext i j; simp
    · filter_upwards [self_mem_nhdsWithin] with z hzΓ
      have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (hne z hzΓ)
      simp only [Function.comp_apply, norm_conj, norm_inv, Real.rpow_neg_one, inv_inv, smul_eq_mul]
      field_simp
  · refine (hasDerivAt_conjInv (hne w hw) (hd.differentiableAt
      (hΓo.mem_nhds (hS w hw)))).differentiableAt.differentiableWithinAt
  · filter_upwards [hinf.eventually hF, mem_inf_of_right (mem_principal_self _)] with w hw hwΓ
    refine ⟨(hasDerivAt_conjInv (hne w hwΓ) hw.1).differentiableAt, ?_⟩
    rw [conjInv, hmapdet, hw.2, map_one]
  · have h5 := isBigO_map_conj (hQ.comp_tendsto hinf)
    refine h5.congr (fun w ↦ ?_) fun w ↦ ?_
    · rw [e1]; ext i j
      simp only [conjInv, Function.comp_apply, Matrix.map_apply, Matrix.sub_apply, map_sub]
    · simp [Real.rpow_neg_one]

end RiemannHilbert
