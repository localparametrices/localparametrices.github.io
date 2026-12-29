module

public import LocalParametrices.RiemannHilbert.Extension
public import LocalParametrices.RiemannHilbert.Expansion
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Differential equations from constant jumps

Let `Ψ s z` solve a Riemann-Hilbert problem with jump matrices which depend neither on `z` nor on
the parameter `s`. Then `∂_z Ψ` and `∂_s Ψ` have the same jumps as `Ψ`, and therefore `(∂_z Ψ) Ψ⁻¹`
and `(∂_s Ψ) Ψ⁻¹` have none. This file turns the observation into theorems.

* `hasDerivAt_of_tendsto`: the equation `∂_z Ψ = P Ψ`, from the behaviour of `(∂_z Ψ) Ψ⁻¹ - P` at
  the base points and at infinity.
* `hasDerivAt_param_of_tendsto`: the equation `∂_s Ψ = P Ψ`.
* `differentiableAt_coeff`, `isBigO_deriv_param`: a locally uniform expansion at infinity may be
  differentiated in the parameter.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator

namespace RiemannHilbert

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-! ### The equation in the spectral variable -/

/-- `Ψ' Ψ⁻¹` has no jump on the rays, if the jumps of `Ψ` are piecewise constant. -/
theorem exists_tendsto_logDeriv [Finite ι] {D : JumpData n ι} {Ψ : ℂ → Matrix n n ℂ}
    {J : ι → Matrix n n ℂ}
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (hJ : D.IsPiecewiseConst J)
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ) (h1 : ∀ z ∈ D.contourᶜ, (Ψ z).det = 1)
    {z : ℂ} (hz : z ∈ D.contour \ D.basePoints) :
    ∃ b, Tendsto (fun z ↦ deriv Ψ z * (Ψ z)⁻¹) (𝓝[D.contourᶜ] z) (𝓝 b) := by
  have hΓ := D.isPiecewiseLinear hdisj
  obtain ⟨k, hk⟩ := D.exists_mem_carrier hz
  have hJu : IsUnit (D.jump k z).det := by rw [hJ.det_jump]; exact isUnit_one
  have hside : ∀ᶠ w in 𝓝 z, w ∈ (D.ray k).left ∪ (D.ray k).right ∪ (D.ray k).carrier := by
    filter_upwards [(D.ray k).eventually_left_or_right hk] with w hw
    by_cases hwk : w ∈ (D.ray k).carrier
    exacts [Or.inr hwk, Or.inl (hw hwk)]
  obtain ⟨B, hBs, hBo, hzB⟩ := _root_.mem_nhds_iff.1
    (((hside.and (D.eventually_mem_carrier hdisj hk hz.2)).and (hJ.eventually_eq k z hk hz.2)).and
      (hΓ.finite.isClosed.isOpen_compl.mem_nhds hz.2))
  obtain ⟨G, hG, hGr, hGl⟩ := D.exists_extension (fun w hw ↦ (hBs hw.1).1.2 hw.2)
    (hJ.det_jump k z) hd hj hBo (fun w hw ↦ (hBs hw).2) (fun w hw ↦ (hBs hw).1.1.1)
    fun w hw ↦ (hBs hw.1).1.1.2 hw.2
  have hoff : ∀ w ∈ B ∩ D.contourᶜ, w ∈ (D.ray k).left ∨ w ∈ (D.ray k).right := by
    intro w hw
    rcases (hBs hw.1).1.1.1 with h | h
    · exact h
    · refine absurd (mem_iUnion.2 ⟨k, ?_⟩) hw.2
      rw [Ray.closedCarrier_eq]; exact mem_insert_of_mem _ h
  -- the determinant of the continuation
  have hdet : ∀ w ∈ B, (G w).det = 1 := by
    have h3 : ∀ w ∈ B ∩ D.contourᶜ, (G w).det = 1 := by
      intro w hw
      rcases hoff w hw with h | h
      · have := h1 w hw.2
        rwa [hGl w ⟨hw.1, h⟩, Matrix.det_mul, hJ.det_jump, mul_one] at this
      · rw [← hGr w ⟨hw.1, h⟩]; exact h1 w hw.2
    intro w hw
    have h4 : w ∈ closure (B ∩ D.contourᶜ) := hΓ.dense_compl.open_subset_closure_inter hBo hw
    have hne : (𝓝[B ∩ D.contourᶜ] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h4
    have h5 : Tendsto (fun x ↦ (G x).det) (𝓝[B ∩ D.contourᶜ] w) (𝓝 (G w).det) :=
      ((ModelRHP.differentiable_det.continuous.tendsto _).comp
        (hG.differentiableAt (hBo.mem_nhds hw)).continuousAt).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h5.congr' ?_) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx using h3 x hx
  have hGz := hG.differentiableAt (hBo.mem_nhds hzB)
  have hcont : ContinuousAt (fun w ↦ deriv G w * (G w)⁻¹) z :=
    (((hG.deriv hBo).differentiableAt (hBo.mem_nhds hzB)).mul (hGz.matrix_inv (by
      filter_upwards [hBo.mem_nhds hzB] with w hw using hdet w hw))).continuousAt
  refine ⟨_, (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hBo.mem_nhds hzB)] with w hw hwB
  have hwd := hG.differentiableAt (hBo.mem_nhds hwB)
  rcases hoff w ⟨hwB, hw⟩ with h | h
  · have e1 : Ψ =ᶠ[𝓝 w] fun x ↦ G x * D.jump k z := by
      filter_upwards [hBo.mem_nhds hwB, (Ray.isOpen_left _).mem_nhds h] with x hx hx'
        using hGl x ⟨hx, hx'⟩
    have e2 : deriv Ψ w = deriv G w * D.jump k z :=
      e1.deriv_eq.trans (hwd.hasDerivAt.mul_const (D.jump k z)).deriv
    rw [e2, e1.eq_of_nhds, Matrix.mul_inv_rev, Matrix.mul_assoc,
      ← Matrix.mul_assoc (D.jump k z),
      Matrix.mul_nonsing_inv _ hJu, Matrix.one_mul]
  · have e1 : Ψ =ᶠ[𝓝 w] G := by
      filter_upwards [hBo.mem_nhds hwB, (Ray.isOpen_right _).mem_nhds h] with x hx hx'
        using hGr x ⟨hx, hx'⟩
    have e2 : deriv Ψ w = deriv G w := e1.deriv_eq
    rw [e2, e1.eq_of_nhds]

/-- **The differential equation in `z`.** Let `Ψ` have constant jumps and determinant one. If
`Ψ' Ψ⁻¹ - P` has removable singularities at the base points and tends to zero at infinity, then
`Ψ' = P Ψ`. -/
theorem hasDerivAt_of_tendsto [Finite ι] {D : JumpData n ι} {Ψ P : ℂ → Matrix n n ℂ}
    {J : ι → Matrix n n ℂ}
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (hJ : D.IsPiecewiseConst J)
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ) (h1 : ∀ z ∈ D.contourᶜ, (Ψ z).det = 1)
    (hP : DifferentiableOn ℂ P D.basePointsᶜ)
    (hs : ∀ s ∈ D.basePoints, HasWeakSingularity (fun z ↦ deriv Ψ z * (Ψ z)⁻¹ - P z) D.contour s)
    (hinf : Tendsto (fun z ↦ deriv Ψ z * (Ψ z)⁻¹ - P z) (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (𝓝 0)) :
    ∀ z ∈ D.contourᶜ, HasDerivAt Ψ (P z * Ψ z) z := by
  have hΓ := D.isPiecewiseLinear hdisj
  have hΓo : IsOpen D.contourᶜ := hΓ.isClosed.isOpen_compl
  have hSΓ : D.contourᶜ ⊆ D.basePointsᶜ := compl_subset_compl.2 hΓ.subset
  have key := eq_const_of_noJump hΓ (Φ := fun z ↦ deriv Ψ z * (Ψ z)⁻¹ - P z) (a := 0)
    (((hd.deriv hΓo).mul fun z hz ↦ (DifferentiableAt.matrix_inv
      (hd.differentiableAt (hΓo.mem_nhds hz)) (by
        filter_upwards [hΓo.mem_nhds hz] with w hw using h1 w hw)).differentiableWithinAt).sub
      (hP.mono hSΓ)) (fun z hz ↦ ?_) hs hinf
  · intro z hz
    have h2 : deriv Ψ z * (Ψ z)⁻¹ = P z := sub_eq_zero.1 (key z hz)
    have hu : IsUnit (Ψ z).det := by rw [h1 z hz]; exact isUnit_one
    rw [← h2, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    exact (hd.differentiableAt (hΓo.mem_nhds hz)).hasDerivAt
  · obtain ⟨b, hb⟩ := exists_tendsto_logDeriv hdisj hJ hd hj h1 hz
    exact ⟨_, hb.sub ((hP.differentiableAt (hΓ.finite.isClosed.isOpen_compl.mem_nhds
      hz.2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩

/-- The coefficients of the derivative of `∑ c k / z ^ k`. -/
def derivCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => (-k : ℂ) • c k

/-- An expansion of `Ψ R⁻¹` at infinity may be differentiated term by term. -/
theorem HasExpansion.deriv_of_gauge [Finite ι] {D : JumpData n ι} {Ψ R : ℂ → Matrix n n ℂ}
    {J : ι → Matrix n n ℂ} {ρ : ℝ} {N : ℕ} {c : ℕ → Matrix n n ℂ} (hρ : 0 < ρ)
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (hJ : D.IsPiecewiseConst J)
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ) (hsep : D.Separated ρ)
    (hg : ∀ k, ∃ Rr Rl, RayGauge (D.ray k) R (J k) ρ N Rr Rl)
    (hR : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, DifferentiableAt ℂ R z ∧ (R z).det = 1)
    (h : HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N c fun z ↦ Ψ z * (R z)⁻¹) :
    HasExpansion (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N (derivCoeff c)
      (deriv fun z ↦ Ψ z * (R z)⁻¹) := by
  have hE : ∀ z : ℂ, z ≠ 0 → HasDerivAt (fun z ↦ ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • c k)
      (∑ k ∈ Finset.range N, (z ^ (k + 1))⁻¹ • derivCoeff c (k + 1)) z := by
    intro z hz
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    refine (((hasDerivAt_pow k z).inv (pow_ne_zero k hz)).smul_const (c k)).congr_deriv ?_
    rw [derivCoeff, smul_smul]
    congr 1
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel]
      field_simp
      ring
  have hne : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz
    exact norm_pos_iff.1 hz
  have hpow : ∀ z : ℂ, ‖z‖ ^ (-(N : ℝ)) = (‖z‖ ^ N)⁻¹ := fun z ↦ by
    rw [Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]
  have hterm : ∀ k : ℕ, ∀ C : Matrix n n ℂ, (fun z : ℂ ↦ (z ^ k)⁻¹ • C) =O[cobounded ℂ]
      fun z ↦ (‖z‖ ^ k)⁻¹ := fun k C ↦ by
    refine .of_bound ‖C‖ (.of_forall fun z ↦ ?_)
    rw [norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg (by positivity), mul_comm]
  have h1 := isBigO_deriv_of_gauge (m := N) hρ (Nat.cast_nonneg N) hdisj hJ hd hj hsep hg hR
    (hne.mono fun z hz ↦ (hE z hz).differentiableAt) (.fun_sum fun k _ ↦ ?_)
    (h.congr_right fun z ↦ (hpow z).symm)
  · have h2 := ((hterm N (derivCoeff c N)).mono inf_le_left).add
      (h1.congr_right fun z ↦ hpow z)
    refine h2.congr' ?_ .rfl
    filter_upwards [hne.filter_mono inf_le_left] with z hz
    rw [(hE z hz).deriv]
    have h3 := Finset.sum_range_succ' (fun k ↦ (z ^ k)⁻¹ • derivCoeff c k) N
    rw [Finset.sum_range_succ, show derivCoeff c 0 = 0 from rfl, smul_zero, add_zero] at h3
    rw [← h3]
    abel
  · refine (hterm k (c k)).trans (.of_bound 1 ?_)
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz
    rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)

/-! ### Differentiation in a parameter -/

section Parameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Difference quotients of a bounded holomorphic function converge at a uniform rate. -/
theorem norm_dslope_sub_deriv_le {g : ℂ → E} {c s : ℂ} {r C : ℝ}
    (hd : DifferentiableOn ℂ g (ball c r)) (hb : ∀ s ∈ ball c r, ‖g s‖ ≤ C) (hs : s ∈ ball c r) :
    ‖dslope g c s - deriv g c‖ ≤ 4 * C / r / r * dist s c := by
  have hr : 0 < r := nonempty_ball.1 ⟨s, hs⟩
  have hc : c ∈ ball c r := mem_ball_self hr
  have h1 : ∀ x ∈ ball c r, ‖dslope g c x‖ ≤ 2 * C / r := fun x hx ↦
    norm_dslope_le_div_of_mapsTo_ball hd (fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (g y) (g c), hb y hy, hb c hc]) hx
  have h2 : DifferentiableOn ℂ (dslope g c) (ball c r) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds hc)).2 hd
  have h3 := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 4 * C / r) h2 (fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm]
      have : 4 * C / r = 2 * C / r + 2 * C / r := by ring
      linarith [norm_sub_le (dslope g c y) (dslope g c c), h1 y hy, h1 c hc]) hs
  rwa [dist_eq_norm, dslope_same] at h3

/-- Let `W s` extend to an entire function for every `s` near `s₀`, let `W` be holomorphic in `s`,
and bounded on annuli locally uniformly in `s`. Then the derivative of `W` in `s` extends to an
entire function. -/
theorem exists_entire_hasDerivAt {Γ S : Set ℂ} (hΓ : IsPiecewiseLinear Γ S) {W : ℂ → ℂ → E}
    {s₀ : ℂ} (he : ∀ᶠ s in 𝓝 s₀, ∃ F : ℂ → E, Differentiable ℂ F ∧ ∀ z ∈ Γᶜ, F z = W s z)
    (hd : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Γᶜ, DifferentiableAt ℂ (fun t ↦ W t z) s)
    (hb : ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Γᶜ, r < ‖z‖ → ‖z‖ < r + 1 → ‖W s z‖ ≤ C) :
    ∃ B : ℂ → E, Differentiable ℂ B ∧ ∀ z ∈ Γᶜ, HasDerivAt (fun s ↦ W s z) (B z) s₀ := by
  classical
  have hdense := hΓ.dense_compl
  have he' : ∀ s, ∃ F : ℂ → E, Differentiable ℂ F ∧
      ((∃ F : ℂ → E, Differentiable ℂ F ∧ ∀ z ∈ Γᶜ, F z = W s z) → ∀ z ∈ Γᶜ, F z = W s z) := by
    intro s
    by_cases h : ∃ F : ℂ → E, Differentiable ℂ F ∧ ∀ z ∈ Γᶜ, F z = W s z
    · obtain ⟨F, h1, h2⟩ := h; exact ⟨F, h1, fun _ ↦ h2⟩
    · exact ⟨0, differentiable_const 0, fun h' ↦ absurd h' h⟩
  choose F hFd hF using he'
  replace hF : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Γᶜ, F s z = W s z := he.mono hF
  have hF0 := hF.self_of_nhds
  -- the difference quotients, as entire functions
  set q : ℂ → ℂ → E := fun s z ↦ (s - s₀)⁻¹ • (F s z - F s₀ z)
  have hqd : ∀ s, Differentiable ℂ (q s) := fun s ↦ ((hFd s).sub (hFd s₀)).const_smul _
  -- they converge uniformly on discs
  have hC : ∀ᶠ r : ℝ in atTop, UniformCauchySeqOn q (𝓝[≠] s₀) (ball 0 r) := by
    filter_upwards [hb, eventually_gt_atTop 0] with r ⟨C, hC⟩ hr
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 (hC.and (hd.and hF))
    set C' := max C 0
    set K := 4 * C' / δ / δ
    have hK : 0 ≤ K := by positivity
    have h1 : ∀ s ∈ ball s₀ δ \ {s₀}, ∀ z ∈ Γᶜ, r < ‖z‖ → ‖z‖ < r + 1 →
        ‖q s z - deriv (fun t ↦ W t z) s₀‖ ≤ K * dist s s₀ := by
      intro s hs z hz hz1 hz2
      have h2 := norm_dslope_sub_deriv_le (g := fun t ↦ W t z) (C := C')
        (fun t ht ↦ ((hδ' t ht).2.1 z hz).differentiableWithinAt)
        (fun t ht ↦ ((hδ' t ht).1 z hz hz1 hz2).trans (le_max_left _ _)) hs.1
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
    have h3 : ∀ z ∈ Γᶜ, r < ‖z‖ → ‖z‖ < r + 1 → ‖q s z - q t z‖ ≤ 2 * ε / 3 := by
      intro z hz hz1 hz2
      have i1 := h1 s hs.1 z hz hz1 hz2
      have i2 := h1 t ht.1 z hz hz1 hz2
      have := norm_sub_le (q s z - deriv (fun t ↦ W t z) s₀) (q t z - deriv (fun t ↦ W t z) s₀)
      rw [sub_sub_sub_cancel_right] at this
      linarith [hs.2, ht.2]
    have hqc : Differentiable ℂ fun z ↦ q s z - q t z := (hqd s).sub (hqd t)
    have h4 : ∀ z ∈ sphere (0 : ℂ) (r + 1 / 2), ‖q s z - q t z‖ ≤ 2 * ε / 3 := by
      intro z hz
      have hz : ‖z‖ = r + 1 / 2 := mem_sphere_zero_iff_norm.1 hz
      have hU : IsOpen {w : ℂ | r < ‖w‖ ∧ ‖w‖ < r + 1} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hz' : z ∈ closure ({w : ℂ | r < ‖w‖ ∧ ‖w‖ < r + 1} ∩ Γᶜ) :=
        hdense.open_subset_closure_inter hU ⟨by linarith, by linarith⟩
      have hcl : IsClosed {w | ‖q s w - q t w‖ ≤ 2 * ε / 3} :=
        isClosed_le hqc.continuous.norm continuous_const
      refine hcl.closure_subset_iff.2 ?_ hz'
      rintro w ⟨⟨hw1, hw2⟩, hw⟩
      exact h3 w hw hw1 hw2
    have hz1 : z ∈ closure (ball (0 : ℂ) (r + 1 / 2)) :=
      subset_closure (ball_subset_ball (by linarith) hz)
    have h5 := norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (r + 1 / 2)) isBounded_ball
      hqc.diffContOnCl (fun w hw ↦ h4 w (by rwa [frontier_ball _ (by positivity)] at hw)) hz1
    rw [dist_eq_norm]
    linarith
  have hlim : ∀ z, ∃ b, Tendsto (fun s ↦ q s z) (𝓝[≠] s₀) (𝓝 b) := by
    intro z
    obtain ⟨r, hr, hzr⟩ := (hC.and (eventually_gt_atTop ‖z‖)).exists
    exact CompleteSpace.complete (hr.cauchy_map (mem_ball_zero_iff.2 hzr))
  choose B hB using hlim
  refine ⟨B, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨r, hr, hzr⟩ := (hC.and (eventually_gt_atTop ‖z‖)).exists
    have h1 := (hr.tendstoUniformlyOn_of_tendsto fun z _ ↦ hB z).tendstoLocallyUniformlyOn
    exact (h1.differentiableOn (.of_forall fun s ↦ (hqd s).differentiableOn)
      isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzr))
  · rw [hasDerivAt_iff_tendsto_slope]
    refine (hB z).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hF] with s hs
    rw [slope_def_module, ← hs z hz, ← hF0 z hz]

omit [CompleteSpace E] in
/-- The set of bounds behind a locally uniform expansion. -/
private theorem exists_uniform {l : Filter ℂ} {N : ℕ} {f : ℂ → ℂ → E} {c : ℕ → ℂ → E} {s₀ : ℂ}
    (hl : l ≤ cobounded ℂ)
    (hf : ∀ᶠ p in 𝓝 s₀ ×ˢ l, DifferentiableAt ℂ (fun s ↦ f s p.2) p.1)
    (h : (fun p : ℂ × ℂ ↦ f p.1 p.2 - ∑ k ∈ Finset.range N, (p.2 ^ k)⁻¹ • c k p.1)
      =O[𝓝 s₀ ×ˢ l] fun p ↦ (‖p.2‖ ^ N)⁻¹) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ᶠ z in l, 1 ≤ ‖z‖ ∧ ∀ s ∈ ball s₀ δ, DifferentiableAt ℂ (fun s ↦ f s z) s ∧
      ‖f s z - ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • c k s‖ ≤ C * (‖z‖ ^ N)⁻¹ := by
  obtain ⟨C, hC, h1⟩ := h.exists_nonneg
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 (hf.and h1.bound)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 hpa
  refine ⟨C, hC, δ, hδ, ?_⟩
  filter_upwards [hpb, (tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono hl]
    with z hz hz1
  refine ⟨hz1, fun s hs ↦ ⟨(hp (hδ' s hs) hz).1, ?_⟩⟩
  have := (hp (hδ' s hs) hz).2
  rwa [Real.norm_of_nonneg (by positivity)] at this

omit [CompleteSpace E] in
/-- The coefficients of an expansion are bounded if the expansion holds uniformly. -/
private theorem coeff_bounded {l : Filter ℂ} [l.NeBot] {N : ℕ} {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    {s₀ : ℂ} (hl : l ≤ cobounded ℂ) {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ z in l, 1 ≤ ‖z‖ ∧ ∀ s ∈ ball s₀ δ, DifferentiableAt ℂ (fun s ↦ f s z) s ∧
      ‖f s z - ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • c k s‖ ≤ C * (‖z‖ ^ N)⁻¹) :
    ∃ K ≥ 0, ∀ᶠ s in 𝓝 s₀, ∀ k < N, ‖c k s‖ ≤ K := by
  have hinf : {z : ℂ | 1 ≤ ‖z‖ ∧ ∀ s ∈ ball s₀ δ, DifferentiableAt ℂ (fun s ↦ f s z) s ∧
      ‖f s z - ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • c k s‖ ≤ C * (‖z‖ ^ N)⁻¹}.Infinite := by
    intro hfin
    have h1 : ∀ᶠ z in l, z ∈ {z : ℂ | 1 ≤ ‖z‖ ∧ ∀ s ∈ ball s₀ δ,
      DifferentiableAt ℂ (fun s ↦ f s z) s ∧
      ‖f s z - ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • c k s‖ ≤ C * (‖z‖ ^ N)⁻¹}ᶜ :=
      hl (isBounded_def.1 hfin.isBounded)
    obtain ⟨z, hz, hz'⟩ := (h.and h1).exists
    exact hz' hz
  set e := hinf.natEmbedding
  set w : Fin N → ℂ := fun i ↦ (e i : ℂ)⁻¹
  have hw : Function.Injective w := fun i j hij ↦
    Fin.ext (e.injective (Subtype.ext (inv_injective hij)))
  set V := Matrix.vandermonde w
  have hV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hw))
  have hc : ∀ s, ∀ k : Fin N, c k s =
      ∑ i, V⁻¹ k i • ∑ j ∈ Finset.range N, ((e i : ℂ) ^ j)⁻¹ • c j s := by
    intro s k
    have h2 : ∀ i : Fin N, ∑ j ∈ Finset.range N, ((e i : ℂ) ^ j)⁻¹ • c j s =
        ∑ j : Fin N, V i j • c j s := by
      intro i
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ((e i : ℂ) ^ j)⁻¹ • c j s)]
      simp [V, Matrix.vandermonde_apply, w]
    simp only [h2, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hV, Matrix.one_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hb : ∀ i : Fin N, ∀ᶠ s in 𝓝 s₀,
      ‖∑ j ∈ Finset.range N, ((e i : ℂ) ^ j)⁻¹ • c j s‖ ≤
        ‖f s₀ (e i)‖ + 1 + C * (‖(e i : ℂ)‖ ^ N)⁻¹ := by
    intro i
    have h3 := (e i).property.2
    filter_upwards [ball_mem_nhds s₀ hδ, (h3 s₀ (mem_ball_self hδ)).1.continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one _))] with s hs hs'
    have h4 := norm_sub_le (f s (e i))
      (f s (e i) - ∑ j ∈ Finset.range N, ((e i : ℂ) ^ j)⁻¹ • c j s)
    rw [sub_sub_cancel] at h4
    linarith [(h3 s hs).2]
  have hN : ∀ i : Fin N, 0 ≤ ‖f s₀ (e i)‖ + 1 + C * (‖(e i : ℂ)‖ ^ N)⁻¹ := fun i ↦
    (norm_nonneg _).trans (hb i).self_of_nhds
  refine ⟨∑ k, ∑ i, ‖V⁻¹ k i‖ * (‖f s₀ (e i)‖ + 1 + C * (‖(e i : ℂ)‖ ^ N)⁻¹),
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hN i), ?_⟩
  filter_upwards [eventually_all.2 hb] with s hs k hk
  rw [hc s ⟨k, hk⟩]
  refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ ∑ i, ‖V⁻¹ k i‖ *
    (‖f s₀ (e i)‖ + 1 + C * (‖(e i : ℂ)‖ ^ N)⁻¹)) (fun k _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (norm_nonneg _) (hN i)) (Finset.mem_univ ⟨k, hk⟩))
  refine norm_sum_le_of_le _ fun i _ ↦ ?_
  rw [norm_smul]
  gcongr
  exact hs i

/-- The coefficients of a locally uniform expansion of a holomorphic family are holomorphic. -/
theorem differentiableAt_coeff {l : Filter ℂ} [l.NeBot] {N : ℕ} {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    {s₀ : ℂ} (hl : l ≤ cobounded ℂ)
    (hf : ∀ᶠ p in 𝓝 s₀ ×ˢ l, DifferentiableAt ℂ (fun s ↦ f s p.2) p.1)
    (h : (fun p : ℂ × ℂ ↦ f p.1 p.2 - ∑ k ∈ Finset.range N, (p.2 ^ k)⁻¹ • c k p.1)
      =O[𝓝 s₀ ×ˢ l] fun p ↦ (‖p.2‖ ^ N)⁻¹) :
    ∀ᶠ s in 𝓝 s₀, ∀ k < N, DifferentiableAt ℂ (c k) s := by
  obtain ⟨C, hC, δ, hδ, h1⟩ := exists_uniform hl hf h
  obtain ⟨K, hK, h2⟩ := coeff_bounded hl hδ h1
  obtain ⟨δ', hδ', h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (ball_mem_nhds s₀ hδ))
  have key : ∀ k < N, DifferentiableOn ℂ (c k) (ball s₀ δ') := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro hk
    have h4 : TendstoUniformlyOn (fun z s ↦ z ^ k • (f s z - ∑ j ∈ Finset.range k,
        (z ^ j)⁻¹ • c j s)) (c k) l (ball s₀ δ') := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h5 : Tendsto (fun z : ℂ ↦ (C + N * K) * ‖z‖⁻¹) l (𝓝 ((C + N * K) * 0)) :=
        (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop.mono_left hl)).const_mul _
      rw [mul_zero] at h5
      filter_upwards [h1, h5.eventually_lt_const hε] with z hz hzε s hs
      refine lt_of_le_of_lt ?_ hzε
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith [hz.1])
      have hinv : ∀ j, k < j → ‖z ^ k‖ * (‖z‖ ^ j)⁻¹ ≤ ‖z‖⁻¹ := by
        intro j hj
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
        have h6 : 1 ≤ ‖z‖ ^ m := one_le_pow₀ hz.1
        have h7 : 0 < ‖z‖ := norm_pos_iff.2 hz0
        rw [norm_pow, pow_succ, pow_add]
        calc ‖z‖ ^ k * (‖z‖ ^ k * ‖z‖ ^ m * ‖z‖)⁻¹ = (‖z‖ ^ m)⁻¹ * ‖z‖⁻¹ := by field_simp
          _ ≤ 1 * ‖z‖⁻¹ := by gcongr; exact inv_le_one_of_one_le₀ h6
          _ = _ := one_mul _
      have h8 : z ^ k • (f s z - ∑ j ∈ Finset.range k, (z ^ j)⁻¹ • c j s) - c k s =
          z ^ k • (f s z - ∑ j ∈ Finset.range N, (z ^ j)⁻¹ • c j s) +
            ∑ j ∈ Finset.Ico (k + 1) N, z ^ k • (z ^ j)⁻¹ • c j s := by
        rw [← Finset.sum_range_add_sum_Ico _ hk.le, Finset.sum_eq_sum_Ico_succ_bot hk,
          ← Finset.smul_sum]
        have h9 : c k s = z ^ k • (z ^ k)⁻¹ • c k s := by
          rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hz0), one_smul]
        nth_rewrite 1 [h9]
        simp only [smul_sub, smul_add]
        abel
      rw [dist_comm, dist_eq_norm, h8]
      refine (norm_add_le _ _).trans ?_
      rw [add_mul]
      refine add_le_add ?_ ?_
      · rw [norm_smul]
        calc _ ≤ ‖z ^ k‖ * (C * (‖z‖ ^ N)⁻¹) := by gcongr; exact (hz.2 s (h3 s hs).2).2
          _ = C * (‖z ^ k‖ * (‖z‖ ^ N)⁻¹) := by ring
          _ ≤ _ := by gcongr; exact hinv N hk
      · refine (norm_sum_le_of_le (f := fun j ↦ z ^ k • (z ^ j)⁻¹ • c j s) _
          (n := fun _ ↦ K * ‖z‖⁻¹) fun j hj ↦ ?_).trans ?_
        · rw [Finset.mem_Ico] at hj
          rw [norm_smul, norm_smul, norm_inv, norm_pow z j, ← mul_assoc, mul_comm K]
          gcongr
          · exact hinv j hj.1
          · exact (h3 s hs).1 j hj.2
        · rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          gcongr
          simp
    refine h4.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_ball
    filter_upwards [h1] with z hz
    refine DifferentiableOn.const_smul (DifferentiableOn.sub (fun s hs ↦
      (hz.2 s (h3 s hs).2).1.differentiableWithinAt) (DifferentiableOn.fun_sum fun j hj ↦ ?_)) _
    have hj := Finset.mem_range.1 hj
    exact (ih j hj (hj.trans hk)).const_smul _
  filter_upwards [ball_mem_nhds s₀ hδ'] with s hs k hk
  exact (key k hk).differentiableAt (isOpen_ball.mem_nhds hs)

/-- A locally uniform expansion of a holomorphic family may be differentiated in the parameter. -/
theorem isBigO_deriv_param {l : Filter ℂ} [l.NeBot] {N : ℕ} {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    {s₀ : ℂ} (hl : l ≤ cobounded ℂ)
    (hf : ∀ᶠ p in 𝓝 s₀ ×ˢ l, DifferentiableAt ℂ (fun s ↦ f s p.2) p.1)
    (h : (fun p : ℂ × ℂ ↦ f p.1 p.2 - ∑ k ∈ Finset.range N, (p.2 ^ k)⁻¹ • c k p.1)
      =O[𝓝 s₀ ×ˢ l] fun p ↦ (‖p.2‖ ^ N)⁻¹) :
    (fun z ↦ deriv (fun s ↦ f s z) s₀ - ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • deriv (c k) s₀)
      =O[l] fun z ↦ (‖z‖ ^ N)⁻¹ := by
  obtain ⟨C, hC, δ, hδ, h1⟩ := exists_uniform hl hf h
  obtain ⟨δ', hδ', h3⟩ := Metric.eventually_nhds_iff_ball.1
    ((differentiableAt_coeff hl hf h).and (ball_mem_nhds s₀ hδ))
  refine IsBigO.of_bound (2 * C / δ') ?_
  filter_upwards [h1] with z hz
  rw [Real.norm_of_nonneg (by positivity)]
  have h0 := mem_ball_self (x := s₀) hδ'
  have h4 : ∀ s ∈ ball s₀ δ', DifferentiableAt ℂ (fun s ↦ ∑ k ∈ Finset.range N,
      (z ^ k)⁻¹ • c k s) s := fun s hs ↦ DifferentiableAt.fun_sum fun k hk ↦
    ((h3 s hs).1 k (Finset.mem_range.1 hk)).const_smul _
  have h5 : deriv (fun s ↦ f s z) s₀ - ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • deriv (c k) s₀ =
      deriv (fun s ↦ f s z - ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • c k s) s₀ := by
    refine (HasDerivAt.deriv ((hz.2 s₀ (h3 s₀ h0).2).1.hasDerivAt.sub
      (HasDerivAt.fun_sum fun k hk ↦ ?_))).symm
    exact ((h3 s₀ h0).1 k (Finset.mem_range.1 hk)).hasDerivAt.const_smul _
  rw [h5]
  refine (norm_deriv_le_div_of_mapsTo_ball (R₂ := 2 * (C * (‖z‖ ^ N)⁻¹)) (fun s hs ↦
    ((hz.2 s (h3 s hs).2).1.sub (h4 s hs)).differentiableWithinAt) (fun s hs ↦ ?_) hδ').trans
    (le_of_eq (by ring))
  rw [mem_closedBall, dist_eq_norm]
  refine (norm_sub_le _ _).trans ?_
  have h6 := (hz.2 s (h3 s hs).2).2
  have h7 := (hz.2 s₀ (h3 s₀ h0).2).2
  linear_combination h6 + h7

/-- `M s z = ∑ k < N, c k s / z ^ k + O(‖z‖ ^ (-N))` along `l`, locally uniformly in the parameter
`s` near `s₀`. -/
def HasUniformExpansion (s₀ : ℂ) (l : Filter ℂ) (N : ℕ) (c : ℕ → ℂ → E) (M : ℂ → ℂ → E) : Prop :=
  (fun p : ℂ × ℂ ↦ M p.1 p.2 - ∑ k ∈ Finset.range N, (p.2 ^ k)⁻¹ • c k p.1)
    =O[𝓝 s₀ ×ˢ l] fun p ↦ (‖p.2‖ ^ N)⁻¹

namespace HasUniformExpansion

variable {l : Filter ℂ} {N : ℕ} {c : ℕ → ℂ → E} {M : ℂ → ℂ → E} {s₀ : ℂ}

omit [CompleteSpace E] in
theorem hasExpansion (h : HasUniformExpansion s₀ l N c M) :
    HasExpansion l N (fun k ↦ c k s₀) (M s₀) :=
  IsBigO.comp_tendsto (k := fun z ↦ (s₀, z)) h (tendsto_const_nhds.prodMk tendsto_id)

theorem deriv [l.NeBot] (hl : l ≤ cobounded ℂ) (h : HasUniformExpansion s₀ l N c M)
    (hd : ∀ᶠ p in 𝓝 s₀ ×ˢ l, DifferentiableAt ℂ (fun s ↦ M s p.2) p.1) :
    HasExpansion l N (fun k ↦ deriv (c k) s₀) fun z ↦ deriv (fun s ↦ M s z) s₀ :=
  isBigO_deriv_param hl hd h

omit [CompleteSpace E] in
theorem exists_bound [l.NeBot] (hl : l ≤ cobounded ℂ) (h : HasUniformExpansion s₀ l N c M)
    (hd : ∀ᶠ p in 𝓝 s₀ ×ˢ l, DifferentiableAt ℂ (fun s ↦ M s p.2) p.1) :
    ∃ C, ∀ᶠ p in 𝓝 s₀ ×ˢ l, ‖M p.1 p.2‖ ≤ C := by
  obtain ⟨C, hC, δ, hδ, h1⟩ := exists_uniform hl hd h
  obtain ⟨K, hK, h2⟩ := coeff_bounded hl hδ h1
  refine ⟨C + N * K, ?_⟩
  filter_upwards [(h2.and (ball_mem_nhds s₀ hδ)).prod_mk h1] with ⟨s, z⟩ ⟨⟨h3, h4⟩, h5, h6⟩
  have h7 := (h6 s h4).2
  have h8 : ∀ k, (‖z‖ ^ k)⁻¹ ≤ 1 := fun k ↦ inv_le_one_of_one_le₀ (one_le_pow₀ h5)
  have h9 : ‖∑ k ∈ Finset.range N, (z ^ k)⁻¹ • c k s‖ ≤ N * K := by
    refine (norm_sum_le_of_le (n := fun _ ↦ K) _ fun k hk ↦ ?_).trans (by simp)
    rw [norm_smul, norm_inv, norm_pow]
    calc _ ≤ 1 * K := by gcongr; exacts [h8 k, h3 k (Finset.mem_range.1 hk)]
      _ = K := one_mul K
  have h10 : C * (‖z‖ ^ N)⁻¹ ≤ C := mul_le_of_le_one_right hC (h8 N)
  calc ‖M s z‖ = ‖(M s z - ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • c k s) +
        ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • c k s‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

end HasUniformExpansion

end Parameter


/-- **The differential equation in the parameter.** Let `Ψ s (Ψ s₀)⁻¹` extend to an entire function
for `s` near `s₀`, with bounds which are locally uniform in `s`. If `(∂_s Ψ) Ψ⁻¹ - P` tends to zero
at infinity, `P` being entire, then `∂_s Ψ = P Ψ` at `s₀`. -/
theorem hasDerivAt_param_of_tendsto {Γ S : Set ℂ} (hΓ : IsPiecewiseLinear Γ S)
    {Ψ : ℂ → ℂ → Matrix n n ℂ} {P : ℂ → Matrix n n ℂ} {s₀ : ℂ}
    (h1 : ∀ z ∈ Γᶜ, (Ψ s₀ z).det = 1)
    (he : ∀ᶠ s in 𝓝 s₀, ∃ F : ℂ → Matrix n n ℂ, Differentiable ℂ F ∧
      ∀ z ∈ Γᶜ, F z = Ψ s z * (Ψ s₀ z)⁻¹)
    (hd : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Γᶜ, DifferentiableAt ℂ (fun t ↦ Ψ t z) s)
    (hb : ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Γᶜ, r < ‖z‖ → ‖z‖ < r + 1 →
      ‖Ψ s z * (Ψ s₀ z)⁻¹‖ ≤ C)
    (hP : Differentiable ℂ P)
    (hinf : Tendsto (fun z ↦ deriv (fun s ↦ Ψ s z) s₀ * (Ψ s₀ z)⁻¹ - P z) (cobounded ℂ ⊓ 𝓟 Γᶜ)
      (𝓝 0)) : ∀ z ∈ Γᶜ, HasDerivAt (fun s ↦ Ψ s z) (P z * Ψ s₀ z) s₀ := by
  obtain ⟨B, hB, hB'⟩ := exists_entire_hasDerivAt hΓ (W := fun s z ↦ Ψ s z * (Ψ s₀ z)⁻¹) he
    (hd.mono fun s hs z hz ↦ (hs z hz).mul_const _) hb
  have hBd : ∀ z ∈ Γᶜ, deriv (fun s ↦ Ψ s z) s₀ * (Ψ s₀ z)⁻¹ = B z := fun z hz ↦
    ((hd.self_of_nhds z hz).hasDerivAt.mul_const _).unique (hB' z hz)
  have hc : Differentiable ℂ fun z ↦ B z - P z := hB.sub hP
  have key := eq_const_of_noJump hΓ (Φ := fun z ↦ B z - P z) (a := 0) hc.differentiableOn
    (fun z _ ↦ ⟨_, (hc z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩) (fun s hs ↦ ?_)
    (hinf.congr' ?_)
  · intro z hz
    have h2 : deriv (fun s ↦ Ψ s z) s₀ * (Ψ s₀ z)⁻¹ = P z :=
      (hBd z hz).trans (sub_eq_zero.1 (key z hz))
    have hu : IsUnit (Ψ s₀ z).det := by rw [h1 z hz]; exact isUnit_one
    rw [← h2, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    exact (hd.self_of_nhds z hz).hasDerivAt
  · have hne : (𝓝[Γᶜ] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hΓ.dense_compl s)
    exact .of_isBigO_one (hΓ.subset hs)
      (((hc s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ)
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    rw [hBd z hz]

/-- There are points off the contour near infinity. -/
theorem IsPiecewiseLinear.neBot_infinity {Γ S : Set ℂ} (h : IsPiecewiseLinear Γ S) :
    (cobounded ℂ ⊓ 𝓟 Γᶜ).NeBot := by
  rw [inf_principal_neBot_iff]
  intro U hU
  obtain ⟨r, hr⟩ := (hasBasis_cobounded_norm).mem_iff.1 hU
  have hW : IsOpen {w : ℂ | r < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hW' : {w : ℂ | r < ‖w‖}.Nonempty := ⟨((|r| + 1 : ℝ) : ℂ), by
    change r < ‖((|r| + 1 : ℝ) : ℂ)‖
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self r]⟩
  obtain ⟨z, hz, hz'⟩ := h.dense_compl.inter_open_nonempty _ hW hW'
  exact ⟨z, hr.2 (le_of_lt (show r < ‖z‖ from hz)), hz'⟩

/-- `Ψ (adj Ψ')` has no jump on the rays, if `Ψ` and `Ψ'` have the same jumps. -/
theorem exists_tendsto_mul_adjugate {D : JumpData n ι} {Ψ Ψ' : ℂ → Matrix n n ℂ}
    (hJ1 : ∀ k z, (D.jump k z).det = 1) (hj : D.HasJump Ψ) (hj' : D.HasJump Ψ') {z : ℂ}
    (hz : z ∈ D.contour \ D.basePoints) :
    ∃ b, Tendsto (fun z ↦ Ψ z * (Ψ' z).adjugate) (𝓝[D.contourᶜ] z) (𝓝 b) := by
  obtain ⟨k, hk⟩ := D.exists_mem_carrier hz
  obtain ⟨A, hA, hA'⟩ := hj k z hk hz.2
  obtain ⟨B, hB, hB'⟩ := hj' k z hk hz.2
  refine ⟨A * B.adjugate, D.tendsto_of_left_right hk
    (hA.mul ((ModelRHP.differentiable_adjugate.continuous.tendsto _).comp hB)) ?_⟩
  have := hA'.mul ((ModelRHP.differentiable_adjugate.continuous.tendsto _).comp hB')
  have e : A * D.jump k z * (B * D.jump k z).adjugate = A * B.adjugate := by
    rw [Matrix.adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc (D.jump k z),
      Matrix.mul_adjugate, hJ1 k z, one_smul, Matrix.one_mul]
  rwa [e] at this

/-- Two solutions with the same constant jumps differ by an entire factor, if the singularities at
the base points are removable. -/
theorem exists_entire_mul_inv [Finite ι] {D : JumpData n ι} {Ψ Ψ' : ℂ → Matrix n n ℂ}
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (hJ1 : ∀ k z, (D.jump k z).det = 1)
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ)
    (hd' : DifferentiableOn ℂ Ψ' D.contourᶜ) (hj' : D.HasJump Ψ')
    (h1 : ∀ z ∈ D.contourᶜ, (Ψ' z).det = 1)
    (hs : ∀ s ∈ D.basePoints, HasWeakSingularity (fun z ↦ Ψ z * (Ψ' z).adjugate) D.contour s) :
    ∃ F : ℂ → Matrix n n ℂ, Differentiable ℂ F ∧ ∀ z ∈ D.contourᶜ, F z = Ψ z * (Ψ' z)⁻¹ := by
  obtain ⟨F, hF, hF'⟩ := exists_entire_of_noJump (D.isPiecewiseLinear hdisj)
    (hd.mul (ModelRHP.differentiable_adjugate.comp_differentiableOn hd'))
    (fun _ ↦ exists_tendsto_mul_adjugate hJ1 hj hj') hs
  refine ⟨F, hF, fun z hz ↦ ?_⟩
  rw [Matrix.inv_def, h1 z hz, Ring.inverse_one, one_smul]
  exact hF' z hz

/-- The ratio of two values of the parameter is bounded on large annuli, if this holds for the right
factor `R`. -/
theorem HasUniformExpansion.exists_bound_mul_inv {S : Set ℂ} {Ψ R : ℂ → ℂ → Matrix n n ℂ}
    {c : ℕ → ℂ → Matrix n n ℂ} {N : ℕ} {s₀ : ℂ} (hne : (cobounded ℂ ⊓ 𝓟 S).NeBot)
    (hexp : HasUniformExpansion s₀ (cobounded ℂ ⊓ 𝓟 S) N c fun s z ↦ Ψ s z * (R s z)⁻¹)
    (h1 : ∀ z ∈ S, (Ψ s₀ z).det = 1)
    (hd : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ S, DifferentiableAt ℂ (fun t ↦ Ψ t z) s)
    (hR : ∀ᶠ p in 𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 S), (R p.1 p.2).det = 1 ∧
      DifferentiableAt ℂ (fun s ↦ R s p.2) p.1)
    (hRb : ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ S, r < ‖z‖ → ‖z‖ < r + 1 →
      ‖R s z * (R s₀ z)⁻¹‖ ≤ C) :
    ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ S, r < ‖z‖ → ‖z‖ < r + 1 →
      ‖Ψ s z * (Ψ s₀ z)⁻¹‖ ≤ C := by
  set l := cobounded ℂ ⊓ 𝓟 S
  have hlS : ∀ᶠ z in l, z ∈ S := mem_inf_of_right (mem_principal_self _)
  have hMd : ∀ᶠ p in 𝓝 s₀ ×ˢ l,
      DifferentiableAt ℂ (fun s ↦ Ψ s p.2 * (R s p.2)⁻¹) p.1 := by
    filter_upwards [hR, hd.prod_mk hlS] with p hp hq
    exact (hq.1 p.2 hq.2).mul (hp.2.matrix_inv_of_ne (by rw [hp.1]; exact one_ne_zero))
  obtain ⟨C, hC⟩ := hexp.exists_bound inf_le_left hMd
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 (hC.and hR)
  obtain ⟨r₀, -, hr₀⟩ := (hasBasis_cobounded_norm).eventually_iff.1 (eventually_inf_principal.1 hpb)
  -- the adjugate is bounded on bounded sets
  obtain ⟨K, hK⟩ : ∃ K, ∀ A : Matrix n n ℂ, ‖A‖ ≤ C → ‖A.adjugate‖ ≤ K := by
    have : ProperSpace (Matrix n n ℂ) := FiniteDimensional.proper ℂ _
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Matrix n n ℂ) C).exists_bound_of_continuousOn
      ModelRHP.differentiable_adjugate.continuous.continuousOn
    exact ⟨K, fun A hA ↦ hK A (mem_closedBall_zero_iff.2 hA)⟩
  filter_upwards [hRb, eventually_ge_atTop r₀] with r ⟨C', hC'⟩ hr
  refine ⟨C * C' * K, ?_⟩
  filter_upwards [hC', hpa] with s hs hsa z hz hz1 hz2
  have hzb := hr₀ (show r₀ ≤ ‖z‖ by linarith) hz
  obtain ⟨i1, i2, -⟩ := hp hsa hzb
  obtain ⟨j1, j2, -⟩ := hp hpa.self_of_nhds hzb
  simp only at i1 i2 j1 j2
  have hu : IsUnit (R s z).det := by rw [i2]; exact isUnit_one
  have hu0 : IsUnit (R s₀ z).det := by rw [j2]; exact isUnit_one
  have e1 : (Ψ s₀ z * (R s₀ z)⁻¹).adjugate = R s₀ z * (Ψ s₀ z)⁻¹ := by
    have h2 : (Ψ s₀ z * (R s₀ z)⁻¹).det = 1 := by
      rw [Matrix.det_mul, h1 z hz, Matrix.det_nonsing_inv, j2, Ring.inverse_one, one_mul]
    have h3 : (Ψ s₀ z * (R s₀ z)⁻¹)⁻¹ = (Ψ s₀ z * (R s₀ z)⁻¹).adjugate := by
      rw [Matrix.inv_def, h2, Ring.inverse_one, one_smul]
    rw [← h3, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu0]
  have e2 : Ψ s z * (Ψ s₀ z)⁻¹ = Ψ s z * (R s z)⁻¹ * (R s z * (R s₀ z)⁻¹) *
      (Ψ s₀ z * (R s₀ z)⁻¹).adjugate := by
    rw [e1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (R s₀ z)⁻¹, Matrix.nonsing_inv_mul _ hu0, Matrix.one_mul,
      ← Matrix.mul_assoc (R s z)⁻¹, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans i1
  have hC0' : 0 ≤ C' := (norm_nonneg _).trans (hs z hz hz1 hz2)
  rw [e2]
  refine (norm_mul_le _ _).trans ?_
  gcongr
  · refine (norm_mul_le _ _).trans ?_
    gcongr
    exact hs z hz hz1 hz2
  · exact hK _ j1

/-- **The equation in the parameter, for a family of solutions.** `Ψ s` solves a problem whose
constant jumps do not depend on `s`, and `Ψ s (R s)⁻¹` has an expansion at infinity which is locally
uniform in `s`. If `(∂_s Ψ) Ψ⁻¹ - P` tends to zero at infinity, `P` being entire, then
`∂_s Ψ = P Ψ` at `s₀`. -/
theorem hasDerivAt_param_of_expansion [Finite ι] {D : JumpData n ι} {Ψ R : ℂ → ℂ → Matrix n n ℂ}
    {P : ℂ → Matrix n n ℂ} {c : ℕ → ℂ → Matrix n n ℂ} {N : ℕ} {s₀ : ℂ}
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (hJ1 : ∀ k z, (D.jump k z).det = 1)
    (hsol : ∀ᶠ s in 𝓝 s₀, DifferentiableOn ℂ (Ψ s) D.contourᶜ ∧ D.HasJump (Ψ s) ∧
      ∀ b ∈ D.basePoints, HasWeakSingularity (fun z ↦ Ψ s z * (Ψ s₀ z).adjugate) D.contour b)
    (h1 : ∀ z ∈ D.contourᶜ, (Ψ s₀ z).det = 1)
    (hd : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ D.contourᶜ, DifferentiableAt ℂ (fun t ↦ Ψ t z) s)
    (hR : ∀ᶠ p in 𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 D.contourᶜ), (R p.1 p.2).det = 1 ∧
      DifferentiableAt ℂ (fun s ↦ R s p.2) p.1)
    (hRb : ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ D.contourᶜ, r < ‖z‖ → ‖z‖ < r + 1 →
      ‖R s z * (R s₀ z)⁻¹‖ ≤ C)
    (hexp : HasUniformExpansion s₀ (cobounded ℂ ⊓ 𝓟 D.contourᶜ) N c fun s z ↦ Ψ s z * (R s z)⁻¹)
    (hP : Differentiable ℂ P)
    (hinf : Tendsto (fun z ↦ deriv (fun s ↦ Ψ s z) s₀ * (Ψ s₀ z)⁻¹ - P z)
      (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (𝓝 0)) :
    ∀ z ∈ D.contourᶜ, HasDerivAt (fun s ↦ Ψ s z) (P z * Ψ s₀ z) s₀ := by
  have hΓ := D.isPiecewiseLinear hdisj
  refine hasDerivAt_param_of_tendsto hΓ h1 ?_ hd
    (hexp.exists_bound_mul_inv hΓ.neBot_infinity h1 hd hR hRb) hP hinf
  have h0 := hsol.self_of_nhds
  filter_upwards [hsol] with s hs
  exact exists_entire_mul_inv hdisj hJ1 hs.1 hs.2.1 h0.1 h0.2.1 h1 hs.2.2

end RiemannHilbert
