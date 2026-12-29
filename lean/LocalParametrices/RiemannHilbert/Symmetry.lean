module

public import LocalParametrices.RiemannHilbert.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Symmetries of model problems

If the contour and the jump matrices are invariant under `z ↦ -z` or under complex conjugation, up
to conjugation with a constant matrix `S` with `S² = 1`, then the symmetry maps solutions to
solutions. Together with uniqueness this gives a relation satisfied by the solution itself.

* `ModelRHP.IsSolution.comp_neg`: `z ↦ S Ψ(-z) S` solves the reflected problem.
* `ModelRHP.IsSolution.sandwich`: `z ↦ S Ψ(z) S` solves the problem with conjugated data.
* `ModelRHP.IsSolution.comp_conj`: `z ↦ S conj (Ψ (conj z)) S` solves the conjugated problem.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator ComplexConjugate

namespace RiemannHilbert

variable {n ι ι' : Type*} [Fintype n] [DecidableEq n]

theorem tendsto_conj_cobounded : Tendsto (fun z : ℂ ↦ conj z) (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa using tendsto_norm_cobounded_atTop

private theorem mul_mul_mul_cancel {S A B : Matrix n n ℂ} (hS : S * S = 1) :
    S * A * S * (S * B * S) = S * (A * B) * S := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S S, hS, Matrix.one_mul]

private theorem inv_sandwich {S A : Matrix n n ℂ} (hS : S * S = 1) :
    (S * A * S)⁻¹ = S * A⁻¹ * S := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hS, Matrix.mul_assoc]

private theorem isBigO_sandwich {S : Matrix n n ℂ} {f : ℂ → Matrix n n ℂ} {g : ℂ → ℝ}
    {l : Filter ℂ} (h : f =O[l] g) : (fun z ↦ S * f z * S) =O[l] g := by
  refine IsBigO.trans (IsBigO.of_bound (‖S‖ * ‖S‖) (.of_forall fun z ↦ ?_)) h
  calc _ ≤ ‖S‖ * ‖f z‖ * ‖S‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ = _ := by ring

/-! ### Reflection -/

/-- The jump relation under `z ↦ -z`. -/
theorem JumpData.HasJump.comp_neg {D : JumpData n ι} {D' : JumpData n ι'} {Ψ : ℂ → Matrix n n ℂ}
    (h : D.HasJump Ψ) (e : ι' → ι) (he : Function.Surjective e)
    (hb : ∀ k, (D.ray (e k)).base = -(D'.ray k).base)
    (hdir : ∀ k, (D.ray (e k)).dir = -(D'.ray k).dir) {S : Matrix n n ℂ} (hS : S * S = 1)
    (hJ : ∀ k z, D'.jump k z = S * D.jump (e k) (-z) * S) :
    D'.HasJump fun z ↦ S * Ψ (-z) * S := by
  intro k z hz hzb
  have hsub : ∀ w : ℂ, (-w - (D.ray (e k)).base) * conj (D.ray (e k)).dir =
      (w - (D'.ray k).base) * conj (D'.ray k).dir := by
    intro w; rw [hb, hdir, map_neg]; ring
  have hz' : -z ∈ (D.ray (e k)).carrier := by
    rw [Ray.mem_carrier_iff, hsub, ← Ray.mem_carrier_iff]; exact hz
  obtain ⟨A, hA, hA'⟩ := h (e k) (-z) hz' (by
    rintro ⟨j, hj⟩
    obtain ⟨l, rfl⟩ := he j
    exact hzb ⟨l, neg_injective ((hb l).symm.trans hj)⟩)
  have hn : Tendsto (fun w : ℂ ↦ -w) (𝓝 z) (𝓝 (-z)) := continuous_neg.tendsto z
  have hr : Tendsto (fun w : ℂ ↦ -w) (𝓝[(D'.ray k).right] z) (𝓝[(D.ray (e k)).right] (-z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hn.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w hw
      change ((-w - _) * _).im < 0; rw [hsub]; exact hw⟩
  have hl : Tendsto (fun w : ℂ ↦ -w) (𝓝[(D'.ray k).left] z) (𝓝[(D.ray (e k)).left] (-z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hn.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w hw
      change 0 < ((-w - _) * _).im; rw [hsub]; exact hw⟩
  refine ⟨S * A * S, ((hA.comp hr).const_mul S).mul_const S, ?_⟩
  rw [hJ, mul_mul_mul_cancel hS]
  exact ((hA'.comp hl).const_mul S).mul_const S

/-- **Reflection.** If the data of `R'` are those of `R` at `-z`, conjugated by `S`, then
`S Ψ(-z) S` solves `R'`, provided that it satisfies the local condition. -/
theorem ModelRHP.IsSolution.comp_neg {R : ModelRHP n ι} {R' : ModelRHP n ι'}
    {Ψ : ℂ → Matrix n n ℂ} (h : R.IsSolution Ψ) (e : ι' → ι) (he : Function.Surjective e)
    (hb : ∀ k, (R.ray (e k)).base = -(R'.ray k).base)
    (hdir : ∀ k, (R.ray (e k)).dir = -(R'.ray k).dir)
    (hΓ : ∀ z ∈ R'.contourᶜ, -z ∈ R.contourᶜ) {S : Matrix n n ℂ} (hS : S * S = 1)
    (hJ : ∀ k z, R'.jump k z = S * R.jump (e k) (-z) * S)
    (hL : ∀ z, R'.leftFactor z = S * R.leftFactor (-z) * S)
    (hR : ∀ z, R'.rightFactor z = S * R.rightFactor (-z) * S)
    (hE : ∀ z, R'.expansion z = S * R.expansion (-z) * S) (hdec : R'.decay = R.decay)
    (hloc : R'.localBehavior fun z ↦ S * Ψ (-z) * S) :
    R'.IsSolution fun z ↦ S * Ψ (-z) * S where
  differentiableOn := ((h.differentiableOn.comp differentiable_neg.differentiableOn
    hΓ).const_mul S).mul_const S
  hasJump := h.hasJump.comp_neg e he hb hdir hS hJ
  localBehavior := hloc
  isBigO := by
    have ht : Tendsto (fun z : ℂ ↦ -z) R'.atInfinity R.atInfinity :=
      Filter.tendsto_neg_cobounded.inf (tendsto_principal_principal.2 hΓ)
    refine (isBigO_sandwich (S := S) (h.isBigO.comp_tendsto ht)).congr (fun z ↦ ?_) fun z ↦ ?_
    · rw [hL, hR, hE, inv_sandwich hS, inv_sandwich hS, mul_mul_mul_cancel hS,
        mul_mul_mul_cancel hS, Function.comp_apply, Matrix.mul_sub, Matrix.sub_mul]
    · simp [hdec]

/-! ### Conjugation with a constant matrix -/

/-- If the data of `R'` are those of `R`, conjugated by `S`, then `S Ψ S` solves `R'`. -/
theorem ModelRHP.IsSolution.sandwich {R R' : ModelRHP n ι}
    {Ψ : ℂ → Matrix n n ℂ} (h : R.IsSolution Ψ) (hray : R'.ray = R.ray)
    {S : Matrix n n ℂ} (hS : S * S = 1)
    (hJ : ∀ k z, R'.jump k z = S * R.jump k z * S)
    (hL : ∀ z, R'.leftFactor z = S * R.leftFactor z * S)
    (hR : ∀ z, R'.rightFactor z = S * R.rightFactor z * S)
    (hE : ∀ z, R'.expansion z = S * R.expansion z * S) (hdec : R'.decay = R.decay)
    (hloc : R'.localBehavior fun z ↦ S * Ψ z * S) :
    R'.IsSolution fun z ↦ S * Ψ z * S := by
  have hc : R'.contour = R.contour := by simp only [JumpData.contour, hray]
  refine ⟨?_, fun k z hz hzb ↦ ?_, hloc, ?_⟩
  · rw [hc]; exact (h.differentiableOn.const_mul S).mul_const S
  · rw [JumpData.basePoints, hray] at hzb
    rw [hray] at hz ⊢
    obtain ⟨A, hA, hA'⟩ := h.hasJump k z hz hzb
    refine ⟨S * A * S, (hA.const_mul S).mul_const S, ?_⟩
    rw [hJ, mul_mul_mul_cancel hS]
    exact (hA'.const_mul S).mul_const S
  · have e : R'.atInfinity = R.atInfinity := by simp only [ModelRHP.atInfinity, hc]
    rw [e, hdec]
    refine (isBigO_sandwich (S := S) h.isBigO).congr_left fun z ↦ ?_
    rw [hL, hR, hE, inv_sandwich hS, inv_sandwich hS, mul_mul_mul_cancel hS,
      mul_mul_mul_cancel hS, Matrix.mul_sub, Matrix.sub_mul]

/-! ### Complex conjugation -/

theorem map_conj_inv (A : Matrix n n ℂ) : (A.map conj)⁻¹ = A⁻¹.map conj := by
  have h1 : (A.map conj).det = conj A.det := (RingHom.map_det (starRingEnd ℂ) A).symm
  have h2 : (A.map conj).adjugate = A.adjugate.map conj :=
    (RingHom.map_adjugate (starRingEnd ℂ) A).symm
  rw [Matrix.inv_def, Matrix.inv_def, h1, h2, Ring.inverse_eq_inv']
  ext i j
  simp

omit [DecidableEq n] in
theorem map_conj_mul (A B : Matrix n n ℂ) : (A * B).map conj = A.map conj * B.map conj :=
  Matrix.map_mul (f := starRingEnd ℂ)

omit [Fintype n] [DecidableEq n] in
theorem continuous_map_conj : Continuous fun A : Matrix n n ℂ ↦ A.map conj :=
  continuous_id.matrix_map continuous_conj

/-- The jump relation under complex conjugation, which exchanges the two sides of a ray. -/
theorem JumpData.HasJump.comp_conj {D : JumpData n ι} {D' : JumpData n ι'}
    {Ψ : ℂ → Matrix n n ℂ} (h : D.HasJump Ψ) (e : ι' → ι)
    (he : Function.Surjective e)
    (hb : ∀ k, (D.ray (e k)).base = conj (D'.ray k).base)
    (hdir : ∀ k, (D.ray (e k)).dir = conj (D'.ray k).dir) {S : Matrix n n ℂ} (hS : S * S = 1)
    (hJ : ∀ k z, S * (D.jump (e k) (conj z)).map conj * S * D'.jump k z = 1) :
    D'.HasJump fun z ↦ S * (Ψ (conj z)).map conj * S := by
  intro k z hz hzb
  have hsub : ∀ w : ℂ, (conj w - (D.ray (e k)).base) * conj (D.ray (e k)).dir =
      conj ((w - (D'.ray k).base) * conj (D'.ray k).dir) := by
    intro w; rw [hb, hdir]; simp
  have hz' : conj z ∈ (D.ray (e k)).carrier := by
    rw [Ray.mem_carrier_iff, hsub, conj_re, conj_im, neg_eq_zero, ← Ray.mem_carrier_iff]; exact hz
  obtain ⟨A, hA, hA'⟩ := h (e k) (conj z) hz' (by
    rintro ⟨j, hj⟩
    obtain ⟨l, rfl⟩ := he j
    exact hzb ⟨l, (starRingEnd ℂ).injective ((hb l).symm.trans hj)⟩)
  have hn : Tendsto (fun w : ℂ ↦ conj w) (𝓝 z) (𝓝 (conj z)) := continuous_conj.tendsto z
  have hr : Tendsto (fun w : ℂ ↦ conj w) (𝓝[(D'.ray k).right] z)
      (𝓝[(D.ray (e k)).left] (conj z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hn.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w hw
      change 0 < ((conj w - _) * _).im
      rw [hsub, conj_im, neg_pos]; exact hw⟩
  have hl : Tendsto (fun w : ℂ ↦ conj w) (𝓝[(D'.ray k).left] z)
      (𝓝[(D.ray (e k)).right] (conj z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hn.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w hw
      change ((conj w - _) * _).im < 0
      rw [hsub, conj_im, neg_lt_zero]; exact hw⟩
  refine ⟨S * (A * D.jump (e k) (conj z)).map conj * S,
    (((continuous_map_conj.tendsto _).comp (hA'.comp hr)).const_mul S).mul_const S, ?_⟩
  have e1 : S * (A * D.jump (e k) (conj z)).map conj * S * D'.jump k z = S * A.map conj * S := by
    rw [map_conj_mul, ← mul_mul_mul_cancel hS, Matrix.mul_assoc _ _ (D'.jump k z), hJ,
      Matrix.mul_one]
  rw [e1]
  exact (((continuous_map_conj.tendsto _).comp (hA.comp hl)).const_mul S).mul_const S

/-- **Complex conjugation.** If the data of `R'` are the complex conjugates of those of `R` at
`conj z`, conjugated by `S`, then `S conj (Ψ (conj z)) S` solves `R'`, provided that it satisfies
the local condition. -/
theorem ModelRHP.IsSolution.comp_conj {R : ModelRHP n ι} {R' : ModelRHP n ι'}
    {Ψ : ℂ → Matrix n n ℂ} (h : R.IsSolution Ψ) (e : ι' → ι) (he : Function.Surjective e)
    (hb : ∀ k, (R.ray (e k)).base = conj (R'.ray k).base)
    (hdir : ∀ k, (R.ray (e k)).dir = conj (R'.ray k).dir)
    (hΓ : ∀ z ∈ R'.contourᶜ, conj z ∈ R.contourᶜ) (hΓo : IsOpen R.contourᶜ)
    {S : Matrix n n ℂ} (hS : S * S = 1)
    (hJ : ∀ k z, S * (R.jump (e k) (conj z)).map conj * S * R'.jump k z = 1)
    (hL : ∀ z, R'.leftFactor z = S * (R.leftFactor (conj z)).map conj * S)
    (hR : ∀ z, R'.rightFactor z = S * (R.rightFactor (conj z)).map conj * S)
    (hE : ∀ z, R'.expansion z = S * (R.expansion (conj z)).map conj * S)
    (hdec : R'.decay = R.decay)
    (hloc : R'.localBehavior fun z ↦ S * (Ψ (conj z)).map conj * S) :
    R'.IsSolution fun z ↦ S * (Ψ (conj z)).map conj * S where
  differentiableOn := by
    refine (DifferentiableOn.const_mul (fun z hz ↦ ?_) S).mul_const S
    refine ModelRHP.differentiableWithinAt_matrix fun i j ↦ ?_
    have h1 : DifferentiableAt ℂ (fun w ↦ Ψ w i j) (conj z) :=
      ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiable _).comp _
        (h.differentiableOn.differentiableAt (hΓo.mem_nhds (hΓ z hz)))
    have h2 := h1.conj_conj
    rw [conj_conj] at h2
    exact h2.differentiableWithinAt
  hasJump := h.hasJump.comp_conj e he hb hdir hS hJ
  localBehavior := hloc
  isBigO := by
    have ht : Tendsto (fun z : ℂ ↦ conj z) R'.atInfinity R.atInfinity :=
      tendsto_conj_cobounded.inf (tendsto_principal_principal.2 hΓ)
    have h0 := h.isBigO.comp_tendsto ht
    have h0' : (fun z ↦ ((R.leftFactor (conj z))⁻¹ * Ψ (conj z) * (R.rightFactor (conj z))⁻¹ -
        R.expansion (conj z)).map conj) =O[R'.atInfinity] fun z ↦ ‖z‖ ^ (-R'.decay) := by
      refine isBigO_matrix fun i j ↦ ?_
      have h1 := (isBigO_entry (g := fun z ↦ ‖z‖ ^ (-R'.decay)) (h0.congr_right fun z ↦ by
        simp [hdec]) i j).norm_left
      refine (h1.congr_left fun z ↦ ?_).of_norm_left
      exact (norm_conj _).symm
    refine (isBigO_sandwich (S := S) h0').congr_left fun z ↦ ?_
    rw [hL, hR, hE, inv_sandwich hS, inv_sandwich hS, mul_mul_mul_cancel hS,
      mul_mul_mul_cancel hS, map_conj_inv, map_conj_inv, ← Matrix.sub_mul, ← Matrix.mul_sub,
      Matrix.map_sub _ (map_sub _), map_conj_mul, map_conj_mul]

end RiemannHilbert
