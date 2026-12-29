module

public import LocalParametrices.RiemannHilbert.Basic

/-!
# Uniqueness by comparison with a known solution

For some model problems the condition at the base points is too weak to bound the determinant of an
arbitrary solution. If one solution `Ψ'` is known explicitly, then it is enough to bound
`Ψ * Ψ'⁻¹`. Here the left factor of the asymptotics is one.

* `IsSolution.det_eq_one_of_weak`: a solution has determinant one if its determinant has only weak
  singularities.
* `IsSolution.eq_of_weak`: two solutions agree if `Ψ * Ψ'⁻¹` has only weak singularities.
-/

@[expose] public section

open Filter Topology Bornology Set Asymptotics
open scoped Matrix.Norms.Operator

namespace RiemannHilbert.ModelRHP

variable {n ι : Type*} [Fintype n] [DecidableEq n] {R : ModelRHP n ι} {Ψ Ψ' : ℂ → Matrix n n ℂ}

/-- Data for which all determinants are one, with a trivial left factor. -/
structure IsUnimodular (R : ModelRHP n ι) : Prop where
  isPiecewiseLinear : IsPiecewiseLinear R.contour R.basePoints
  det_jump : ∀ k, ∀ z ∈ (R.ray k).carrier, z ∉ R.basePoints → (R.jump k z).det = 1
  leftFactor : ∀ z, R.leftFactor z = 1
  det_rightFactor : ∀ᶠ z in R.atInfinity, (R.rightFactor z).det = 1
  tendsto_expansion : Tendsto R.expansion R.atInfinity (𝓝 1)
  decay_pos : 0 < R.decay

theorem IsSolution.tendsto_mul_inv (h : R.IsSolution Ψ) (hR : R.IsUnimodular) :
    Tendsto (fun z ↦ Ψ z * (R.rightFactor z)⁻¹) R.atInfinity (𝓝 1) := by
  have h1 := h.tendsto_one_of_decay hR.decay_pos hR.tendsto_expansion
  simpa only [hR.leftFactor, inv_one, one_mul] using h1

theorem IsSolution.det_eq_one_of_weak (h : R.IsSolution Ψ) (hR : R.IsUnimodular)
    (hw : ∀ s ∈ R.basePoints, HasWeakSingularity (fun z ↦ (Ψ z).det) R.contour s) :
    ∀ z ∈ R.contourᶜ, (Ψ z).det = 1 := by
  refine eq_const_of_noJump hR.isPiecewiseLinear (Φ := fun z ↦ (Ψ z).det)
    (differentiable_det.comp_differentiableOn h.differentiableOn) (fun z hz ↦ ?_) hw ?_
  · obtain ⟨k, hk⟩ := R.exists_mem_carrier hz
    obtain ⟨A, hA, hA'⟩ := h.hasJump k z hk hz.2
    refine ⟨A.det, R.tendsto_of_left_right hk
      ((differentiable_det.continuous.tendsto _).comp hA) ?_⟩
    have := (differentiable_det.continuous.tendsto _).comp hA'
    simp only [Matrix.det_mul, hR.det_jump k z hk hz.2, mul_one] at this
    exact this
  · have h1 := (differentiable_det.continuous.tendsto _).comp (h.tendsto_mul_inv hR)
    simp only [Matrix.det_one] at h1
    refine h1.congr' ?_
    filter_upwards [hR.det_rightFactor] with z hz
    simp only [Function.comp, Matrix.det_mul, Matrix.det_nonsing_inv, hz, Ring.inverse_one, mul_one]

theorem IsSolution.eq_of_weak (h : R.IsSolution Ψ) (h' : R.IsSolution Ψ') (hR : R.IsUnimodular)
    (hd : ∀ z ∈ R.contourᶜ, (Ψ' z).det = 1)
    (hw : ∀ s ∈ R.basePoints, HasWeakSingularity (fun z ↦ Ψ z * (Ψ' z).adjugate) R.contour s) :
    ∀ z ∈ R.contourᶜ, Ψ z = Ψ' z := by
  have key : ∀ z ∈ R.contourᶜ, Ψ z * (Ψ' z).adjugate = 1 := by
    refine eq_const_of_noJump hR.isPiecewiseLinear
      (h.differentiableOn.mul (differentiable_adjugate.comp_differentiableOn h'.differentiableOn))
      (fun z hz ↦ ?_) hw ?_
    · obtain ⟨k, hk⟩ := R.exists_mem_carrier hz
      obtain ⟨A, hA, hA'⟩ := h.hasJump k z hk hz.2
      obtain ⟨B, hB, hB'⟩ := h'.hasJump k z hk hz.2
      refine ⟨A * B.adjugate, R.tendsto_of_left_right hk
        (hA.mul ((differentiable_adjugate.continuous.tendsto _).comp hB)) ?_⟩
      have := hA'.mul ((differentiable_adjugate.continuous.tendsto _).comp hB')
      have e : A * R.jump k z * (B * R.jump k z).adjugate = A * B.adjugate := by
        rw [Matrix.adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc (R.jump k z),
          Matrix.mul_adjugate, hR.det_jump k z hk hz.2, one_smul, Matrix.one_mul]
      rwa [e] at this
    · have h1 := (h.tendsto_mul_inv hR).mul
        ((differentiable_adjugate.continuous.tendsto _).comp (h'.tendsto_mul_inv hR))
      rw [Matrix.adjugate_one, mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [hR.det_rightFactor] with z hz
      simp only [Function.comp]
      rw [Matrix.adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc (R.rightFactor z)⁻¹,
        Matrix.mul_adjugate, Matrix.det_nonsing_inv, hz, Ring.inverse_one, one_smul, Matrix.one_mul]
  intro z hz
  calc Ψ z = Ψ z * ((Ψ' z).adjugate * Ψ' z) := by
        rw [Matrix.adjugate_mul, hd z hz, one_smul, Matrix.mul_one]
    _ = Ψ' z := by rw [← Matrix.mul_assoc, key z hz, Matrix.one_mul]

end RiemannHilbert.ModelRHP
