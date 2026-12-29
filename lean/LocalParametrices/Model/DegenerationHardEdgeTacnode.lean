module

public import LocalParametrices.Model.HardEdge

/-!
# From the hard-edge tacnode problem to the tacnode problem

For `ν = 0`, which is `α = -1/2`, the jumps of the hard-edge tacnode problem are those of the
tacnode problem, there is no logarithm, and the condition at the origin says that the solution is
bounded. Hence the two problems have the same solutions.

* `htac_zero_isSolution_iff`: a function solves the hard-edge problem with `ν = 0` if and only if
  it solves the tacnode problem.
* `htac_zero_eq_tac`: hence the two solutions agree.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {φ₁ φ₂ r₁ r₂ : ℝ} {c s₁ s₂ l : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ}
  {Ψ Ψ' : ℂ → Matrix (Fin 4) (Fin 4) ℂ}

theorem htacJump_zero' : htacJump 0 = tacJump := funext htacJump_zero

theorem htacData_zero : htacData φ₁ φ₂ 0 = tacData φ₁ φ₂ := by
  simp only [htacData, tacData, htacJump_zero']

/-- For `ν = 0` there is no logarithm. -/
theorem IsHtacConn.c_eq_zero (hA : IsHtacConn 0 c A) : c = 0 := by
  refine hA.log.resolve_right fun h ↦ ?_
  rw [mul_zero, zero_mul, exp_zero] at h
  norm_num at h

theorem htacPow_zero : htacPow 0 0 = fun _ ↦ (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  funext ℓ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [htacPow, logPow, tacBlock]

/-- For `ν = 0` the local form is `A` times the products of the jumps. -/
theorem htacLocal_zero (hφ : IsTacAngles φ₁ φ₂) {z : ℂ} (hz : z ∈ (tacData φ₁ φ₂).contourᶜ) :
    htacLocal φ₁ φ₂ 0 0 A z =
      A * sectorForm (tacAngle φ₁ φ₂) (fun _ ↦ 1) (partialProd tacJump) z := by
  obtain ⟨h0, k, hk⟩ := hφ.sector.exists_sector (D := tacData φ₁ φ₂) (fun _ ↦ rfl) hz
  rw [htacLocal, sectorForm_isSectorial hφ.sector _ _ k z h0 hk,
    sectorForm_isSectorial hφ.sector _ _ k z h0 hk, htacPow_zero, htacJump_zero']
  simp only [Matrix.one_mul]

/-- **The hard-edge tacnode problem with `ν = 0` is the tacnode problem.** -/
theorem htac_zero_isSolution_iff (hφ : IsTacAngles φ₁ φ₂) (hA : IsHtacConn 0 c A) :
    (htacRHP φ₁ φ₂ r₁ r₂ 0 c A s₁ s₂ l).IsSolution Ψ ↔
      (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution Ψ := by
  obtain rfl := hA.c_eq_zero
  have hu : IsUnit A.det := by rw [hA.det]; exact isUnit_one
  have hE := entire_mul_sectorForm (D := tacData φ₁ φ₂) (J := tacJump) hφ.sector (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) tacJump_cyclic (F := fun _ ↦ 1) (differentiable_const _)
  constructor
  · intro h
    have h1 := h.differentiableOn
    have h2 := h.hasJump
    have h3 : HasLocalForm (htacLocal φ₁ φ₂ 0 0 A) Ψ (htacData φ₁ φ₂ 0).contour 0 :=
      h.localBehavior
    have h4 := h.isBigO
    change DifferentiableOn ℂ Ψ (htacData φ₁ φ₂ 0).contourᶜ at h1
    change (htacData φ₁ φ₂ 0).HasJump Ψ at h2
    change _ =O[cobounded ℂ ⊓ 𝓟 (htacData φ₁ φ₂ 0).contourᶜ] _ at h4
    rw [htacData_zero] at h1 h2 h3 h4
    refine ⟨h1, h2, ?_, h4⟩
    obtain ⟨H, hH, hH'⟩ := h3
    have h5 : (fun z ↦ H z * A) =O[𝓝[(tacData φ₁ φ₂).contourᶜ] 0] fun _ ↦ (1 : ℝ) :=
      ((hH.self_of_nhds.mul_const A).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).isBigO_one ℝ
    have h6 := h5.mul hE.2.2
    simp only [Matrix.one_mul, mul_one] at h6
    refine h6.congr' ?_ .rfl
    filter_upwards [hH', self_mem_nhdsWithin] with z hz hzc
    rw [hz, htacLocal_zero hφ hzc, Matrix.mul_assoc]
  · intro h
    have h1 := h.differentiableOn
    have h2 := h.hasJump
    have h4 := h.isBigO
    obtain ⟨F, hF, hF'⟩ := exists_entire_of_bounded (D := tacData φ₁ φ₂) (J := tacJump) hφ.sector
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) det_tacJump tacJump_cyclic h1 h2 h.localBehavior
    have h3 : HasLocalForm (htacLocal φ₁ φ₂ 0 0 A) Ψ (tacData φ₁ φ₂).contour 0 := by
      refine ⟨fun z ↦ F z * A⁻¹, .of_forall fun z ↦ (hF z).mul_const _, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hF' z hz, htacLocal_zero hφ hz, Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹,
        Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    change DifferentiableOn ℂ Ψ (tacData φ₁ φ₂).contourᶜ at h1
    change (tacData φ₁ φ₂).HasJump Ψ at h2
    change _ =O[cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ] _ at h4
    rw [← htacData_zero] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩

/-- **The two solutions agree.** -/
theorem htac_zero_eq_tac (hφ : IsTacAngles φ₁ φ₂) (hA : IsHtacConn 0 c A)
    (h : (htacRHP φ₁ φ₂ r₁ r₂ 0 c A s₁ s₂ l).IsSolution Ψ)
    (h' : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution Ψ') :
    EqOn Ψ Ψ' (tacData φ₁ φ₂).contourᶜ :=
  (tac_admissible hφ r₁ r₂ s₁ s₂ l).unique ((htac_zero_isSolution_iff hφ hA).1 h) h'

end RiemannHilbert
