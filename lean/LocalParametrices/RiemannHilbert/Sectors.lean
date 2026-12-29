module

public import LocalParametrices.RiemannHilbert.RealAxis

/-!
# Problems whose solution is given sector by sector

Let `θ 0 < θ 1 < ⋯ < θ n = π` be angles in `(-π, π]`. The rays at these angles, all oriented away
from the origin, cut the plane into the sectors `arg z ∈ (sectorLo θ k, θ k)`, where
`sectorLo θ 0 = -π` and `sectorLo θ (k + 1) = θ k`. For a function `Ψ` which is given by `M k` in
the `k`-th sector, this file reduces the conditions of a model Riemann-Hilbert problem to conditions
on the `M k`.

* `IsSectorial`: `Ψ` is given by `M k` in the `k`-th sector.
* `IsSectorial.hasJump`, `IsSectorial.differentiableOn`, `IsSectorial.isBigO_one`,
  `IsSectorial.isBigO_atInfinity`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {n : ℕ}

/-- The lower end of the `k`-th sector. -/
noncomputable def sectorLo (θ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases (-π) fun j ↦ θ j.castSucc

@[simp] theorem sectorLo_zero (θ : Fin (n + 1) → ℝ) : sectorLo θ 0 = -π := rfl

@[simp] theorem sectorLo_succ (θ : Fin (n + 1) → ℝ) (j : Fin n) :
    sectorLo θ j.succ = θ j.castSucc := rfl

/-- Increasing angles in `(-π, π]`, the last one being `π`. -/
structure IsSectorAngles (θ : Fin (n + 1) → ℝ) : Prop where
  strictMono : StrictMono θ
  neg_pi_lt : -π < θ 0
  last : θ (Fin.last n) = π

namespace IsSectorAngles

variable {θ : Fin (n + 1) → ℝ}

theorem mem (h : IsSectorAngles θ) (k : Fin (n + 1)) : θ k ∈ Ioc (-π) π :=
  ⟨h.neg_pi_lt.trans_le (h.strictMono.monotone (Fin.zero_le k)),
    h.last ▸ h.strictMono.monotone (Fin.le_last k)⟩

theorem lt_pi (h : IsSectorAngles θ) (j : Fin n) : θ j.castSucc < π :=
  h.last ▸ h.strictMono (Fin.castSucc_lt_last j)

theorem sectorLo_lt (h : IsSectorAngles θ) (k : Fin (n + 1)) : sectorLo θ k < θ k := by
  induction k using Fin.cases with
  | zero => exact h.neg_pi_lt
  | succ j => exact h.strictMono j.castSucc_lt_succ

theorem disjoint (h : IsSectorAngles θ) : Pairwise fun j k ↦
    Disjoint (Ray.ofAngle (θ j)).carrier (Ray.ofAngle (θ k)).carrier := fun _ _ hjk ↦
  Ray.disjoint_ofAngle (h.mem _) (h.mem _) (h.strictMono.injective.ne hjk)

theorem mem_contour_compl {m : Type*} {D : JumpData m (Fin (n + 1))} (h : IsSectorAngles θ)
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k)) {z : ℂ} :
    z ∈ D.contourᶜ ↔ z ≠ 0 ∧ ∀ k, arg z ≠ θ k := by
  simp only [JumpData.contour, mem_compl_iff, mem_iUnion, not_exists, hD,
    Ray.mem_closedCarrier_ofAngle (h.mem _), not_or]
  exact ⟨fun H ↦ ⟨(H 0).1, fun k ↦ (H k).2⟩, fun H k ↦ ⟨H.1, H.2 k⟩⟩

/-- Off the contour, every point lies in one of the sectors. -/
theorem exists_sector {m : Type*} {D : JumpData m (Fin (n + 1))} (h : IsSectorAngles θ)
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k)) {z : ℂ} (hz : z ∈ D.contourᶜ) :
    z ≠ 0 ∧ ∃ k, arg z ∈ Ioo (sectorLo θ k) (θ k) := by
  obtain ⟨h0, h1⟩ := (h.mem_contour_compl hD).1 hz
  refine ⟨h0, ?_⟩
  by_contra! H
  have key : ∀ k, θ k < arg z := by
    intro k
    induction k using Fin.induction with
    | zero =>
      exact ((not_lt.1 fun h2 ↦ H 0 ⟨neg_pi_lt_arg z, h2⟩)).lt_of_ne (h1 0).symm
    | succ j ih =>
      exact ((not_lt.1 fun h2 ↦ H j.succ ⟨ih, h2⟩)).lt_of_ne (h1 _).symm
  have h2 := key (Fin.last n)
  rw [h.last] at h2
  exact absurd (arg_le_pi z) (not_le.2 h2)

end IsSectorAngles

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `Ψ` is given by `M k` in the sector `arg z ∈ (sectorLo θ k, θ k)`. -/
def IsSectorial (θ : Fin (n + 1) → ℝ) (Ψ : ℂ → Matrix m m ℂ) (M : Fin (n + 1) → ℂ → Matrix m m ℂ) :
    Prop :=
  ∀ k z, z ≠ 0 → arg z ∈ Ioo (sectorLo θ k) (θ k) → Ψ z = M k z

namespace IsSectorial

variable {θ : Fin (n + 1) → ℝ} {Ψ : ℂ → Matrix m m ℂ} {M : Fin (n + 1) → ℂ → Matrix m m ℂ}
  {D : JumpData m (Fin (n + 1))}

omit [Fintype m] [DecidableEq m] in
theorem differentiableOn (hΨ : IsSectorial θ Ψ M) (h : IsSectorAngles θ)
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k))
    (hM : ∀ k z, z ≠ 0 → arg z ∈ Ioo (sectorLo θ k) (θ k) → DifferentiableAt ℂ (M k) z) :
    DifferentiableOn ℂ Ψ D.contourᶜ := by
  intro z hz
  obtain ⟨h0, k, hk⟩ := h.exists_sector hD hz
  refine DifferentiableAt.differentiableWithinAt ((hM k z h0 hk).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_arg_mem (h.mem k).2 h0 hk] with w hw using hΨ k w hw.1 hw.2

omit [DecidableEq m] in
/-- A differential equation which holds in each sector holds off the contour. -/
theorem hasDerivAt (hΨ : IsSectorial θ Ψ M) (h : IsSectorAngles θ)
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k)) {A : ℂ → Matrix m m ℂ}
    (hM : ∀ k z, HasDerivAt (M k) (A z * M k z) z) {z : ℂ} (hz : z ∈ D.contourᶜ) :
    HasDerivAt Ψ (A z * Ψ z) z := by
  obtain ⟨h0, k, hk⟩ := h.exists_sector hD hz
  rw [hΨ k z h0 hk]
  refine (hM k z).congr_of_eventuallyEq ?_
  filter_upwards [eventually_arg_mem (h.mem k).2 h0 hk] with w hw using hΨ k w hw.1 hw.2

omit [DecidableEq m] in
theorem hasJump (hΨ : IsSectorial θ Ψ M) (h : IsSectorAngles θ)
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k))
    (hr : ∀ k z, z ≠ 0 → arg z = θ k → ContinuousAt (M k) z)
    (hl : ∀ (j : Fin n) z, z ≠ 0 → arg z = θ j.castSucc → ContinuousAt (M j.succ) z)
    (hl0 : ∀ z, z ≠ 0 → arg z = π → ContinuousAt (M 0) z)
    (hJ : ∀ (j : Fin n) z, z ≠ 0 → arg z = θ j.castSucc →
      M j.succ z = M j.castSucc z * D.jump j.castSucc z)
    (hJ0 : ∀ z, z ≠ 0 → arg z = π → M 0 z = M (Fin.last n) z * D.jump (Fin.last n) z) :
    D.HasJump Ψ := by
  have hπ := Real.pi_pos
  intro k z hz _
  rw [hD] at hz ⊢
  obtain ⟨h0, ha⟩ := (Ray.mem_carrier_ofAngle (h.mem k)).1 hz
  induction k using Fin.lastCases with
  | last =>
    rw [h.last] at hz ha ⊢
    refine exists_boundaryValues (M := M (Fin.last n)) (M' := M 0) ?_ ?_
      ((hr _ z h0 (by rw [ha, h.last])).tendsto.mono_left nhdsWithin_le_nhds)
      ((hl0 z h0 ha).tendsto.mono_left nhdsWithin_le_nhds) (hJ0 z h0 ha)
    · have h1 := h.sectorLo_lt (Fin.last n)
      rw [h.last] at h1
      filter_upwards [Ray.eventually_right_pi (sub_pos.2 h1) hz] with w hw
      exact hΨ _ w hw.1 (by rw [h.last]; simpa using hw.2)
    · have h1 := h.neg_pi_lt
      filter_upwards [Ray.eventually_left_pi (sub_pos.2 h1) hz] with w hw
      exact hΨ _ w hw.1 (by simpa using hw.2)
  | cast j =>
    have hθ : θ j.castSucc ∈ Ioo (-π) π := ⟨(h.mem _).1, h.lt_pi j⟩
    refine exists_boundaryValues (M := M j.castSucc) (M' := M j.succ) ?_ ?_
      ((hr _ z h0 ha).tendsto.mono_left nhdsWithin_le_nhds)
      ((hl j z h0 ha).tendsto.mono_left nhdsWithin_le_nhds) (hJ j z h0 ha)
    · filter_upwards [Ray.eventually_right_ofAngle hθ (sub_pos.2 (h.sectorLo_lt j.castSucc)) hz]
        with w hw
      exact hΨ _ w hw.1 (by simpa using hw.2)
    · filter_upwards [Ray.eventually_left_ofAngle hθ
        (sub_pos.2 (h.strictMono j.castSucc_lt_succ)) hz] with w hw
      exact hΨ _ w hw.1 (by simpa using hw.2)

/-- If all the `M k` are continuous at the origin, then `Ψ` is bounded there. -/
theorem isBigO_one (hΨ : IsSectorial θ Ψ M) (h : IsSectorAngles θ)
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k)) (hM : ∀ k, ContinuousAt (M k) 0) :
    Ψ =O[𝓝[D.contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
  have h1 : ∀ᶠ z in 𝓝[D.contourᶜ] (0 : ℂ), ∀ k, ‖M k z‖ ≤ ‖M k 0‖ + 1 :=
    eventually_all.2 fun k ↦ (((hM k).tendsto.norm).eventually
      (Iic_mem_nhds (lt_add_one _))).filter_mono nhdsWithin_le_nhds
  refine IsBigO.of_bound (∑ k, (‖M k 0‖ + 1)) ?_
  filter_upwards [h1, self_mem_nhdsWithin] with z hz hzc
  obtain ⟨h0, k, hk⟩ := h.exists_sector hD hzc
  rw [hΨ k z h0 hk, norm_one, mul_one]
  exact (hz k).trans (Finset.single_le_sum (f := fun k ↦ ‖M k 0‖ + 1)
    (fun _ _ ↦ by positivity) (Finset.mem_univ k))

omit [Fintype m] [DecidableEq m] in
/-- Estimates at infinity can be checked sector by sector. -/
theorem _root_.RiemannHilbert.IsSectorAngles.isBigO_atInfinity {E : Type*} [NormedAddCommGroup E]
    (h : IsSectorAngles θ) (hD : ∀ k, D.ray k = Ray.ofAngle (θ k)) {F : ℂ → E} {g : ℂ → ℝ}
    (hF : ∀ k, ∃ C : ℝ, ∀ z, 1 ≤ ‖z‖ → arg z ∈ Ioo (sectorLo θ k) (θ k) → ‖F z‖ ≤ C * ‖g z‖) :
    F =O[cobounded ℂ ⊓ 𝓟 D.contourᶜ] g := by
  choose C hC using hF
  refine IsBigO.of_bound (∑ k, |C k|) ?_
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz hzc
  obtain ⟨h0, k, hk⟩ := h.exists_sector hD hzc
  refine (hC k z hz hk).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |C k|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))

end IsSectorial

end RiemannHilbert
