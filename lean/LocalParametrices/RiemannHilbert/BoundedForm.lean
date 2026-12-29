module

public import LocalParametrices.RiemannHilbert.LogForm

/-!
# Solutions which are bounded at the origin

Let the rays leave the origin at increasing angles `θ 0 < ⋯ < θ (n + 1) = π`, with constant jumps
`J k` whose product, once around the origin, is one. The products `E k = J 0 * ⋯ * J (k - 1)` then
give a function with the same jumps which is constant in each sector. A function `Ψ` with these
jumps which is bounded at the origin is `F * E k`, with an entire function `F`.

* `exists_entire_of_bounded`: the entire function `F`.
* `entire_mul_sectorForm`: conversely, `F * E k` has these properties for every entire `F`.
* `isBigO_logDeriv_of_bounded`: `Ψ' Ψ⁻¹` is bounded at the origin.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m] {θ : Fin (n + 2) → ℝ}
  {D : JumpData m (Fin (n + 2))} {J : Fin (n + 2) → Matrix m m ℂ} {Ψ : ℂ → Matrix m m ℂ}

/-- The products `1, J 0, J 0 * J 1, …` of the jump matrices, without the last one. -/
def partialProd (J : Fin (n + 1) → Matrix m m ℂ) : Fin (n + 1) → Matrix m m ℂ :=
  Fin.induction 1 fun j P ↦ P * J j.castSucc

theorem det_partialProd {J : Fin (n + 1) → Matrix m m ℂ} (hJ : ∀ k, (J k).det = 1) (k) :
    (partialProd J k).det = 1 := by
  induction k using Fin.induction with
  | zero => exact Matrix.det_one
  | succ j ih =>
    change (partialProd J j.castSucc * J j.castSucc).det = 1
    rw [Matrix.det_mul, ih, hJ, one_mul]

/-- **The entire function behind a bounded solution.** -/
theorem exists_entire_of_bounded (h : IsSectorAngles θ) (hD : ∀ k, D.ray k = Ray.ofAngle (θ k))
    (hJ : ∀ k z, D.jump k z = J k) (hJ1 : ∀ k, (J k).det = 1)
    (hcyc : partialProd J (Fin.last _) * J (Fin.last _) = 1)
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ)
    (hb : Ψ =O[𝓝[D.contourᶜ] 0] fun _ ↦ (1 : ℝ)) :
    ∃ F : ℂ → Matrix m m ℂ, Differentiable ℂ F ∧
      ∀ z ∈ D.contourᶜ, Ψ z = F z * sectorForm θ (fun _ ↦ 1) (partialProd J) z := by
  have hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier := by
    simpa only [hD] using h.disjoint
  have hpl := D.isPiecewiseLinear hdisj
  have hG1 : ∀ z, (sectorForm θ (fun _ ↦ 1) (partialProd J) z).det = 1 :=
    det_sectorForm (fun _ ↦ Matrix.det_one) (det_partialProd hJ1)
  have hd' : DifferentiableOn ℂ (sectorForm θ (fun _ ↦ 1) (partialProd J)) D.contourᶜ := fun z hz ↦
    (hasDerivAt_sectorForm h hD (K := fun _ ↦ 0) (fun ℓ ↦ by
      rw [zero_mul]; exact hasDerivAt_const ℓ _) _ hz).differentiableAt.differentiableWithinAt
  have hw : ∀ c ∈ D.basePoints, HasWeakSingularity
      (fun z ↦ Ψ z * (sectorForm θ (fun _ ↦ 1) (partialProd J) z).adjugate) D.contour c := by
    intro c hc
    obtain rfl : c = 0 := by rwa [basePoints_of_angles hD] at hc
    have : (𝓝[D.contourᶜ] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hpl.dense_compl 0)
    refine .of_isBigO_one (hpl.subset hc) ?_
    have h1 : (fun z ↦ (sectorForm θ (fun _ ↦ 1) (partialProd J) z).adjugate) =O[𝓝[D.contourᶜ] 0]
        fun _ ↦ (1 : ℝ) := by
      refine IsBigO.of_bound (∑ k, ‖(partialProd J k).adjugate‖) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨h0, k, hk⟩ := h.exists_sector hD hz
      rw [sectorForm_isSectorial h _ _ k z h0 hk]
      beta_reduce
      rw [Matrix.one_mul, norm_one, mul_one]
      exact Finset.single_le_sum (f := fun k ↦ ‖(partialProd J k).adjugate‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
    simpa using hb.mul h1
  obtain ⟨F, hF, hF'⟩ := exists_entire_mul_inv
    (Ψ' := sectorForm θ (fun _ ↦ 1) (partialProd J)) hdisj (fun k z ↦ by rw [hJ, hJ1]) hd hj hd'
    (sectorForm_hasJump h hD hJ continuous_const (fun _ ↦ rfl) fun _ ↦ by
      rw [Matrix.one_mul, Matrix.one_mul, hcyc]; rfl) (fun z _ ↦ hG1 z) hw
  refine ⟨F, hF, fun z hz ↦ ?_⟩
  rw [hF' z hz, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rw [hG1]; exact isUnit_one),
    Matrix.mul_one]

/-- **The converse**: for an entire function `F`, the function `F * E k` is holomorphic off the
rays, has the jumps `J k`, and is bounded at the origin. -/
theorem entire_mul_sectorForm (h : IsSectorAngles θ) (hD : ∀ k, D.ray k = Ray.ofAngle (θ k))
    (hJ : ∀ k z, D.jump k z = J k)
    (hcyc : partialProd J (Fin.last _) * J (Fin.last _) = 1) {F : ℂ → Matrix m m ℂ}
    (hF : Differentiable ℂ F) :
    let Φ := fun z ↦ F z * sectorForm θ (fun _ ↦ 1) (partialProd J) z
    DifferentiableOn ℂ Φ D.contourᶜ ∧ D.HasJump Φ ∧
      Φ =O[𝓝[D.contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
  refine ⟨hF.differentiableOn.mul fun z hz ↦ (hasDerivAt_sectorForm h hD (K := fun _ ↦ 0)
    (fun ℓ ↦ by rw [zero_mul]; exact hasDerivAt_const ℓ _) _ hz).differentiableAt
      |>.differentiableWithinAt, fun k z hz hzb ↦ ?_, ?_⟩
  · obtain ⟨A, hA, hA'⟩ := sectorForm_hasJump h hD hJ (G := fun _ ↦ 1) (E := partialProd J)
      continuous_const (fun _ ↦ rfl) (fun _ ↦ by
        rw [Matrix.one_mul, Matrix.one_mul, hcyc]; rfl) k z hz hzb
    have h1 : ∀ S : Set ℂ, Tendsto F (𝓝[S] z) (𝓝 (F z)) := fun S ↦
      (hF z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨F z * A, (h1 _).mul hA, ?_⟩
    rw [Matrix.mul_assoc]
    exact (h1 _).mul hA'
  · have h1 : (fun z ↦ sectorForm θ (fun _ ↦ 1) (partialProd J) z) =O[𝓝[D.contourᶜ] 0]
        fun _ ↦ (1 : ℝ) := by
      refine IsBigO.of_bound (∑ k, ‖partialProd J k‖) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨h0, k, hk⟩ := h.exists_sector hD hz
      rw [sectorForm_isSectorial h _ _ k z h0 hk]
      beta_reduce
      rw [Matrix.one_mul, norm_one, mul_one]
      exact Finset.single_le_sum (f := fun k ↦ ‖partialProd J k‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
    simpa using (((hF 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).mul h1

/-- A bound at infinity on a dense subset extends by continuity. -/
theorem isBigO_of_dense {E : Type*} [NormedAddCommGroup E] {S S' : Set ℂ} {f : ℂ → E} {r : ℝ}
    (hS : S' ⊆ S) (hd : S ⊆ closure S') (hf : ContinuousOn f S)
    (h : f =O[cobounded ℂ ⊓ 𝓟 S'] fun z ↦ ‖z‖ ^ r) :
    f =O[cobounded ℂ ⊓ 𝓟 S] fun z ↦ ‖z‖ ^ r := by
  obtain ⟨C, hC⟩ := h.bound
  rw [eventually_inf_principal] at hC
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm.eventually_iff).1 hC
  refine IsBigO.of_bound C ?_
  rw [eventually_inf_principal]
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop (max R 0)]
    with z hz hzS
  have hz0 : 0 < ‖z‖ := (le_max_right _ _).trans_lt hz
  have h1 : ∀ᶠ w in 𝓝 z, R < ‖w‖ :=
    continuous_norm.continuousAt.eventually_const_lt ((le_max_left _ _).trans_lt hz)
  have : (𝓝[S'] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd hzS)
  have h2 : Tendsto (fun w ↦ ‖f w‖) (𝓝[S'] z) (𝓝 ‖f z‖) :=
    (((hf z hzS).mono_left (nhdsWithin_mono _ hS))).norm
  have h3 : Tendsto (fun w : ℂ ↦ C * ‖‖w‖ ^ r‖) (𝓝[S'] z) (𝓝 (C * ‖‖z‖ ^ r‖)) :=
    (((continuous_norm.continuousAt (x := z)).rpow_const (Or.inl hz0.ne')).norm.const_mul
      C).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h2 h3 ?_
  filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds] with w hw hw1
  exact hR hw1.le hw

/-- The logarithmic derivative of a bounded solution is bounded at the origin. -/
theorem isBigO_logDeriv_of_bounded (h : IsSectorAngles θ) (hD : ∀ k, D.ray k = Ray.ofAngle (θ k))
    (hJ : ∀ k z, D.jump k z = J k) (hJ1 : ∀ k, (J k).det = 1)
    (hcyc : partialProd J (Fin.last _) * J (Fin.last _) = 1)
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ)
    (hb : Ψ =O[𝓝[D.contourᶜ] 0] fun _ ↦ (1 : ℝ))
    (hdet : ∀ z ∈ D.contourᶜ, (Ψ z).det = 1) :
    (fun z ↦ deriv Ψ z * (Ψ z)⁻¹) =O[𝓝[D.contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
  obtain ⟨F, hF, hF'⟩ := exists_entire_of_bounded h hD hJ hJ1 hcyc hd hj hb
  have hpl := D.isPiecewiseLinear (by simpa only [hD] using h.disjoint)
  have h1 : HasLocalForm (sectorForm θ (fun _ ↦ 1) (partialProd J)) Ψ D.contour 0 :=
    ⟨F, .of_forall fun z ↦ hF z, by filter_upwards [self_mem_nhdsWithin] with z hz using hF' z hz⟩
  obtain ⟨T, -, hT⟩ := h1.exists_residue (K := 0) (Λ := 0) hpl.isClosed.isOpen_compl
    (hpl.subset (by rw [basePoints_of_angles hD]; rfl)) hpl.dense_compl
    (.of_forall (det_sectorForm (fun _ ↦ Matrix.det_one) (det_partialProd hJ1)))
    (by filter_upwards [self_mem_nhdsWithin] with z hz using hdet z hz)
    (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      refine (hasDerivAt_sectorForm h hD (K := fun _ ↦ 0) (fun ℓ ↦ by
        rw [zero_mul]; exact hasDerivAt_const ℓ _) _ hz).congr_deriv ?_
      simp) (isBigO_zero _ _)
  simpa using hT

end RiemannHilbert
