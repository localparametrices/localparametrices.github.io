module

public import LocalParametrices.RiemannHilbert.Isomonodromy
public import LocalParametrices.RiemannHilbert.RealAxis

/-!
# Fuchsian behaviour at the base point of the rays

Many model problems prescribe, at a point `c` where rays meet,
`Ψ ζ = H ζ * (ζ - c) ^ a * E k` in the `k`-th sector, with `H` holomorphic at `c`, exponents `a` and
constant connection matrices `E k`. The matrices `E k` are not free: the jump relations force
`E (k + 1) = E k * J k`, and going once around the point forces `E 0 = exp (2πi a) * E last`.
`IsFuchsian` records all of this. For exponents which do not differ by nonzero integers the
condition determines the solution, and it gives the residue of `Ψ' Ψ⁻¹`.

* `IsFuchsian.exists_mul_adjugate`: two functions with the same data differ by a holomorphic factor.
* `exists_isFuchsian`: the local form follows from the jumps and a growth condition.
* `IsFuchsian.isBigO_logDeriv`: `Ψ' Ψ⁻¹` has a simple pole with residue `H c * diag a * (H c)⁻¹`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

/-- The diagonal matrix with entries `z ^ a i` (principal branch). -/
noncomputable def powDiag (a : n → ℂ) (z : ℂ) : Matrix n n ℂ := Matrix.diagonal fun i ↦ z ^ a i

/-- The `k`-th sector cut out by the rays `arg z = θ j` and the negative axis: `arg z` lies above
the first `k` angles and below the other ones. -/
def arc (θ : Fin m → ℝ) (k : Fin (m + 1)) : Set ℂ :=
  {z | ∀ j : Fin m, (j.castSucc < k → θ j < arg z) ∧ (k ≤ j.castSucc → arg z < θ j)}

/-- The points near `c` which lie on none of the rays `arg (z - c) = θ j`. -/
def offRays (θ : Fin m → ℝ) (c : ℂ) : Set ℂ := {z | z ≠ c ∧ ∀ j, arg (z - c) ≠ θ j}

/-- Exponents which do not differ by nonzero integers. -/
def Nonresonant (a : n → ℂ) : Prop := ∀ i j, ∀ k : ℤ, a i - a j = k → a i = a j

/-- `Ψ z = H z * (z - c) ^ a * E k` in the `k`-th sector near `c`, with `H` holomorphic at `c` and
connection matrices `E k` which are compatible with the jumps `J k` and with the monodromy. -/
structure IsFuchsian (θ : Fin m → ℝ) (J : Fin m → Matrix n n ℂ) (a : n → ℂ) (c : ℂ)
    (Ψ H : ℂ → Matrix n n ℂ) (E : Fin (m + 1) → Matrix n n ℂ) : Prop where
  differentiableAt : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ H z
  det_left : (H c).det = 1
  det_right : (E 0).det = 1
  step : ∀ j : Fin m, E j.succ = E j.castSucc * J j
  closing : E 0 = Matrix.diagonal (fun i ↦ exp (2 * π * I * a i)) * E (Fin.last m)
  eq : ∀ᶠ z in 𝓝[≠] c, ∀ k, z - c ∈ arc θ k → Ψ z = H z * powDiag a (z - c) * E k

theorem exists_mem_arc {θ : Fin m → ℝ} (hθ : StrictMono θ) {z : ℂ} (hz : ∀ j, arg z ≠ θ j) :
    ∃ k, z ∈ arc θ k := by
  classical
  set S : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun k ↦ ∀ j : Fin m, j.castSucc < k → θ j < arg z
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  have hk := S.max'_mem hS
  set k := S.max' hS
  have hk' := (Finset.mem_filter.1 hk).2
  refine ⟨k, fun j ↦ ⟨hk' j, fun hj ↦ ?_⟩⟩
  by_contra! hle
  have h1 : θ j < arg z := hle.lt_of_ne (hz j).symm
  have h2 : j.succ ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
    exact (hθ.monotone (Fin.castSucc_lt_succ_iff.1 hi)).trans_lt h1
  exact absurd (S.le_max' _ h2) (not_le.2 (hj.trans_lt j.castSucc_lt_succ))

theorem det_powDiag {a : n → ℂ} (ha : ∑ i, a i = 0) {z : ℂ} (hz : z ≠ 0) :
    (powDiag a z).det = 1 := by
  simp only [powDiag, Matrix.det_diagonal, cpow_def_of_ne_zero hz]
  rw [← exp_sum, ← Finset.mul_sum, ha, mul_zero, exp_zero]

/-- A matrix which commutes with the monodromy commutes with the powers. -/
theorem commute_powDiag {a : n → ℂ} {C : Matrix n n ℂ} (hC : ∀ i j, C i j ≠ 0 → a i = a j) (z : ℂ) :
    powDiag a z * C = C * powDiag a z := by
  ext i j
  rw [powDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : C i j = 0
  · simp [h]
  · rw [hC i j h, mul_comm]

/-! ### Rays from the origin with given angles -/

section Angles

variable {θ : Fin m → ℝ} {D : JumpData n (Fin m)}

omit [Fintype n] [DecidableEq n] in
theorem disjoint_of_angles (hθ : StrictMono θ) (hθ' : ∀ j, θ j ∈ Ioc (-π) π)
    (hD : ∀ j, D.ray j = Ray.ofAngle (θ j)) :
    Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier := fun j k hjk ↦ by
  simp only [hD]; exact Ray.disjoint_ofAngle (hθ' _) (hθ' _) (hθ.injective.ne hjk)

omit [Fintype n] [DecidableEq n] in
theorem contour_compl_eq_offRays [NeZero m] (hθ' : ∀ j, θ j ∈ Ioc (-π) π)
    (hD : ∀ j, D.ray j = Ray.ofAngle (θ j)) : D.contourᶜ = offRays θ 0 := by
  ext z
  simp only [JumpData.contour, mem_compl_iff, mem_iUnion, not_exists, hD,
    Ray.mem_closedCarrier_ofAngle (hθ' _), not_or, offRays, mem_ofPred_eq, sub_zero]
  exact ⟨fun H ↦ ⟨(H 0).1, fun k ↦ (H k).2⟩, fun H k ↦ ⟨H.1, H.2 k⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem basePoints_of_angles [NeZero m] (hD : ∀ j, D.ray j = Ray.ofAngle (θ j)) :
    D.basePoints = {0} := by
  ext z
  simp only [JumpData.basePoints, mem_range, hD, Ray.base_ofAngle, mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩

end Angles

namespace IsFuchsian

variable {θ : Fin m → ℝ} {J : Fin m → Matrix n n ℂ} {a : n → ℂ} {c : ℂ}
  {Ψ Ψ' H H' : ℂ → Matrix n n ℂ} {E E' : Fin (m + 1) → Matrix n n ℂ}

theorem det_connection (h : IsFuchsian θ J a c Ψ H E) (hJ : ∀ j, (J j).det = 1) (k) :
    (E k).det = 1 := by
  induction k using Fin.induction with
  | zero => exact h.det_right
  | succ j ih => rw [h.step, Matrix.det_mul, ih, hJ, mul_one]

/-- The connection matrices of two functions with the same data differ by one matrix `C`, which only
mixes equal exponents. -/
theorem exists_connection (h : IsFuchsian θ J a c Ψ H E) (h' : IsFuchsian θ J a c Ψ' H' E')
    (hJ : ∀ j, (J j).det = 1) (ha : ∑ i, a i = 0) (hr : Nonresonant a) :
    ∃ C : Matrix n n ℂ, (∀ k, E k * (E' k).adjugate = C) ∧ ∀ i j, C i j ≠ 0 → a i = a j := by
  have h1 : ∀ k, E k * (E' k).adjugate = E 0 * (E' 0).adjugate := by
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [← ih, h.step, h'.step, Matrix.adjugate_mul_distrib, Matrix.mul_assoc,
        ← Matrix.mul_assoc (J j), Matrix.mul_adjugate, hJ, one_smul, Matrix.one_mul]
  refine ⟨_, h1, fun i j hij ↦ ?_⟩
  set D : Matrix n n ℂ := Matrix.diagonal (fun i ↦ exp (2 * π * I * a i)) with hD
  have hDd : D.det = 1 := by
    rw [hD, Matrix.det_diagonal, ← exp_sum, ← Finset.mul_sum, ha, mul_zero, exp_zero]
  set C := E 0 * (E' 0).adjugate
  have h2 : C * D = D * C := by
    have h3 : C = D * C * D.adjugate := by
      conv_lhs => rw [show C = E 0 * (E' 0).adjugate from rfl, h.closing, h'.closing]
      rw [Matrix.adjugate_mul_distrib, ← h1 (Fin.last m)]
      simp only [Matrix.mul_assoc, D]
    calc C * D = D * C * D.adjugate * D := by rw [← h3]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.adjugate_mul, hDd, one_smul, Matrix.mul_one]
  have h4 := congrFun (congrFun h2 i) j
  rw [hD, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h4
  have h5 := mul_right_cancel₀ hij h4
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h5.symm
  refine hr i j k ?_
  have h6 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  refine mul_left_cancel₀ h6 ?_
  linear_combination hk

theorem eventually_exists_arc (hθ : StrictMono θ) (h : IsFuchsian θ J a c Ψ H E) :
    ∀ᶠ z in 𝓝[offRays θ c] c, ∃ k, z - c ∈ arc θ k ∧ Ψ z = H z * powDiag a (z - c) * E k := by
  have hle : 𝓝[offRays θ c] c ≤ 𝓝[≠] c := nhdsWithin_mono _ fun z hz ↦ hz.1
  filter_upwards [h.eq.filter_mono hle, self_mem_nhdsWithin] with z hz hzo
  obtain ⟨k, hk⟩ := exists_mem_arc hθ hzo.2
  exact ⟨k, hk, hz k hk⟩

/-- Two functions with the same Fuchsian data differ by a holomorphic factor. -/
theorem exists_mul_adjugate (hθ : StrictMono θ) (h : IsFuchsian θ J a c Ψ H E)
    (h' : IsFuchsian θ J a c Ψ' H' E') (hJ : ∀ j, (J j).det = 1) (ha : ∑ i, a i = 0)
    (hr : Nonresonant a) :
    ∃ C : Matrix n n ℂ, (∀ k, E k * (E' k).adjugate = C) ∧ (∀ i j, C i j ≠ 0 → a i = a j) ∧
      ∀ᶠ z in 𝓝[offRays θ c] c, Ψ z * (Ψ' z).adjugate = H z * C * (H' z).adjugate := by
  obtain ⟨C, hC, hCa⟩ := h.exists_connection h' hJ ha hr
  refine ⟨C, hC, hCa, ?_⟩
  have hle : 𝓝[offRays θ c] c ≤ 𝓝[≠] c := nhdsWithin_mono _ fun z hz ↦ hz.1
  filter_upwards [h.eventually_exists_arc hθ, h'.eq.filter_mono hle, self_mem_nhdsWithin]
    with z ⟨k, hk, hz⟩ hz' hzo
  have hT := det_powDiag ha (sub_ne_zero.2 hzo.1)
  rw [hz, hz' k hk]
  simp only [Matrix.adjugate_mul_distrib, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E k), hC, ← Matrix.mul_assoc C, ← Matrix.mul_assoc (powDiag a _),
    ← Matrix.mul_assoc (powDiag a _), commute_powDiag hCa, Matrix.mul_assoc C, Matrix.mul_adjugate,
    hT, one_smul, Matrix.mul_one]

theorem isBigO_mul_adjugate (hθ : StrictMono θ) (h : IsFuchsian θ J a c Ψ H E)
    (h' : IsFuchsian θ J a c Ψ' H' E') (hJ : ∀ j, (J j).det = 1) (ha : ∑ i, a i = 0)
    (hr : Nonresonant a) :
    (fun z ↦ Ψ z * (Ψ' z).adjugate) =O[𝓝[offRays θ c] c] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, -, -, hz⟩ := h.exists_mul_adjugate hθ h' hJ ha hr
  have h1 : ContinuousAt (fun z ↦ H z * C * (H' z).adjugate) c :=
    ((h.differentiableAt.self_of_nhds.mul_const C).mul
      ((ModelRHP.differentiable_adjugate _).comp c h'.differentiableAt.self_of_nhds)).continuousAt
  exact ((h1.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).congr' (hz.mono fun z hz ↦ hz.symm)
    .rfl

theorem isBigO_det (hθ : StrictMono θ) (h : IsFuchsian θ J a c Ψ H E)
    (hJ : ∀ j, (J j).det = 1) (ha : ∑ i, a i = 0) :
    (fun z ↦ (Ψ z).det) =O[𝓝[offRays θ c] c] fun _ ↦ (1 : ℝ) := by
  have h1 : ContinuousAt (fun z ↦ (H z).det) c :=
    ((ModelRHP.differentiable_det _).comp c h.differentiableAt.self_of_nhds).continuousAt
  refine ((h1.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).congr' ?_ .rfl
  filter_upwards [h.eventually_exists_arc hθ, self_mem_nhdsWithin] with z ⟨k, hk, hz⟩ hzo
  rw [hz, Matrix.det_mul, Matrix.det_mul, det_powDiag ha (sub_ne_zero.2 hzo.1),
    h.det_connection hJ, mul_one, mul_one]

/-- The two conditions at a base point which make a model problem admissible. -/
theorem weak_det (hθ : StrictMono θ) (h : IsFuchsian θ J a c Ψ H E)
    (hJ : ∀ j, (J j).det = 1) (ha : ∑ i, a i = 0) {Γ : Set ℂ} (hc : c ∈ Γ) (hΓ : Dense Γᶜ)
    (hle : 𝓝[Γᶜ] c ≤ 𝓝[offRays θ c] c) : HasWeakSingularity (fun z ↦ (Ψ z).det) Γ c := by
  have : (𝓝[Γᶜ] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hΓ c)
  exact .of_isBigO_one hc ((h.isBigO_det hθ hJ ha).mono hle)

theorem weak_mul_adjugate (hθ : StrictMono θ) (h : IsFuchsian θ J a c Ψ H E)
    (h' : IsFuchsian θ J a c Ψ' H' E') (hJ : ∀ j, (J j).det = 1) (ha : ∑ i, a i = 0)
    (hr : Nonresonant a) {Γ : Set ℂ} (hc : c ∈ Γ) (hΓ : Dense Γᶜ)
    (hle : 𝓝[Γᶜ] c ≤ 𝓝[offRays θ c] c) :
    HasWeakSingularity (fun z ↦ Ψ z * (Ψ' z).adjugate) Γ c := by
  have : (𝓝[Γᶜ] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hΓ c)
  exact .of_isBigO_one hc ((h.isBigO_mul_adjugate hθ h' hJ ha hr).mono hle)

/-! ### The logarithmic derivative -/

private theorem isOpen_arc {k : Fin (m + 1)} {z : ℂ} (hz : z ∈ arc θ k) (hs : z ∈ slitPlane) :
    ∀ᶠ w in 𝓝 z, w ∈ arc θ k := by
  refine eventually_all.2 fun j ↦ ?_
  by_cases h : j.castSucc < k
  · filter_upwards [(continuousAt_arg hs).eventually (lt_mem_nhds ((hz j).1 h))] with w hw
    exact ⟨fun _ ↦ hw, fun h' ↦ absurd h (not_lt.2 h')⟩
  · filter_upwards [(continuousAt_arg hs).eventually (gt_mem_nhds ((hz j).2 (not_lt.1 h)))]
      with w hw
    exact ⟨fun h' ↦ absurd h' h, fun _ ↦ hw⟩

/-- Near a point off the rays, a function which is given sector by sector by
`H w * (w - c) ^ a * E k` is given by one holomorphic branch of the powers, also across the negative
axis. -/
theorem exists_branch (hθ : StrictMono θ) (hθ' : ∀ j, θ j ∈ Ioc (-π) π)
    (hE : ∀ k, (E k).det = 1)
    (hcl : E 0 = Matrix.diagonal (fun i ↦ exp (2 * π * I * a i)) * E (Fin.last m)) {z : ℂ}
    (hzo : z ∈ offRays θ c)
    (hz : ∀ᶠ w in 𝓝 z, ∀ k, w - c ∈ arc θ k → Ψ w = H w * powDiag a (w - c) * E k) :
    ∃ (L : ℂ → ℂ) (F : Matrix n n ℂ), HasDerivAt L (z - c)⁻¹ z ∧
      F.det = 1 ∧ Ψ =ᶠ[𝓝 z] fun w ↦ H w * Matrix.diagonal (fun i ↦ exp (a i * L w)) * F := by
  have hz0 : z - c ≠ 0 := sub_ne_zero.2 hzo.1
  have hsub : Tendsto (fun w ↦ w - c) (𝓝 z) (𝓝 (z - c)) := by
    have : Continuous fun w ↦ w - c := by fun_prop
    exact this.tendsto z
  obtain ⟨k, hk⟩ := exists_mem_arc hθ hzo.2
  by_cases hs : z - c ∈ slitPlane
  · refine ⟨fun w ↦ log (w - c), E k, ?_, hE k, ?_⟩
    · simpa using ((hasDerivAt_id z).sub_const c).clog hs
    · filter_upwards [hz, hsub.eventually (isOpen_arc hk hs), hsub.eventually_ne hz0]
        with w hw hwk hw0
      rw [hw k hwk, powDiag]
      simp only [cpow_def_of_ne_zero hw0, mul_comm]
  · -- the negative axis
    have hpi : arg (z - c) = π := by
      by_contra hne; exact hs (mem_slitPlane_iff_arg.2 ⟨hne, hz0⟩)
    obtain ⟨hre, him⟩ := arg_eq_pi_iff.1 hpi
    have hlt : ∀ j, θ j < π := fun j ↦ (hθ' j).2.lt_of_ne fun e ↦ hzo.2 j (hpi.trans e.symm)
    have hneg : -(z - c) ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simpa using hre))
    have hcw : ContinuousWithinAt arg {w : ℂ | 0 ≤ w.im} (z - c) :=
      continuousWithinAt_arg_of_re_neg_of_im_zero hre him
    have hup : ∀ᶠ w in 𝓝 (z - c), 0 ≤ w.im → ∀ j, θ j < arg w :=
      eventually_nhdsWithin_iff.1 (hcw.eventually (eventually_all.2 fun j ↦
        lt_mem_nhds (by rw [hpi]; exact hlt j)))
    have hdown : ∀ᶠ w in 𝓝 (z - c), w.im < 0 → ∀ j, arg w < θ j :=
      eventually_nhdsWithin_iff.1 ((tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
        hre him).eventually (eventually_all.2 fun j ↦ gt_mem_nhds (hθ' j).1))
    have hre' : ∀ᶠ w : ℂ in 𝓝 (z - c), w.re < 0 := (isOpen_lt continuous_re
      continuous_const).mem_nhds hre
    refine ⟨fun w ↦ log (-(w - c)) + π * I, E (Fin.last m), ?_, hE _, ?_⟩
    · refine ((((hasDerivAt_id z).sub_const c).neg).clog hneg).add_const _ |>.congr_deriv ?_
      exact (neg_div_neg_eq _ _).trans (one_div _)
    · filter_upwards [hz, hsub.eventually hup, hsub.eventually hdown, hsub.eventually hre',
        hsub.eventually_ne hz0] with w hw hw1 hw2 hw3 hw0
      rcases le_or_gt 0 (w - c).im with him' | him'
      · have hwk : w - c ∈ arc θ (Fin.last m) := fun j ↦
          ⟨fun _ ↦ hw1 him' j, fun h' ↦ absurd h' (not_le.2 j.castSucc_lt_last)⟩
        have harg : arg (-(w - c)) = arg (w - c) - π := arg_neg_eq_arg_sub_pi_iff.2
          (him'.lt_or_eq.imp_right fun e ↦ ⟨e.symm, hw3⟩)
        rw [hw _ hwk, powDiag]
        congr 3
        funext i
        rw [cpow_def_of_ne_zero hw0, log, log, norm_neg, harg]
        congr 1
        push_cast; ring
      · have hwk : w - c ∈ arc θ 0 := fun j ↦
          ⟨fun h' ↦ absurd h' (Fin.not_lt_zero _), fun _ ↦ hw2 him' j⟩
        have harg : arg (-(w - c)) = arg (w - c) + π :=
          arg_neg_eq_arg_add_pi_iff.2 (Or.inl him')
        rw [hw _ hwk, hcl, ← Matrix.mul_assoc, powDiag, Matrix.mul_assoc (H w),
          Matrix.diagonal_mul_diagonal]
        congr 3
        funext i
        rw [cpow_def_of_ne_zero hw0, ← exp_add, log, log, norm_neg, harg]
        congr 1
        push_cast; ring

/-- Near any point off the rays, `Ψ` is given by one holomorphic branch of the powers, also across
the negative axis. -/
theorem eventually_exists_branch (hθ : StrictMono θ) (hθ' : ∀ j, θ j ∈ Ioc (-π) π)
    (h : IsFuchsian θ J a c Ψ H E) (hJ : ∀ j, (J j).det = 1) :
    ∀ᶠ z in 𝓝[offRays θ c] c, ∃ (L : ℂ → ℂ) (F : Matrix n n ℂ), HasDerivAt L (z - c)⁻¹ z ∧
      F.det = 1 ∧ Ψ =ᶠ[𝓝 z] fun w ↦ H w * Matrix.diagonal (fun i ↦ exp (a i * L w)) * F := by
  have hle : 𝓝[offRays θ c] c ≤ 𝓝[≠] c := nhdsWithin_mono _ fun z hz ↦ hz.1
  have h1 := (eventually_eventually_nhdsWithin.2 h.eq).filter_mono hle
  filter_upwards [h1, self_mem_nhdsWithin] with z hz hzo
  rw [isOpen_compl_singleton.nhdsWithin_eq hzo.1] at hz
  exact exists_branch hθ hθ' (h.det_connection hJ) h.closing hzo hz

/-- **The logarithmic derivative** of a function with Fuchsian behaviour at `c` has a simple pole
with residue `H c * diag a * (H c)⁻¹`. -/
theorem isBigO_logDeriv (hθ : StrictMono θ) (hθ' : ∀ j, θ j ∈ Ioc (-π) π)
    (h : IsFuchsian θ J a c Ψ H E) (hJ : ∀ j, (J j).det = 1) :
    (fun z ↦ deriv Ψ z * (Ψ z)⁻¹ - (z - c)⁻¹ • (H c * Matrix.diagonal a * (H c)⁻¹))
      =O[𝓝[offRays θ c] c] fun _ ↦ (1 : ℝ) := by
  have hHc := h.differentiableAt.self_of_nhds
  have hdet : ∀ᶠ z in 𝓝 c, (H z).det ≠ 0 :=
    ((ModelRHP.differentiable_det _).comp c hHc).continuousAt.eventually_ne
      (by rw [Function.comp_apply, h.det_left]; exact one_ne_zero)
  have hHd : DifferentiableAt ℂ (deriv H) c := by
    obtain ⟨U, hU, hUo, hcU⟩ := _root_.mem_nhds_iff.1 h.differentiableAt
    have : DifferentiableOn ℂ H U := fun w hw ↦ (hU hw).differentiableWithinAt
    exact (this.deriv hUo).differentiableAt (hUo.mem_nhds hcU)
  have hinv := hHc.matrix_inv_of_ne hdet.self_of_nhds
  set K : ℂ → Matrix n n ℂ := fun z ↦ H z * Matrix.diagonal a * (H z)⁻¹
  have hK : DifferentiableAt ℂ K c := (hHc.mul_const _).mul hinv
  have h1 : (fun z ↦ deriv H z * (H z)⁻¹) =O[𝓝[offRays θ c] c] fun _ ↦ (1 : ℝ) :=
    ((hHd.mul hinv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have h2 : (fun z ↦ (z - c)⁻¹ • (K z - K c)) =O[𝓝[offRays θ c] c] fun _ ↦ (1 : ℝ) := by
    have h3 := (isBigO_refl (fun z ↦ (z - c)⁻¹) (𝓝[offRays θ c] c)).smul
      (hK.isBigO_sub.mono (nhdsWithin_le_nhds (s := offRays θ c)))
    refine h3.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.2 hz.1)]; simp
  refine (h1.add h2).congr' ?_ .rfl
  filter_upwards [h.eventually_exists_branch hθ hθ' hJ, self_mem_nhdsWithin,
    nhdsWithin_le_nhds hdet, nhdsWithin_le_nhds h.differentiableAt]
    with z ⟨L, F, hL, hF, hΨ⟩ hzo hd hHz
  set T : ℂ → Matrix n n ℂ := fun w ↦ Matrix.diagonal fun i ↦ exp (a i * L w)
  have hT : HasDerivAt T ((z - c)⁻¹ • (Matrix.diagonal a * T z)) z := by
    refine hasDerivAt_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [T, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.diagonal_mul_diagonal]
      refine (hL.const_mul (a i)).cexp.congr_deriv ?_
      simp only [smul_eq_mul]; ring
    · simp only [T, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, Matrix.diagonal_mul_diagonal,
        smul_zero]
      exact hasDerivAt_const _ _
  have hTu : IsUnit (T z * F).det := by
    rw [Matrix.det_mul, hF, mul_one, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ exp_ne_zero _)
  have hd' : deriv Ψ z = (deriv H z + (z - c)⁻¹ • (H z * Matrix.diagonal a)) * (T z * F) := by
    refine hΨ.deriv_eq.trans (((hHz.hasDerivAt.mul hT).mul_const F).deriv.trans ?_)
    simp only [Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hv : Ψ z = H z * (T z * F) := by rw [hΨ.eq_of_nhds, Matrix.mul_assoc]
  change deriv H z * (H z)⁻¹ + (z - c)⁻¹ • (K z - K c) = deriv Ψ z * (Ψ z)⁻¹ - (z - c)⁻¹ • K c
  rw [hd', hv, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (T z * F),
    Matrix.mul_nonsing_inv _ hTu, Matrix.one_mul, Matrix.add_mul, Matrix.smul_mul, smul_sub]
  abel

end IsFuchsian

/-! ### Fuchsian behaviour from a growth condition -/

section Growth

variable {θ : Fin m → ℝ} {J : Fin m → Matrix n n ℂ} {a : n → ℂ}
  {Ψ : ℂ → Matrix n n ℂ} {E : Fin (m + 1) → Matrix n n ℂ}

theorem arc_unique {k k' : Fin (m + 1)} {z : ℂ} (h : z ∈ arc θ k) (h' : z ∈ arc θ k') :
    k = k' := by
  have key : ∀ {k k' : Fin (m + 1)}, z ∈ arc θ k → z ∈ arc θ k' → ¬ k < k' := by
    intro k k' h h' hlt
    have hk : (k : ℕ) < m := lt_of_lt_of_le (Fin.lt_def.1 hlt) (Nat.lt_succ_iff.1 k'.isLt)
    have e : (⟨k, hk⟩ : Fin m).castSucc = k := rfl
    exact lt_asymm ((h ⟨k, hk⟩).2 e.ge) ((h' ⟨k, hk⟩).1 (e.trans_lt hlt))
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

open Classical in
/-- The function `z ^ a * E k` in the `k`-th sector. -/
noncomputable def sectorPow (θ : Fin m → ℝ) (a : n → ℂ) (E : Fin (m + 1) → Matrix n n ℂ) (z : ℂ) :
    Matrix n n ℂ :=
  powDiag a z * E (if h : ∃ k, z ∈ arc θ k then h.choose else 0)

omit [Fintype n] in
theorem sectorPow_eq [Fintype n] {k : Fin (m + 1)} {z : ℂ} (h : z ∈ arc θ k) :
    sectorPow θ a E z = powDiag a z * E k := by
  have h1 : ∃ k, z ∈ arc θ k := ⟨k, h⟩
  rw [sectorPow, dite_eq_left h1, arc_unique h1.choose_spec h]

/-- **Fuchsian behaviour from a growth condition.** Let `Ψ` have constant jumps `J k` on rays from
the origin, and let the matrices `E k` be compatible with the jumps and with the exponents `a`. If
`Ψ * (z ^ a * E k)⁻¹ = o(1 / z)` in each sector, then `Ψ = H * z ^ a * E k` near the origin, with
`H` entire. -/
theorem exists_isFuchsian [NeZero m] (hθ : StrictMono θ) (hθ' : ∀ j, θ j ∈ Ioo (-π) π)
    {D : JumpData n (Fin m)} (hD : ∀ j, D.ray j = Ray.ofAngle (θ j))
    (hDJ : ∀ j z, D.jump j z = J j) (hJ : ∀ j, (J j).det = 1) (ha : ∑ i, a i = 0)
    (hE0 : (E 0).det = 1) (hstep : ∀ j : Fin m, E j.succ = E j.castSucc * J j)
    (hcl : E 0 = Matrix.diagonal (fun i ↦ exp (2 * π * I * a i)) * E (Fin.last m))
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ)
    (hdet : ∀ z ∈ D.contourᶜ, (Ψ z).det = 1)
    (hw : ∀ k, (fun z ↦ Ψ z * (powDiag a z * E k)⁻¹) =o[𝓝[arc θ k ∩ {0}ᶜ] 0] fun z ↦ z⁻¹) :
    ∃ H, IsFuchsian θ J a 0 Ψ H E ∧ Differentiable ℂ H := by
  have hθ'' : ∀ j, θ j ∈ Ioc (-π) π := fun j ↦ Ioo_subset_Ioc_self (hθ' j)
  have hdisj := disjoint_of_angles hθ hθ'' hD
  have hc := contour_compl_eq_offRays hθ'' hD
  have hb : D.basePoints = {0} := basePoints_of_angles hD
  have hpl := D.isPiecewiseLinear hdisj
  have h0Γ : (0 : ℂ) ∈ D.contour := hpl.subset (by rw [hb]; rfl)
  have hE : ∀ k, (E k).det = 1 := by
    intro k
    induction k using Fin.induction with
    | zero => exact hE0
    | succ j ih => rw [hstep, Matrix.det_mul, ih, hJ, mul_one]
  have hdet' : ∀ z ∈ D.contourᶜ, (sectorPow θ a E z).det = 1 := by
    intro z hz
    rw [hc] at hz
    obtain ⟨k, hk⟩ := exists_mem_arc hθ fun j ↦ by simpa using hz.2 j
    rw [sectorPow_eq hk, Matrix.det_mul, det_powDiag ha hz.1, hE, one_mul]
  have hd' : DifferentiableOn ℂ (sectorPow θ a E) D.contourᶜ := by
    intro z hz
    rw [hc] at hz
    obtain ⟨L, F, hL, -, h1⟩ := IsFuchsian.exists_branch (Ψ := sectorPow θ a E) (H := fun _ ↦ 1)
      (a := a) hθ hθ'' hE hcl hz (.of_forall fun w k hk ↦ by
        rw [sub_zero] at hk ⊢; rw [sectorPow_eq hk, Matrix.one_mul])
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.congr_of_eventuallyEq ?_ h1)
    refine ((ModelRHP.differentiableWithinAt_matrix (s := univ) fun i j ↦ ?_).differentiableAt
      univ_mem).mul_const F
    simp only [Matrix.one_mul, Matrix.diagonal_apply]
    split_ifs
    · exact (hL.differentiableAt.const_mul (a i)).cexp.differentiableWithinAt
    · exact differentiableWithinAt_const _
  have hj' : D.HasJump (sectorPow θ a E) := by
    intro j z hz
    rw [hD] at hz ⊢
    rw [hDJ]
    obtain ⟨h0, harg⟩ := (Ray.mem_carrier_ofAngle (hθ'' j)).1 hz
    have hs : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨by rw [harg]; exact (hθ' j).2.ne, h0⟩
    have hcont : ContinuousAt (powDiag a) z := by
      refine (ModelRHP.differentiableWithinAt_matrix (s := univ) fun i k ↦ ?_).differentiableAt
        univ_mem |>.continuousAt
      simp only [powDiag, Matrix.diagonal_apply]
      split_ifs
      · exact (differentiableAt_id.cpow_const hs).differentiableWithinAt
      · exact differentiableWithinAt_const _
    have harc : ∀ᶠ w in 𝓝 z, ∀ i, (i < j → θ i < arg w) ∧ (j < i → arg w < θ i) := by
      refine eventually_all.2 fun i ↦ ?_
      rcases lt_trichotomy i j with h | h | h
      · filter_upwards [(continuousAt_arg hs).eventually (lt_mem_nhds (harg ▸ hθ h))] with w hw
        exact ⟨fun _ ↦ hw, fun h' ↦ absurd h (not_lt.2 h'.le)⟩
      · exact .of_forall fun w ↦ ⟨fun h' ↦ absurd h h'.ne, fun h' ↦ absurd h h'.ne'⟩
      · filter_upwards [(continuousAt_arg hs).eventually (gt_mem_nhds (harg ▸ hθ h))] with w hw
        exact ⟨fun h' ↦ absurd h (not_lt.2 h'.le), fun _ ↦ hw⟩
    refine fun _ ↦ exists_boundaryValues (M := fun w ↦ powDiag a w * E j.castSucc)
      (M' := fun w ↦ powDiag a w * E j.succ) ?_ ?_
      ((hcont.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)
      (by rw [hstep, Matrix.mul_assoc])
    · filter_upwards [Ray.eventually_right_ofAngle (hθ' j) one_pos hz, nhdsWithin_le_nhds harc]
        with w hw hw'
      refine sectorPow_eq fun i ↦ ⟨fun h ↦ (hw' i).1 (Fin.castSucc_lt_castSucc_iff.1 h), fun h ↦ ?_⟩
      rcases (Fin.castSucc_le_castSucc_iff.1 h).eq_or_lt with rfl | h
      · exact hw.2.2
      · exact (hw' i).2 h
    · filter_upwards [Ray.eventually_left_ofAngle (hθ' j) one_pos hz, nhdsWithin_le_nhds harc]
        with w hw hw'
      refine sectorPow_eq fun i ↦ ⟨fun h ↦ ?_, fun h ↦ (hw' i).2 (Fin.succ_le_castSucc_iff.1 h)⟩
      rcases (Fin.castSucc_lt_succ_iff.1 h).eq_or_lt with rfl | h
      · exact hw.2.1
      · exact (hw' i).1 h
  have hweak : (fun z ↦ Ψ z * (sectorPow θ a E z).adjugate) =o[𝓝[D.contourᶜ] 0]
      fun z ↦ (z - 0)⁻¹ := by
    simp only [sub_zero]
    have h1 : 𝓝[D.contourᶜ] (0 : ℂ) ≤ ⨆ k, 𝓝[arc θ k ∩ {0}ᶜ] 0 := by
      rw [← nhdsWithin_iUnion]
      refine nhdsWithin_mono _ fun z hz ↦ ?_
      rw [hc] at hz
      obtain ⟨k, hk⟩ := exists_mem_arc hθ fun j ↦ by simpa using hz.2 j
      exact mem_iUnion.2 ⟨k, hk, hz.1⟩
    have key : ∀ k, (fun z ↦ Ψ z * (sectorPow θ a E z).adjugate) =o[𝓝[arc θ k ∩ {0}ᶜ] 0]
        fun z ↦ z⁻¹ := fun k ↦ by
      refine (hw k).congr' ?_ .rfl
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [sectorPow_eq hz.1, Matrix.inv_def, Matrix.det_mul, det_powDiag ha hz.2, hE, one_mul,
        Ring.inverse_one, one_smul]
    exact IsLittleO.mono (isLittleO_iff.2 fun c hc ↦
      eventually_iSup.2 fun k ↦ isLittleO_iff.1 (key k) hc) h1
  have : (𝓝[D.contourᶜ] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hpl.dense_compl 0)
  obtain ⟨H, hH, hH'⟩ := exists_entire_mul_inv hdisj (fun j z ↦ by rw [hDJ, hJ]) hd hj hd' hj' hdet'
    (fun s hs ↦ by
      obtain rfl : s = 0 := by rwa [hb] at hs
      exact .of_isLittleO hweak)
  refine ⟨H, ⟨.of_forall fun z ↦ hH z, ?_, hE0, hstep, hcl, ?_⟩, hH⟩
  · have h1 : Tendsto (fun z ↦ (H z).det) (𝓝[D.contourᶜ] 0) (𝓝 (H 0).det) :=
      ((ModelRHP.differentiable_det.comp hH).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hH' z hz, Matrix.det_mul, Matrix.det_nonsing_inv, hdet z hz, hdet' z hz]
    simp
  · filter_upwards [self_mem_nhdsWithin] with z hz k hk
    rw [sub_zero] at hk ⊢
    have hzc : z ∈ D.contourᶜ := by
      rw [hc]
      refine ⟨hz, fun j ↦ ?_⟩
      rw [sub_zero]
      rcases lt_or_ge j.castSucc k with h | h
      · exact ((hk j).1 h).ne'
      · exact ((hk j).2 h).ne
    have hu : IsUnit (sectorPow θ a E z).det := by rw [hdet' z hzc]; exact isUnit_one
    rw [hH' z hzc, Matrix.mul_assoc, ← sectorPow_eq hk, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

end Growth

end RiemannHilbert
