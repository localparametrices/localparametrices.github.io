module

public import LocalParametrices.RiemannHilbert.ExpGauge
public import LocalParametrices.RiemannHilbert.TwoPoint

/-!
# Local forms with an essential singularity at the origin

The local form `Ψ = (Q + O(z)) diag (z ^ (a i) exp (c i / z)) E k`, `z` in the `k`-th sector, for a
problem with constant jumps `J` on rays from the origin, the last ray being the negative axis.

* `essGauge a c`: the diagonal factor. In the variable `1 / conj z` it is an `expRight`.
* `JumpData.HasJump.mul_sectorMat`: multiplication by constant matrices in the sectors.
* `ModelRHP.Admissible.of_isBigO_one`: a solution with such a local form has determinant one, and it
  is unique. The matrices `E k` play no role here.
* `IsEssForm`: consistency of the local form with the jumps. The jump `E k * J k * (E (k + 1))⁻¹` of
  the diagonal factor may only have entries which are exponentially small at the origin.
* `IsEssForm.isBigO_deriv`: then `(Ψ F⁻¹)' = O(1/z)` for the local form `F`.
* `IsEssForm.isBigO_logDeriv`: `z² Ψ' Ψ⁻¹ = -Q diag (c i) Q⁻¹ + O(z)`.
* `HasEssExpansion.isBigO_logDeriv_param`: `z (∂_s Ψ) Ψ⁻¹ = Q diag (∂_s c i) Q⁻¹ + O(z)`, if `c`
  depends on a parameter `s` and the local form holds locally uniformly in `s`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-! ### Uniqueness -/

/-- A problem whose solutions satisfy `Ψ F⁻¹ = O(1)` at the origin, the only base point, is
admissible, if its left factor is one. -/
theorem ModelRHP.Admissible.of_isBigO_one_of_tendsto {n ι : Type*} [Fintype n] [DecidableEq n]
    [Finite ι] {R : ModelRHP n ι} {F : ℂ → Matrix n n ℂ}
    (hdisj : Pairwise fun j k ↦ Disjoint (R.ray j).carrier (R.ray k).carrier)
    (hb : R.basePoints = {0}) (hJ : ∀ k z, (R.jump k z).det = 1)
    (hL : ∀ z, R.leftFactor z = 1) (hR : ∀ᶠ z in R.atInfinity, (R.rightFactor z).det = 1)
    (hE : Tendsto R.expansion R.atInfinity (𝓝 1)) (hdec : 0 < R.decay)
    (hloc : ∀ Ψ, R.localBehavior Ψ →
      (fun z ↦ Ψ z * (F z)⁻¹) =O[𝓝[R.contourᶜ] 0] fun _ ↦ (1 : ℝ))
    (hF : ∀ᶠ z in 𝓝[R.contourᶜ] 0, (F z).det = 1) : R.Admissible := by
  have hpl := R.isPiecewiseLinear hdisj
  have : (𝓝[R.contourᶜ] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hpl.dense_compl 0)
  have h0 : (0 : ℂ) ∈ R.contour := hpl.subset (by rw [hb]; rfl)
  have hbd : ∀ {G : ℂ → Matrix n n ℂ}, (G =O[𝓝[R.contourᶜ] 0] fun _ ↦ (1 : ℝ)) →
      ∃ C, ∀ᶠ z in 𝓝[R.contourᶜ] 0, G z ∈ closedBall (0 : Matrix n n ℂ) C := fun h ↦ by
    obtain ⟨C, hC⟩ := h.bound
    exact ⟨C, hC.mono fun z hz ↦ by simpa using hz⟩
  refine ⟨hdisj, fun k z _ ↦ hJ k z, ?_, hE, hdec, ?_, fun Ψ hΨ s hs ↦ ?_,
    fun Ψ Ψ' hΨ hΨ' s hs ↦ ?_⟩
  · filter_upwards [hR] with z hz
    rw [hL, Matrix.det_one, one_mul, hz]
  · have h := isLittleO_norm_rpow hdec (l := R.atInfinity) inf_le_left
    simp only [Real.rpow_zero] at h
    simp only [hL]
    exact IsBigO.trans_isLittleO (isBigO_const_const (‖(1 : Matrix n n ℂ)‖ *
      ‖(1 : Matrix n n ℂ)⁻¹‖) one_ne_zero _) h
  · obtain rfl : s = 0 := by rwa [hb] at hs
    refine .of_isBigO_one h0 ?_
    obtain ⟨C, hC⟩ := hbd (hloc Ψ hΨ)
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Matrix n n ℂ) C).exists_bound_of_continuousOn
      differentiable_det.continuous.continuousOn
    refine .of_bound K ?_
    filter_upwards [hC, hF] with z hz hFz
    have h1 := hK _ hz
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, hFz, Ring.inverse_one, mul_one] at h1
    simpa using h1
  · obtain rfl : s = 0 := by rwa [hb] at hs
    refine .of_isBigO_one h0 ?_
    obtain ⟨C, hC⟩ := hbd (hloc Ψ' hΨ')
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Matrix n n ℂ) C).exists_bound_of_continuousOn
      differentiable_adjugate.continuous.continuousOn
    have h2 : (fun z ↦ (Ψ' z * (F z)⁻¹).adjugate) =O[𝓝[R.contourᶜ] 0] fun _ ↦ (1 : ℝ) :=
      .of_bound K (hC.mono fun z hz ↦ by simpa using hK _ hz)
    refine ((hloc Ψ hΨ).mul h2).congr' ?_ (.of_forall fun _ ↦ mul_one _)
    filter_upwards [hF] with z hFz
    have hu : IsUnit (F z).det := by rw [hFz]; exact isUnit_one
    have h3 : (F z)⁻¹.adjugate = F z := by
      have h4 := Matrix.nonsing_inv_nonsing_inv _ hu
      rwa [Matrix.inv_def, Matrix.det_nonsing_inv, hFz, Ring.inverse_one, Ring.inverse_one,
        one_smul] at h4
    rw [Matrix.adjugate_mul_distrib, h3, Matrix.mul_assoc, ← Matrix.mul_assoc (F z)⁻¹,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

/-- A normalized problem whose solutions satisfy `Ψ F⁻¹ = O(1)` at the origin, the only base point,
is admissible. -/
theorem ModelRHP.Admissible.of_isBigO_one {n ι : Type*} [Fintype n] [DecidableEq n] [Finite ι]
    {R : ModelRHP n ι} {F : ℂ → Matrix n n ℂ}
    (hdisj : Pairwise fun j k ↦ Disjoint (R.ray j).carrier (R.ray k).carrier)
    (hb : R.basePoints = {0}) (hJ : ∀ k z, (R.jump k z).det = 1)
    (hL : ∀ z, R.leftFactor z = 1) (hR : ∀ᶠ z in R.atInfinity, (R.rightFactor z).det = 1)
    (hE : ∀ z, R.expansion z = 1) (hdec : 0 < R.decay)
    (hloc : ∀ Ψ, R.localBehavior Ψ →
      (fun z ↦ Ψ z * (F z)⁻¹) =O[𝓝[R.contourᶜ] 0] fun _ ↦ (1 : ℝ))
    (hF : ∀ᶠ z in 𝓝[R.contourᶜ] 0, (F z).det = 1) : R.Admissible :=
  .of_isBigO_one_of_tendsto hdisj hb hJ hL hR
    (by simp only [funext hE]; exact tendsto_const_nhds) hdec hloc hF

/-! ### Constant matrices in the sectors -/

variable {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m] {θ : Fin (n + 1) → ℝ}

/-- Let `Ψ` have the constant jumps `J`. Multiplying `Ψ` by `K k` in the `k`-th sector leads to the
jumps `T k = (K k)⁻¹ * J k * K (k + 1)`. -/
theorem JumpData.HasJump.mul_sectorMat (h : IsSectorAngles θ) {D : JumpData m (Fin (n + 1))}
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k)) {J K T : Fin (n + 1) → Matrix m m ℂ}
    (hJ : ∀ k z, D.jump k z = J k) {Ψ : ℂ → Matrix m m ℂ} (hj : D.HasJump Ψ)
    (hK : ∀ j : Fin n, J j.castSucc * K j.succ = K j.castSucc * T j.castSucc)
    (hK0 : J (Fin.last n) * K 0 = K (Fin.last n) * T (Fin.last n)) :
    ({ ray := D.ray, jump := fun k _ ↦ T k } : JumpData m (Fin (n + 1))).HasJump
      fun z ↦ Ψ z * sectorMat θ K z := by
  intro k z hz hzb
  obtain ⟨A, hA, hA'⟩ := hj k z hz hzb
  change z ∈ (D.ray k).carrier at hz
  change ∃ A, HasBoundaryValue _ (D.ray k).right z A ∧ HasBoundaryValue _ (D.ray k).left z (A * T k)
  rw [hJ] at hA'
  have key : ∀ {S : Set ℂ} {B : Matrix m m ℂ} {l : Fin (n + 1)}, HasBoundaryValue Ψ S z B →
      (∀ᶠ w in 𝓝[S] z, w ≠ 0 ∧ arg w ∈ Ioo (sectorLo θ l) (θ l)) →
      HasBoundaryValue (fun z ↦ Ψ z * sectorMat θ K z) S z (B * K l) := fun {S B l} hB hl ↦ by
    refine (Tendsto.mul hB (tendsto_const_nhds (x := K l))).congr' ?_
    filter_upwards [hl] with w hw
    rw [sectorMat_eq h hw.2]
  rw [hD] at hz hA hA' ⊢
  refine ⟨A * K k, key hA ?_, ?_⟩
  · induction k using Fin.lastCases with
    | last =>
      have h1 := h.sectorLo_lt (Fin.last n)
      rw [h.last] at h1 hz ⊢
      filter_upwards [Ray.eventually_right_pi (sub_pos.2 h1) hz] with w hw
      exact ⟨hw.1, by simpa using hw.2⟩
    | cast j =>
      have hθ : θ j.castSucc ∈ Ioo (-π) π := ⟨(h.mem _).1, h.lt_pi j⟩
      filter_upwards [Ray.eventually_right_ofAngle hθ (sub_pos.2 (h.sectorLo_lt j.castSucc)) hz]
        with w hw
      exact ⟨hw.1, by simpa using hw.2⟩
  · induction k using Fin.lastCases with
    | last =>
      rw [Matrix.mul_assoc, ← hK0, ← Matrix.mul_assoc]
      refine key hA' ?_
      have h1 := h.neg_pi_lt
      rw [h.last] at hz ⊢
      filter_upwards [Ray.eventually_left_pi (sub_pos.2 h1) hz] with w hw
      exact ⟨hw.1, by simpa using hw.2⟩
    | cast j =>
      rw [Matrix.mul_assoc, ← hK, ← Matrix.mul_assoc]
      refine key hA' ?_
      have hθ : θ j.castSucc ∈ Ioo (-π) π := ⟨(h.mem _).1, h.lt_pi j⟩
      filter_upwards [Ray.eventually_left_ofAngle hθ
        (sub_pos.2 (h.strictMono j.castSucc_lt_succ)) hz] with w hw
      exact ⟨hw.1, by simpa using hw.2⟩

omit [Fintype m] in
theorem eventually_sectorMat (h : IsSectorAngles θ) {D : JumpData m (Fin (n + 1))}
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k)) (E : Fin (n + 1) → Matrix m m ℂ) {z : ℂ}
    (hz : z ∈ D.contourᶜ) : ∃ k, ∀ᶠ w in 𝓝 z, sectorMat θ E w = E k := by
  obtain ⟨h0, k, hk⟩ := h.exists_sector hD hz
  refine ⟨k, ?_⟩
  filter_upwards [eventually_arg_mem (h.mem k).2 h0 hk] with w hw using sectorMat_eq h hw.2

/-! ### The diagonal factor -/

omit [Fintype m] in
/-- The factor `diag (z ^ (a i) exp (c i / z))`. -/
noncomputable def essGauge (a c : m → ℂ) (z : ℂ) : Matrix m m ℂ :=
  Matrix.diagonal fun i ↦ exp (a i * log z + c i / z)

variable {a c : m → ℂ}

theorem det_essGauge (ha : ∑ i, a i = 0) (hc : ∑ i, c i = 0) (z : ℂ) :
    (essGauge a c z).det = 1 := by
  rw [essGauge, Matrix.det_diagonal, ← exp_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ha,
    ← Finset.sum_div, hc]
  simp

theorem hasDerivAt_essGauge {z : ℂ} (hz : z ∈ slitPlane) : HasDerivAt (essGauge a c)
    (Matrix.diagonal (fun i ↦ a i / z - c i / z ^ 2) * essGauge a c z) z := by
  have h0 := slitPlane_ne_zero hz
  refine hasDerivAt_matrix fun i j ↦ ?_
  rw [essGauge, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp only [essGauge, Matrix.diagonal_apply_eq]
    have h1 := (((hasDerivAt_log hz).const_mul (a i)).add
      ((hasDerivAt_inv h0).const_mul (c i))).cexp
    refine h1.congr_deriv ?_
    simp only [Pi.add_apply, div_eq_mul_inv]
    ring
  · simp only [essGauge, Matrix.diagonal_apply_ne _ hij]
    exact hasDerivAt_const z 0

theorem log_conj_inv (w : ℂ) : conj (log (conj w⁻¹)) = -log w := by
  have h1 : arg (conj w⁻¹) = arg w := by
    by_cases h0 : w = 0
    · simp [h0]
    have h2 : conj w⁻¹ = ((normSq w)⁻¹ : ℝ) * w := by
      rw [inv_def, map_mul, conj_conj, conj_ofReal, mul_comm]
    rw [h2, arg_ofReal_mul (inv_pos.2 (normSq_pos.2 h0))]
  apply Complex.ext
  · rw [conj_re, log_re, neg_re, log_re, norm_conj, norm_inv, Real.log_inv]
  · rw [conj_im, log_im, neg_im, log_im, h1]

omit [Fintype m] in
/-- In the variable `1 / conj w`, the singularity at the origin is one at infinity. -/
theorem conjInv_essGauge (a c : m → ℂ) : conjInv (essGauge a c) =
    expRight (fun i ↦ -conj (a i)) (fun i _ w ↦ conj (c i) * w) 0 := by
  funext w
  ext i j
  rw [conjInv, Matrix.map_apply, essGauge, expRight]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← exp_conj, map_add, map_mul,
      log_conj_inv, map_div₀, conj_conj, div_inv_eq_mul]
    congr 1; ring
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]

/-! ### Decay -/

/-- `w ^ a exp (κ w)` decays faster than any power along a ray with direction `d`, if
`re (κ d) < 0`. -/
theorem Ray.isBigO_exp_linear {γ : Ray} (h0 : γ.base = 0) (ρ : ℝ) {κ : ℂ}
    (h : (κ * γ.dir).re < 0) (a : ℂ) (M : ℝ) :
    (fun w ↦ exp (a * log w + κ * w)) =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)]
      fun w ↦ ‖w‖ ^ M := by
  set l := cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)
  have hn : Tendsto (fun w : ℂ ↦ ‖w‖) l atTop := tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have h1 : Tendsto (fun w ↦ (a * log w + κ * w) / ‖w‖) l (𝓝 (a * 0 + κ * γ.dir)) := by
    have h2 : Tendsto (fun w : ℂ ↦ log w / ‖w‖) l (𝓝 0) := by
      have h3 := (isLittleO_log_cobounded one_pos).mono (inf_le_left : l ≤ _)
      simp only [Real.rpow_one] at h3
      exact (h3.trans_isBigO (.of_bound 1 (.of_forall fun w ↦ by simp))).tendsto_div_nhds_zero
    refine ((h2.const_mul a).add ((Ray.tendsto_div_norm h0 ρ).const_mul κ)).congr fun w ↦ ?_
    ring
  rw [mul_zero, zero_add] at h1
  set ε := -(κ * γ.dir).re / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have h4 := ((continuous_re.tendsto _).comp h1).eventually
    (gt_mem_nhds (show (κ * γ.dir).re < -ε by rw [hε]; linarith))
  have h5 : (fun w ↦ exp (a * log w + κ * w)) =O[l] fun w ↦ Real.exp (-ε * ‖w‖) := by
    refine .of_bound 1 ?_
    filter_upwards [h4, hn.eventually_gt_atTop 0] with w hw hw0
    rw [Function.comp_apply, div_ofReal_re, div_lt_iff₀ hw0] at hw
    rw [norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact Real.exp_le_exp.2 hw.le
  exact h5.trans ((isLittleO_exp_neg_mul_rpow_atTop hε0 M).comp_tendsto hn).isBigO

/-! ### Consistency of the local form -/

/-- The local form `essGauge a c z * E k`, `z` in the `k`-th sector, is consistent with the jumps
`J`. For `T k = E k * J k * (E (k + 1))⁻¹`, only those off-diagonal entries `(i, j)` of `T k` may
be different from zero for which `exp (c i / z - c j / z)` is small along the ray. On the negative
axis, the factor `diag (exp (-2πi a i))` is split off. -/
structure IsEssForm (θ : Fin (n + 1) → ℝ) (J E : Fin (n + 1) → Matrix m m ℂ) (a c : m → ℂ) :
    Prop where
  sum_a : ∑ i, a i = 0
  sum_c : ∑ i, c i = 0
  det_E : ∀ k, (E k).det = 1
  exists_unipotent : ∃ N N' : Fin (n + 1) → Matrix m m ℂ,
    (∀ j : Fin n, E j.castSucc * J j.castSucc = N j.castSucc * E j.succ) ∧
    (∀ j : Fin n, N' j.castSucc = N j.castSucc) ∧
    E (Fin.last n) * J (Fin.last n) =
      N (Fin.last n) * (Matrix.diagonal fun i ↦ exp (-(2 * π * I * a i))) * E 0 ∧
    N (Fin.last n) * (Matrix.diagonal fun i ↦ exp (-(2 * π * I * a i))) =
      (Matrix.diagonal fun i ↦ exp (-(2 * π * I * a i))) * N' (Fin.last n) ∧
    ∀ k i j, (N k - 1) i j ≠ 0 ∨ ((N' k)⁻¹ - 1) i j ≠ 0 →
      (conj (c i - c j) * exp (θ k * I)).re < 0

/-- Multiplying a jump by a damped matrix does not change the gauge condition. -/
theorem RayGauge.mul {γ : Ray} {R Rr Rl : ℂ → Matrix m m ℂ} {Δ N N' : Matrix m m ℂ} {ρ : ℝ}
    {q : ℝ} (hq : 0 ≤ q) (h : RayGauge γ R Δ ρ q Rr Rl)
    (hR : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier), (R w).det = 1)
    (hΔ : Δ.det = 1) (hN : N * Δ = Δ * N')
    (h1 : (fun w ↦ R w * N * (R w)⁻¹ - 1) =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)]
      fun w ↦ ‖w‖ ^ (-q))
    (h2 : (fun w ↦ R w * N'⁻¹ * (R w)⁻¹ - 1) =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)]
      fun w ↦ ‖w‖ ^ (-q)) : RayGauge γ R (N * Δ) ρ q Rr Rl := by
  have key : ∀ {l : Filter ℂ} {X Y : ℂ → Matrix m m ℂ}, l ≤ cobounded ℂ →
      ((fun w ↦ X w - 1) =O[l] fun w ↦ ‖w‖ ^ (-q)) → ((fun w ↦ Y w - 1) =O[l] fun w ↦ ‖w‖ ^ (-q)) →
      (fun w ↦ X w * Y w - 1) =O[l] fun w ↦ ‖w‖ ^ (-q) := by
    intro l X Y hl hX hY
    have h3 : (fun w : ℂ ↦ ‖w‖ ^ (-q)) =O[l] fun _ ↦ (1 : ℝ) := by
      refine .of_bound 1 ?_
      filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono hl] with w hw
      rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos hw (neg_nonpos.2 hq)
    have h4 : (fun w ↦ (X w - 1) * (Y w - 1)) =O[l] fun w ↦ ‖w‖ ^ (-q) := by
      simpa using hX.mul (hY.trans h3)
    refine ((h4.add hX).add hY).congr_left fun w ↦ ?_
    noncomm_ring
  have hle : ∀ S : Set ℂ, cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier ∩ S) ≤
      cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier) := fun S ↦
    inf_le_inf_left _ (principal_mono.2 inter_subset_left)
  have hu : IsUnit Δ.det := by rw [hΔ]; exact isUnit_one
  refine ⟨h.right_diff, h.left_diff, h.right_eq, h.left_eq, ?_, ?_⟩
  · refine (key inf_le_left (h2.mono (hle _)) h.right_jump).congr' ?_ .rfl
    filter_upwards [hR.filter_mono (hle _)] with w hw
    have hu' : IsUnit (R w).det := by rw [hw]; exact isUnit_one
    rw [hN, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (R w)⁻¹ (R w), Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]
  · refine (key inf_le_left (h1.mono (hle _)) h.left_jump).congr' ?_ .rfl
    filter_upwards [hR.filter_mono (hle _)] with w hw
    have hu' : IsUnit (R w).det := by rw [hw]; exact isUnit_one
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (R w)⁻¹ (R w), Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]

theorem rayGauge_mul_expRight {a c : m → ℂ} (ha : ∑ i, a i = 0) (hc : ∑ i, c i = 0) {γ : Ray}
    (h0 : γ.base = 0) {Rr Rl : ℂ → Matrix m m ℂ} {Δ N N' : Matrix m m ℂ} {q : ℝ} (hq : 0 ≤ q)
    (h : RayGauge γ (conjInv (essGauge a c)) (Δ.map conj) 1 q Rr Rl) (hΔ : Δ.det = 1)
    (hN : N * Δ = Δ * N')
    (hd : ∀ i j, (N - 1) i j ≠ 0 ∨ (N'⁻¹ - 1) i j ≠ 0 → (conj (c i - c j) * γ.dir).re < 0) :
    RayGauge γ (conjInv (essGauge a c)) ((N * Δ).map conj) 1 q Rr Rl := by
  have hdet : ∀ w, (conjInv (essGauge a c) w).det = 1 := fun w ↦ by
    rw [conjInv_essGauge]
    refine det_expRight ?_ (fun _ w ↦ ?_) _ _
    · rw [Finset.sum_neg_distrib, ← map_sum, ha, map_zero, neg_zero]
    · rw [← Finset.sum_mul, ← map_sum, hc, map_zero, zero_mul]
  have key : ∀ M : Matrix m m ℂ, (∀ i j, (M - 1) i j ≠ 0 → (conj (c i - c j) * γ.dir).re < 0) →
      (fun w ↦ conjInv (essGauge a c) w * M.map conj * (conjInv (essGauge a c) w)⁻¹ - 1)
        =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier)] fun w ↦ ‖w‖ ^ (-q) := by
    intro M hM
    have h1 := isBigO_conj_of_isBigO (P := fun _ ↦ (1 : Matrix m m ℂ))
      (φ := fun i w ↦ -conj (a i) * log w + conj (c i) * w)
      (l := cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier)) inf_le_left (b := 0) (m := q)
      (J := M.map conj) (by simp only [Real.rpow_zero]; exact isBigO_const_const _ one_ne_zero _)
      (by simp only [Real.rpow_zero]; exact isBigO_const_const _ one_ne_zero _)
      (.of_forall fun _ ↦ Matrix.det_one) fun i j hij ↦ ?_
    · simp only [Matrix.one_mul] at h1
      rw [conjInv_essGauge]
      exact h1
    · have h2 : (M - 1) i j ≠ 0 := fun h3 ↦ hij (by
        have h4 : (M.map conj - 1) i j = conj ((M - 1) i j) := by
          by_cases h5 : i = j <;> simp [h5]
        rw [h4, h3, map_zero])
      refine (Ray.isBigO_exp_linear h0 1 (hM i j h2) (-conj (a i) + conj (a j)) _).congr_left
        fun w ↦ ?_
      rw [map_sub]; congr 1; ring
  rw [Matrix.map_mul]
  refine h.mul hq (.of_forall hdet) ?_ (by rw [← Matrix.map_mul, ← Matrix.map_mul, hN])
    (key N fun i j h ↦ hd i j (Or.inl h)) ?_
  · have h1 := ((starRingEnd ℂ).map_det Δ).symm
    rw [RingHom.mapMatrix_apply] at h1
    rw [h1, hΔ, map_one]
  · rw [map_conj_inv]
    exact key N'⁻¹ fun i j h ↦ hd i j (Or.inr h)

variable {J E : Fin (n + 1) → Matrix m m ℂ}

/-- The local form `diag (z ^ (a i) exp (c i / z)) E k` in the `k`-th sector. -/
noncomputable def essForm (θ : Fin (n + 1) → ℝ) (E : Fin (n + 1) → Matrix m m ℂ) (a c : m → ℂ)
    (z : ℂ) : Matrix m m ℂ := essGauge a c z * sectorMat θ E z

namespace IsEssForm

variable (hE : IsEssForm θ J E a c)
include hE

theorem det_essForm (z : ℂ) : (essForm θ E a c z).det = 1 := by
  classical
  rw [essForm, Matrix.det_mul, det_essGauge hE.sum_a hE.sum_c, one_mul, sectorMat]
  split_ifs
  exacts [hE.det_E _, Matrix.det_one]

/-- **Differentiating the local form.** -/
theorem isBigO_deriv (h : IsSectorAngles θ) {D : JumpData m (Fin (n + 1))}
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k)) (hJ : ∀ k z, D.jump k z = J k)
    (hJ1 : ∀ k, (J k).det = 1) {Ψ : ℂ → Matrix m m ℂ} {Q : Matrix m m ℂ}
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ)
    (hQ : (fun z ↦ Ψ z * (essForm θ E a c z)⁻¹ - Q) =O[𝓝[D.contourᶜ] 0] fun z ↦ ‖z‖) :
    (deriv fun z ↦ Ψ z * (essForm θ E a c z)⁻¹) =O[𝓝[D.contourᶜ] 0] fun z ↦ ‖z‖⁻¹ := by
  obtain ⟨N, N', h1, h2, h3, h4, h5⟩ := hE.exists_unipotent
  set Δ : Matrix m m ℂ := Matrix.diagonal fun i ↦ exp (-(2 * π * I * a i)) with hΔ
  have hΔ1 : Δ.det = 1 := by
    rw [hΔ, Matrix.det_diagonal, ← exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, hE.sum_a]
    simp
  have hu : ∀ k, IsUnit (E k).det := fun k ↦ by rw [hE.det_E]; exact isUnit_one
  let T : Fin (n + 1) → Matrix m m ℂ := Fin.lastCases (N (Fin.last n) * Δ) fun j ↦ N j.castSucc
  have hTl : T (Fin.last n) = N (Fin.last n) * Δ := Fin.lastCases_last ..
  have hTc : ∀ j : Fin n, T j.castSucc = N j.castSucc := fun j ↦ Fin.lastCases_castSucc ..
  have hTE : ∀ j : Fin n, T j.castSucc = E j.castSucc * J j.castSucc * (E j.succ)⁻¹ := fun j ↦ by
    rw [hTc, h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hu _), Matrix.mul_one]
  have hTE0 : T (Fin.last n) = E (Fin.last n) * J (Fin.last n) * (E 0)⁻¹ := by
    rw [hTl, h3, Matrix.mul_assoc _ (E 0), Matrix.mul_nonsing_inv _ (hu _), Matrix.mul_one]
  have hT1 : ∀ k, (T k).det = 1 := by
    intro k
    induction k using Fin.lastCases with
    | last => rw [hTE0]; simp [Matrix.det_nonsing_inv, hE.det_E, hJ1]
    | cast j => rw [hTE]; simp [Matrix.det_nonsing_inv, hE.det_E, hJ1]
  set D' : JumpData m (Fin (n + 1)) := { ray := D.ray, jump := fun k _ ↦ T k }
  set Φ : ℂ → Matrix m m ℂ := fun z ↦ Ψ z * sectorMat θ (fun k ↦ (E k)⁻¹) z
  have hΦj : D'.HasJump Φ := by
    refine hj.mul_sectorMat h hD hJ (fun j ↦ ?_) ?_
    · rw [hTE]; simp only [← Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul _ (hu _), Matrix.one_mul]
    · rw [hTE0]; simp only [← Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul _ (hu _), Matrix.one_mul]
  have hΓo : IsOpen D.contourᶜ :=
    (D.isPiecewiseLinear (by simpa only [hD] using h.disjoint)).isClosed.isOpen_compl
  have hΦd : DifferentiableOn ℂ Φ D'.contourᶜ := fun z hz ↦ by
    obtain ⟨k, hk⟩ := eventually_sectorMat h hD (fun k ↦ (E k)⁻¹) hz
    refine (((hd.differentiableAt (hΓo.mem_nhds hz)).mul_const (E k)⁻¹).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    filter_upwards [hk] with w hw
    simp only [Φ, hw]
  have e : ∀ z ∈ D.contourᶜ, Ψ z * (essForm θ E a c z)⁻¹ = Φ z * (essGauge a c z)⁻¹ := by
    intro z hz
    obtain ⟨h0, k, hk⟩ := h.exists_sector hD hz
    simp only [Φ, essForm, sectorMat_eq h hk]
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc]
  have key := isBigO_deriv_at_zero (D := D') (Ψ := Φ) (F := essGauge a c) (J := T) (Q := Q)
    (fun k ↦ by change (D.ray k).base = 0; rw [hD]; rfl)
    (by change Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier
        simpa only [hD] using h.disjoint)
    (not_not.1 fun h0 ↦ ((h.mem_contour_compl hD).1 h0).1 rfl) (fun _ _ ↦ rfl) hT1
    hΦd hΦj (fun k ↦ ?_) ?_ ?_
  · refine key.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hΓo.mem_nhds hz] with w hw using (e w hw).symm
  · have hsum : ∑ i, -conj (a i) = 0 := by
      rw [Finset.sum_neg_distrib, ← map_sum, hE.sum_a, map_zero, neg_zero]
    have hsum' : ∀ _ w : ℂ, ∑ i, conj (c i) * w = 0 := fun _ w ↦ by
      rw [← Finset.sum_mul, ← map_sum, hE.sum_c, map_zero, zero_mul]
    have hdz : ∀ (i : m) (_ w : ℂ), HasDerivAt (fun w ↦ conj (c i) * w) (conj (c i)) w :=
      fun i _ w ↦ by simpa using (hasDerivAt_id w).const_mul (conj (c i))
    change ∃ Rr Rl, RayGauge (D.ray k) _ _ 1 1 Rr Rl
    rw [hD]
    have h5k := h5 k
    induction k using Fin.lastCases with
    | last =>
      rw [hTl]
      have h6 := rayGauge_expRight_pi (a := fun i ↦ -conj (a i)) hsum hsum'
        (φz := fun i _ _ ↦ conj (c i)) hdz 1 0
      rw [← conjInv_essGauge] at h6
      have h7 : (Matrix.diagonal fun i ↦ exp (-(2 * π * I * -conj (a i)))) = Δ.map conj := by
        rw [hΔ, Matrix.diagonal_map (map_zero _)]
        congr 1; funext i
        simp [← exp_conj, map_ofNat]
      rw [h7, ← h.last] at h6
      obtain ⟨Rr, Rl, h6⟩ := h6
      refine ⟨Rr, Rl, rayGauge_mul_expRight hE.sum_a hE.sum_c rfl zero_le_one h6 hΔ1 h4 ?_⟩
      rw [Ray.dir_ofAngle]; exact h5k
    | cast j =>
      rw [hTc]
      have hs : (Ray.ofAngle (θ j.castSucc)).dir ∈ slitPlane := by
        have h2 : arg (exp (θ j.castSucc * I)) = θ j.castSucc := by
          rw [arg_exp_mul_I, toIocMod_eq_self]
          exact ⟨(h.mem _).1, by linarith [(h.mem j.castSucc).2]⟩
        rw [Ray.dir_ofAngle, mem_slitPlane_iff_arg, h2]
        exact ⟨(h.lt_pi j).ne, exp_ne_zero _⟩
      have h6 := rayGauge_expRight (a := fun i ↦ -conj (a i)) (s := 0) hsum hsum'
        (φz := fun i _ _ ↦ conj (c i)) hdz (Ray.base_ofAngle (θ j.castSucc)) hs (J := 1) 1
        (fun i j hij ↦ by simp at hij)
      rw [← conjInv_essGauge] at h6
      have h7 : (1 : Matrix m m ℂ) = (1 : Matrix m m ℂ).map conj := by
        rw [Matrix.map_one _ (map_zero _) (map_one _)]
      rw [h7] at h6
      have h8 := rayGauge_mul_expRight (N := N j.castSucc) (N' := N' j.castSucc) hE.sum_a hE.sum_c
        rfl zero_le_one h6 Matrix.det_one (by rw [h2, Matrix.mul_one, Matrix.one_mul])
        (by rw [Ray.dir_ofAngle]; exact h5k)
      rw [Matrix.mul_one] at h8
      exact ⟨_, _, h8⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨(hasDerivAt_essGauge (h.mem_slitPlane hD hz)).differentiableAt,
      det_essGauge hE.sum_a hE.sum_c z⟩
  · refine hQ.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [e z hz]

end IsEssForm

/-! ### The logarithmic derivatives at the origin -/

/-- Conjugation by `M = Q + O(z)`. -/
theorem isBigO_conj_sub {l : Filter ℂ} [l.NeBot] {M Λ : ℂ → Matrix m m ℂ} {Q Λ₀ : Matrix m m ℂ}
    (hl : l ≤ 𝓝 0) (hM : (fun z ↦ M z - Q) =O[l] fun z ↦ ‖z‖) (h1 : ∀ᶠ z in l, (M z).det = 1)
    (hΛ : (fun z ↦ Λ z - Λ₀) =O[l] fun z ↦ ‖z‖) :
    Q.det = 1 ∧ (fun z ↦ (M z)⁻¹) =O[l] (fun _ ↦ (1 : ℝ)) ∧
      (fun z ↦ M z * Λ z * (M z)⁻¹ - Q * Λ₀ * Q⁻¹) =O[l] fun z ↦ ‖z‖ := by
  have hz : Tendsto (fun z : ℂ ↦ ‖z‖) l (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left hl
  have hlim : ∀ {X : ℂ → Matrix m m ℂ} {Y : Matrix m m ℂ}, ((fun z ↦ X z - Y) =O[l] fun z ↦ ‖z‖) →
      Tendsto X l (𝓝 Y) := fun h ↦
    tendsto_sub_nhds_zero_iff.1 (h.trans_tendsto hz)
  have hQ : Q.det = 1 := tendsto_nhds_unique
    ((ModelRHP.differentiable_det.continuous.tendsto Q).comp (hlim hM))
    (tendsto_const_nhds.congr' (h1.mono fun z hz ↦ hz.symm))
  have huQ : IsUnit Q.det := by rw [hQ]; exact isUnit_one
  have hinv : (fun z ↦ (M z)⁻¹) =O[l] fun _ ↦ (1 : ℝ) := by
    refine (((ModelRHP.differentiable_adjugate.continuous.tendsto Q).comp
      (hlim hM)).isBigO_one ℝ).congr' ?_ .rfl
    filter_upwards [h1] with z hz
    rw [Matrix.inv_def, hz, Ring.inverse_one, one_smul]; rfl
  have hinv' : (fun z ↦ (M z)⁻¹ - Q⁻¹) =O[l] fun z ↦ ‖z‖ := by
    have h2 := ((hinv.mul hM).mul (isBigO_const_const Q⁻¹ (one_ne_zero (α := ℝ)) l)).neg_left
    refine h2.congr' ?_ (.of_forall fun z ↦ by simp)
    filter_upwards [h1] with z hz
    have hu : IsUnit (M z).det := by rw [hz]; exact isUnit_one
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hu, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huQ, Matrix.mul_one, neg_sub]
  refine ⟨hQ, hinv, ?_⟩
  have h3 := (hM.mul ((hlim hΛ).isBigO_one ℝ)).mul hinv
  have h4 := ((isBigO_const_const Q (one_ne_zero (α := ℝ)) l).mul hΛ).mul hinv
  have h5 := (isBigO_const_const (Q * Λ₀) (one_ne_zero (α := ℝ)) l).mul hinv'
  simp only [mul_one, one_mul] at h3 h4 h5
  refine ((h3.add h4).add h5).congr_left fun z ↦ ?_
  noncomm_ring

omit [Fintype m] in
/-- The local form satisfies a linear equation in the parameter. -/
theorem hasDerivAt_essGauge_param {c : ℂ → m → ℂ} {c' : m → ℂ} {s : ℂ}
    (h : ∀ i, HasDerivAt (fun s ↦ c s i) (c' i) s) (z : ℂ) (i j : m) :
    HasDerivAt (fun s ↦ essGauge a (c s) z i j) (c' i / z * essGauge a (c s) z i j) s := by
  by_cases hij : i = j
  · subst hij
    simp only [essGauge, Matrix.diagonal_apply_eq]
    refine (((h i).div_const z).const_add (a i * log z)).cexp.congr_deriv ?_
    ring
  · simp only [essGauge, Matrix.diagonal_apply_ne _ hij, mul_zero]
    exact hasDerivAt_const s 0

theorem hasDerivAt_essForm_param {c : ℂ → m → ℂ} {c' : m → ℂ} {s : ℂ}
    (h : ∀ i, HasDerivAt (fun s ↦ c s i) (c' i) s) (z : ℂ) :
    HasDerivAt (fun s ↦ essForm θ E a (c s) z)
      (Matrix.diagonal (fun i ↦ c' i / z) * essForm θ E a (c s) z) s := by
  have h1 : HasDerivAt (fun s ↦ essGauge a (c s) z)
      (Matrix.diagonal (fun i ↦ c' i / z) * essGauge a (c s) z) s :=
    hasDerivAt_matrix fun i j ↦ by
      rw [Matrix.diagonal_mul]; exact hasDerivAt_essGauge_param h z i j
  rw [essForm, ← Matrix.mul_assoc]
  exact h1.mul_const _

theorem hasDerivAt_essForm (h : IsSectorAngles θ) {D : JumpData m (Fin (n + 1))}
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k)) {z : ℂ} (hz : z ∈ D.contourᶜ) :
    HasDerivAt (essForm θ E a c)
      (Matrix.diagonal (fun i ↦ a i / z - c i / z ^ 2) * essForm θ E a c z) z := by
  obtain ⟨k, hk⟩ := eventually_sectorMat h hD E hz
  refine (((hasDerivAt_essGauge (a := a) (c := c)
    (h.mem_slitPlane hD hz)).mul_const (E k)).congr_of_eventuallyEq
    ?_).congr_deriv ?_
  · filter_upwards [hk] with w hw
    rw [essForm, hw]
  · rw [essForm, hk.self_of_nhds, Matrix.mul_assoc]

/-- The logarithmic derivative of `Ψ = M F`. -/
theorem logDeriv_eq {Ψ F : ℂ → Matrix m m ℂ} {Ψ' Λ : Matrix m m ℂ} {z : ℂ}
    (hΨ : HasDerivAt Ψ Ψ' z) (hF : HasDerivAt F (Λ * F z) z) (h1 : (F z).det = 1)
    (hΨ1 : (Ψ z).det = 1) :
    Ψ' * (Ψ z)⁻¹ = deriv (fun z ↦ Ψ z * (F z)⁻¹) z * (Ψ z * (F z)⁻¹)⁻¹ +
      Ψ z * (F z)⁻¹ * Λ * (Ψ z * (F z)⁻¹)⁻¹ := by
  have hu : IsUnit (F z).det := by rw [h1]; exact isUnit_one
  have hu' : IsUnit (Ψ z).det := by rw [hΨ1]; exact isUnit_one
  have hM : IsUnit (Ψ z * (F z)⁻¹).det := by
    rw [Matrix.det_mul, hΨ1, Matrix.det_nonsing_inv, h1, Ring.inverse_one, one_mul]
    exact isUnit_one
  have h2 : HasDerivAt Ψ (Ψ' * (Ψ z)⁻¹ * Ψ z) z := by
    rwa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu', Matrix.mul_one]
  rw [(hasDerivAt_mul_inv h2 hF h1).deriv, ← Matrix.add_mul, sub_add_cancel, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hM, Matrix.mul_one]

/-- **The logarithmic derivative at the origin.** -/
theorem IsEssForm.isBigO_logDeriv {J : Fin (n + 1) → Matrix m m ℂ} (hE : IsEssForm θ J E a c)
    (h : IsSectorAngles θ) {D : JumpData m (Fin (n + 1))}
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k)) (hJ : ∀ k z, D.jump k z = J k)
    (hJ1 : ∀ k, (J k).det = 1) {Ψ : ℂ → Matrix m m ℂ} {Q : Matrix m m ℂ}
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ) (h1 : ∀ z ∈ D.contourᶜ, (Ψ z).det = 1)
    (hQ : (fun z ↦ Ψ z * (essForm θ E a c z)⁻¹ - Q) =O[𝓝[D.contourᶜ] 0] fun z ↦ ‖z‖) :
    (fun z ↦ z ^ 2 • (deriv Ψ z * (Ψ z)⁻¹) + Q * Matrix.diagonal c * Q⁻¹)
      =O[𝓝[D.contourᶜ] 0] fun z ↦ ‖z‖ := by
  have hpl := D.isPiecewiseLinear (by simpa only [hD] using h.disjoint)
  have : (𝓝[D.contourᶜ] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hpl.dense_compl 0)
  have hdet : ∀ᶠ z in 𝓝[D.contourᶜ] 0, (Ψ z * (essForm θ E a c z)⁻¹).det = 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Matrix.det_mul, h1 z hz, Matrix.det_nonsing_inv, hE.det_essForm, Ring.inverse_one, one_mul]
  have hΛ : (fun z ↦ Matrix.diagonal (fun i ↦ a i * z - c i) - Matrix.diagonal fun i ↦ -c i)
      =O[𝓝[D.contourᶜ] 0] fun z : ℂ ↦ ‖z‖ := by
    refine ((isBigO_refl (fun z : ℂ ↦ z) _).norm_right.smul
      (isBigO_const_const (Matrix.diagonal a) (one_ne_zero (α := ℝ)) _)).congr (fun z ↦ ?_)
      fun z ↦ by simp
    rw [Matrix.diagonal_sub, ← Matrix.diagonal_smul]
    congr 1; funext i
    simp [mul_comm]
  obtain ⟨-, hinv, h2⟩ := isBigO_conj_sub nhdsWithin_le_nhds hQ hdet hΛ
  have h3 := hE.isBigO_deriv h hD hJ hJ1 hd hj hQ
  have h4 : (fun z : ℂ ↦ z ^ 2) =O[𝓝[D.contourᶜ] 0] fun z ↦ ‖z‖ ^ 2 :=
    .of_bound 1 (.of_forall fun z ↦ by simp)
  have h5 := (h4.smul (h3.mul hinv)).congr_right (g₂ := fun z ↦ ‖z‖) fun z ↦ by
    by_cases h0 : ‖z‖ = 0
    · simp [h0]
    · simp only [smul_eq_mul, mul_one]; field_simp
  refine (h5.add h2).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hΓo : IsOpen D.contourᶜ := hpl.isClosed.isOpen_compl
  have h0 : z ≠ 0 := ((h.mem_contour_compl hD).1 hz).1
  have h6 := logDeriv_eq (hd.differentiableAt (hΓo.mem_nhds hz)).hasDerivAt
    (hasDerivAt_essForm (E := E) (a := a) (c := c) h hD hz) (hE.det_essForm z) (h1 z hz)
  have h7 : z ^ 2 • (Matrix.diagonal fun i ↦ a i / z - c i / z ^ 2) =
      Matrix.diagonal fun i ↦ a i * z - c i := by
    rw [← Matrix.diagonal_smul]
    congr 1; funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  have h8 : (Matrix.diagonal fun i ↦ -c i) = -Matrix.diagonal c := by
    rw [Matrix.diagonal_neg]
  rw [h6, smul_add, ← h7, h8, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, add_assoc]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-! ### Dependence on a parameter -/

/-- The local form `F` holds locally uniformly in the parameter `s` near `s₀`. -/
def HasEssExpansion (D : JumpData m (Fin (n + 1))) (F Ψ : ℂ → ℂ → Matrix m m ℂ)
    (Q : ℂ → Matrix m m ℂ) (s₀ : ℂ) : Prop :=
  (fun p : ℂ × ℂ ↦ Ψ p.1 p.2 * (F p.1 p.2)⁻¹ - Q p.1) =O[𝓝 s₀ ×ˢ 𝓝[D.contourᶜ] 0]
    fun p ↦ ‖p.2‖

namespace HasEssExpansion

variable {D : JumpData m (Fin (n + 1))} {F Ψ : ℂ → ℂ → Matrix m m ℂ} {Q : ℂ → Matrix m m ℂ}
  {s₀ : ℂ}

theorem isBigO (h : HasEssExpansion D F Ψ Q s₀) :
    (fun z ↦ Ψ s₀ z * (F s₀ z)⁻¹ - Q s₀) =O[𝓝[D.contourᶜ] 0] fun z ↦ ‖z‖ :=
  IsBigO.comp_tendsto (k := fun z ↦ (s₀, z)) h (tendsto_const_nhds.prodMk tendsto_id)

omit [Fintype m] [DecidableEq m] in
theorem tendsto_inv_infinity (D : JumpData m (Fin (n + 1))) :
    Tendsto (fun w : ℂ ↦ w⁻¹) (cobounded ℂ ⊓ 𝓟 {w | w⁻¹ ∈ D.contourᶜ}) (𝓝[D.contourᶜ] 0) :=
  tendsto_inv₀_cobounded.inf (tendsto_principal_principal.2 fun _ h ↦ h)

omit [Fintype m] [DecidableEq m] in
theorem tendsto_inv_zero (h0 : (0 : ℂ) ∈ D.contour) :
    Tendsto (fun w : ℂ ↦ w⁻¹) (𝓝[D.contourᶜ] 0) (cobounded ℂ ⊓ 𝓟 {w | w⁻¹ ∈ D.contourᶜ}) := by
  refine tendsto_inf.2 ⟨tendsto_inv₀_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun z hz ↦ ?_),
    tendsto_principal.2 ?_⟩
  · exact fun e ↦ hz (e ▸ h0)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rwa [mem_ofPred_eq, inv_inv]

/-- In the variable `1 / z`, this is an expansion at infinity. -/
theorem hasUniformExpansion (h : HasEssExpansion D F Ψ Q s₀) :
    HasUniformExpansion s₀ (cobounded ℂ ⊓ 𝓟 {w | w⁻¹ ∈ D.contourᶜ}) 1 (fun _ ↦ Q)
      fun s w ↦ Ψ s w⁻¹ * (F s w⁻¹)⁻¹ := by
  refine (IsBigO.comp_tendsto h (tendsto_id.prodMap (tendsto_inv_infinity D))).congr
    (fun p ↦ ?_) fun p ↦ ?_
  · simp
  · simp

variable {c : ℂ → m → ℂ} {c' : m → ℂ}

theorem isBigO_logDeriv_param (h : HasEssExpansion D (fun s ↦ essForm θ E a (c s)) Ψ Q s₀)
    (hne : (𝓝[D.contourᶜ] (0 : ℂ)).NeBot) (h0 : (0 : ℂ) ∈ D.contour)
    (hF : ∀ᶠ s in 𝓝 s₀, ∀ z, (essForm θ E a (c s) z).det = 1)
    (hc : ∀ᶠ s in 𝓝 s₀, ∀ i, DifferentiableAt ℂ (fun s ↦ c s i) s)
    (hc' : ∀ i, HasDerivAt (fun s ↦ c s i) (c' i) s₀)
    (hd : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ D.contourᶜ, DifferentiableAt ℂ (fun t ↦ Ψ t z) s)
    (h1 : ∀ z ∈ D.contourᶜ, (Ψ s₀ z).det = 1) :
    (fun z ↦ z • (deriv (fun s ↦ Ψ s z) s₀ * (Ψ s₀ z)⁻¹) -
      Q s₀ * Matrix.diagonal c' * (Q s₀)⁻¹) =O[𝓝[D.contourᶜ] 0] fun z ↦ ‖z‖ := by
  have hne' : (cobounded ℂ ⊓ 𝓟 {w | w⁻¹ ∈ D.contourᶜ}).NeBot := hne.map _ |>.mono
    (tendsto_inv_zero h0)
  have hFd : ∀ᶠ s in 𝓝 s₀, ∀ z, DifferentiableAt ℂ (fun s ↦ essForm θ E a (c s) z) s := by
    filter_upwards [hc] with s hs z
    exact (hasDerivAt_essForm_param (fun i ↦ (hs i).hasDerivAt) z).differentiableAt
  have h2 := h.hasUniformExpansion.deriv inf_le_left (by
    filter_upwards [(hd.and (hF.and hFd)).prod_mk (mem_inf_of_right (mem_principal_self _))]
      with p hp
    exact (hp.1.1 _ hp.2).mul ((hp.1.2.2 _).matrix_inv_of_ne (by
      rw [hp.1.2.1]; exact one_ne_zero)))
  have h3 : (fun z ↦ deriv (fun s ↦ Ψ s z * (essForm θ E a (c s) z)⁻¹) s₀)
      =O[𝓝[D.contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
    have h4 := ((h2.tendsto (N := 0) inf_le_left).isBigO_one ℝ).comp_tendsto (tendsto_inv_zero h0)
    refine h4.congr_left fun z ↦ ?_
    simp only [Function.comp_apply, inv_inv]
    rfl
  have hdet : ∀ᶠ z in 𝓝[D.contourᶜ] 0, (Ψ s₀ z * (essForm θ E a (c s₀) z)⁻¹).det = 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Matrix.det_mul, h1 z hz, Matrix.det_nonsing_inv, hF.self_of_nhds, Ring.inverse_one, one_mul]
  obtain ⟨-, hinv, h5⟩ := isBigO_conj_sub (Λ := fun _ ↦ Matrix.diagonal c')
    (Λ₀ := Matrix.diagonal c') nhdsWithin_le_nhds h.isBigO hdet
    (by simp only [sub_self]; exact isBigO_zero _ _)
  have h6 := ((isBigO_refl (fun z : ℂ ↦ z) (𝓝[D.contourᶜ] 0)).norm_right.smul (h3.mul hinv))
  simp only [mul_one, smul_eq_mul] at h6
  refine (h6.add h5).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := fun e ↦ hz (e ▸ h0)
  have h7 := logDeriv_eq (z := s₀) (Ψ := fun s ↦ Ψ s z) (F := fun s ↦ essForm θ E a (c s) z)
    (hd.self_of_nhds z hz).hasDerivAt (hasDerivAt_essForm_param hc' z) (hF.self_of_nhds z) (h1 z hz)
  have h8 : z • (Matrix.diagonal fun i ↦ c' i / z) = Matrix.diagonal c' := by
    rw [← Matrix.diagonal_smul]
    congr 1; funext i
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  rw [h7, smul_add, ← h8, add_sub_assoc]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Two values of the parameter have bounded ratio on small annuli. -/
theorem exists_bound (h : HasEssExpansion D (fun s ↦ essForm θ E a (c s)) Ψ Q s₀)
    (hne : (𝓝[D.contourᶜ] (0 : ℂ)).NeBot) (h0 : (0 : ℂ) ∈ D.contour)
    (hF : ∀ᶠ s in 𝓝 s₀, ∀ z, (essForm θ E a (c s) z).det = 1)
    (hc : ∀ᶠ s in 𝓝 s₀, ∀ i, DifferentiableAt ℂ (fun s ↦ c s i) s)
    (hd : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ D.contourᶜ, DifferentiableAt ℂ (fun t ↦ Ψ t z) s)
    (h1 : ∀ z ∈ D.contourᶜ, (Ψ s₀ z).det = 1) :
    ∀ᶠ r : ℝ in atTop, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ D.contourᶜ, r < ‖z‖⁻¹ → ‖z‖⁻¹ < r + 1 →
      ‖Ψ s z * (Ψ s₀ z)⁻¹‖ ≤ C := by
  have hne' : (cobounded ℂ ⊓ 𝓟 {w | w⁻¹ ∈ D.contourᶜ}).NeBot := hne.map _ |>.mono
    (tendsto_inv_zero h0)
  have hFd : ∀ᶠ s in 𝓝 s₀, ∀ z, DifferentiableAt ℂ (fun s ↦ essForm θ E a (c s) z) s := by
    filter_upwards [hc] with s hs z
    exact (hasDerivAt_essForm_param (fun i ↦ (hs i).hasDerivAt) z).differentiableAt
  have h2 := h.hasUniformExpansion.exists_bound_mul_inv hne' (fun w hw ↦ h1 _ hw)
    (hd.mono fun s hs w hw ↦ hs _ hw)
    (by filter_upwards [(hF.and hFd).prod_mk (Filter.univ_mem' fun _ ↦ trivial)] with p hp
        exact ⟨hp.1.1 _, hp.1.2 _⟩) (.of_forall fun r ↦ ?_)
  · filter_upwards [h2] with r ⟨C, hC⟩
    refine ⟨C, hC.mono fun s hs z hz h3 h4 ↦ ?_⟩
    have h5 := hs z⁻¹ (by rwa [mem_ofPred_eq, inv_inv]) (by rwa [norm_inv])
      (by rwa [norm_inv])
    simpa only [inv_inv] using h5
  · have h3 : ∀ᶠ s in 𝓝 s₀, ∀ i, ‖c s i - c s₀ i‖ ≤ 1 := eventually_all.2 fun i ↦ by
      have h4 := (hc.self_of_nhds i).continuousAt
      filter_upwards [h4.eventually (closedBall_mem_nhds _ one_pos)] with s hs
      rw [← dist_eq_norm]; exact hs
    refine ⟨Real.exp (|r| + 1), ?_⟩
    filter_upwards [h3] with s hs w _ _ hw
    have hu : IsUnit (sectorMat θ E w⁻¹).det := by
      have h5 := hF.self_of_nhds w⁻¹
      rw [essForm, Matrix.det_mul] at h5
      exact IsUnit.of_mul_eq_one_right _ h5
    have hinv : (essGauge a (c s₀) w⁻¹)⁻¹ =
        Matrix.diagonal fun i ↦ exp (-(a i * log w⁻¹ + c s₀ i / w⁻¹)) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [essGauge, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i
      rw [← exp_add, add_neg_cancel, exp_zero]
    rw [essForm, essForm, Matrix.mul_inv_rev, Matrix.mul_assoc,
      ← Matrix.mul_assoc (sectorMat _ _ _), Matrix.mul_nonsing_inv _ hu, Matrix.one_mul,
      hinv, essGauge, Matrix.diagonal_mul_diagonal,
      Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun i ↦ ?_
    rw [← exp_add, norm_exp]
    refine Real.exp_le_exp.2 ?_
    have e : a i * log w⁻¹ + c s i / w⁻¹ + -(a i * log w⁻¹ + c s₀ i / w⁻¹) =
        (c s i - c s₀ i) * w := by rw [div_inv_eq_mul, div_inv_eq_mul]; ring
    rw [e]
    refine (re_le_norm _).trans ?_
    rw [norm_mul]
    calc _ ≤ 1 * (|r| + 1) := by
          gcongr; exacts [hs i, hw.le.trans (by gcongr; exact le_abs_self r)]
      _ = _ := one_mul _

end HasEssExpansion

end RiemannHilbert
