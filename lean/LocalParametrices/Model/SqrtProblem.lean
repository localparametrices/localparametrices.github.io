module

public import LocalParametrices.Model.SqrtGauge
public import LocalParametrices.RiemannHilbert.BoundedForm

/-!
# Problems with a square root at infinity and bounded solutions

The problems of the Painlevé I hierarchy have constant jumps on rays from the origin, solutions
which are bounded at the origin, and the normalization `Ψ ~ ζ ^ (-σ₃/4) M exp (-θ σ₃)` with
`θ = ζ ^ (1/2) p(s, ζ)`. This file treats them together, for `∂_s p = 1`.

* `sqrtRHP`: the problem. `IsSqrtData` collects the conditions on the data.
* `IsSqrtData.admissible`, `IsSqrtData.isLaxProblem`: determinant one, uniqueness, and the
  conditions for the Lax pair.
* `IsSqrtFamily.lax_s`: `∂_s Ψ = B Ψ` with `B = [[-H, i], [-i (ζ - 2 a₁), H]]`, where
  `Ψ₁ = [[a₁, b₁], [c₁, -a₁]]` and `H = i b₁`.
* `IsSqrtFamily.hasDerivAt_H`: `H' = 2 a₁ - H²`.
* `IsSqrtFamily.lax_zeta`: `∂_ζ Ψ = A Ψ` for a polynomial `A` with the right expansion.
* `tendsto_trace_sq`: the trace of `A²` up to the first correction.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {n : ℕ}

/-- Rays at the angles `θ k` with constant jumps `J k`. -/
noncomputable def rayJumpData (θ : Fin (n + 1) → ℝ) (J : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    JumpData (Fin 2) (Fin (n + 1)) where
  ray k := Ray.ofAngle (θ k)
  jump k _ := J k

/-- Constant jumps `J k`, bounded solutions, and the right factor `sqrtGauge p s`. -/
noncomputable def sqrtRHP (θ : Fin (n + 1) → ℝ) (J : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (p : ℂ → ℂ → ℂ) (s : ℂ) : ModelRHP (Fin 2) (Fin (n + 1)) where
  toJumpData := rayJumpData θ J
  localBehavior Ψ := Ψ =O[𝓝[(rayJumpData θ J).contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor := sqrtGauge p s
  expansion _ := 1
  decay := 1

/-- The conditions on the data. The last ray is the negative axis, the product of the jumps is one,
and the jumps on the other rays are damped by `exp (-θ σ₃)`. -/
structure IsSqrtData (θ : Fin (n + 2) → ℝ) (J : Fin (n + 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (p pz : ℂ → ℂ → ℂ) : Prop where
  sector : IsSectorAngles θ
  det_jump : ∀ k, (J k).det = 1
  last : J (Fin.last _) = !![0, -1; 1, 0]
  cyclic : partialProd J (Fin.last _) * J (Fin.last _) = 1
  hasDerivAt : ∀ s z, HasDerivAt (p s) (pz s z) z
  hasDerivAt_param : ∀ s z, HasDerivAt (fun s ↦ p s z) 1 s
  continuous : Continuous fun q : ℂ × ℂ ↦ p q.1 q.2
  decay : ∀ s, ∀ k : Fin (n + 1), ∀ i j,
    (J k.castSucc - 1) i j ≠ 0 ∨ ((J k.castSucc)⁻¹ - 1) i j ≠ 0 →
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle (θ k.castSucc)).carrier),
      (((![-1, 1] : Fin 2 → ℂ) i - (![-1, 1] : Fin 2 → ℂ) j) * sqrtPhase p s w).re ≤ -‖w‖

variable {θ : Fin (n + 2) → ℝ} {J : Fin (n + 2) → Matrix (Fin 2) (Fin 2) ℂ} {p pz : ℂ → ℂ → ℂ}
  {s : ℂ} {U : Set ℂ}

namespace IsSqrtData

variable (hD : IsSqrtData θ J p pz)
include hD

theorem disjoint : Pairwise fun j k ↦
    Disjoint ((rayJumpData θ J).ray j).carrier ((rayJumpData θ J).ray k).carrier :=
  hD.sector.disjoint

theorem isPiecewiseLinear :
    IsPiecewiseLinear (rayJumpData θ J).contour (rayJumpData θ J).basePoints :=
  (rayJumpData θ J).isPiecewiseLinear hD.disjoint

theorem mem_slitPlane {z : ℂ} (hz : z ∈ (rayJumpData θ J).contourᶜ) : z ∈ slitPlane :=
  hD.sector.mem_slitPlane (fun _ ↦ rfl) hz

/-- **Determinant one and uniqueness.** -/
theorem admissible (s : ℂ) : (sqrtRHP θ J p s).Admissible := by
  refine .of_bounded (fun _ ↦ rfl) hD.disjoint (fun _ h ↦ h) (fun _ ↦ rfl)
    (fun k _ _ ↦ hD.det_jump k) ?_ tendsto_const_nhds one_pos
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  exact det_sqrtGauge (slitPlane_ne_zero (hD.mem_slitPlane hz))

/-- The conditions for the Lax pair. -/
theorem isLaxProblem (hU : IsOpen U) : IsLaxProblem (sqrtRHP θ J p) (rayJumpData θ J) J U
    (fun s z ↦ sqrtQ (p s z) (pz s z) z) fun _ z ↦ sqrtQs 1 z :=
  isLaxProblem_sqrtGauge (ps := fun _ _ ↦ 1) hD.sector (fun _ ↦ rfl) hU (fun _ ↦ rfl)
    (fun s _ ↦ hD.admissible s) (fun _ _ ↦ rfl) hD.det_jump (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hD.hasDerivAt hD.hasDerivAt_param hD.continuous hD.last
    fun s _ k i j hij ↦ isBigO_exp_of_re_le inf_le_left (hD.decay s k i j hij)

/-- The logarithmic derivative of a solution is bounded at the origin. -/
theorem isBigO_logDeriv {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : (sqrtRHP θ J p s).IsSolution Ψ) :
    (fun z ↦ deriv Ψ z * (Ψ z)⁻¹) =O[𝓝[(rayJumpData θ J).contourᶜ] 0] fun _ ↦ (1 : ℝ) :=
  isBigO_logDeriv_of_bounded hD.sector (fun _ ↦ rfl) (fun _ _ ↦ rfl) hD.det_jump hD.cyclic
    hΨ.differentiableOn hΨ.hasJump hΨ.localBehavior ((hD.admissible s).det_eq_one hΨ)

end IsSqrtData

/-- The decay condition along a ray, from the leading term `c ζ ^ m` of `p`. -/
theorem sqrtPhase_re_le {φ : ℝ} (hφ : φ ∈ Ioo (-π) π) {m : ℕ} (hm : 0 < m) {c a : ℂ}
    (hp : (fun z ↦ p s z - c * z ^ m) =o[cobounded ℂ] fun z ↦ ‖z‖ ^ m)
    (ha : (a * c * exp (((m + 1 / 2) * φ : ℝ) * I)).re < 0) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle φ).carrier),
      (a * sqrtPhase p s w).re ≤ -‖w‖ := by
  have h1 : arg (exp (φ * I)) = φ := by
    rw [arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨hφ.1, by linarith [hφ.2]⟩
  have hsl : (Ray.ofAngle φ).dir ∈ slitPlane := by
    rw [Ray.dir_ofAngle]
    exact mem_slitPlane_iff_arg.2 ⟨by rw [h1]; exact hφ.2.ne, exp_ne_zero _⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : (1 : ℝ) < m + 1 / 2 := by linarith
  have hpow : (Ray.ofAngle φ).dir ^ ((m + 1 / 2 : ℝ) : ℂ) =
      exp (((m + 1 / 2) * φ : ℝ) * I) := by
    have h2 : log (exp (φ * I)) = φ * I := by
      rw [log_exp] <;> simp [hφ.1, hφ.2.le]
    rw [Ray.dir_ofAngle, cpow_def_of_ne_zero (exp_ne_zero _), h2]
    congr 1; push_cast; ring
  have hg : (fun w ↦ a * (w ^ (1 / 2 : ℂ) * (p s w - c * w ^ m)))
      =o[cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle φ).carrier)]
      fun w ↦ ‖w‖ ^ (m + 1 / 2 : ℝ) := by
    have h3 : (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) =O[cobounded ℂ] fun w ↦ ‖w‖ ^ (1 / 2 : ℝ) := by
      refine IsBigO.of_bound 1 (.of_forall fun w ↦ ?_)
      have := norm_cpow_real w (1 / 2)
      push_cast at this
      rw [this, one_mul]
      exact le_abs_self _
    refine (((h3.mul_isLittleO hp).const_mul_left a).congr' .rfl ?_).mono inf_le_left
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0] with w hw
    rw [Real.rpow_add hw, Real.rpow_natCast, mul_comm]
  have key := Ray.re_le_of_isLittleO (Ray.base_ofAngle φ) 1 hsl hr (c := a * c)
    (by rw [hpow]; exact ha) hg
  filter_upwards [key, Ray.eventually_slitPlane (Ray.base_ofAngle φ) 1 hsl] with w hw hw0
  convert hw using 2
  rw [sqrtPhase]
  push_cast
  rw [cpow_add _ _ (slitPlane_ne_zero hw0), cpow_natCast]
  ring

/-! ### The equation in `s` -/

variable {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- A holomorphic family of solutions, with an expansion with `N` terms at infinity. -/
abbrev IsSqrtFamily (θ : Fin (n + 2) → ℝ) (J : Fin (n + 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (p : ℂ → ℂ → ℂ) (U : Set ℂ) (N : ℕ) (Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsSolutionFamily (sqrtRHP θ J p) (rayJumpData θ J) U N Ψ C

/-- `a₁ = (Ψ₁)₁₁`. -/
def sqrtA (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ := C 1 s 0 0

/-- `H = i (Ψ₁)₁₂`. -/
noncomputable def sqrtH (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ := I * C 1 s 0 1

/-- The coefficient of `ζ` in `B`. -/
noncomputable def sqrtLead : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; -I, 0]

/-- The constant term of `B`. -/
noncomputable def sqrtB₀ (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![-sqrtH C s, I; 2 * I * sqrtA C s, sqrtH C s]

/-- The matrix `B` of `∂_s Ψ = B Ψ`. -/
noncomputable def sqrtB (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := !![-sqrtH C s, I; -I * (ζ - 2 * sqrtA C s), sqrtH C s]

theorem sqrtB_eq (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s ζ : ℂ) :
    sqrtB C s ζ = ζ • sqrtLead + sqrtB₀ C s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sqrtB, sqrtLead, sqrtB₀]; ring

theorem sqrtQs_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) :
    HasExpansion l N (coeff₃ sqrtLead !![0, I; 0, 0] 0) fun z ↦ (z ^ 1)⁻¹ • sqrtQs 1 z := by
  refine .of_laurent hl N (.of_forall fun z ↦ ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sqrtQs, sqrtLead]; ring

theorem sqrtB_expansion {l : Filter ℂ} (hl : l ≤ cobounded ℂ) (N : ℕ) :
    HasExpansion l N (coeff₃ sqrtLead (sqrtB₀ C s) 0) fun z ↦ (z ^ 1)⁻¹ • sqrtB C s z :=
  .of_laurent hl N (.of_forall fun z ↦ by rw [sqrtB_eq, smul_zero, add_zero])

theorem sqrt_commutator (h1 : C 1 s 1 1 = -C 1 s 0 0) :
    !![0, I; 0, 0] + C 1 s * sqrtLead - sqrtLead * C 1 s = sqrtB₀ C s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sqrtLead, sqrtB₀, sqrtH, sqrtA, Matrix.mul_apply, Matrix.vecMul, dotProduct, h1] <;> ring

namespace IsSqrtFamily

/-- **The Lax equation in `s`**: `∂_s Ψ = B Ψ`. -/
theorem lax_s (h : IsSqrtFamily θ J p U (N + 2) Ψ C) (hD : IsSqrtData θ J p pz) (hU : IsOpen U)
    (hs : s ∈ U) : ∀ ζ ∈ (rayJumpData θ J).contourᶜ,
      HasDerivAt (fun s ↦ Ψ s ζ) (sqrtB C s ζ * Ψ s ζ) s := by
  have hR := hD.isLaxProblem hU
  have h0 : C 0 s = 1 := h.coeff_zero hR hs
  have hcomm := sqrt_commutator (h.coeff_trace hR hs)
  refine IsSolutionFamily.lax_s h (d := 1) (P := sqrtB C s) hR (fun _ _ ↦ rfl) hs ?_
    (sqrtB_expansion inf_le_left _) (sqrtQs_expansion inf_le_left _) (by omega) ?_
  · rw [funext (sqrtB_eq C s)]; fun_prop
  · intro k hk
    match k with
    | 0 => rw [defectCoeff_zero, h0]; simp [coeff₃]
    | 1 =>
      rw [defectCoeff_one, h0, h.deriv_coeff_zero hR hs]
      simp only [coeff₃, Matrix.one_mul, Matrix.mul_one, ← hcomm]
      abel

/-- The derivative of `Ψ₁` in terms of `Ψ₁` and `Ψ₂`. -/
theorem hasDerivAt_coeff_one (h : IsSqrtFamily θ J p U (N + 3) Ψ C) (hD : IsSqrtData θ J p pz)
    (hU : IsOpen U) (hs : s ∈ U) : HasDerivAt (C 1) (sqrtLead * C 2 s + sqrtB₀ C s * C 1 s -
      (C 1 s * !![0, I; 0, 0] + C 2 s * sqrtLead)) s := by
  have hR := hD.isLaxProblem hU
  have h0 : C 0 s = 1 := h.coeff_zero hR hs
  refine (h.differentiableAt_coeff hR hs (k := 1) (by omega)).hasDerivAt.congr_deriv ?_
  have h2 := h.coeff_s (d := 1) (P := sqrtB C s) hR hs (sqrtB_expansion inf_le_left _)
    (sqrtQs_expansion inf_le_left _) (lax_s h hD hU hs) 2 (by omega)
  rw [defectCoeff_two, h0] at h2
  simp only [coeff₃, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at h2
  rw [← sub_eq_zero, ← h2]
  abel

/-- `H' = 2 a₁ - H²`. -/
theorem hasDerivAt_H (h : IsSqrtFamily θ J p U (N + 3) Ψ C) (hD : IsSqrtData θ J p pz)
    (hU : IsOpen U) (hs : s ∈ U) :
    HasDerivAt (sqrtH C) (2 * sqrtA C s - sqrtH C s ^ 2) s := by
  have h1 := h.coeff_trace (hD.isLaxProblem hU) hs
  refine ((hasDerivAt_entry (hasDerivAt_coeff_one h hD hU hs) 0 1).const_mul I).congr_deriv ?_
  simp [sqrtLead, sqrtB₀, sqrtH, sqrtA, Matrix.mul_apply, Matrix.vecMul, dotProduct, h1]
  linear_combination (-2 * C 1 s 0 0) * I_sq

theorem differentiableAt_A (h : IsSqrtFamily θ J p U (N + 3) Ψ C) (hD : IsSqrtData θ J p pz)
    (hU : IsOpen U) (hs : s ∈ U) : DifferentiableAt ℂ (sqrtA C) s :=
  (hasDerivAt_entry (hasDerivAt_coeff_one h hD hU hs) 0 0).differentiableAt

/-! ### The equation in `ζ` -/

/-- **The Lax equation in `ζ`**: if the entire function `P` has the right expansion at infinity,
then `∂_ζ Ψ = P Ψ`. -/
theorem lax_zeta (h : IsSqrtFamily θ J p U N Ψ C) (hD : IsSqrtData θ J p pz) (hU : IsOpen U)
    (hs : s ∈ U) {P : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {a q : ℕ → Matrix (Fin 2) (Fin 2) ℂ} {d : ℕ}
    (hP : Differentiable ℂ P)
    (ha : HasExpansion (cobounded ℂ ⊓ 𝓟 (rayJumpData θ J).contourᶜ) (d + 1) a
      fun z ↦ (z ^ d)⁻¹ • P z)
    (hq : HasExpansion (cobounded ℂ ⊓ 𝓟 (rayJumpData θ J).contourᶜ) (d + 1) q
      fun z ↦ (z ^ d)⁻¹ • sqrtQ (p s z) (pz s z) z) (hN : d + 1 ≤ N)
    (h0 : ∀ k < d + 1, defectCoeff d a q (fun k ↦ C k s) (derivCoeff fun k ↦ C k s) k = 0) :
    ∀ ζ ∈ (rayJumpData θ J).contourᶜ, HasDerivAt (Ψ s) (P ζ * Ψ s ζ) ζ := by
  have hb : (rayJumpData θ J).basePoints = {0} := basePoints_of_angles (θ := θ) fun _ ↦ rfl
  refine h.lax_z (hD.isLaxProblem hU) hs hP.differentiableOn ?_ ha hq hN h0
  intro w hw
  obtain rfl : w = 0 := by rwa [hb] at hw
  have : (𝓝[(rayJumpData θ J).contourᶜ] (0 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hD.isPiecewiseLinear.dense_compl 0)
  exact .of_isBigO_one (hD.isPiecewiseLinear.subset hw)
    ((hD.isBigO_logDeriv (h.isSolution s hs)).sub
      (((hP 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ))

end IsSqrtFamily

/-! ### The trace of the square -/

/-- A polynomial which has a limit along a filter at infinity is constant. -/
theorem coeff_of_tendsto {l : Filter ℂ} [l.NeBot] (hl : l ≤ cobounded ℂ) (N : ℕ) (a : ℕ → ℂ)
    {L : ℂ} (h : Tendsto (fun z ↦ ∑ k ∈ Finset.range (N + 1), a k * z ^ k) l (𝓝 L)) :
    a 0 = L ∧ ∀ k, 0 < k → k ≤ N → a k = 0 := by
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) l (𝓝 0) := tendsto_inv₀_cobounded.mono_left hl
  have h0 : ∀ᶠ z : ℂ in l, z ≠ 0 := by
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl] with z hz
    exact norm_pos_iff.1 hz
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h
    exact ⟨tendsto_nhds_unique tendsto_const_nhds h, fun k h1 h2 ↦ absurd h1 (by omega)⟩
  | succ N ih =>
    have h1 : Tendsto (fun z ↦ (∑ k ∈ Finset.range (N + 2), a k * z ^ k) * z⁻¹ ^ (N + 1)) l
        (𝓝 0) := by
      simpa using h.mul (hinv.pow (N + 1))
    have h2 : Tendsto (fun z ↦ (∑ k ∈ Finset.range (N + 1), a k * z⁻¹ ^ (N + 1 - k)) + a (N + 1)) l
        (𝓝 (0 + a (N + 1))) := by
      refine Tendsto.add_const _ ?_
      rw [← Finset.sum_const_zero (s := Finset.range (N + 1))]
      refine tendsto_finsetSum _ fun k hk ↦ ?_
      have hk' : N + 1 - k ≠ 0 := by have := Finset.mem_range.1 hk; omega
      simpa [hk'] using (hinv.pow (N + 1 - k)).const_mul (a k)
    have h3 : a (N + 1) = 0 := by
      rw [← zero_add (a (N + 1))]
      refine tendsto_nhds_unique h2 (h1.congr' ?_)
      filter_upwards [h0] with z hz
      rw [Finset.sum_range_succ, add_mul, Finset.sum_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz,
        one_pow, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : N + 1 = k + (N + 1 - k) := by have := Finset.mem_range.1 hk; omega
      rw [mul_assoc]
      congr 1
      conv_lhs => rw [hk', pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]
    have h4 := ih (h.congr fun z ↦ by rw [Finset.sum_range_succ _ (N + 1), h3, zero_mul, add_zero])
    refine ⟨h4.1, fun k h5 h6 ↦ ?_⟩
    rcases Nat.lt_or_ge N k with h7 | h7
    · rw [show k = N + 1 by omega, h3]
    · exact h4.2 k h5 h7

/-- The first nonzero coefficient of an expansion as a limit. -/
theorem HasExpansion.tendsto_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {m : ℕ} {c : ℕ → E} {M : ℂ → E}
    (h : HasExpansion l (m + 1) c M) (hc : ∀ k < m, c k = 0) :
    Tendsto (fun z ↦ z ^ m • M z) l (𝓝 (c m)) := by
  have hn := tendsto_norm_cobounded_atTop.mono_left hl
  have h1 : (fun z ↦ z ^ m • M z - c m) =O[l] fun z ↦ ‖z‖⁻¹ := by
    have h2 : (fun z : ℂ ↦ z ^ m) =O[l] fun z ↦ ‖z‖ ^ m :=
      IsBigO.of_bound 1 (.of_forall fun z ↦ by simp)
    refine (h2.smul h).congr' ?_ ?_
    · filter_upwards [hn.eventually_gt_atTop 0] with z hz
      have h0 : z ≠ 0 := norm_pos_iff.1 hz
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
        rw [hc k (Finset.mem_range.1 hk), smul_zero], zero_add, smul_sub, smul_smul,
        mul_inv_cancel₀ (pow_ne_zero m h0), one_smul]
    · filter_upwards [hn.eventually_gt_atTop 0] with z hz
      rw [smul_eq_mul, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos hz m).ne', one_mul]
  exact tendsto_sub_nhds_zero_iff.1 (h1.trans_tendsto (tendsto_inv_atTop_zero.comp hn))

/-- If `P G = G' + G Q`, then `tr P² = tr Q² + 2 tr (G⁻¹ G' Q) + tr (G⁻¹ G')²`. -/
theorem trace_sq_of_gauge {m : Type*} [Fintype m] [DecidableEq m] {G G' P Q : Matrix m m ℂ}
    (hG : IsUnit G.det) (h : P * G = G' + G * Q) : (P * P).trace - (Q * Q).trace =
      2 * (G⁻¹ * G' * Q).trace + (G⁻¹ * G' * (G⁻¹ * G')).trace := by
  have h1 : G⁻¹ * P * G = G⁻¹ * G' + Q := by
    rw [Matrix.mul_assoc, h, Matrix.mul_add, ← Matrix.mul_assoc G⁻¹ G,
      Matrix.nonsing_inv_mul _ hG, Matrix.one_mul]
  have h2 : (P * P).trace = ((G⁻¹ * P * G) * (G⁻¹ * P * G)).trace := by
    have e : (G⁻¹ * P * G) * (G⁻¹ * P * G) = G⁻¹ * (P * P * G) := by
      rw [show G⁻¹ * P * G * (G⁻¹ * P * G) = G⁻¹ * P * (G * G⁻¹) * P * G by
        simp only [Matrix.mul_assoc], Matrix.mul_nonsing_inv _ hG]
      simp only [Matrix.mul_assoc, Matrix.one_mul]
    rw [e, Matrix.trace_mul_comm G⁻¹, Matrix.mul_assoc (P * P), Matrix.mul_nonsing_inv _ hG,
      Matrix.mul_one]
  rw [h2, h1, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_mul_comm Q]
  ring

/-- The first correction to `tr P²`: `z² (tr P² - tr Q²) / z ^ d → -2 tr (Ψ₁ K)`, where `K` is the
leading coefficient of `Q`. -/
theorem IsSqrtFamily.tendsto_trace_sq (h : IsSqrtFamily θ J p U (N + 3) Ψ C)
    (hD : IsSqrtData θ J p pz) (hU : IsOpen U) (hs : s ∈ U) {P : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {K : Matrix (Fin 2) (Fin 2) ℂ} {d : ℕ}
    (hP : ∀ ζ ∈ (rayJumpData θ J).contourᶜ, HasDerivAt (Ψ s) (P ζ * Ψ s ζ) ζ)
    (hK : Tendsto (fun z ↦ (z ^ d)⁻¹ • sqrtQ (p s z) (pz s z) z)
      (cobounded ℂ ⊓ 𝓟 (rayJumpData θ J).contourᶜ) (𝓝 K)) :
    Tendsto (fun z ↦ z ^ 2 * (z ^ d)⁻¹ * ((P z * P z).trace -
      (sqrtQ (p s z) (pz s z) z * sqrtQ (p s z) (pz s z) z).trace))
      (cobounded ℂ ⊓ 𝓟 (rayJumpData θ J).contourᶜ) (𝓝 (-2 * (C 1 s * K).trace)) := by
  have hR := hD.isLaxProblem hU
  have := hR.neBot hs
  have hl : cobounded ℂ ⊓ 𝓟 (rayJumpData θ J).contourᶜ ≤ cobounded ℂ := inf_le_left
  set l := cobounded ℂ ⊓ 𝓟 (rayJumpData θ J).contourᶜ with hldef
  set G := fun z ↦ Ψ s z * (sqrtGauge p s z)⁻¹ with hG
  have hG1 : Tendsto G l (𝓝 1) := h.tendsto_one hR hs
  have hGi : Tendsto (fun z ↦ (G z)⁻¹) l (𝓝 1) := by
    have h1 : Tendsto (fun z ↦ (G z).adjugate) l (𝓝 1) := by
      have h1 := (ModelRHP.differentiable_adjugate.continuous.tendsto _).comp hG1
      rwa [Matrix.adjugate_one] at h1
    refine h1.congr' ?_
    filter_upwards [hR.det_rightFactor, mem_inf_of_right (mem_principal_self _)] with z h2 h3
    have e : (G z).det = 1 := by
      have h4 : (sqrtGauge p s z).det = 1 := h2 s hs
      rw [hG, Matrix.det_mul, h.det_eq_one hR hs z h3, Matrix.det_nonsing_inv, h4,
        Ring.inverse_one, one_mul]
    rw [Matrix.inv_def, e, Ring.inverse_one, one_smul]
  have hG' : Tendsto (fun z ↦ z ^ 2 • deriv G z) l (𝓝 (-C 1 s)) := by
    have h1 := HasExpansion.tendsto_pow_smul hl (m := 2)
      ((h.expansion_z hR hs).mono (N' := 3) (by omega) hl) (by intro k hk; match k with
        | 0 => rfl
        | 1 => simp [derivCoeff])
    have e : derivCoeff (fun k ↦ C k s) 2 = -C 1 s := by simp [derivCoeff]
    rwa [e] at h1
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) l (𝓝 0) := tendsto_inv₀_cobounded.mono_left hl
  set Q := fun z ↦ sqrtQ (p s z) (pz s z) z with hQ
  have key : ∀ᶠ z in l, 2 * ((G z)⁻¹ * (z ^ 2 • deriv G z) * ((z ^ d)⁻¹ • Q z)).trace +
      z⁻¹ ^ (d + 2) * ((G z)⁻¹ * (z ^ 2 • deriv G z) * ((G z)⁻¹ * (z ^ 2 • deriv G z))).trace =
      z ^ 2 * (z ^ d)⁻¹ * ((P z * P z).trace - (Q z * Q z).trace) := by
    filter_upwards [hR.hasDerivAt, hR.det_rightFactor, mem_inf_of_right (mem_principal_self _),
      (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl] with z h1 h2 hz hz0
    have h0 : z ≠ 0 := norm_pos_iff.1 hz0
    have e : (G z).det = 1 := by
      have h4 : (sqrtGauge p s z).det = 1 := h2 s hs
      rw [hG, Matrix.det_mul, h.det_eq_one hR hs z hz, Matrix.det_nonsing_inv, h4,
        Ring.inverse_one, one_mul]
    have h3 : deriv G z = P z * G z - G z * Q z :=
      (hasDerivAt_mul_inv (hP z hz) (h1 s hs) (h2 s hs)).deriv
    rw [trace_sq_of_gauge (G := G z) (G' := deriv G z) (Q := Q z) (by rw [e]; exact isUnit_one)
      (by rw [h3, sub_add_cancel])]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [show z⁻¹ ^ (d + 2) = (z ^ d)⁻¹ * (z ^ 2)⁻¹ by rw [inv_pow, pow_add, mul_inv]]
    field_simp
  refine Tendsto.congr' key ?_
  have t1 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A.trace :=
    Continuous.matrix_trace continuous_id
  have h1 := (t1.tendsto _).comp ((hGi.mul hG').mul hK)
  have h2 := (t1.tendsto _).comp ((hGi.mul hG').mul (hGi.mul hG'))
  have h3 := (h1.const_mul 2).add ((hinv.pow (d + 2)).mul h2)
  have e : 2 * (1 * -C 1 s * K).trace + 0 ^ (d + 2) * (1 * -C 1 s * (1 * -C 1 s)).trace =
      -2 * (C 1 s * K).trace := by simp
  rw [e] at h3
  exact h3

end RiemannHilbert
