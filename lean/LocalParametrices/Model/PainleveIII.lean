module

public import LocalParametrices.Model.SqrtProblem
public import LocalParametrices.RiemannHilbert.EssentialForm

/-!
# The hard-edge Painlevé III (D₇) parametrix

The jumps are those of the Bessel problem, and `Ψ ~ ζ ^ (-σ₃/4) M exp (2 ζ ^ (1/2) σ₃)` at infinity.
At the origin, `Ψ = (Q + O(ζ)) exp (-s/(2ζ) σ₃) ζ ^ (β/2 σ₃) E k` in the `k`-th sector, with
constant matrices `E k`. The rays are listed by increasing angle, `-2π/3, 2π/3, π`, so that the
sectors `0, 1, 2` are `Ω₃, Ω₁, Ω₂`.

* `IsPIIIData α β E s`: consistency of this local form with the jumps.
* `isPIIIData_of_lower`, `isPIIIData_neg`, `isPIIIData_self`: two choices of the matrices `E k`, for
  `β = -α` and for `β = α`. In the first one, `E k` differs from the matrices `1, J₁, J₃⁻¹` in the
  literature by `[[0, 1], [-1, 0]]`, which exchanges the two exponentials.
* `piii_admissible`: determinant one and uniqueness, for every choice of the matrices `E k`.
* `piii_isLaxProblem`: the conditions for the Lax pair.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {α β s : ℂ} {E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}

/-- The angles of the rays `Σ₃, Σ₁, Σ₂`. -/
noncomputable def piiiAngle : Fin 3 → ℝ := ![-(2 * π / 3), 2 * π / 3, π]

theorem piiiAngle_sector : IsSectorAngles piiiAngle := by
  have := Real.pi_pos
  refine ⟨?_, ?_, rfl⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · change -(2 * π / 3) < 2 * π / 3; linarith
    · change 2 * π / 3 < π; linarith
  · change -π < -(2 * π / 3); linarith

/-- The jumps `J₃, J₁, J₂`. -/
noncomputable def piiiJump (α : ℂ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; -exp (-(I * π * α)), 1], !![1, 0; -exp (I * π * α), 1], !![0, -1; 1, 0]]

theorem det_piiiJump (k : Fin 3) : (piiiJump α k).det = 1 := by
  fin_cases k <;> simp [piiiJump, Matrix.det_fin_two]

/-- The local form `exp (-s/(2ζ) σ₃) ζ ^ (β/2 σ₃) E k`. -/
noncomputable def piiiForm (β : ℂ) (E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  essForm piiiAngle E ![β / 2, -(β / 2)] ![-(s / 2), s / 2]

/-- The local form is consistent with the jumps, up to exponentially small terms. -/
abbrev IsPIIIData (α β : ℂ) (E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : Prop :=
  IsEssForm piiiAngle (piiiJump α) E ![β / 2, -(β / 2)] ![-(s / 2), s / 2]

/-- The data are consistent for `re s > 0`, if the matrices `E k` absorb the jumps on `Σ₁` and `Σ₃`,
and the remaining jump on the negative axis is lower triangular. -/
theorem isPIIIData_of_lower {t : ℂ} (hs : 0 < s.re) (hE : ∀ k, (E k).det = 1)
    (h0 : E 0 * piiiJump α 0 = E 1) (h1 : E 1 * piiiJump α 1 = E 2)
    (h2 : E 2 * piiiJump α 2 = !![exp (-(I * π * β)), 0; t, exp (I * π * β)] * E 0) :
    IsPIIIData α β E s := by
  set q := exp (I * π * β) with hq
  have hq' : exp (-(I * π * β)) = q⁻¹ := exp_neg _
  have hq0 : q ≠ 0 := exp_ne_zero _
  have hΔ : (Matrix.diagonal fun i ↦ exp (-(2 * π * I * (![β / 2, -(β / 2)] : Fin 2 → ℂ) i))) =
      !![q⁻¹, 0; 0, q] := by
    rw [← hq', hq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  refine ⟨by simp, by simp, hE, ![1, 1, !![1, 0; t * q, 1]], ![1, 1, !![1, 0; t * q⁻¹, 1]],
    fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, fun k i j hij ↦ ?_⟩
  · fin_cases j
    · exact h0.trans (Matrix.one_mul _).symm
    · exact h1.trans (Matrix.one_mul _).symm
  · fin_cases j <;> rfl
  · rw [hΔ]
    refine h2.trans ?_
    rw [hq']
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq0]
  · rw [hΔ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq0]
    field_simp
  · fin_cases k
    · simp at hij
    · simp at hij
    · have h3 : i = 1 ∧ j = 0 := by
        change ((!![1, 0; t * q, 1] : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0 ∨
          ((!![1, 0; t * q⁻¹, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ - 1) i j ≠ 0 at hij
        rw [lower_inv] at hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      obtain ⟨rfl, rfl⟩ := h3
      change (conj (s / 2 - -(s / 2)) * exp ((π : ℝ) * I)).re < 0
      rw [sub_neg_eq_add, add_halves, exp_pi_mul_I, mul_neg_one, neg_re, conj_re]
      linarith

/-- The product of the jumps around the origin. -/
theorem piii_cyclic (α : ℂ) : piiiJump α 1 * piiiJump α 2 * piiiJump α 0 =
    !![exp (-(I * π * α)), -1; 0, exp (I * π * α)] := by
  have h : exp (I * π * α) * exp (-(I * π * α)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [piiiJump, h]

/-- The matrices `E k` which absorb the jumps on `Σ₁` and `Σ₃`. -/
noncomputable def piiiConn (α : ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![S * (piiiJump α 0)⁻¹, S, S * piiiJump α 1]

theorem isPIIIData_conn {t : ℂ} (hs : 0 < s.re) {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.det = 1)
    (h : S * !![exp (-(I * π * α)), -1; 0, exp (I * π * α)] =
      !![exp (-(I * π * β)), 0; t, exp (I * π * β)] * S) :
    IsPIIIData α β (piiiConn α S) s := by
  have hu : IsUnit (piiiJump α 0).det := by rw [det_piiiJump]; exact isUnit_one
  refine isPIIIData_of_lower (t := t) hs (fun k ↦ ?_) ?_ rfl ?_
  · fin_cases k <;> simp [piiiConn, hS, det_piiiJump, Matrix.det_nonsing_inv]
  · change S * (piiiJump α 0)⁻¹ * piiiJump α 0 = S
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  · change S * piiiJump α 1 * piiiJump α 2 = _ * (S * (piiiJump α 0)⁻¹)
    rw [← Matrix.mul_assoc, ← h, ← piii_cyclic]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- The choice in the literature: `β = -α`, and `E = S, S J₁, S J₃⁻¹` in `Ω₁, Ω₂, Ω₃`, where
`S = [[0, 1], [-1, 0]]` exchanges the two exponentials. -/
theorem isPIIIData_neg (α : ℂ) (hs : 0 < s.re) :
    IsPIIIData α (-α) (piiiConn α !![0, 1; -1, 0]) s := by
  refine isPIIIData_conn (t := 1) hs (by simp [Matrix.det_fin_two]) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- A choice of the matrices `E k` for `β = α`. -/
theorem isPIIIData_self (α : ℂ) (hs : 0 < s.re) :
    IsPIIIData α α (piiiConn α !![exp (I * π * α) - exp (-(I * π * α)), 1; -1, 0]) s := by
  refine isPIIIData_conn (t := 1) hs (by simp [Matrix.det_fin_two]) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-! ### The problem -/

/-- The rays and the jumps. -/
noncomputable abbrev piiiJumpData (α : ℂ) : JumpData (Fin 2) (Fin 3) :=
  rayJumpData piiiAngle (piiiJump α)

/-- **The hard-edge Painlevé III model problem.** -/
noncomputable def piiiRHP (α β : ℂ) (E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    ModelRHP (Fin 2) (Fin 3) where
  toJumpData := piiiJumpData α
  localBehavior Ψ := ∃ Q : Matrix (Fin 2) (Fin 2) ℂ, Q.det = 1 ∧
    (fun ζ ↦ Ψ ζ * (piiiForm β E s ζ)⁻¹ - Q) =O[𝓝[(piiiJumpData α).contourᶜ] 0] fun ζ ↦ ‖ζ‖
  leftFactor _ := 1
  rightFactor := sqrtGauge (fun _ _ ↦ -2) 0
  expansion _ := 1
  decay := 1

theorem piii_disjoint : Pairwise fun j k ↦
    Disjoint ((piiiJumpData α).ray j).carrier ((piiiJumpData α).ray k).carrier :=
  piiiAngle_sector.disjoint

theorem piii_basePoints : (piiiJumpData α).basePoints = {0} := basePoints_of_angles fun _ ↦ rfl

theorem piii_mem_slitPlane {ζ : ℂ} (hζ : ζ ∈ (piiiJumpData α).contourᶜ) : ζ ∈ slitPlane :=
  piiiAngle_sector.mem_slitPlane (fun _ ↦ rfl) hζ

theorem piii_zero_mem : (0 : ℂ) ∈ (piiiJumpData α).contour :=
  not_not.1 fun h ↦ slitPlane_ne_zero (piii_mem_slitPlane h) rfl

theorem piii_neBot : (𝓝[(piiiJumpData α).contourᶜ] (0 : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1
    (((piiiJumpData α).isPiecewiseLinear piii_disjoint).dense_compl 0)

theorem det_piiiForm (hE : ∀ k, (E k).det = 1) (ζ : ℂ) : (piiiForm β E s ζ).det = 1 := by
  classical
  rw [piiiForm, essForm, Matrix.det_mul, det_essGauge (by simp) (by simp), one_mul, sectorMat]
  split_ifs
  exacts [hE _, Matrix.det_one]

/-- **Determinant one and uniqueness.** -/
theorem piii_admissible (hE : ∀ k, (E k).det = 1) (s : ℂ) : (piiiRHP α β E s).Admissible := by
  refine .of_isBigO_one (F := piiiForm β E s) piii_disjoint piii_basePoints
    (fun k _ ↦ det_piiiJump k) (fun _ ↦ rfl) ?_ (fun _ ↦ rfl) one_pos (fun Ψ ⟨Q, _, hΨ⟩ ↦ ?_)
    (.of_forall (det_piiiForm hE))
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
    exact det_sqrtGauge (slitPlane_ne_zero (piii_mem_slitPlane hζ))
  · have h1 : (fun ζ : ℂ ↦ ‖ζ‖) =O[𝓝[(piiiJumpData α).contourᶜ] 0] fun _ ↦ (1 : ℝ) :=
      ((continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    exact ((hΨ.trans h1).add (isBigO_const_const Q one_ne_zero _)).congr_left fun ζ ↦
      sub_add_cancel _ _

/-- `exp (-c w ^ (1/2))` decays faster than any power along a ray other than the negative axis. -/
theorem isBigO_exp_sqrt {φ : ℝ} (hφ : φ ∈ Ioo (-π) π) {κ : ℝ} (hκ : 0 < κ) (M : ℝ) :
    (fun w : ℂ ↦ exp (-κ * w ^ (1 / 2 : ℂ))) =O[cobounded ℂ ⊓
      𝓟 (thickening (2 * 1) (Ray.ofAngle φ).carrier)] fun w ↦ ‖w‖ ^ M := by
  set l := cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle φ).carrier)
  have hn : Tendsto (fun w : ℂ ↦ ‖w‖) l atTop := tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have h1 : arg (exp (φ * I)) = φ := by
    rw [arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨hφ.1, by linarith [hφ.2]⟩
  have hsl : (Ray.ofAngle φ).dir ∈ slitPlane := by
    rw [Ray.dir_ofAngle]
    exact mem_slitPlane_iff_arg.2 ⟨by rw [h1]; exact hφ.2.ne, exp_ne_zero _⟩
  have hpow : ((Ray.ofAngle φ).dir ^ ((1 / 2 : ℝ) : ℂ)).re = Real.cos (φ / 2) := by
    have h2 : log (exp (φ * I)) = φ * I := by
      rw [log_exp] <;> simp [hφ.1, hφ.2.le]
    rw [Ray.dir_ofAngle, cpow_def_of_ne_zero (exp_ne_zero _), h2,
      show φ * I * ((1 / 2 : ℝ) : ℂ) = (φ / 2 : ℝ) * I by push_cast; ring, exp_ofReal_mul_I_re]
  have hcos : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have h3 := ((continuous_re.tendsto _).comp
    (Ray.tendsto_cpow_div (Ray.base_ofAngle φ) 1 hsl (1 / 2))).eventually
    (lt_mem_nhds (show Real.cos (φ / 2) / 2 < _ by rw [hpow]; linarith))
  set ε := κ * (Real.cos (φ / 2) / 2)
  have hε : 0 < ε := by positivity
  have h4 : (fun w : ℂ ↦ exp (-κ * w ^ (1 / 2 : ℂ))) =O[l]
      fun w ↦ Real.exp (-ε * ‖w‖ ^ (1 / 2 : ℝ)) := by
    refine .of_bound 1 ?_
    filter_upwards [h3, hn.eventually_gt_atTop 0] with w hw hw0
    have hp : 0 < ‖w‖ ^ (1 / 2 : ℝ) := by positivity
    rw [Function.comp_apply, div_ofReal_re, lt_div_iff₀ hp] at hw
    push_cast at hw
    rw [norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    refine Real.exp_le_exp.2 ?_
    rw [← ofReal_neg, re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left hw.le hκ.le
    simp only [ε]
    linarith
  refine h4.trans ((((isLittleO_exp_neg_mul_rpow_atTop hε (2 * M)).comp_tendsto
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hn)).isBigO).congr'
      (.of_forall fun _ ↦ rfl) ?_)
  filter_upwards with w
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul (norm_nonneg w)]
  congr 1; ring

/-- The conditions for the Lax pair, at infinity. -/
theorem piii_isLaxProblem (hE : ∀ k, (E k).det = 1) {U : Set ℂ} (hU : IsOpen U) :
    IsLaxProblem (piiiRHP α β E) (piiiJumpData α) (piiiJump α) U (fun _ ζ ↦ sqrtQ (-2) 0 ζ)
      fun _ ζ ↦ sqrtQs 0 ζ := by
  have hπ := Real.pi_pos
  refine isLaxProblem_sqrtGauge (p := fun _ _ ↦ -2) (pz := fun _ _ ↦ 0) (ps := fun _ _ ↦ 0)
    piiiAngle_sector (fun _ ↦ rfl) hU (fun _ ↦ rfl) (fun s _ ↦ piii_admissible hE s)
    (fun _ _ ↦ rfl) det_piiiJump (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ ↦ hasDerivAt_const _ _) continuous_const rfl
    fun s _ k i j hij M ↦ ?_
  have h1 : i = 1 ∧ j = 0 ∧ piiiAngle k.castSucc ∈ Ioo (-π) π := by
    fin_cases k
    · change ((!![1, 0; -exp (-(I * π * α)), 1] : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0 ∨
        ((!![1, 0; -exp (-(I * π * α)), 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ - 1) i j ≠ 0 at hij
      have h2 : -(2 * π / 3) ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
      rw [lower_inv] at hij
      have h3 : i = 1 ∧ j = 0 := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
      exact ⟨h3.1, h3.2, h2⟩
    · change ((!![1, 0; -exp (I * π * α), 1] : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0 ∨
        ((!![1, 0; -exp (I * π * α), 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ - 1) i j ≠ 0 at hij
      have h2 : 2 * π / 3 ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
      rw [lower_inv] at hij
      have h3 : i = 1 ∧ j = 0 := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
      exact ⟨h3.1, h3.2, h2⟩
  obtain ⟨rfl, rfl, h2⟩ := h1
  refine (isBigO_exp_sqrt h2 (by norm_num : (0 : ℝ) < 4) M).congr_left fun w ↦ ?_
  congr 1
  change _ = (1 - -1 : ℂ) * (w ^ (1 / 2 : ℂ) * -2)
  push_cast; ring

end RiemannHilbert
