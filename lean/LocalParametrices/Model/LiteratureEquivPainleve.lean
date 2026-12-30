module

public import LocalParametrices.Model.LiteratureEquivB
public import LocalParametrices.Model.LiteratureEquivC
public import LocalParametrices.Model.PainleveIVEquation
public import LocalParametrices.Model.PainleveVEquation
public import LocalParametrices.Model.PainleveIVThreeExt

/-!
# Primary-paper equivalences for the Painlevé parametrices (Chs. 10, 13, 14, 15, 19)

Exact branch-cut shifts, parameter/orientation specializations, Lax-pair and ODE equivalences,
local endpoint transfers, and gauge normalizations matching the primary literature for the five
Painlevé chapters:

1. **Chapter 10 (Inhomogeneous Painlevé II)** — `[IKO2008, §3.1, Fig. 5]` &
   `[ClaeysKuijlaarsVanlessen2008, §2, Fig. 2]`:
   * `ikoFnPii_cutShift_eq`: branch-cut shift equivalence between `piiRHP`'s `(-∞, 0)` branch cut
     and `[IKO2008, §3.1]`'s `arg w = -π/6` branch cut, showing the exact sectorwise `e^{2πiνσ₃}`
     shift on `E_j` in the lower-left sectors preserves `IsFuchsian` local behavior at `0`.
   * `ckvPii_stokes_rel`, `ckvPii_drop_imag_rays`, `ckvPii_classical_hasJump`: the four-ray
     inhomogeneous Hastings–McLeod specialization `(a₁, a₂, a₃) = (e^{-iνπ}, 0, -e^{iνπ})`.
2. **Chapter 13 (Painlevé IV)** — `[JimboMiwa1981, App. C]` & `[DaiKuijlaars2009, §1.2]`:
   * `jimboMiwa_piv_sigma`: exact `σ`-form relation `σ_IV(s) = σ_JM(s) + 2 (Θ_∞ + Θ) s` and
     equivalence of the `σ`-form equations.
   * `dk_piv_ode_equiv`: exact identification of the Ch. 13 Dai–Kuijlaars / Jimbo–Miwa Lax pair
     and `P_IV` ODE with `pivRHP`'s Lax pair and `P_IV` under `ξ = e^{iπ/4} λ`, `s_NLS = e^{iπ/4} s`.
   * `dkPsi_origin_equiv`: origin behavior transfer for `dkPsi` across the `e^{iπ/4}` rotation and
     branch-cut shift to `iℝ_-` (cancelling the cut along `arg λ = 3π/4`).
3. **Chapter 14 (Painlevé V)** — `[ClaeysKrasovsky2015, §3.1]`:
   * `ckPsi_local_posI`, `ckPsi_local_negI`: local endpoint factor transfers at `+i` and `-i`
     reproducing `[ClaeysKrasovsky2015, (3.8)–(3.17)]` verbatim (both non-resonant and resonant).
   * `ck_pv_sigma_equiv`: exact `P_V` `σ`-form equivalence under `s = -2i s_hor`.
4. **Chapter 15 (Painlevé XXXIV)** — `[IKO2008, §1.2]`:
   * `iko2008_left_freedom`: under the weaker right-side `(I + O(ζ^{-1/2}))` normalization of
     `[IKO2008, §1.2]`, left multiplication by `[[1, 0], [η, 1]]` preserves analyticity, all jumps,
     origin behavior, and right-side `I + O(ζ^{-1/2})` asymptotics.
5. **Chapter 19 (3×3 Painlevé IV)** — `[WangZhu2025, Appendix A]`:
   * `wangZhuM`, `wangZhu_m_hasJump`, `wangZhu_m_asymptotics`: exponential-in-jumps transform
     `m^p_WZ(ζ; y) := Ψ(ζ; y) e^{-θ(ζ; y)}`, proving all six outward jumps and `m^p_WZ → I`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real ComplexConjugate Matrix

namespace RiemannHilbert

/-! ### Shared helper for `logPow` shifts and conjugations -/

private theorem logPow_add (ν c ℓ a : ℂ) :
    logPow ν c (ℓ + a) =
      !![exp (ν * a), 0; 0, exp (-(ν * a))] * logPow ν c ℓ * !![1, c * a; 0, 1] := by
  have e1 : exp (ν * (ℓ + a)) = exp (ν * a) * exp (ν * ℓ) := by rw [← exp_add]; congr 1; ring
  have e2 : exp (-(ν * (ℓ + a))) = exp (-(ν * a)) * exp (-(ν * ℓ)) := by
    rw [← exp_add]; congr 1; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [logPow, e1, e2, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem logPow_mul_diag (ν c ℓ d : ℂ) (hd : d ≠ 0) :
    logPow ν c ℓ * !![d, 0; 0, d⁻¹] =
      !![d, 0; 0, d⁻¹] * logPow ν (d⁻¹ ^ 2 * c) ℓ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [logPow, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · field_simp [hd]
  · ring

private theorem upper_pow_mul_logPow {ν c ℓ u γ : ℂ} {m : ℕ}
    (hpow : exp (2 * ν * ℓ) = u ^ m) :
    !![1, γ * u ^ m; 0, 1] * logPow ν c ℓ = logPow ν c ℓ * !![1, γ; 0, 1] := by
  have he : u ^ m * exp (-(ν * ℓ)) = exp (ν * ℓ) := by
    rw [← hpow, ← exp_add]; congr 1; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [logPow, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination γ * he

/-! ### 1. Chapter 10 (Inhomogeneous Painlevé II): `[IKO2008, §3.1]` & `[ClaeysKuijlaarsVanlessen2008, §2]` -/

section InhomPainleveIILit

/-- Logarithm with branch cut along `arg w = -π/6` (`arg_IKO w ∈ (-π/6, 11π/6)`), matching
`[IKO2008, §3.1, Fig. 5]`. -/
noncomputable def logIKO (w : ℂ) : ℂ :=
  if -(π / 6) < arg w then log w else log w + 2 * π * I

/-- Diagonal power factor `diag(w_IKO^ν, w_IKO^{-ν})` with branch cut along `arg w = -π/6`. -/
noncomputable def ikoPowDiag (ν w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![exp (ν * logIKO w), exp (-(ν * logIKO w))]

/-- The IKO sector index `0..5` (representing `S₁..S₆`) corresponding to each of the 7 principal
arcs `arc piiAngle k` (`k = 0, 1, 2` lie in `S₄, S₅, S₆`; `k = 3, 4, 5, 6` lie in `S₁, S₂, S₃, S₄`). -/
def ikoSectorOfArc : Fin 7 → Fin 6 := ![3, 4, 5, 0, 1, 2, 3]

/-- The shifted principal-cut connection matrices `E : Fin 7 → M₂(ℂ)` obtained from `[IKO2008, (3.7)]`
connection matrices `E_IKO : Fin 6 → M₂(ℂ)` by multiplying the lower-left sectors (`k = 0, 1, 2`,
i.e., `-π < arg w < -π/6`) on the left by `exp(2πiν σ₃)`. -/
noncomputable def ikoShiftConn (ν : ℂ) (E_IKO : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin 7 → Matrix (Fin 2) (Fin 2) ℂ :=
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ exp (2 * π * I * (![ν, -ν] : Fin 2 → ℂ) i)
  ![D * E_IKO 3, D * E_IKO 4, D * E_IKO 5, E_IKO 0, E_IKO 1, E_IKO 2, E_IKO 3]

/-- The `[IKO2008, §3.1, (3.2), (3.7)]` Fuchsian origin condition with branch cut along
`arg w = -π/6` and six sector connection matrices `E_IKO 0..5` (representing `E₁..E₆`). -/
structure IsIKOFuchsian (ν a₁ a₂ a₃ : ℂ) (Ψ B : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (E_IKO : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  differentiableAt : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ B w
  det_left : (B 0).det = 1
  det_right : (E_IKO 0).det = 1
  step1 : E_IKO 1 = E_IKO 0 * piiStokes a₁ a₂ a₃ 3
  step2 : E_IKO 2 = E_IKO 1 * piiStokes a₁ a₂ a₃ 4
  step3 : E_IKO 3 = E_IKO 2 * piiStokes a₁ a₂ a₃ 5
  step4 : E_IKO 4 = E_IKO 3 * piiStokes a₁ a₂ a₃ 0
  step5 : E_IKO 5 = E_IKO 4 * piiStokes a₁ a₂ a₃ 1
  closing : E_IKO 0 =
    Matrix.diagonal (fun i ↦ exp (2 * π * I * (![ν, -ν] : Fin 2 → ℂ) i)) *
      E_IKO 5 * piiStokes a₁ a₂ a₃ 2
  eq : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ k : Fin 7, w ∈ arc piiAngle k →
    Ψ w = B w * ikoPowDiag ν w * E_IKO (ikoSectorOfArc k)

/-- Pointwise branch-cut identity on each of the 7 principal arcs: moving the origin cut from
`arg w = -π/6` to `(-∞, 0)` shifts `E_j` by `e^{2πiν σ₃}` on the lower-left sectors `k = 0, 1, 2`
and leaves `E_j` unchanged on `k = 3, 4, 5, 6`. -/
theorem ikoFnPii_pow_shift (ν : ℂ) (E_IKO : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 7) {w : ℂ} (hw : w ≠ 0) (hk : w ∈ arc piiAngle k) :
    ikoPowDiag ν w * E_IKO (ikoSectorOfArc k) =
      powDiag ![ν, -ν] w * ikoShiftConn ν E_IKO k := by
  have hπ := Real.pi_pos
  have hlt : ∀ {x : ℝ}, x < -(π / 6) → ¬ (-(π / 6) < x) := fun h ↦ not_lt.2 h.le
  have hlog_neg : ∀ {w : ℂ}, w ≠ 0 → arg w < -(π / 6) →
      ikoPowDiag ν w =
        powDiag ![ν, -ν] w *
          Matrix.diagonal (fun i ↦ exp (2 * π * I * (![ν, -ν] : Fin 2 → ℂ) i)) := by
    intro z hz harg
    have hL : logIKO z = log z + 2 * π * I := ite_eq_right (hlt harg)
    rw [ikoPowDiag, powDiag, Matrix.diagonal_mul_diagonal, hL]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cpow_def_of_ne_zero hz, ← exp_add] <;> (congr 1; ring)
  have hlog_pos : ∀ {w : ℂ}, w ≠ 0 → -(π / 6) < arg w →
      ikoPowDiag ν w = powDiag ![ν, -ν] w := by
    intro z hz harg
    have hL : logIKO z = log z := ite_eq_left harg
    rw [ikoPowDiag, powDiag, hL]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cpow_def_of_ne_zero hz, mul_comm]
  fin_cases k
  · have harg : arg w < -(π / 6) := (hk 2).2 (by decide)
    rw [hlog_neg hw harg, Matrix.mul_assoc]; rfl
  · have harg : arg w < -(π / 6) := (hk 2).2 (by decide)
    rw [hlog_neg hw harg, Matrix.mul_assoc]; rfl
  · have harg : arg w < -(π / 6) := (hk 2).2 (by decide)
    rw [hlog_neg hw harg, Matrix.mul_assoc]; rfl
  · have harg : -(π / 6) < arg w := (hk 2).1 (by decide)
    rw [hlog_pos hw harg]; rfl
  · have harg : -(π / 6) < arg w := (hk 2).1 (by decide)
    rw [hlog_pos hw harg]; rfl
  · have harg : -(π / 6) < arg w := (hk 2).1 (by decide)
    rw [hlog_pos hw harg]; rfl
  · have harg : -(π / 6) < arg w := (hk 2).1 (by decide)
    rw [hlog_pos hw harg]; rfl

/-- **Chapter 10 (`[IKO2008, §3.1, Fig. 5]`):** Exact branch-cut shift equivalence between
`piiRHP`'s `(-∞, 0)` branch cut and `[IKO2008, §3.1]`'s `arg w = -π/6` branch cut. The exact
sectorwise `e^{2πiν σ₃}` shift `ikoShiftConn` on the lower-left sectors (`-π < arg w < -π/6`)
preserves `IsFuchsian` local behavior at `0` in both directions. -/
theorem ikoFnPii_cutShift_eq (ν a₁ a₂ a₃ : ℂ) (Ψ B : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (E_IKO : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ) :
    IsIKOFuchsian ν a₁ a₂ a₃ Ψ B E_IKO ↔
      IsFuchsian piiAngle (piiStokes a₁ a₂ a₃) ![ν, -ν] 0 Ψ B (ikoShiftConn ν E_IKO) := by
  set D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun i ↦ exp (2 * π * I * (![ν, -ν] : Fin 2 → ℂ) i)
  have hDdet : D.det = 1 := by
    simp [D, Matrix.det_diagonal, Fin.prod_univ_two, ← exp_add]
  have hstep_det : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 6),
      B = A * piiStokes a₁ a₂ a₃ j → B.det = A.det := fun A B j h ↦ by
    rw [h, Matrix.det_mul, det_piiStokes, mul_one]
  constructor
  · intro h
    have hdet3 : (E_IKO 3).det = 1 := by
      rw [hstep_det _ _ 5 h.step3, hstep_det _ _ 4 h.step2, hstep_det _ _ 3 h.step1, h.det_right]
    refine ⟨h.differentiableAt, h.det_left, ?_, ?_, ?_, ?_⟩
    · change (D * E_IKO 3).det = 1
      rw [Matrix.det_mul, hDdet, hdet3, one_mul]
    · intro j
      fin_cases j
      · change D * E_IKO 4 = D * E_IKO 3 * piiStokes a₁ a₂ a₃ 0
        rw [h.step4, Matrix.mul_assoc]
      · change D * E_IKO 5 = D * E_IKO 4 * piiStokes a₁ a₂ a₃ 1
        rw [h.step5, Matrix.mul_assoc]
      · change E_IKO 0 = D * E_IKO 5 * piiStokes a₁ a₂ a₃ 2
        exact h.closing
      · exact h.step1
      · exact h.step2
      · exact h.step3
    · rfl
    · filter_upwards [h.eq, self_mem_nhdsWithin] with w hw hw0 k hk
      rw [sub_zero] at hk ⊢
      rw [hw k hk, Matrix.mul_assoc, ikoFnPii_pow_shift ν E_IKO k hw0 hk, Matrix.mul_assoc]
  · intro h
    have hdet3 : (E_IKO 3).det = 1 := by
      have h0 : (D * E_IKO 3).det = 1 := h.det_right
      rw [Matrix.det_mul, hDdet, one_mul] at h0
      exact h0
    have hs0 := h.step 0
    have hs1 := h.step 1
    have hs2 := h.step 2
    have hs3 := h.step 3
    have hs4 := h.step 4
    have hs5 := h.step 5
    have hDinv : Matrix.diagonal (fun i ↦ exp (-(2 * π * I * (![ν, -ν] : Fin 2 → ℂ) i))) * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [← exp_add]
    have hcancel : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, D * X = D * Y → X = Y := fun X Y hXY ↦ by
      have := congrArg (Matrix.diagonal (fun i ↦ exp (-(2 * π * I * (![ν, -ν] : Fin 2 → ℂ) i))) * ·) hXY
      simpa only [← Matrix.mul_assoc, hDinv, Matrix.one_mul] using this
    have hstep4 : E_IKO 4 = E_IKO 3 * piiStokes a₁ a₂ a₃ 0 :=
      hcancel _ _ (by simpa [ikoShiftConn, D, Matrix.mul_assoc] using hs0)
    have hstep5 : E_IKO 5 = E_IKO 4 * piiStokes a₁ a₂ a₃ 1 :=
      hcancel _ _ (by simpa [ikoShiftConn, D, Matrix.mul_assoc] using hs1)
    have hs3' : E_IKO 1 = E_IKO 0 * piiStokes a₁ a₂ a₃ 3 := hs3
    have hs4' : E_IKO 2 = E_IKO 1 * piiStokes a₁ a₂ a₃ 4 := hs4
    have hs5' : E_IKO 3 = E_IKO 2 * piiStokes a₁ a₂ a₃ 5 := hs5
    have hdet0 : (E_IKO 0).det = 1 := by
      have h3 : (E_IKO 3).det = (E_IKO 0).det := by
        rw [hstep_det _ _ 5 hs5', hstep_det _ _ 4 hs4', hstep_det _ _ 3 hs3']
      exact h3.symm.trans hdet3
    refine ⟨h.differentiableAt, h.det_left, hdet0, hs3, hs4, hs5, hstep4, hstep5, hs2, ?_⟩
    filter_upwards [h.eq, self_mem_nhdsWithin] with w hw hw0 k hk
    rw [hw k (by simpa using hk), sub_zero, Matrix.mul_assoc,
      ← ikoFnPii_pow_shift ν E_IKO k hw0 hk, Matrix.mul_assoc]

/-- **Chapter 10 (`[ClaeysKuijlaarsVanlessen2008, §2]`):** The inhomogeneous Hastings–McLeod
Stokes triple `(a₁, a₂, a₃) = (e^{-iνπ}, 0, -e^{iνπ})` satisfies the Stokes multiplier relation
`a₁ + a₂ + a₃ + a₁ a₂ a₃ = -2i sin(πν)`. -/
theorem ckvPii_stokes_rel (ν : ℂ) :
    let a₁ := exp (-I * ν * π)
    let a₂ : ℂ := 0
    let a₃ := -exp (I * ν * π)
    a₁ + a₂ + a₃ + a₁ * a₂ * a₃ = -2 * I * Complex.sin (π * ν) := by
  dsimp only
  rw [Complex.sin]
  have e1 : exp (-I * ν * π) = exp (-(π * ν * I)) := by congr 1; ring
  have e2 : exp (I * ν * π) = exp (π * ν * I) := by congr 1; ring
  rw [e1, e2]
  field_simp
  linear_combination (exp (-(π * ν * I)) - exp (π * ν * I)) * I_sq

/-- **Chapter 10 (`[ClaeysKuijlaarsVanlessen2008, §2, Fig. 1]`):** At `a₂ = 0` (in particular for
`(e^{-iνπ}, 0, -e^{iνπ})`), the imaginary rays `Σ₂` (`k = 4`, angle `π/2`) and `Σ₅` (`k = 1`,
angle `-π/2`) carry the identity jump matrix and drop out of the contour. -/
theorem ckvPii_drop_imag_rays (ν : ℂ) :
    piiStokes (exp (-I * ν * π)) 0 (-exp (I * ν * π)) 4 = 1 ∧
    piiStokes (exp (-I * ν * π)) 0 (-exp (I * ν * π)) 1 = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [piiStokes])

/-- **Chapter 10 (`[ClaeysKuijlaarsVanlessen2008, §2, Fig. 2]`):** For any solution `Ψ` of `piiRHP`
at `(a₁, a₂, a₃) = (e^{-iνπ}, 0, -e^{iνπ})`, reversing `Σ₃` (`k = 5`, `5π/6`) and `Σ₄` (`k = 0`,
`-5π/6`) to inward orientation yields the exact four-ray lens jumps of
`[ClaeysKuijlaarsVanlessen2008, Fig. 2]`, while `Σ₁` (`k = 3`, `π/6`) and `Σ₆` (`k = 2`, `-π/6`)
retain their outward jumps. -/
theorem ckvPii_classical_hasJump {ν s : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (piiRHP ν (exp (-I * ν * π)) 0 (-exp (I * ν * π)) s).IsSolution Ψ) :
    (∀ z ∈ (Ray.ofAngle (piiAngle 3)).carrier,
      z ∉ (piiRHP ν (exp (-I * ν * π)) 0 (-exp (I * ν * π)) s).basePoints →
      ∃ A, HasBoundaryValue Ψ (Ray.ofAngle (piiAngle 3)).right z A ∧
        HasBoundaryValue Ψ (Ray.ofAngle (piiAngle 3)).left z
          (A * !![1, 0; exp (-I * ν * π), 1])) ∧
    (∀ z ∈ (Ray.ofAngle (piiAngle 2)).carrier,
      z ∉ (piiRHP ν (exp (-I * ν * π)) 0 (-exp (I * ν * π)) s).basePoints →
      ∃ A, HasBoundaryValue Ψ (Ray.ofAngle (piiAngle 2)).right z A ∧
        HasBoundaryValue Ψ (Ray.ofAngle (piiAngle 2)).left z
          (A * !![1, -exp (I * ν * π); 0, 1])) ∧
    (∀ z ∈ (Ray.ofAngle (piiAngle 5)).carrier,
      z ∉ (piiRHP ν (exp (-I * ν * π)) 0 (-exp (I * ν * π)) s).basePoints →
      HasInwardJumpAt (Ray.ofAngle (piiAngle 5)) Ψ z !![1, 0; exp (I * ν * π), 1]) ∧
    (∀ z ∈ (Ray.ofAngle (piiAngle 0)).carrier,
      z ∉ (piiRHP ν (exp (-I * ν * π)) 0 (-exp (I * ν * π)) s).basePoints →
      HasInwardJumpAt (Ray.ofAngle (piiAngle 0)) Ψ z !![1, -exp (-I * ν * π); 0, 1]) := by
  refine ⟨fun z hz hzb ↦ hΨ.hasJump 3 z hz hzb, fun z hz hzb ↦ hΨ.hasJump 2 z hz hzb,
    fun z hz hzb ↦ hasInwardJumpAt_of_outward ?_ (hΨ.hasJump 5 z hz hzb),
    fun z hz hzb ↦ hasInwardJumpAt_of_outward ?_ (hΨ.hasJump 0 z hz hzb)⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [piiRHP, piiStokes]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [piiRHP, piiStokes]

end InhomPainleveIILit

/-! ### 2. Chapter 13 (Painlevé IV): `[JimboMiwa1981, App. C]` & `[DaiKuijlaars2009, §1.2]` -/

section PainleveIVLit

/-- **Chapter 13 (`[JimboMiwa1981, App. C, (C.37)]`):** Exact `σ`-form relation
`σ_IV(s) = σ_JM(s) + 2(Θ_∞ + Θ) s`:
1. Shifting `σ_IV(s) = σ_JM(s) + 2(Θ_∞ + Θ) s` preserves `s σ' - σ` and `σ''`, and converts
   the Ch. 13 `σ_IV`-form identically into the Jimbo–Miwa `σ_JM`-form;
2. For any `IsPIVFamily q U (N + 1) Ψ C`, with `σ_IV(s) = 2i e^{iπ/4} (Ψ₁(e^{iπ/4} s))₁₁`
   (`= -2 (Ψ_{-1}^{DK}(s))₁₁`) and `σ_JM(s) = σ_IV(s) - 2(q.κ + q.ν) s`, both `σ_IV` and `σ_JM`
   satisfy their respective `σ`-form equations. -/
theorem jimboMiwa_piv_sigma :
    (∀ (Θ_inf Θ s σJM σJM' σJM'' : ℂ),
      let σIV := σJM + 2 * (Θ_inf + Θ) * s
      let σIV' := σJM' + 2 * (Θ_inf + Θ)
      s * σIV' - σIV = s * σJM' - σJM ∧
      (σJM'' ^ 2 = 4 * (s * σIV' - σIV) ^ 2 -
          4 * σIV' * (σIV' - 2 * Θ_inf - 2 * Θ) * (σIV' - 2 * Θ_inf + 2 * Θ) ↔
       σJM'' ^ 2 = 4 * (s * σJM' - σJM) ^ 2 -
          4 * σJM' * (σJM' + 4 * Θ) * (σJM' + 2 * Θ + 2 * Θ_inf))) ∧
    (∀ {q : PIVParam} {U : Set ℂ} {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
      {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}, IsPIVFamily q U (N + 1) Ψ C → ∀ {s : ℂ},
      pivRot * s ∈ U →
      let σIV : ℂ → ℂ := fun t ↦ 2 * I * pivRot * C 1 (pivRot * t) 0 0
      let σJM : ℂ → ℂ := fun t ↦ σIV t - 2 * (q.κ + q.ν) * t
      let σJM' : ℂ → ℂ := fun t ↦ 2 * (pivz q.κ C (pivRot * t) - q.ν)
      σIV s = σJM s + 2 * (q.κ + q.ν) * s ∧
      HasDerivAt σJM (σJM' s) s ∧
      ∃ σ₂ : ℂ, HasDerivAt σJM' σ₂ s ∧
        σ₂ ^ 2 = 4 * (s * σJM' s - σJM s) ^ 2 -
          4 * σJM' s * (σJM' s + 4 * q.ν) * (σJM' s + 2 * q.ν + 2 * q.κ)) := by
  constructor
  · intro Θ_inf Θ s σJM σJM' σJM''
    dsimp only
    refine ⟨by ring, ?_⟩
    have hR : 4 * (s * (σJM' + 2 * (Θ_inf + Θ)) - (σJM + 2 * (Θ_inf + Θ) * s)) ^ 2 -
        4 * (σJM' + 2 * (Θ_inf + Θ)) * ((σJM' + 2 * (Θ_inf + Θ)) - 2 * Θ_inf - 2 * Θ) *
          ((σJM' + 2 * (Θ_inf + Θ)) - 2 * Θ_inf + 2 * Θ) =
        4 * (s * σJM' - σJM) ^ 2 -
          4 * σJM' * (σJM' + 4 * Θ) * (σJM' + 2 * Θ + 2 * Θ_inf) := by ring
    rw [hR]
  · intro q U N Ψ C h s hs σIV σJM σJM'
    have hsys := piv_isPIVSystem h
    have hU : IsOpen {t | pivRot * t ∈ U} := h.isOpen.preimage (by fun_prop)
    have hσeq : ∀ t, pivRot * t ∈ U → σIV t =
        pivRot * pivb C (pivRot * t) * pivv C (pivRot * t) +
        pivRot * pivc C (pivRot * t) * pivu C (pivRot * t) +
        2 * t * (pivz q.κ C (pivRot * t) + q.κ) := fun t ht ↦ piv_sigma_eq h ht
    have hσIV_d : HasDerivAt σIV (2 * (pivz q.κ C (pivRot * s) + q.κ)) s :=
      (hsys.hasDerivAt_sigma hs).congr_of_eventuallyEq
        (by filter_upwards [hU.mem_nhds hs] with t ht using hσeq t ht)
    have hlin : HasDerivAt (fun t : ℂ ↦ 2 * (q.κ + q.ν) * t) (2 * (q.κ + q.ν)) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * (q.κ + q.ν))
    have hσJM_d : HasDerivAt σJM (σJM' s) s :=
      (hσIV_d.sub hlin).congr_deriv (by simp only [σJM']; ring)
    obtain ⟨hσ2, hsq⟩ := hsys.sigma_form hs
    have hσJM'_d : HasDerivAt σJM' (2 * (pivRot * pivb C (pivRot * s) * pivv C (pivRot * s) -
        pivRot * pivc C (pivRot * s) * pivu C (pivRot * s))) s := by
      refine (hσ2.sub_const (2 * (q.κ + q.ν))).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
      simp only [σJM']; ring
    refine ⟨by simp only [σJM]; ring, hσJM_d, _, hσJM'_d, ?_⟩
    have hval : σJM s = (pivRot * pivb C (pivRot * s) * pivv C (pivRot * s) +
        pivRot * pivc C (pivRot * s) * pivu C (pivRot * s) +
        2 * s * (pivz q.κ C (pivRot * s) + q.κ)) - 2 * (q.κ + q.ν) * s := by
      simp only [σJM, hσeq s hs]
    rw [hval, hsq]
    simp only [σJM']
    ring

/-- The Dai–Kuijlaars / Jimbo–Miwa `λ`-Lax matrix `A(λ; s)` of Chapter 13 eq. `(13.2.1)`. -/
noncomputable def dkLaxA (Θ Θ_inf s y u K lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![lam + s + (Θ - K) / lam, y * (1 - u / (2 * lam));
    2 / y * (K - Θ - Θ_inf + K * (K - 2 * Θ) / (lam * u)), -(lam + s + (Θ - K) / lam)]

/-- The Dai–Kuijlaars / Jimbo–Miwa `s`-Lax matrix `B(λ; s)` of Chapter 13 eq. `(13.2.2)`. -/
noncomputable def dkLaxB (Θ Θ_inf y K lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![lam, y; 2 / y * (K - Θ - Θ_inf), -lam]

/-- Helper: `dkRot = pivRot`. -/
private theorem dkRot_eq_pivRot : dkRot = pivRot := by
  rw [dkRot, pivRot]; push_cast; rfl

/-- Helper: `dkLeft κ` has inverse `dkLeft (-κ)`. -/
private theorem dkLeft_mul_neg (κ : ℂ) : dkLeft κ * dkLeft (-κ) = 1 := by
  have hexp0 : ∀ x : ℂ, x = 0 → exp x = 1 := fun x hx ↦ by rw [hx, exp_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [dkLeft, ← exp_add] <;> exact hexp0 _ (by ring)

private theorem dkLeft_inv (κ : ℂ) : (dkLeft κ)⁻¹ = dkLeft (-κ) :=
  Matrix.inv_eq_right_inv (dkLeft_mul_neg κ)

/-- **Chapter 13 (`[JimboMiwa1981, App. C]` & `[DaiKuijlaars2009, (1.10)–(1.16)]`):**
Under `ξ = e^{iπ/4} λ`, `s_NLS = e^{iπ/4} s`, `(Θ_∞, Θ) = (q.κ, q.ν)`, with
`Ψ_{-1}^{DK}(s) = e^{-iπ/4} dkLeft(q.κ) C₁(e^{iπ/4} s) dkLeft(q.κ)⁻¹`,
`y(s) = -2 (Ψ_{-1}^{DK})_{12}(s)`, `K(s) = Θ + Θ_∞ - 2 (Ψ_{-1}^{DK})_{12}(s) (Ψ_{-1}^{DK})_{21}(s)`,
and `u(s) = pivw C s`:
1. The rotated/gauged Lax matrices of `pivRHP` agree identically with `dkLaxA` and `dkLaxB` of
   Chapter 13 eqs. `(13.2.1)–(13.2.2)` (and `dkPsi` solves `∂_λ Ψ^{DK} = A Ψ^{DK}`,
   `∂_s Ψ^{DK} = B Ψ^{DK}` off the rays);
2. `u(s) = -2 s - y'(s) / y(s)` satisfies the Ch. 13 Painlevé IV ODE `(13.2.4)` verbatim! -/
theorem dk_piv_ode_equiv {q : PIVParam} {U : Set ℂ} {N : ℕ}
    {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsPIVFamily q U N Ψ C) (hb : ∀ s ∈ U, C 1 s 0 1 ≠ 0) {s : ℂ} (hs : dkRot * s ∈ U) :
    let Ψ1DK : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun t ↦ dkRot⁻¹ • (dkLeft q.κ * C 1 (dkRot * t) * (dkLeft q.κ)⁻¹)
    let y : ℂ → ℂ := fun t ↦ -2 * Ψ1DK t 0 1
    let K : ℂ → ℂ := fun t ↦ q.ν + q.κ - 2 * Ψ1DK t 0 1 * Ψ1DK t 1 0
    let u : ℂ → ℂ := pivw C
    (u s = -2 * s - deriv y s / y s) ∧
    (u s ≠ 0 →
      (∀ lam : ℂ, lam ≠ 0 →
        dkRot • (dkLeft q.κ * pivA q.κ C (dkRot * s) (dkRot * lam) * (dkLeft q.κ)⁻¹) =
          dkLaxA q.ν q.κ s (y s) (u s) (K s) lam ∧
        dkRot • (dkLeft q.κ * pivB C (dkRot * s) (dkRot * lam) * (dkLeft q.κ)⁻¹) =
          dkLaxB q.ν q.κ (y s) (K s) lam) ∧
      (∀ lam : ℂ, dkRot * lam ∈ (pivJumpData q).contourᶜ →
        HasDerivAt (fun w ↦ dkPsi q.κ (Ψ (dkRot * s)) w)
          (dkLaxA q.ν q.κ s (y s) (u s) (K s) lam * dkPsi q.κ (Ψ (dkRot * s)) lam) lam ∧
        HasDerivAt (fun t ↦ dkPsi q.κ (Ψ (dkRot * t)) lam)
          (dkLaxB q.ν q.κ (y s) (K s) lam * dkPsi q.κ (Ψ (dkRot * s)) lam) s) ∧
      deriv (deriv u) s = deriv u s ^ 2 / (2 * u s) + 3 / 2 * u s ^ 3 + 4 * s * u s ^ 2 +
        2 * (s ^ 2 + 1 - 2 * q.κ) * u s - 8 * q.ν ^ 2 / u s) := by
  intro Ψ1DK y K u
  have hs' : pivRot * s ∈ U := by rwa [← dkRot_eq_pivRot]
  have hrot0 : dkRot ≠ 0 := by rw [dkRot_eq_pivRot]; exact pivRot_ne_zero
  have hrot2 : dkRot ^ 2 = I := dkRot_sq
  have hrot_inv : dkRot⁻¹ = -I * dkRot := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination (-I) * hrot2 - I_sq
  have he_p : exp (π * I * q.κ / 4) * exp (π * I * q.κ / 4) = exp (π * I * q.κ / 2) := by
    rw [← exp_add]; congr 1; ring
  have he_m : exp (-(π * I * q.κ / 4)) * exp (-(π * I * q.κ / 4)) = exp (-(π * I * q.κ / 2)) := by
    rw [← exp_add]; congr 1; ring
  have he_pm : exp (π * I * q.κ / 2) * exp (-(π * I * q.κ / 2)) = 1 := by
    rw [← exp_add]; simp
  have he_pm4 : exp (π * I * q.κ / 4) * exp (-(π * I * q.κ / 4)) = 1 := by
    rw [← exp_add]; simp
  have hdkInv : (dkLeft q.κ)⁻¹ = !![exp (-(π * I * q.κ / 4)), 0; 0, exp (π * I * q.κ / 4)] := by
    rw [dkLeft_inv, dkLeft]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> congr 1 <;> ring
  have hdiag_conj : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
      dkLeft q.κ * M * (dkLeft q.κ)⁻¹ =
        !![M 0 0, exp (π * I * q.κ / 2) * M 0 1;
          exp (-(π * I * q.κ / 2)) * M 1 0, M 1 1] := fun M ↦ by
    rw [hdkInv, dkLeft]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · linear_combination M 0 0 * he_pm4
    · linear_combination M 0 1 * he_p
    · linear_combination M 1 0 * he_m
    · linear_combination M 1 1 * he_pm4
  have hΨ1_01 : ∀ t, Ψ1DK t 0 1 = dkRot⁻¹ * exp (π * I * q.κ / 2) * C 1 (dkRot * t) 0 1 := fun t ↦ by
    simp only [Ψ1DK, hdiag_conj, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hΨ1_10 : ∀ t, Ψ1DK t 1 0 = dkRot⁻¹ * exp (-(π * I * q.κ / 2)) * C 1 (dkRot * t) 1 0 := fun t ↦ by
    simp only [Ψ1DK, hdiag_conj, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hy_eq : ∀ t, y t = exp (π * I * q.κ / 2) * (dkRot * pivb C (dkRot * t)) := fun t ↦ by
    simp only [y, hΨ1_01, pivb, hrot_inv]
    ring
  have hy_ne : y s ≠ 0 := by
    rw [hy_eq s]
    exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero hrot0
      (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (hb _ hs)))
  have hK_eq : K s = q.ν - pivz q.κ C (dkRot * s) := by
    simp only [K, hΨ1_01, hΨ1_10, pivz, hrot_inv]
    have h2 : (-I * dkRot) * (-I * dkRot) = -I := by
      linear_combination -hrot2 + dkRot ^ 2 * I_sq
    linear_combination
      -(2 * C 1 (dkRot * s) 0 1 * C 1 (dkRot * s) 1 0 * (-I * dkRot) * (-I * dkRot)) * he_pm -
      (2 * C 1 (dkRot * s) 0 1 * C 1 (dkRot * s) 1 0) * h2
  have hu_log : u s = -2 * s - deriv y s / y s := by
    have hconst : y = fun t ↦ (-2 * dkRot⁻¹ * exp (π * I * q.κ / 2)) * C 1 (pivRot * t) 0 1 := by
      funext t; rw [← dkRot_eq_pivRot]; simp only [y, hΨ1_01]; ring
    have hc0 : -2 * dkRot⁻¹ * exp (π * I * q.κ / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero hrot0)) (exp_ne_zero _)
    rw [hconst, deriv_const_mul_field, mul_div_mul_left _ _ hc0]
    exact pivw_eq_logDeriv h hs' (hb _ hs')
  refine ⟨hu_log, fun hu0 ↦ ?_⟩
  have hAB : ∀ lam : ℂ, lam ≠ 0 →
      dkRot • (dkLeft q.κ * pivA q.κ C (dkRot * s) (dkRot * lam) * (dkLeft q.κ)⁻¹) =
        dkLaxA q.ν q.κ s (y s) (u s) (K s) lam ∧
      dkRot • (dkLeft q.κ * pivB C (dkRot * s) (dkRot * lam) * (dkLeft q.κ)⁻¹) =
        dkLaxB q.ν q.κ (y s) (K s) lam := by
    intro lam hlam
    have hint1 : pivz q.κ C (dkRot * s) ^ 2 + pivu C (dkRot * s) * pivv C (dkRot * s) = q.ν ^ 2 :=
      piv_integral h hs
    have hint2 : pivb C (dkRot * s) * pivc C (dkRot * s) =
        2 * I * (pivz q.κ C (dkRot * s) + q.κ) := piv_integral' q.κ C (dkRot * s)
    have hu_rel : exp (π * I * q.κ / 2) * pivu C (dkRot * s) = -(y s * u s / 2) := by
      have hb0 : pivb C (dkRot * s) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (hb _ hs)
      rw [hy_eq s]
      simp only [u, pivw, ← dkRot_eq_pivRot]
      field_simp [hrot0, hb0]
    have hc_rel : dkRot * exp (-(π * I * q.κ / 2)) * pivc C (dkRot * s) =
        2 / y s * (K s - q.ν - q.κ) := by
      apply mul_left_cancel₀ hy_ne
      conv_rhs => rw [← mul_assoc, mul_div_cancel₀ _ hy_ne]
      rw [hy_eq s, hK_eq]
      have hbc : (dkRot * pivb C (dkRot * s)) * (dkRot * pivc C (dkRot * s)) =
          -2 * (pivz q.κ C (dkRot * s) + q.κ) := by
        linear_combination (pivb C (dkRot * s) * pivc C (dkRot * s)) * hrot2 +
          I * hint2 + 2 * (pivz q.κ C (dkRot * s) + q.κ) * I_sq
      linear_combination (dkRot * pivb C (dkRot * s) * (dkRot * pivc C (dkRot * s))) * he_pm + hbc
    have hv_rel : exp (-(π * I * q.κ / 2)) * pivv C (dkRot * s) =
        2 / (y s * u s) * (K s * (K s - 2 * q.ν)) := by
      have hyu : y s * u s ≠ 0 := mul_ne_zero hy_ne hu0
      apply mul_left_cancel₀ hyu
      have hprod : -(y s * u s / 2) * (exp (-(π * I * q.κ / 2)) * pivv C (dkRot * s)) =
          -(K s * (K s - 2 * q.ν)) := by
        rw [← hu_rel, hK_eq]
        linear_combination (pivu C (dkRot * s) * pivv C (dkRot * s)) * he_pm + hint1
      field_simp [hyu]
      linear_combination -2 * hprod
    constructor
    · rw [hdiag_conj]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [dkLaxA, pivA, pivLead, pivA₀, pivRes]
      · rw [hK_eq]; field_simp [hrot0, hlam]
        linear_combination (-I * (lam ^ 2 + s * lam)) * hrot2 - (lam ^ 2 + s * lam) * I_sq
      · have h1 : dkRot * (exp (π * I * q.κ / 2) * (pivb C (dkRot * s) +
            lam⁻¹ * dkRot⁻¹ * pivu C (dkRot * s))) =
            exp (π * I * q.κ / 2) * (dkRot * pivb C (dkRot * s)) +
              (exp (π * I * q.κ / 2) * pivu C (dkRot * s)) / lam := by
          field_simp [hrot0, hlam]
        rw [h1, ← hy_eq s, hu_rel]; ring
      · have h2 : dkRot * (exp (-(π * I * q.κ / 2)) * (pivc C (dkRot * s) +
            (lam⁻¹ * dkRot⁻¹) * pivv C (dkRot * s))) =
            dkRot * exp (-(π * I * q.κ / 2)) * pivc C (dkRot * s) +
              (exp (-(π * I * q.κ / 2)) * pivv C (dkRot * s)) / lam := by
          field_simp [hrot0, hlam]
        rw [h2, hc_rel, hv_rel]
        field_simp [hy_ne, hlam, hu0]
      · rw [hK_eq]; field_simp [hrot0, hlam]
        linear_combination (I * (lam ^ 2 + s * lam)) * hrot2 + (lam ^ 2 + s * lam) * I_sq
    · rw [hdiag_conj]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [dkLaxB, pivB, pivLead, pivB₀]
      · linear_combination (-I * lam) * hrot2 - lam * I_sq
      · rw [hy_eq s]; ring
      · rw [← hc_rel]; ring
      · linear_combination (I * lam) * hrot2 + lam * I_sq
  refine ⟨hAB, fun lam hlam_off ↦ ?_, ?_⟩
  · have hA := millerAngle_isSectorAngles
    obtain ⟨hξ0, k, hk⟩ := hA.exists_sector (pivRay q) hlam_off
    have hlam0 : lam ≠ 0 := right_ne_zero_of_mul hξ0
    have hbr_const : ∀ᶠ w in 𝓝 lam, dkBranch q.κ (dkRot * w) = dkBranch q.κ (dkRot * lam) := by
      have hopen := eventually_arg_mem (hA.mem k).2 hξ0 hk
      have hcont : ContinuousAt (fun w : ℂ ↦ dkRot * w) lam := by fun_prop
      filter_upwards [hcont.eventually hopen] with w hw
      have hπ := Real.pi_pos
      fin_cases k
      · have h1 : arg (dkRot * lam) < -(π / 4) := lt_trans hk.2 (by simp [millerAngle]; linarith)
        have h2 : arg (dkRot * w) < -(π / 4) := lt_trans hw.2.2 (by simp [millerAngle]; linarith)
        rw [dkBranch, dkBranch, ite_eq_right (fun hc ↦ by linarith),
          ite_eq_right (fun hc ↦ by linarith)]
      · have h1 : arg (dkRot * lam) < -(π / 4) := hk.2
        have h2 : arg (dkRot * w) < -(π / 4) := hw.2.2
        rw [dkBranch, dkBranch, ite_eq_right (fun hc ↦ by linarith),
          ite_eq_right (fun hc ↦ by linarith)]
      · have hk1 : -(π / 4) < arg (dkRot * lam) := hk.1
        have hk2 : arg (dkRot * lam) < π / 4 := hk.2
        have hw1 : -(π / 4) < arg (dkRot * w) := hw.2.1
        have hw2 : arg (dkRot * w) < π / 4 := hw.2.2
        rw [dkBranch, dkBranch, ite_eq_left ⟨by linarith, by linarith⟩,
          ite_eq_left ⟨by linarith, by linarith⟩]
      · have hk1 : π / 4 < arg (dkRot * lam) := hk.1
        have hk2 : arg (dkRot * lam) < 3 * π / 4 := hk.2
        have hw1 : π / 4 < arg (dkRot * w) := hw.2.1
        have hw2 : arg (dkRot * w) < 3 * π / 4 := hw.2.2
        rw [dkBranch, dkBranch, ite_eq_left ⟨by linarith, by linarith⟩,
          ite_eq_left ⟨by linarith, by linarith⟩]
      · have hk1 : 3 * π / 4 < arg (dkRot * lam) := hk.1
        have hk2 : arg (dkRot * lam) < π := hk.2
        have hw1 : 3 * π / 4 < arg (dkRot * w) := hw.2.1
        have hw2 : arg (dkRot * w) < π := hw.2.2
        rw [dkBranch, dkBranch, ite_eq_left ⟨by linarith, by linarith⟩,
          ite_eq_left ⟨by linarith, by linarith⟩]
    have hmulL : (dkLeft q.κ)⁻¹ * dkLeft q.κ = 1 := by
      rw [dkLeft_inv]
      simpa using dkLeft_mul_neg (-q.κ)
    have hLxi := piv_lax_xi h hs (dkRot * lam) hlam_off
    have hLs := piv_lax_s h hs (dkRot * lam) hlam_off
    constructor
    · have h1 : HasDerivAt (fun w ↦ dkLeft q.κ * Ψ (dkRot * s) (dkRot * w) *
          dkBranch q.κ (dkRot * lam))
          (dkLeft q.κ * (dkRot • (pivA q.κ C (dkRot * s) (dkRot * lam) *
            Ψ (dkRot * s) (dkRot * lam))) * dkBranch q.κ (dkRot * lam)) lam :=
        ((hLxi.scomp lam (by simpa using (hasDerivAt_id lam).const_mul dkRot)).const_mul
          (dkLeft q.κ)).mul_const (dkBranch q.κ (dkRot * lam))
      refine (h1.congr_of_eventuallyEq (hbr_const.mono fun w hw ↦ by simp [dkPsi, hw])).congr_deriv ?_
      rw [← (hAB lam hlam0).1]
      simp only [dkPsi, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (dkLeft q.κ)⁻¹ (dkLeft q.κ), hmulL, Matrix.one_mul]
    · have h1 : HasDerivAt (fun t ↦ dkLeft q.κ * Ψ (dkRot * t) (dkRot * lam) *
          dkBranch q.κ (dkRot * lam))
          (dkLeft q.κ * (dkRot • (pivB C (dkRot * s) (dkRot * lam) *
            Ψ (dkRot * s) (dkRot * lam))) * dkBranch q.κ (dkRot * lam)) s :=
        ((hLs.scomp s (by simpa using (hasDerivAt_id s).const_mul dkRot)).const_mul
          (dkLeft q.κ)).mul_const (dkBranch q.κ (dkRot * lam))
      refine h1.congr_deriv ?_
      rw [← (hAB lam hlam0).2]
      simp only [dkPsi, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (dkLeft q.κ)⁻¹ (dkLeft q.κ), hmulL, Matrix.one_mul]
  · have hp4 := piv_isP4Solution h hb
    have hU' : IsOpen {x | pivRot * x ∈ U} := h.isOpen.preimage (by fun_prop)
    have hderiv_eq : deriv u =ᶠ[𝓝 s] fun x ↦ u x ^ 2 + 2 * x * u x + 4 * pivz q.κ C (pivRot * x) := by
      filter_upwards [hU'.mem_nhds hs'] with x hx using (hp4 x hx).1.deriv
    have hdd : deriv (deriv u) s =
        deriv (fun x ↦ u x ^ 2 + 2 * x * u x + 4 * pivz q.κ C (pivRot * x)) s :=
      hderiv_eq.deriv_eq
    rw [hdd, hp4.eq_div hs' hu0, (hp4 s hs').1.deriv]
    simp only [u] at hu0 ⊢
    field_simp [hu0]; ring

/-- Quadrant index `0, 1, 2, 3` representing `Ω₄, Ω₁, Ω₂, Ω₃` for Model RHP 13.1 (cut along `iℝ_-`,
`arg λ ∈ (-π/2, 3π/2)`). -/
noncomputable def dkQuad (lam : ℂ) : Fin 4 :=
  if -(π / 2) < arg lam ∧ arg lam < 0 then 0
  else if 0 < arg lam ∧ arg lam < π / 2 then 1
  else if π / 2 < arg lam then 2
  else 3

/-- The four quadrant connection matrices of Model RHP 13.1 Condition (d), in order `Ω₄, Ω₁, Ω₂, Ω₃`,
incorporating the constant upper-triangular `iπ/4` log-shift `[[1, c₀ (iπ/4)], [0, 1]]` (which is
`1` in the non-resonant case `c₀ = 0`). -/
noncomputable def dkConn (q : PIVParam) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  let Cdk := !![1, q.c₀ * ((π / 4 : ℝ) * I); 0, 1] * q.C₀
  ![Cdk, Cdk * dkJump q 1, Cdk * dkJump q 1 * dkJump q 2,
    Cdk * dkJump q 1 * dkJump q 2 * dkJump q 3]

/-- The Dai–Kuijlaars local origin model `λ^{Θ σ₃} [[1, c₀ log_DK λ], [0, 1]] C_j` on `Ω₄, Ω₁, Ω₂, Ω₃`
(with branch cut along `iℝ_-` and zero jump across `arg λ = 3π/4`). -/
noncomputable def dkLocal (q : PIVParam) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  logPow q.ν q.c₀ (logDK lam) * dkConn q (dkQuad lam)

/-- **Chapter 13 (`[DaiKuijlaars2009, §1.2]` origin transfer):** Complementing `dkPsi_hasJump` and
`dkPsi_rightFactor_eq` in `LiteratureEquivB.lean`, if `Ψ` solves `pivRHP q (e^{iπ/4} s_DK)` for
compatible data `q.IsData`, then `dkPsi q.κ Ψ` inherits the exact `λ → 0` Fuchsian local form
`dkLocal q` in all four quadrants `Ω₄, Ω₁, Ω₂, Ω₃` (with branch cut `iℝ_-` and the `arg λ = 3π/4`
cut cancelled completely). -/
theorem dkPsi_origin_equiv {q : PIVParam} {sDK : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hq : q.IsData) (h : (pivRHP q (dkRot * sDK)).IsSolution Ψ) :
    HasLocalForm (dkLocal q) (dkPsi q.κ Ψ) {lam : ℂ | dkRot * lam ∈ (pivJumpData q).contour} 0 := by
  have hπ := Real.pi_pos
  have hrot0 : dkRot ≠ 0 := exp_ne_zero _
  set Lν : Matrix (Fin 2) (Fin 2) ℂ :=
    !![exp (q.ν * ((π / 4 : ℝ) * I)), 0; 0, exp (-(q.ν * ((π / 4 : ℝ) * I)))]
  set U0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, q.c₀ * ((π / 4 : ℝ) * I); 0, 1]
  set D : Matrix (Fin 2) (Fin 2) ℂ :=
    !![exp (-(2 * π * I * q.κ)), 0; 0, exp (2 * π * I * q.κ)]
  have hJ3D : q.J₃ * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PIVParam.J₃, D, ← exp_add]
  have hM0_conn0 : logMonodromy q.ν q.c₀ * q.conn 0 = q.conn 4 * q.J₃ := by
    have e4' : !![1, 0; q.s₄, 1] * !![1, 0; -q.s₄, 1] = 1 := by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
    have e5' : !![1, q.s₅; 0, 1] * !![1, -q.s₅; 0, 1] = 1 := by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
    change logMonodromy q.ν q.c₀ * (q.C₀ * !![1, -q.s₅; 0, 1] * !![1, 0; -q.s₄, 1]) =
      q.C₀ * !![1, 0; q.s₁, 1] * !![1, q.s₂; 0, 1] * q.J₃
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hq.conj]
    change q.C₀ * (!![1, 0; q.s₁, 1] * !![1, q.s₂; 0, 1] * q.J₃ * !![1, 0; q.s₄, 1] *
      !![1, q.s₅; 0, 1]) * !![1, -q.s₅; 0, 1] * !![1, 0; -q.s₄, 1] = _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc !![1, q.s₅; 0, 1], e5', Matrix.one_mul, e4', Matrix.mul_one]
  have hM0_conn1 : logMonodromy q.ν q.c₀ * q.conn 1 =
      q.conn 4 * q.J₃ * q.jump 0 := by
    have e4 : !![1, 0; -q.s₄, 1] * !![1, 0; q.s₄, 1] = 1 := by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
    have hconn01 : q.conn 0 * q.jump 0 = q.conn 1 := by
      change q.C₀ * !![1, -q.s₅; 0, 1] * !![1, 0; -q.s₄, 1] * !![1, 0; q.s₄, 1] =
        q.C₀ * !![1, -q.s₅; 0, 1]
      rw [Matrix.mul_assoc, e4, Matrix.mul_one]
    rw [← hconn01, ← Matrix.mul_assoc, hM0_conn0]
  have hlocal_pt : ∀ lam : ℂ, dkRot * lam ∈ (pivJumpData q).contourᶜ →
      pivLocal q (dkRot * lam) * dkBranch q.κ (dkRot * lam) = Lν * dkLocal q lam := by
    intro lam hmem
    have hA := millerAngle_isSectorAngles
    obtain ⟨hξ0, k, hk⟩ := hA.exists_sector (pivRay q) hmem
    have hlam0 : lam ≠ 0 := right_ne_zero_of_mul hξ0
    have hnorm : ‖dkRot * lam‖ = ‖lam‖ := by
      rw [norm_mul, dkRot, Complex.norm_exp_ofReal_mul_I, one_mul]
    have harg_le : arg lam ≤ π := arg_le_pi lam
    have harg_gt : -π < arg lam := neg_pi_lt_arg lam
    have harg_eq_lt : arg lam < 3 * π / 4 →
        arg (dkRot * lam) = arg lam + π / 4 ∧ log (dkRot * lam) = log lam + (π / 4 : ℝ) * I := by
      intro hlt
      have hre : dkRot * lam = (‖lam‖ : ℂ) * exp (((arg lam + π / 4 : ℝ) : ℂ) * I) := by
        rw [dkRot, show ((arg lam + π / 4 : ℝ) : ℂ) * I =
          ((π / 4 : ℝ) : ℂ) * I + (arg lam : ℂ) * I by push_cast; ring, exp_add]
        calc exp ((π / 4 : ℝ) * I) * lam
            = exp ((π / 4 : ℝ) * I) * ((‖lam‖ : ℂ) * exp (arg lam * I)) := by
              rw [norm_mul_exp_arg_mul_I]
          _ = _ := by ring
      have ha : arg (dkRot * lam) = arg lam + π / 4 := by
        rw [hre, arg_ofReal_mul (norm_pos_iff.2 hlam0), arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨by linarith, by linarith⟩
      exact ⟨ha, by rw [log, log, hnorm, ha]; push_cast; ring⟩
    have harg_eq_gt : 3 * π / 4 < arg lam →
        arg (dkRot * lam) = arg lam - 7 * π / 4 ∧
        log (dkRot * lam) = log lam - (7 * π / 4 : ℝ) * I := by
      intro hgt
      have hre : dkRot * lam = (‖lam‖ : ℂ) * exp (((arg lam - 7 * π / 4 : ℝ) : ℂ) * I) := by
        rw [dkRot, show ((arg lam - 7 * π / 4 : ℝ) : ℂ) * I =
          ((π / 4 : ℝ) : ℂ) * I + (arg lam : ℂ) * I - 2 * π * I by push_cast; ring,
          exp_sub, exp_two_pi_mul_I, div_one, exp_add]
        calc exp ((π / 4 : ℝ) * I) * lam
            = exp ((π / 4 : ℝ) * I) * ((‖lam‖ : ℂ) * exp (arg lam * I)) := by
              rw [norm_mul_exp_arg_mul_I]
          _ = _ := by ring
      have ha : arg (dkRot * lam) = arg lam - 7 * π / 4 := by
        rw [hre, arg_ofReal_mul (norm_pos_iff.2 hlam0), arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨by linarith, by linarith⟩
      exact ⟨ha, by rw [log, log, hnorm, ha]; push_cast; ring⟩
    have hnot34 : arg lam ≠ 3 * π / 4 := by
      intro heq
      have hpi : arg (dkRot * lam) = π := by
        have hre : dkRot * lam = (‖lam‖ : ℂ) * exp ((π : ℝ) * I) := by
          rw [dkRot, show (π : ℂ) * I = ((π / 4 : ℝ) : ℂ) * I + ((3 * π / 4 : ℝ) : ℂ) * I by
            push_cast; ring, exp_add, ← heq]
          calc exp ((π / 4 : ℝ) * I) * lam
              = exp ((π / 4 : ℝ) * I) * ((‖lam‖ : ℂ) * exp (arg lam * I)) := by
                rw [norm_mul_exp_arg_mul_I]
            _ = _ := by ring
        rw [hre, arg_ofReal_mul (norm_pos_iff.2 hlam0), arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨by linarith, by linarith⟩
      exact ((hA.mem_contour_compl (pivRay q)).1 hmem).2 4 hpi
    rw [pivLocal, sectorForm_isSectorial hA _ _ k (dkRot * lam) hξ0 hk]
    dsimp only
    fin_cases k <;> dsimp only
    · -- k = 0: `-π < arg ξ < -3π/4` ⇒ `3π/4 < arg lam ≤ π` (Region `Ω₂`, branch cut `3π/4` cancelled!)
      have hgt : 3 * π / 4 < arg lam := by
        by_contra hle
        have hlt : arg lam < 3 * π / 4 := lt_of_le_of_ne (not_lt.1 hle) hnot34
        have ha := (harg_eq_lt hlt).1
        have h1 : arg (dkRot * lam) < -(3 * π / 4) := hk.2
        linarith
      have hlog := (harg_eq_gt hgt).2
      have hbr : dkBranch q.κ (dkRot * lam) = D :=
        ite_eq_right (fun hc ↦ by have : arg (dkRot * lam) < -(3 * π / 4) := hk.2; linarith)
      have hldk : logDK lam = log lam := ite_eq_left (by linarith)
      have hq2 : dkQuad lam = 2 := by
        rw [dkQuad, ite_eq_right (fun hc ↦ by linarith), ite_eq_right (fun hc ↦ by linarith),
          ite_eq_left (by linarith)]
      have hl_split : log (dkRot * lam) = (logDK lam + (π / 4 : ℝ) * I) - 2 * π * I := by
        rw [hlog, hldk]; push_cast; ring
      change logPow q.ν q.c₀ (log (dkRot * lam)) * q.conn 0 * dkBranch q.κ (dkRot * lam) = _
      rw [hbr, hl_split, logPow_sub hq.log, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (logMonodromy q.ν q.c₀), hM0_conn0, Matrix.mul_assoc (q.conn 4),
        hJ3D, Matrix.mul_one, logPow_add, dkLocal, hq2]
      simp [dkConn, Lν, PIVParam.conn, dkJump, Matrix.mul_assoc]
    · -- k = 1: `-3π/4 < arg ξ < -π/4` ⇒ `-π < arg lam < -π/2` (Region `Ω₃`)
      have hlt : arg lam < -(π / 2) := by
        by_contra hge
        by_cases hlt34 : arg lam < 3 * π / 4
        · have ha := (harg_eq_lt hlt34).1
          have h1 : arg (dkRot * lam) < -(π / 4) := hk.2
          linarith
        · have hgt : 3 * π / 4 < arg lam := lt_of_le_of_ne (not_lt.1 hlt34) hnot34.symm
          have ha := (harg_eq_gt hgt).1
          have h1 : -(3 * π / 4) < arg (dkRot * lam) := hk.1
          linarith
      have hlog := (harg_eq_lt (by linarith)).2
      have hbr : dkBranch q.κ (dkRot * lam) = D :=
        ite_eq_right (fun hc ↦ by have : arg (dkRot * lam) < -(π / 4) := hk.2; linarith)
      have hldk : logDK lam = log lam + 2 * π * I := ite_eq_right (not_lt.2 hlt.le)
      have hq3 : dkQuad lam = 3 := by
        rw [dkQuad, ite_eq_right (fun hc ↦ by linarith), ite_eq_right (fun hc ↦ by linarith),
          ite_eq_right (by linarith)]
      have hl_split : log (dkRot * lam) = (logDK lam + (π / 4 : ℝ) * I) - 2 * π * I := by
        rw [hlog, hldk]; push_cast; ring
      have hJ3S4D : q.J₃ * q.jump 0 * D = dkJump q 3 := (dk_jump_matrices q).1
      change logPow q.ν q.c₀ (log (dkRot * lam)) * q.conn 1 * dkBranch q.κ (dkRot * lam) = _
      rw [hbr, hl_split, logPow_sub hq.log, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (logMonodromy q.ν q.c₀), hM0_conn1,
        Matrix.mul_assoc (q.conn 4), Matrix.mul_assoc (q.conn 4),
        hJ3S4D, logPow_add, dkLocal, hq3]
      simp [dkConn, Lν, PIVParam.conn, dkJump, Matrix.mul_assoc]
    · -- k = 2: `-π/4 < arg ξ < π/4` ⇒ `-π/2 < arg lam < 0` (Region `Ω₄`)
      have hlt34 : arg lam < 3 * π / 4 := by
        by_contra hge
        have ha := (harg_eq_gt (lt_of_le_of_ne (not_lt.1 hge) hnot34.symm)).1
        have h1 : -(π / 4) < arg (dkRot * lam) := hk.1
        linarith
      obtain ⟨ha, hlog⟩ := harg_eq_lt hlt34
      have h1 : -(π / 4) < arg (dkRot * lam) ∧ arg (dkRot * lam) < π / 4 := hk
      have hbr : dkBranch q.κ (dkRot * lam) = 1 := ite_eq_left ⟨by linarith, by linarith⟩
      have hldk : logDK lam = log lam := ite_eq_left (by linarith)
      have hq0 : dkQuad lam = 0 := ite_eq_left ⟨by linarith, by linarith⟩
      change logPow q.ν q.c₀ (log (dkRot * lam)) * q.conn 2 * dkBranch q.κ (dkRot * lam) = _
      rw [hbr, Matrix.mul_one, hlog, ← hldk, logPow_add, dkLocal, hq0]
      simp [dkConn, Lν, PIVParam.conn, Matrix.mul_assoc]
    · -- k = 3: `π/4 < arg ξ < 3π/4` ⇒ `0 < arg lam < π/2` (Region `Ω₁`)
      have hlt34 : arg lam < 3 * π / 4 := by
        by_contra hge
        have ha := (harg_eq_gt (lt_of_le_of_ne (not_lt.1 hge) hnot34.symm)).1
        have h1 : π / 4 < arg (dkRot * lam) := hk.1
        linarith
      obtain ⟨ha, hlog⟩ := harg_eq_lt hlt34
      have h1 : π / 4 < arg (dkRot * lam) ∧ arg (dkRot * lam) < 3 * π / 4 := hk
      have hbr : dkBranch q.κ (dkRot * lam) = 1 := ite_eq_left ⟨by linarith, by linarith⟩
      have hldk : logDK lam = log lam := ite_eq_left (by linarith)
      have hq1 : dkQuad lam = 1 := by
        rw [dkQuad, ite_eq_right (fun hc ↦ by linarith), ite_eq_left ⟨by linarith, by linarith⟩]
      change logPow q.ν q.c₀ (log (dkRot * lam)) * q.conn 3 * dkBranch q.κ (dkRot * lam) = _
      rw [hbr, Matrix.mul_one, hlog, ← hldk, logPow_add, dkLocal, hq1]
      simp [dkConn, Lν, PIVParam.conn, dkJump, Matrix.mul_assoc]
    · -- k = 4: `3π/4 < arg ξ < π` ⇒ `π/2 < arg lam < 3π/4` (Region `Ω₂`)
      have hlt34 : arg lam < 3 * π / 4 := by
        by_contra hge
        have ha := (harg_eq_gt (lt_of_le_of_ne (not_lt.1 hge) hnot34.symm)).1
        have h1 : 3 * π / 4 < arg (dkRot * lam) := hk.1
        linarith
      obtain ⟨ha, hlog⟩ := harg_eq_lt hlt34
      have h1 : 3 * π / 4 < arg (dkRot * lam) ∧ arg (dkRot * lam) < π := hk
      have hbr : dkBranch q.κ (dkRot * lam) = 1 := ite_eq_left ⟨by linarith, by linarith⟩
      have hldk : logDK lam = log lam := ite_eq_left (by linarith)
      have hq2 : dkQuad lam = 2 := by
        rw [dkQuad, ite_eq_right (fun hc ↦ by linarith), ite_eq_right (fun hc ↦ by linarith),
          ite_eq_left (by linarith)]
      change logPow q.ν q.c₀ (log (dkRot * lam)) * q.conn 4 * dkBranch q.κ (dkRot * lam) = _
      rw [hbr, Matrix.mul_one, hlog, ← hldk, logPow_add, dkLocal, hq2]
      simp [dkConn, Lν, PIVParam.conn, dkJump, Matrix.mul_assoc]
  obtain ⟨H, hH, hH'⟩ := h.localBehavior
  have hcont0 : Tendsto (fun w : ℂ ↦ dkRot * w) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul dkRot).tendsto (0 : ℂ)
  have hcont_c : Tendsto (fun w : ℂ ↦ dkRot * w)
      (𝓝[{lam : ℂ | dkRot * lam ∈ (pivJumpData q).contour}ᶜ] 0)
      (𝓝[(pivJumpData q).contourᶜ] 0) :=
    hcont0.inf (tendsto_principal_principal.2 fun w hw ↦ hw)
  refine ⟨fun w ↦ dkLeft q.κ * H (dkRot * w) * Lν, ?_, ?_⟩
  · filter_upwards [hcont0.eventually hH] with w hw
    exact ((hw.comp w (differentiableAt_id.const_mul dkRot)).const_mul _).mul_const _
  · filter_upwards [hcont_c.eventually hH', self_mem_nhdsWithin] with lam hlam hmem
    change dkLeft q.κ * Ψ (dkRot * lam) * dkBranch q.κ (dkRot * lam) =
      dkLeft q.κ * H (dkRot * lam) * Lν * dkLocal q lam
    rw [hlam, Matrix.mul_assoc (dkLeft q.κ), Matrix.mul_assoc (H (dkRot * lam)),
      hlocal_pt lam hmem]
    simp only [Matrix.mul_assoc]

end PainleveIVLit

/-! ### 3. Chapter 14 (Painlevé V): `[ClaeysKrasovsky2015, §3.1]` local endpoints & `σ`-form -/

section PainleveVLit

/-- Logarithm near `+i` with branch cut along `Γ₂` (`arg(w - i) ∈ (-5π/4, 3π/4)`), matching
`[ClaeysKrasovsky2015, (3.8)–(3.12)]`. -/
noncomputable def logCKPosI (u : ℂ) : ℂ :=
  if arg u < 3 * π / 4 then log u else log u - 2 * π * I

/-- Logarithm near `-i` with branch cut along `Γ₃` (`arg(w + i) ∈ (-3π/4, 5π/4)`), matching
`[ClaeysKrasovsky2015, (3.13)–(3.17)]`. -/
noncomputable def logCKNegI (u : ℂ) : ℂ :=
  if -(3 * π / 4) < arg u then log u else log u + 2 * π * I

/-- The non-resonant constant `g` of `[ClaeysKrasovsky2015, (3.9)]` (in `PVParam` variables
`q.β₁ = -β₁^{CK}`). -/
noncomputable def ckG (q : PVParam) : ℂ :=
  -(exp (2 * π * I * q.α₁) - exp (2 * π * I * q.β₁)) / (2 * I * Complex.sin (2 * π * q.α₁))

/-- The resonant logarithmic coefficient `g_int` of `[ClaeysKrasovsky2015, (3.11)]`
(`q.β₁ = -β₁^{CK}`). -/
noncomputable def ckGInt (q : PVParam) : ℂ :=
  (exp (2 * π * I * q.β₁) - exp (2 * π * I * q.α₁)) / (2 * π * I * exp (2 * π * I * q.α₁))

/-- The non-resonant constant `h` of `[ClaeysKrasovsky2015, (3.14)]` (`q.β₂ = -β₂^{CK}`). -/
noncomputable def ckH (q : PVParam) : ℂ :=
  -(exp (-(2 * π * I * q.β₂)) - exp (-(2 * π * I * q.α₂))) / (2 * I * Complex.sin (2 * π * q.α₂))

/-- The resonant logarithmic coefficient `h_int` of `[ClaeysKrasovsky2015, (3.16)]`
(`q.β₂ = -β₂^{CK}`). -/
noncomputable def ckHInt (q : PVParam) : ℂ :=
  (exp (-(2 * π * I * q.α₂)) - exp (-(2 * π * I * q.β₂))) /
    (2 * π * I * exp (-(2 * π * I * q.α₂)))

/-- The four sectors around `+i` in `[ClaeysKrasovsky2015, Fig. 1]`:
`0 → III`, `1 → VI`, `2 → I`, `3 → II`. -/
noncomputable def ckPosISector (u : ℂ) : Fin 4 :=
  if -(π / 2) < arg u ∧ arg u < 0 then 1
  else if 0 < arg u ∧ arg u < π / 4 then 2
  else if π / 4 < arg u ∧ arg u < 3 * π / 4 then 3
  else 0

/-- The four sectors around `-i` in `[ClaeysKrasovsky2015, Fig. 1]`:
`0 → III`, `1 → VI`, `2 → V`, `3 → IV`. -/
noncomputable def ckNegISector (u : ℂ) : Fin 4 :=
  if 0 < arg u ∧ arg u < π / 2 then 1
  else if -(π / 4) < arg u ∧ arg u < 0 then 2
  else if -(3 * π / 4) < arg u ∧ arg u < -(π / 4) then 3
  else 0

open Classical in
/-- Connection matrices `G_III, G_VI, G_I, G_II` at `+i` matching `[ClaeysKrasovsky2015, (3.8)–(3.12)]`:
`G_III = [[1, g], [0, 1]]` if `2α₁ ∉ ℤ`, `G_III = I` if `2α₁ ∈ ℤ`, and
`G_VI = G_III J₇⁻¹`, `G_I = G_VI J₆`, `G_II = G_I J₁`. -/
noncomputable def ckPosIConn (q : PVParam) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  let GIII : Matrix (Fin 2) (Fin 2) ℂ :=
    if ∃ k : ℤ, 2 * q.α₁ = k then 1 else !![1, ckG q; 0, 1]
  let J7inv : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 1, 0]
  let J6 : Matrix (Fin 2) (Fin 2) ℂ :=
    !![exp (-(2 * π * I * q.β₁)), 0; 0, exp (2 * π * I * q.β₁)]
  let J1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, exp (2 * π * I * (q.α₁ + q.β₁)); 0, 1]
  ![GIII, GIII * J7inv, GIII * J7inv * J6, GIII * J7inv * J6 * J1]

open Classical in
/-- Local endpoint model at `+i` (`u = w - i`) matching `[ClaeysKrasovsky2015, (3.8)–(3.12)]`. -/
noncomputable def ckLocalPosI (q : PVParam) (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  logPow q.α₁ (if ∃ k : ℤ, 2 * q.α₁ = k then ckGInt q else 0) (logCKPosI u) *
    ckPosIConn q (ckPosISector u)

open Classical in
/-- Connection matrices `H_III, H_VI, H_V, H_IV` at `-i` matching `[ClaeysKrasovsky2015, (3.13)–(3.17)]`:
`H_III = [[1, h], [0, 1]]` if `2α₂ ∉ ℤ`, `H_III = I` if `2α₂ ∈ ℤ`, and
`H_VI = H_III J₇⁻¹`, `H_V = H_VI J₅⁻¹`, `H_IV = H_V J₄`. -/
noncomputable def ckNegIConn (q : PVParam) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  let HIII : Matrix (Fin 2) (Fin 2) ℂ :=
    if ∃ k : ℤ, 2 * q.α₂ = k then 1 else !![1, ckH q; 0, 1]
  let J7inv : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 1, 0]
  let J5inv : Matrix (Fin 2) (Fin 2) ℂ :=
    !![exp (2 * π * I * q.β₂), 0; 0, exp (-(2 * π * I * q.β₂))]
  let J4 : Matrix (Fin 2) (Fin 2) ℂ := !![1, exp (-(2 * π * I * (q.α₂ + q.β₂))); 0, 1]
  ![HIII, HIII * J7inv, HIII * J7inv * J5inv, HIII * J7inv * J5inv * J4]

open Classical in
/-- Local endpoint model at `-i` (`u = w + i`) matching `[ClaeysKrasovsky2015, (3.13)–(3.17)]`. -/
noncomputable def ckLocalNegI (q : PVParam) (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  logPow q.α₂ (if ∃ k : ℤ, 2 * q.α₂ = k then ckHInt q else 0) (logCKNegI u) *
    ckNegIConn q (ckNegISector u)

/-- Helper: argument and logarithm of `I * u`. -/
private theorem arg_log_I_mul_lt {u : ℂ} (hu : u ≠ 0) (hlt : arg u < π / 2) :
    arg (I * u) = arg u + π / 2 ∧ log (I * u) = log u + (π / 2 : ℝ) * I := by
  have hπ := Real.pi_pos
  have hI : I = exp ((π / 2 : ℝ) * I) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hmem : arg u + π / 2 ∈ Ioc (-π) π := ⟨by linarith [neg_pi_lt_arg u], by linarith⟩
  constructor
  · conv_lhs => rw [hI]
    exact arg_exp_mul hu hmem
  · conv_lhs => rw [hI]
    exact log_exp_mul hu hmem

private theorem arg_log_I_mul_gt {u : ℂ} (hu : u ≠ 0) (hgt : π / 2 < arg u) :
    arg (I * u) = arg u - 3 * π / 2 ∧ log (I * u) = log u - (3 * π / 2 : ℝ) * I := by
  have hπ := Real.pi_pos
  have hI : I = exp ((-(3 * π / 2) : ℝ) * I) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      show 3 * π / 2 = π + π / 2 by ring, Real.cos_add, Real.sin_add,
      Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hmem : arg u + (-(3 * π / 2)) ∈ Ioc (-π) π := ⟨by linarith, by linarith [arg_le_pi u]⟩
  have ha := arg_exp_mul hu hmem
  have hl := log_exp_mul hu hmem
  constructor
  · conv_lhs => rw [hI]
    rw [ha]; linarith
  · conv_lhs => rw [hI]
    rw [hl]; push_cast; ring

/-- Helper: algebraic factorization of `pvConn α c * (q.J 0)⁻¹ * ckDiag (-ckDeltaE q)`. -/
private theorem pvConn_J0inv_ckDiag (q : PVParam) (α c : ℂ) :
    let d : ℂ := -exp (π * I * (q.α₁ - q.α₂ + 2 * q.β₂) / 2)
    pvConn α c * (q.J 0)⁻¹ * ckDiag (-ckDeltaE q) =
      !![d, 0; 0, d⁻¹] * !![1, pvKappa α c * exp (-(π * I * (q.α₁ - q.α₂ + 2 * q.β₂))) - 1; 0, 1] := by
  intro d
  have hJ0inv : (q.J 0)⁻¹ =
      !![0, exp (-(π * I * (q.α₁ - q.α₂)));
        -exp (π * I * (q.α₁ - q.α₂)), exp (2 * π * I * q.β₂)] := by
    rw [inv_eq_of_det_one (det_pvJ 0)]; simp [PVParam.J]
  have hckE : ckDiag (-ckDeltaE q) =
      !![exp (π * I * (2 * q.β₂ - q.α₁ + q.α₂) / 2), 0;
        0, exp (-(π * I * (2 * q.β₂ - q.α₁ + q.α₂) / 2))] := by
    simp only [ckDiag, ckDeltaE]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> congr 1 <;> ring
  have hd_inv : d⁻¹ = -exp (-(π * I * (q.α₁ - q.α₂ + 2 * q.β₂) / 2)) := by
    simp only [d, inv_neg, ← exp_neg]
  have e1 : exp (π * I * (q.α₁ - q.α₂)) * exp (π * I * (2 * q.β₂ - q.α₁ + q.α₂) / 2) =
      exp (π * I * (q.α₁ - q.α₂ + 2 * q.β₂) / 2) := by rw [← exp_add]; congr 1; ring
  have e2 : exp (-(π * I * (q.α₁ - q.α₂))) * exp (-(π * I * (2 * q.β₂ - q.α₁ + q.α₂) / 2)) =
      exp (-(π * I * (q.α₁ - q.α₂ + 2 * q.β₂) / 2)) := by rw [← exp_add]; congr 1; ring
  have e3 : exp (2 * π * I * q.β₂) * exp (-(π * I * (2 * q.β₂ - q.α₁ + q.α₂) / 2)) =
      exp (π * I * (q.α₁ - q.α₂ + 2 * q.β₂) / 2) := by rw [← exp_add]; congr 1; ring
  have e4 : exp (π * I * (q.α₁ - q.α₂ + 2 * q.β₂) / 2) *
      exp (-(π * I * (q.α₁ - q.α₂ + 2 * q.β₂))) =
      exp (-(π * I * (q.α₁ - q.α₂ + 2 * q.β₂) / 2)) := by rw [← exp_add]; congr 1; ring
  rw [hJ0inv, hckE, hd_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pvConn, d, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination e1
  · linear_combination -pvKappa α c * e2 + e3 + pvKappa α c * e4
  · linear_combination e2

/-- **Chapter 14 (`[ClaeysKrasovsky2015, (3.8)–(3.12)]`):** Local endpoint factor transfer at
`w = +i` (`ζ = -1`) for `ckPsi q s Ψ` when `Re α₁ > -1/2`: reproduces `ckLocalPosI q (w - i)`
(with exact `g`, `g_int`, branch cut `Γ₂`, and `Γ₃` cancelled) in all four regions `III, VI, I, II`. -/
theorem ckPsi_local_posI {q : PVParam} {s : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hα₁ : -(1 / 2 : ℝ) < q.α₁.re) (h : (pvRHP q s).IsSolution Ψ) :
    HasLocalForm (fun w ↦ ckLocalPosI q (w - I)) (ckPsi q s Ψ)
      ({w : ℂ | I * w ∈ (pvJumpData q).contour} ∪ (Ray.ofAngleAt I 0).closedCarrier) I := by
  classical
  have hπ := Real.pi_pos
  set d : ℂ := -exp (π * I * (q.α₁ - q.α₂ + 2 * q.β₂) / 2)
  have hd0 : d ≠ 0 := neg_ne_zero.2 (exp_ne_zero _)
  have hd_inv_sq : d⁻¹ ^ 2 = exp (-(π * I * (q.α₁ - q.α₂ + 2 * q.β₂))) := by
    simp only [d, inv_neg]
    rw [neg_sq, sq, ← exp_neg, ← exp_add]; congr 1; ring
  have hd_c1 : d⁻¹ ^ 2 * q.c₁ = exp (2 * π * I * q.β₁) - exp (-(2 * π * I * q.α₁)) := by
    rw [hd_inv_sq, PVParam.c₁, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc]
    simp only [← exp_add]; congr 1 <;> (congr 1; ring)
  set μCK : ℂ := if ∃ k : ℤ, 2 * q.α₁ = k then ckGInt q else 0
  have hμ_eq : d⁻¹ ^ 2 * (-pvMu q.α₁ q.c₁) = μCK := by
    by_cases hk : ∃ k : ℤ, 2 * q.α₁ = k
    · obtain ⟨k, hkeq⟩ := hk
      have hk' : ∃ k : ℤ, 2 * q.α₁ = k := ⟨k, hkeq⟩
      have hexp2 : exp (2 * π * I * q.α₁) ^ 2 = 1 := by
        rw [← exp_natCast_mul, exp_eq_one_iff]
        exact ⟨k, by push_cast; linear_combination (2 * π * I) * hkeq⟩
      have hexp_neg : exp (-(2 * π * I * q.α₁)) = exp (2 * π * I * q.α₁) := by
        rw [exp_neg]; exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hexp2)
      simp only [μCK, pvMu, ite_eq_left hk', ckGInt]
      have h1 : d⁻¹ ^ 2 * -(-(exp (2 * π * I * q.α₁) * q.c₁ / (2 * π * I))) =
          exp (2 * π * I * q.α₁) * (d⁻¹ ^ 2 * q.c₁) / (2 * π * I) := by ring
      rw [h1, hd_c1, hexp_neg]
      have hne : exp (2 * π * I * q.α₁) ≠ 0 := exp_ne_zero _
      have h2pi : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
      field_simp [hne, h2pi]
      linear_combination (exp (2 * π * I * q.β₁) - exp (2 * π * I * q.α₁)) * hexp2
    · simp [μCK, pvMu, ite_eq_right hk]
  have hsin_eq : 2 * I * Complex.sin (2 * π * q.α₁) =
      exp (2 * π * I * q.α₁) - exp (-(2 * π * I * q.α₁)) := by
    rw [Complex.sin]
    have e1 : exp (-(2 * π * q.α₁) * I) = exp (-(2 * π * I * q.α₁)) := by congr 1; ring
    have e2 : exp (2 * π * q.α₁ * I) = exp (2 * π * I * q.α₁) := by congr 1; ring
    rw [e1, e2]
    linear_combination (exp (-(2 * π * I * q.α₁)) - exp (2 * π * I * q.α₁)) * I_sq
  have hkap_eq : ¬ (∃ k : ℤ, 2 * q.α₁ = k) →
      pvKappa q.α₁ q.c₁ * exp (-(π * I * (q.α₁ - q.α₂ + 2 * q.β₂))) - 1 = ckG q := by
    intro hnk
    have hden : exp (2 * π * I * q.α₁) - exp (-(2 * π * I * q.α₁)) ≠ 0 := by
      intro hz
      refine hnk ?_
      have h2 : exp (2 * π * I * q.α₁) ^ 2 = 1 := by
        have hmul := congrArg (exp (2 * π * I * q.α₁) * ·) hz
        simp only [mul_sub, mul_zero, ← exp_add, add_neg_cancel, exp_zero] at hmul
        rw [sq, ← exp_add]; linear_combination hmul
      rw [← exp_natCast_mul, exp_eq_one_iff] at h2
      obtain ⟨k, hk⟩ := h2
      exact ⟨k, mul_left_cancel₀ two_pi_I_ne_zero (by push_cast at hk; linear_combination hk)⟩
    rw [pvKappa, ite_eq_right hnk, ckG, hsin_eq, ← hd_inv_sq]
    have : q.c₁ / (exp (2 * π * I * q.α₁) - exp (-(2 * π * I * q.α₁))) * d⁻¹ ^ 2 - 1 =
        (d⁻¹ ^ 2 * q.c₁) / (exp (2 * π * I * q.α₁) - exp (-(2 * π * I * q.α₁))) - 1 := by ring
    rw [this, hd_c1]
    field_simp [hden]; ring
  set Lα : Matrix (Fin 2) (Fin 2) ℂ :=
    !![exp (q.α₁ * ((π / 2 : ℝ) * I)), 0; 0, exp (-(q.α₁ * ((π / 2 : ℝ) * I)))]
  -- Choose the polynomial shear `P(u)` absorbed into `F₁`: `1` when non-resonant,
  -- `[[1, (μCK * (iπ/2) - 1) * u^m], [0, 1]]` when `2α₁ = m ∈ ℕ`.
  obtain ⟨P, hP_diff, hP_eq⟩ : ∃ P : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      Differentiable ℂ P ∧
      ∀ u : ℂ, u ≠ 0 →
        logPow q.α₁ (-pvMu q.α₁ q.c₁) (logCKPosI u + (π / 2 : ℝ) * I) *
          (pvConn q.α₁ q.c₁ * (q.J 0)⁻¹ * ckDiag (-ckDeltaE q)) =
          Lα * !![d, 0; 0, d⁻¹] * P u *
            logPow q.α₁ μCK (logCKPosI u) * ckPosIConn q 0 := by
    by_cases hk : ∃ k : ℤ, 2 * q.α₁ = k
    · obtain ⟨k, hkeq⟩ := hk
      have hk' : ∃ k : ℤ, 2 * q.α₁ = k := ⟨k, hkeq⟩
      have hk_nonneg : 0 ≤ k := by
        have hre : 2 * q.α₁.re = (k : ℝ) := by simpa using congrArg Complex.re hkeq
        have : (-1 : ℝ) < (k : ℝ) := by linarith
        have : (-1 : ℤ) < k := by exact_mod_cast this
        omega
      lift k to ℕ using hk_nonneg
      have hkm : 2 * q.α₁ = (k : ℂ) := by exact_mod_cast hkeq
      set γ : ℂ := μCK * ((π / 2 : ℝ) * I) - 1
      refine ⟨fun u ↦ !![1, γ * u ^ k; 0, 1], ?_, fun u hu ↦ ?_⟩
      · intro u; rw [← differentiableWithinAt_univ]
        refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
          DifferentiableAt.differentiableWithinAt ?_
        fin_cases i <;> fin_cases j
        · exact differentiableAt_const _
        · exact (differentiableAt_id.pow k).const_mul γ
        · exact differentiableAt_const _
        · exact differentiableAt_const _
      · have hkap0 : pvKappa q.α₁ q.c₁ = 0 := by rw [pvKappa, ite_eq_left hk']
        have hpow : exp (2 * q.α₁ * logCKPosI u) = u ^ k := by
          rw [hkm, logCKPosI]
          split_ifs
          · rw [exp_natCast_mul, exp_log hu]
          · rw [mul_sub, exp_sub, exp_natCast_mul, exp_log hu,
              show (k : ℂ) * (2 * π * I) = (k : ℤ) * (2 * π * I) by norm_cast,
              exp_int_mul_two_pi_mul_I, div_one]
        rw [logPow_add, pvConn_J0inv_ckDiag, hkap0, zero_mul, zero_sub]
        have hmid : !![1, -pvMu q.α₁ q.c₁ * ((π / 2 : ℝ) * I); 0, 1] * !![d, 0; 0, d⁻¹] =
            !![d, 0; 0, d⁻¹] * !![1, μCK * ((π / 2 : ℝ) * I); 0, 1] := by
          rw [← hμ_eq]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
          field_simp [hd0]
        have hsh : !![1, μCK * ((π / 2 : ℝ) * I); 0, 1] * !![1, -1; 0, 1] = !![1, γ; 0, 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [γ]; ring
        calc Lα * logPow q.α₁ (-pvMu q.α₁ q.c₁) (logCKPosI u) *
              !![1, -pvMu q.α₁ q.c₁ * ((π / 2 : ℝ) * I); 0, 1] *
              (!![d, 0; 0, d⁻¹] * !![1, -1; 0, 1])
            = Lα * (logPow q.α₁ (-pvMu q.α₁ q.c₁) (logCKPosI u) * !![d, 0; 0, d⁻¹]) *
                (!![1, μCK * ((π / 2 : ℝ) * I); 0, 1] * !![1, -1; 0, 1]) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc !![1, -pvMu q.α₁ q.c₁ * ((π / 2 : ℝ) * I); 0, 1] !![d, 0; 0, d⁻¹],
                hmid]
              simp only [Matrix.mul_assoc]
          _ = Lα * !![d, 0; 0, d⁻¹] * (logPow q.α₁ μCK (logCKPosI u) * !![1, γ; 0, 1]) := by
              rw [logPow_mul_diag _ _ _ _ hd0, hμ_eq, hsh]; simp only [Matrix.mul_assoc]
          _ = Lα * !![d, 0; 0, d⁻¹] * !![1, γ * u ^ k; 0, 1] *
                logPow q.α₁ μCK (logCKPosI u) * ckPosIConn q 0 := by
              rw [← upper_pow_mul_logPow hpow]
              have hG : ckPosIConn q 0 = 1 := by simp [ckPosIConn, ite_eq_left hk']
              rw [hG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    · refine ⟨fun _ ↦ 1, differentiable_const _, fun u _ ↦ ?_⟩
      have hμ0 : -pvMu q.α₁ q.c₁ = 0 := by simp [pvMu, ite_eq_right hk]
      have hμCK0 : μCK = 0 := by simp [μCK, ite_eq_right hk]
      rw [logPow_add, pvConn_J0inv_ckDiag, hkap_eq hk, hμ0, zero_mul,
        show (!![1, (0 : ℂ); 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 by
          ext i j; fin_cases i <;> fin_cases j <;> simp, Matrix.mul_one]
      have hG : ckPosIConn q 0 = !![1, ckG q; 0, 1] := by simp [ckPosIConn, ite_eq_right hk]
      rw [hG, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (logPow q.α₁ 0 _),
        logPow_mul_diag _ _ _ _ hd0, mul_zero, hμCK0]
      simp only [Lα, Matrix.mul_assoc]
  -- Now prove the pointwise local-form identity on `ball I 2` off the contour:
  have hM_left : logMonodromy q.α₁ (-pvMu q.α₁ q.c₁) * q.connLeft 0 =
      pvConn q.α₁ q.c₁ * q.J 2 * q.J 3 := by
    have h1 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 → B * A * A⁻¹ = B := fun A B hA ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [hA]; exact isUnit_one), Matrix.mul_one]
    change logMonodromy q.α₁ (-pvMu q.α₁ q.c₁) *
      (pvConn q.α₁ q.c₁ * (q.J 0)⁻¹ * (q.J 4)⁻¹) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pvConn_monodromy, ← pv_monodromy_left]
    simp only [← Matrix.mul_assoc]
    rw [h1 _ _ (det_pvJ 0), h1 _ _ (det_pvJ 4)]
  have hstep_pos :
      pvConn q.α₁ q.c₁ * ckDiag (-ckDeltaM q) =
        (pvConn q.α₁ q.c₁ * (q.J 0)⁻¹ * ckDiag (-ckDeltaE q)) * !![1, -1; 1, 0] ∧
      pvConn q.α₁ q.c₁ * ckDiag (-ckDeltaL q) =
        (pvConn q.α₁ q.c₁ * ckDiag (-ckDeltaM q)) *
          !![exp (-(2 * π * I * q.β₁)), 0; 0, exp (2 * π * I * q.β₁)] ∧
      pvConn q.α₁ q.c₁ * q.J 2 * ckDiag (-ckDeltaL q) =
        (pvConn q.α₁ q.c₁ * ckDiag (-ckDeltaL q)) *
          !![1, exp (2 * π * I * (q.α₁ + q.β₁)); 0, 1] := by
    obtain ⟨hj0, _, hj2, _, _, _, hjM, _⟩ := ck_jump_matrices q
    refine ⟨?_, ?_, ?_⟩
    · rw [← hj0]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ckDiag (-ckDeltaE q)), ckDiag_neg_mul, Matrix.one_mul,
        ← Matrix.mul_assoc (q.J 0)⁻¹, Matrix.nonsing_inv_mul _ (isUnit_det_pvJ 0), Matrix.one_mul]
    · rw [← hjM]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ckDiag (-ckDeltaM q)), ckDiag_neg_mul, Matrix.one_mul]
    · rw [← hj2]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ckDiag (-ckDeltaL q)), ckDiag_neg_mul, Matrix.one_mul]
  have hlocal_pt : ∀ w : ℂ, dist w I < 2 →
      w ∈ ({w : ℂ | I * w ∈ (pvJumpData q).contour} ∪ (Ray.ofAngleAt I 0).closedCarrier)ᶜ →
      pvLocalLeft q (I * w - (-1)) * ckDiag (-ckDelta q (I * w)) =
        Lα * !![d, 0; 0, d⁻¹] * P (w - I) * ckLocalPosI q (w - I) := by
    intro w hdist hw
    set u := w - I
    have hu_norm : ‖u‖ < 2 := by simpa [u, dist_eq_norm] using hdist
    have hmem : I * w ∈ (pvJumpData q).contourᶜ := fun hc ↦ hw (Or.inl hc)
    have hnot0 : w ∉ (Ray.ofAngleAt I 0).closedCarrier := fun hc ↦ hw (Or.inr hc)
    have hIu : I * w - (-1) = I * u := by simp only [u]; linear_combination I_sq
    have hnot_ray0 : u ≠ 0 ∧ arg u ≠ 0 := by
      rwa [Ray.mem_closed_ofAngleAt, Ray.mem_closedCarrier_ofAngle
        ⟨by linarith, by linarith⟩, not_or] at hnot0
    have hu0 : u ≠ 0 := hnot_ray0.1
    have harg_ne : arg u ≠ 0 ∧ arg u ≠ π / 4 ∧ arg u ≠ π / 2 ∧ arg u ≠ 3 * π / 4 ∧
        arg u ≠ -(π / 2) := by
      have hre_I : (I * w).im = u.re := by simp [u]
      have hnot_im : (I * w).im ≠ 0 := pv_im_ne_zero hmem
      have hu_re_ne : u.re ≠ 0 := by rwa [← hre_I]
      refine ⟨hnot_ray0.2, ?_, ?_, ?_, ?_⟩
      · intro heq
        have h1 := (arg_log_I_mul_lt hu0 (by linarith)).1
        rw [heq] at h1
        have h2 := (pv_notMem (k := 2) hmem).2
        rw [pvBase, pvAngle] at h2
        change arg (I * w - (-1)) ≠ 3 * π / 4 at h2
        rw [hIu, h1] at h2; exact h2 (by ring)
      · intro heq
        exact hu_re_ne (by rw [← norm_mul_cos_arg u, heq, Real.cos_pi_div_two, mul_zero])
      · intro heq
        have h1 := (arg_log_I_mul_gt hu0 (by linarith)).1
        rw [heq] at h1
        have h2 := (pv_notMem (k := 4) hmem).2
        rw [pvBase, pvAngle] at h2
        change arg (I * w - (-1)) ≠ -(3 * π / 4) at h2
        rw [hIu, h1] at h2; exact h2 (by ring)
      · intro heq
        exact hu_re_ne (by rw [← norm_mul_cos_arg u, heq, Real.cos_neg, Real.cos_pi_div_two,
          mul_zero])
    have hre_I : (I * w).im = u.re := by simp [u]
    have him_I : (I * w).re = -1 - u.im := by simp [u]; ring
    have hu_im_lt2 : |u.im| < 2 := (abs_im_le_norm u).trans_lt hu_norm
    rw [hIu, pvLocalLeft]
    by_cases h1 : -(π / 2) < arg u ∧ arg u < 0
    · -- Region `VI`
      obtain ⟨ha, hl⟩ := arg_log_I_mul_lt hu0 (by linarith)
      have hre_pos : 0 < u.re := by
        rw [← norm_mul_cos_arg u]
        exact mul_pos (norm_pos_iff.2 hu0) (Real.cos_pos_of_mem_Ioo ⟨h1.1, by linarith⟩)
      have him_neg : u.im < 0 := by
        rw [← norm_mul_sin_arg u]
        exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hu0)
          (Real.sin_neg_of_neg_of_neg_pi_lt h1.2 (by linarith))
      have hdel : ckDelta q (I * w) = ckDeltaM q := by
        have h2 : -1 < (I * w).re ∧ (I * w).re < 1 := by
          rw [him_I]; constructor <;> linarith [(abs_lt.1 hu_im_lt2).1]
        rw [ckDelta, ite_eq_right (fun hc ↦ by linarith), ite_eq_left ⟨by linarith, h2⟩]
      have hsec : sectorForm pvAngleLeft (logPow q.α₁ (-pvMu q.α₁ q.c₁)) q.connLeft (I * u) =
          logPow q.α₁ (-pvMu q.α₁ q.c₁) (log (I * u)) * pvConn q.α₁ q.c₁ :=
        sectorForm_isSectorial pvAngleLeft_sector _ _ 2 (I * u) (mul_ne_zero I_ne_zero hu0)
          ⟨by change 0 < arg (I * u); linarith, by change arg (I * u) < 3 * π / 4; linarith⟩
      have hlck : logCKPosI u = log u := ite_eq_left (by linarith)
      have hq : ckPosISector u = 1 := ite_eq_left h1
      rw [hsec, hdel, hl, ← hlck, Matrix.mul_assoc, hstep_pos.1, ← Matrix.mul_assoc,
        hP_eq u hu0, ckLocalPosI, hq]
      simp only [ckPosIConn, μCK, Matrix.mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one]
    · by_cases h2 : 0 < arg u ∧ arg u < π / 4
      · -- Region `I`
        obtain ⟨ha, hl⟩ := arg_log_I_mul_lt hu0 (by linarith)
        have hre_pos : 0 < u.re := by
          rw [← norm_mul_cos_arg u]
          exact mul_pos (norm_pos_iff.2 hu0) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
        have him_pos : 0 < u.im := by
          rw [← norm_mul_sin_arg u]
          exact mul_pos (norm_pos_iff.2 hu0) (Real.sin_pos_of_pos_of_lt_pi h2.1 (by linarith))
        have hdel : ckDelta q (I * w) = ckDeltaL q := by
          rw [ckDelta, ite_eq_left ⟨by linarith, by rw [him_I]; linarith⟩]
        have hsec : sectorForm pvAngleLeft (logPow q.α₁ (-pvMu q.α₁ q.c₁)) q.connLeft (I * u) =
            logPow q.α₁ (-pvMu q.α₁ q.c₁) (log (I * u)) * pvConn q.α₁ q.c₁ :=
          sectorForm_isSectorial pvAngleLeft_sector _ _ 2 (I * u) (mul_ne_zero I_ne_zero hu0)
            ⟨by change 0 < arg (I * u); linarith, by change arg (I * u) < 3 * π / 4; linarith⟩
        have hlck : logCKPosI u = log u := ite_eq_left (by linarith)
        have hq : ckPosISector u = 2 := by rw [ckPosISector, ite_eq_right h1, ite_eq_left h2]
        rw [hsec, hdel, hl, ← hlck, Matrix.mul_assoc, hstep_pos.2.1, hstep_pos.1,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_eq u hu0, ckLocalPosI, hq]
        simp only [ckPosIConn, μCK, Matrix.mul_assoc, Matrix.cons_val_zero, Matrix.cons_val]
      · by_cases h3 : π / 4 < arg u ∧ arg u < 3 * π / 4
        · -- Region `II`: splits at `π/2`, cut cancels!
          have hlck : logCKPosI u = log u := ite_eq_left h3.2
          have hq : ckPosISector u = 3 := by
            rw [ckPosISector, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          by_cases h3a : arg u < π / 2
          · -- `II_a`: `π/4 < arg u < π/2`
            obtain ⟨ha, hl⟩ := arg_log_I_mul_lt hu0 h3a
            have hre_pos : 0 < u.re := by
              rw [← norm_mul_cos_arg u]
              exact mul_pos (norm_pos_iff.2 hu0)
                (Real.cos_pos_of_mem_Ioo ⟨by linarith, h3a⟩)
            have him_pos : 0 < u.im := by
              rw [← norm_mul_sin_arg u]
              exact mul_pos (norm_pos_iff.2 hu0)
                (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
            have hdel : ckDelta q (I * w) = ckDeltaL q := by
              rw [ckDelta, ite_eq_left ⟨by linarith, by rw [him_I]; linarith⟩]
            have hsec : sectorForm pvAngleLeft (logPow q.α₁ (-pvMu q.α₁ q.c₁)) q.connLeft (I * u) =
                logPow q.α₁ (-pvMu q.α₁ q.c₁) (log (I * u)) * (pvConn q.α₁ q.c₁ * q.J 2) :=
              sectorForm_isSectorial pvAngleLeft_sector _ _ 3 (I * u) (mul_ne_zero I_ne_zero hu0)
                ⟨by change 3 * π / 4 < arg (I * u); linarith, by change arg (I * u) < π; linarith⟩
            rw [hsec, hdel, hl, ← hlck, Matrix.mul_assoc (logPow _ _ _), hstep_pos.2.2,
              hstep_pos.2.1, hstep_pos.1,
              ← Matrix.mul_assoc (logPow _ _ _), ← Matrix.mul_assoc (logPow _ _ _),
              ← Matrix.mul_assoc (logPow _ _ _), hP_eq u hu0, ckLocalPosI, hq]
            simp only [ckPosIConn, μCK, Matrix.mul_assoc, Matrix.cons_val_zero, Matrix.cons_val]
          · -- `II_b`: `π/2 < arg u < 3π/4` (across `Γ₃`!)
            have h3b : π / 2 < arg u := lt_of_le_of_ne (not_lt.1 h3a) harg_ne.2.2.1.symm
            obtain ⟨ha, hl⟩ := arg_log_I_mul_gt hu0 h3b
            have hre_neg : u.re < 0 := by
              rw [← norm_mul_cos_arg u]
              exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hu0)
                (Real.cos_neg_of_pi_div_two_lt_of_lt h3b (by linarith))
            have hdel : ckDelta q (I * w) = ckDeltaE q := by
              rw [ckDelta, ite_eq_right (fun hc ↦ by linarith),
                ite_eq_right (fun hc ↦ by linarith)]
            have hsec : sectorForm pvAngleLeft (logPow q.α₁ (-pvMu q.α₁ q.c₁)) q.connLeft (I * u) =
                logPow q.α₁ (-pvMu q.α₁ q.c₁) (log (I * u)) * q.connLeft 0 :=
              sectorForm_isSectorial pvAngleLeft_sector _ _ 0 (I * u) (mul_ne_zero I_ne_zero hu0)
                ⟨by change -π < arg (I * u); linarith,
                 by change arg (I * u) < -(3 * π / 4); linarith⟩
            have hl_split : log (I * u) = (logCKPosI u + (π / 2 : ℝ) * I) - 2 * π * I := by
              rw [hl, hlck]; push_cast; ring
            have hmu_case : -pvMu q.α₁ q.c₁ = 0 ∨ ∃ k : ℤ, 2 * q.α₁ = k := by
              by_cases hkk : ∃ k : ℤ, 2 * q.α₁ = k
              · exact Or.inr hkk
              · exact Or.inl (by simp [pvMu, ite_eq_right hkk])
            have hJ3_eq : q.J 3 * ckDiag (-ckDeltaE q) = ckDiag (-ckDeltaL q) := by
              have hj3 := (ck_jump_matrices q).2.2.2.1
              have := congrArg (ckDiag (-ckDeltaL q) * ·) hj3
              simpa only [← Matrix.mul_assoc, ckDiag_neg_mul, Matrix.one_mul, Matrix.mul_one]
                using this
            rw [hsec, hdel, hl_split, logPow_sub hmu_case, Matrix.mul_assoc, Matrix.mul_assoc,
              ← Matrix.mul_assoc (logMonodromy q.α₁ _), hM_left,
              Matrix.mul_assoc (pvConn q.α₁ q.c₁ * q.J 2), hJ3_eq,
              hstep_pos.2.2, hstep_pos.2.1, hstep_pos.1,
              ← Matrix.mul_assoc (logPow _ _ _), ← Matrix.mul_assoc (logPow _ _ _),
              ← Matrix.mul_assoc (logPow _ _ _), hP_eq u hu0, ckLocalPosI, hq]
            simp only [ckPosIConn, μCK, Matrix.mul_assoc, Matrix.cons_val_zero, Matrix.cons_val]
        · -- Region `III`: `3π/4 < arg u ≤ π` or `-π < arg u < -π/2`
          have hq : ckPosISector u = 0 := by
            rw [ckPosISector, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          have h_III : arg (I * u) ∈ Ioo (-(3 * π / 4)) 0 ∧
              log (I * u) = logCKPosI u + (π / 2 : ℝ) * I ∧ u.re < 0 := by
            by_cases hgt34 : 3 * π / 4 < arg u
            · obtain ⟨ha, hl⟩ := arg_log_I_mul_gt hu0 (by linarith)
              have hlck : logCKPosI u = log u - 2 * π * I := ite_eq_right (not_lt.2 hgt34.le)
              have hre_neg : u.re < 0 := by
                rw [← norm_mul_cos_arg u]
                exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hu0)
                  (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
                    (by linarith [arg_le_pi u]))
              exact ⟨⟨by linarith, by linarith [arg_le_pi u]⟩,
                by rw [hl, hlck]; push_cast; ring, hre_neg⟩
            · have hltm : arg u < -(π / 2) := by
                have hle34 : arg u < 3 * π / 4 := lt_of_le_of_ne (not_lt.1 hgt34) harg_ne.2.2.2.1
                by_contra hge
                have hgt' : -(π / 2) < arg u := lt_of_le_of_ne (not_lt.1 hge) harg_ne.2.2.2.2.symm
                rcases lt_or_gt_of_ne harg_ne.1 with hlt0 | hgt0
                · exact h1 ⟨hgt', hlt0⟩
                · rcases lt_or_gt_of_ne harg_ne.2.1 with hlt4 | hgt4
                  · exact h2 ⟨hgt0, hlt4⟩
                  · exact h3 ⟨hgt4, hle34⟩
              obtain ⟨ha, hl⟩ := arg_log_I_mul_lt hu0 (by linarith)
              have hlck : logCKPosI u = log u := ite_eq_left (by linarith)
              have hre_neg : u.re < 0 := by
                rw [← norm_mul_cos_arg u]
                have hcos : Real.cos (arg u) < 0 := by
                  rw [← Real.cos_neg]
                  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
                    (by linarith [neg_pi_lt_arg u])
                exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hu0) hcos
              exact ⟨⟨by linarith [neg_pi_lt_arg u], by linarith⟩, by rw [hl, hlck], hre_neg⟩
          obtain ⟨hargIu, hl_eq, hre_neg⟩ := h_III
          have hdel : ckDelta q (I * w) = ckDeltaE q := by
            rw [ckDelta, ite_eq_right (fun hc ↦ by linarith), ite_eq_right (fun hc ↦ by linarith)]
          have hsec : sectorForm pvAngleLeft (logPow q.α₁ (-pvMu q.α₁ q.c₁)) q.connLeft (I * u) =
              logPow q.α₁ (-pvMu q.α₁ q.c₁) (log (I * u)) * (pvConn q.α₁ q.c₁ * (q.J 0)⁻¹) :=
            sectorForm_isSectorial pvAngleLeft_sector _ _ 1 (I * u) (mul_ne_zero I_ne_zero hu0)
              hargIu
          rw [hsec, hdel, hl_eq, Matrix.mul_assoc, hP_eq u hu0, ckLocalPosI, hq]
          simp only [μCK, Matrix.mul_assoc]
  obtain ⟨H, hH, hH'⟩ := h.localBehavior.1
  have hcont_I : Tendsto (fun w : ℂ ↦ I * w) (𝓝 I) (𝓝 (-1 : ℂ)) := by
    have hval : I * I = -1 := I_mul_I
    simpa [hval] using (continuous_const_mul I).tendsto I
  have hcont_c : Tendsto (fun w : ℂ ↦ I * w)
      (𝓝[({w : ℂ | I * w ∈ (pvJumpData q).contour} ∪ (Ray.ofAngleAt I 0).closedCarrier)ᶜ] I)
      (𝓝[(pvJumpData q).contourᶜ] (-1 : ℂ)) :=
    hcont_I.inf (tendsto_principal_principal.2 fun w hw hc ↦ hw (Or.inl hc))
  refine ⟨fun w ↦ ckLeft q s * H (I * w) * (Lα * !![d, 0; 0, d⁻¹] * P (w - I)), ?_, ?_⟩
  · filter_upwards [hcont_I.eventually hH] with w hw
    have hP' : DifferentiableAt ℂ (fun z ↦ P (z - I)) w :=
      (hP_diff (w - I)).comp w (differentiableAt_id.sub_const I)
    exact (((hw.comp w (differentiableAt_id.const_mul I)).const_mul _).mul
      (hP'.const_mul _))
  · filter_upwards [hcont_c.eventually hH',
      nhdsWithin_le_nhds (Metric.ball_mem_nhds I two_pos), self_mem_nhdsWithin]
      with w hw hball hwc
    change ckLeft q s * Ψ (I * w) * ckDiag (-ckDelta q (I * w)) = _
    rw [hw, Matrix.mul_assoc (ckLeft q s), Matrix.mul_assoc (H (I * w)),
      hlocal_pt w hball hwc]
    simp only [Matrix.mul_assoc]

/-- **Chapter 14 (`[ClaeysKrasovsky2015, (3.13)–(3.17)]`):** Local endpoint factor transfer at
`w = -i` (`ζ = +1`) for `ckPsi q s Ψ` when `Re α₂ > -1/2`: reproduces `ckLocalNegI q (w + i)`
(with exact `h`, `h_int`, and branch cut `Γ₃`) in all four regions `III, VI, V, IV`. -/
theorem ckPsi_local_negI {q : PVParam} {s : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hα₂ : -(1 / 2 : ℝ) < q.α₂.re) (h : (pvRHP q s).IsSolution Ψ) :
    HasLocalForm (fun w ↦ ckLocalNegI q (w + I)) (ckPsi q s Ψ)
      ({w : ℂ | I * w ∈ (pvJumpData q).contour} ∪ (Ray.ofAngleAt (-I) 0).closedCarrier) (-I) := by
  classical
  have hπ := Real.pi_pos
  set d : ℂ := -exp (π * I * (q.α₁ - q.α₂ + 2 * q.β₂) / 2)
  have hd0 : d ≠ 0 := neg_ne_zero.2 (exp_ne_zero _)
  have hd_inv_sq : d⁻¹ ^ 2 = exp (-(π * I * (q.α₁ - q.α₂ + 2 * q.β₂))) := by
    simp only [d, inv_neg]; rw [neg_sq, sq, ← exp_neg, ← exp_add]; congr 1; ring
  have hd_c2 : d⁻¹ ^ 2 * q.c₂ = exp (2 * π * I * q.α₂) - exp (-(2 * π * I * q.β₂)) := by
    rw [hd_inv_sq, PVParam.c₂, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc]
    simp only [← exp_add]; congr 1 <;> (congr 1; ring)
  set μCK : ℂ := if ∃ k : ℤ, 2 * q.α₂ = k then ckHInt q else 0
  have hμ_eq : d⁻¹ ^ 2 * (-pvMu q.α₂ q.c₂) = μCK := by
    by_cases hk : ∃ k : ℤ, 2 * q.α₂ = k
    · obtain ⟨k, hkeq⟩ := hk
      have hk' : ∃ k : ℤ, 2 * q.α₂ = k := ⟨k, hkeq⟩
      have hexp2 : exp (2 * π * I * q.α₂) ^ 2 = 1 := by
        rw [← exp_natCast_mul, exp_eq_one_iff]
        exact ⟨k, by push_cast; linear_combination (2 * π * I) * hkeq⟩
      have hexp_neg : exp (-(2 * π * I * q.α₂)) = exp (2 * π * I * q.α₂) := by
        rw [exp_neg]; exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hexp2)
      simp only [μCK, pvMu, ite_eq_left hk', ckHInt]
      have h1 : d⁻¹ ^ 2 * -(-(exp (2 * π * I * q.α₂) * q.c₂ / (2 * π * I))) =
          exp (2 * π * I * q.α₂) * (d⁻¹ ^ 2 * q.c₂) / (2 * π * I) := by ring
      rw [h1, hd_c2, hexp_neg]
      have hne : exp (2 * π * I * q.α₂) ≠ 0 := exp_ne_zero _
      have h2pi : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
      field_simp [hne, h2pi]
      linear_combination (exp (2 * π * I * q.α₂) - exp (-(2 * π * I * q.β₂))) * hexp2
    · simp [μCK, pvMu, ite_eq_right hk]
  have hsin_eq : 2 * I * Complex.sin (2 * π * q.α₂) =
      exp (2 * π * I * q.α₂) - exp (-(2 * π * I * q.α₂)) := by
    rw [Complex.sin]
    have e1 : exp (-(2 * π * q.α₂) * I) = exp (-(2 * π * I * q.α₂)) := by congr 1; ring
    have e2 : exp (2 * π * q.α₂ * I) = exp (2 * π * I * q.α₂) := by congr 1; ring
    rw [e1, e2]
    linear_combination (exp (-(2 * π * I * q.α₂)) - exp (2 * π * I * q.α₂)) * I_sq
  have hkap_eq : ¬ (∃ k : ℤ, 2 * q.α₂ = k) →
      pvKappa q.α₂ q.c₂ * exp (-(π * I * (q.α₁ - q.α₂ + 2 * q.β₂))) - 1 = ckH q := by
    intro hnk
    have hden : exp (2 * π * I * q.α₂) - exp (-(2 * π * I * q.α₂)) ≠ 0 := by
      intro hz
      refine hnk ?_
      have h2 : exp (2 * π * I * q.α₂) ^ 2 = 1 := by
        have hmul := congrArg (exp (2 * π * I * q.α₂) * ·) hz
        simp only [mul_sub, mul_zero, ← exp_add, add_neg_cancel, exp_zero] at hmul
        rw [sq, ← exp_add]
        linear_combination hmul
      rw [← exp_natCast_mul, exp_eq_one_iff] at h2
      obtain ⟨k, hk⟩ := h2
      exact ⟨k, mul_left_cancel₀ two_pi_I_ne_zero (by push_cast at hk; linear_combination hk)⟩
    rw [pvKappa, ite_eq_right hnk, ckH, hsin_eq, ← hd_inv_sq]
    have : q.c₂ / (exp (2 * π * I * q.α₂) - exp (-(2 * π * I * q.α₂))) * d⁻¹ ^ 2 - 1 =
        (d⁻¹ ^ 2 * q.c₂) / (exp (2 * π * I * q.α₂) - exp (-(2 * π * I * q.α₂))) - 1 := by ring
    rw [this, hd_c2]
    field_simp [hden]; ring
  set Lα : Matrix (Fin 2) (Fin 2) ℂ :=
    !![exp (q.α₂ * ((π / 2 : ℝ) * I)), 0; 0, exp (-(q.α₂ * ((π / 2 : ℝ) * I)))]
  obtain ⟨P, hP_diff, hP_eq⟩ : ∃ P : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      Differentiable ℂ P ∧
      ∀ u : ℂ, u ≠ 0 →
        logPow q.α₂ (-pvMu q.α₂ q.c₂) (logCKNegI u + (π / 2 : ℝ) * I) *
          (pvConn q.α₂ q.c₂ * (q.J 0)⁻¹ * ckDiag (-ckDeltaE q)) =
          Lα * !![d, 0; 0, d⁻¹] * P u *
            logPow q.α₂ μCK (logCKNegI u) * ckNegIConn q 0 := by
    by_cases hk : ∃ k : ℤ, 2 * q.α₂ = k
    · obtain ⟨k, hkeq⟩ := hk
      have hk' : ∃ k : ℤ, 2 * q.α₂ = k := ⟨k, hkeq⟩
      have hk_nonneg : 0 ≤ k := by
        have hre : 2 * q.α₂.re = (k : ℝ) := by simpa using congrArg Complex.re hkeq
        have : (-1 : ℝ) < (k : ℝ) := by linarith
        have : (-1 : ℤ) < k := by exact_mod_cast this
        omega
      lift k to ℕ using hk_nonneg
      have hkm : 2 * q.α₂ = (k : ℂ) := by exact_mod_cast hkeq
      set γ : ℂ := μCK * ((π / 2 : ℝ) * I) - 1
      refine ⟨fun u ↦ !![1, γ * u ^ k; 0, 1], ?_, fun u hu ↦ ?_⟩
      · intro u; rw [← differentiableWithinAt_univ]
        refine ModelRHP.differentiableWithinAt_matrix fun i j ↦
          DifferentiableAt.differentiableWithinAt ?_
        fin_cases i <;> fin_cases j
        · exact differentiableAt_const _
        · exact (differentiableAt_id.pow k).const_mul γ
        · exact differentiableAt_const _
        · exact differentiableAt_const _
      · have hkap0 : pvKappa q.α₂ q.c₂ = 0 := by rw [pvKappa, ite_eq_left hk']
        have hpow : exp (2 * q.α₂ * logCKNegI u) = u ^ k := by
          rw [hkm, logCKNegI]
          split_ifs
          · rw [exp_natCast_mul, exp_log hu]
          · rw [mul_add, exp_add, exp_natCast_mul, exp_log hu,
              show (k : ℂ) * (2 * π * I) = (k : ℤ) * (2 * π * I) by norm_cast,
              exp_int_mul_two_pi_mul_I, mul_one]
        rw [logPow_add, pvConn_J0inv_ckDiag, hkap0, zero_mul, zero_sub]
        have hmid : !![1, -pvMu q.α₂ q.c₂ * ((π / 2 : ℝ) * I); 0, 1] * !![d, 0; 0, d⁻¹] =
            !![d, 0; 0, d⁻¹] * !![1, μCK * ((π / 2 : ℝ) * I); 0, 1] := by
          rw [← hμ_eq]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
          field_simp [hd0]
        have hsh : !![1, μCK * ((π / 2 : ℝ) * I); 0, 1] * !![1, -1; 0, 1] = !![1, γ; 0, 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [γ]; ring
        calc Lα * logPow q.α₂ (-pvMu q.α₂ q.c₂) (logCKNegI u) *
              !![1, -pvMu q.α₂ q.c₂ * ((π / 2 : ℝ) * I); 0, 1] *
              (!![d, 0; 0, d⁻¹] * !![1, -1; 0, 1])
            = Lα * (logPow q.α₂ (-pvMu q.α₂ q.c₂) (logCKNegI u) * !![d, 0; 0, d⁻¹]) *
                (!![1, μCK * ((π / 2 : ℝ) * I); 0, 1] * !![1, -1; 0, 1]) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc !![1, -pvMu q.α₂ q.c₂ * ((π / 2 : ℝ) * I); 0, 1] !![d, 0; 0, d⁻¹],
                hmid]
              simp only [Matrix.mul_assoc]
          _ = Lα * !![d, 0; 0, d⁻¹] * (logPow q.α₂ μCK (logCKNegI u) * !![1, γ; 0, 1]) := by
              rw [logPow_mul_diag _ _ _ _ hd0, hμ_eq, hsh]; simp only [Matrix.mul_assoc]
          _ = Lα * !![d, 0; 0, d⁻¹] * !![1, γ * u ^ k; 0, 1] *
                logPow q.α₂ μCK (logCKNegI u) * ckNegIConn q 0 := by
              rw [← upper_pow_mul_logPow hpow]
              have hH : ckNegIConn q 0 = 1 := by simp [ckNegIConn, ite_eq_left hk']
              rw [hH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    · refine ⟨fun _ ↦ 1, differentiable_const _, fun u _ ↦ ?_⟩
      have hμ0 : -pvMu q.α₂ q.c₂ = 0 := by simp [pvMu, ite_eq_right hk]
      have hμCK0 : μCK = 0 := by simp [μCK, ite_eq_right hk]
      rw [logPow_add, pvConn_J0inv_ckDiag, hkap_eq hk, hμ0, zero_mul,
        show (!![1, (0 : ℂ); 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 by
          ext i j; fin_cases i <;> fin_cases j <;> simp, Matrix.mul_one]
      have hH : ckNegIConn q 0 = !![1, ckH q; 0, 1] := by simp [ckNegIConn, ite_eq_right hk]
      rw [hH, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (logPow q.α₂ 0 _),
        logPow_mul_diag _ _ _ _ hd0, mul_zero, hμCK0]
      simp only [Lα, Matrix.mul_assoc]
  have hM_right : logMonodromy q.α₂ (-pvMu q.α₂ q.c₂) * q.connRight 0 =
      pvConn q.α₂ q.c₂ * (q.J 0)⁻¹ := by
    have h1 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 → B * A * A⁻¹ = B := fun A B hA ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [hA]; exact isUnit_one), Matrix.mul_one]
    change logMonodromy q.α₂ (-pvMu q.α₂ q.c₂) *
      (pvConn q.α₂ q.c₂ * (q.J 1)⁻¹ * (q.J 5)⁻¹) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pvConn_monodromy, ← pv_monodromy_right]
    simp only [← Matrix.mul_assoc]
    rw [h1 _ _ (det_pvJ 1), h1 _ _ (det_pvJ 5)]
  have hstep_neg :
      pvConn q.α₂ q.c₂ * ckDiag (-ckDeltaM q) =
        (pvConn q.α₂ q.c₂ * (q.J 0)⁻¹ * ckDiag (-ckDeltaE q)) * !![1, -1; 1, 0] ∧
      pvConn q.α₂ q.c₂ * ckDiag (-ckDeltaE q) =
        (pvConn q.α₂ q.c₂ * ckDiag (-ckDeltaM q)) *
          !![exp (2 * π * I * q.β₂), 0; 0, exp (-(2 * π * I * q.β₂))] ∧
      pvConn q.α₂ q.c₂ * (q.J 1)⁻¹ * ckDiag (-ckDeltaE q) =
        (pvConn q.α₂ q.c₂ * ckDiag (-ckDeltaE q)) *
          !![1, exp (-(2 * π * I * (q.α₂ + q.β₂))); 0, 1] := by
    obtain ⟨hj0, hj1, _, _, _, _, _, hjE⟩ := ck_jump_matrices q
    refine ⟨?_, ?_, ?_⟩
    · rw [← hj0]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ckDiag (-ckDeltaE q)), ckDiag_neg_mul, Matrix.one_mul,
        ← Matrix.mul_assoc (q.J 0)⁻¹, Matrix.nonsing_inv_mul _ (isUnit_det_pvJ 0), Matrix.one_mul]
    · have hinvE : ckDiag (ckDeltaM q) * ckDiag (-ckDeltaE q) =
          !![exp (2 * π * I * q.β₂), 0; 0, exp (-(2 * π * I * q.β₂))] := by
        have hmul : !![exp (-(2 * π * I * q.β₂)), 0; 0, exp (2 * π * I * q.β₂)] *
            !![exp (2 * π * I * q.β₂), 0; 0, exp (-(2 * π * I * q.β₂))] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [← exp_add]
        have h1 : (ckDiag (ckDeltaE q) * ckDiag (-ckDeltaM q)) *
            (ckDiag (ckDeltaM q) * ckDiag (-ckDeltaE q)) = 1 := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (ckDiag (-ckDeltaM q)), ckDiag_neg_mul, Matrix.one_mul,
            ckDiag_mul_neg]
        rw [hjE] at h1
        have h2 := congrArg (!![exp (2 * π * I * q.β₂), 0; 0, exp (-(2 * π * I * q.β₂))] * ·) h1
        have hmul' : !![exp (2 * π * I * q.β₂), 0; 0, exp (-(2 * π * I * q.β₂))] *
            !![exp (-(2 * π * I * q.β₂)), 0; 0, exp (2 * π * I * q.β₂)] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [← exp_add]
        simpa only [← Matrix.mul_assoc, hmul', Matrix.one_mul, Matrix.mul_one] using h2
      rw [← hinvE]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ckDiag (-ckDeltaM q)), ckDiag_neg_mul, Matrix.one_mul]
    · have hJ1inv : ckDiag (ckDeltaE q) * (q.J 1)⁻¹ * ckDiag (-ckDeltaE q) =
          !![1, exp (-(2 * π * I * (q.α₂ + q.β₂))); 0, 1] := by
        have hmul : !![1, -exp (-(2 * π * I * (q.α₂ + q.β₂))); 0, 1] *
            !![1, exp (-(2 * π * I * (q.α₂ + q.β₂))); 0, 1] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        have h1 : (ckDiag (ckDeltaE q) * q.J 1 * ckDiag (-ckDeltaE q)) *
            (ckDiag (ckDeltaE q) * (q.J 1)⁻¹ * ckDiag (-ckDeltaE q)) = 1 := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (ckDiag (-ckDeltaE q)), ckDiag_neg_mul, Matrix.one_mul,
            ← Matrix.mul_assoc (q.J 1), Matrix.mul_nonsing_inv _ (isUnit_det_pvJ 1),
            Matrix.one_mul, ckDiag_mul_neg]
        rw [hj1] at h1
        have h2 := congrArg (!![1, exp (-(2 * π * I * (q.α₂ + q.β₂))); 0, 1] * ·) h1
        have hmul' : !![1, exp (-(2 * π * I * (q.α₂ + q.β₂))); 0, 1] *
            !![1, -exp (-(2 * π * I * (q.α₂ + q.β₂))); 0, 1] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        simpa only [← Matrix.mul_assoc, hmul', Matrix.one_mul, Matrix.mul_one] using h2
      rw [← hJ1inv]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ckDiag (-ckDeltaE q)), ckDiag_neg_mul, Matrix.one_mul]
  have hlocal_pt : ∀ w : ℂ, dist w (-I) < 2 →
      w ∈ ({w : ℂ | I * w ∈ (pvJumpData q).contour} ∪ (Ray.ofAngleAt (-I) 0).closedCarrier)ᶜ →
      pvLocalRight q (I * w - 1) * ckDiag (-ckDelta q (I * w)) =
        Lα * !![d, 0; 0, d⁻¹] * P (w + I) * ckLocalNegI q (w + I) := by
    intro w hdist hw
    set u := w + I
    have hu_norm : ‖u‖ < 2 := by
      have : dist w (-I) = ‖u‖ := by rw [dist_eq_norm, sub_neg_eq_add]
      rwa [← this]
    have hmem : I * w ∈ (pvJumpData q).contourᶜ := fun hc ↦ hw (Or.inl hc)
    have hnot0 : w ∉ (Ray.ofAngleAt (-I) 0).closedCarrier := fun hc ↦ hw (Or.inr hc)
    have hIu : I * w - 1 = I * u := by simp only [u]; linear_combination -I_sq
    have hnot_ray0 : u ≠ 0 ∧ arg u ≠ 0 := by
      rw [Ray.mem_closed_ofAngleAt, sub_neg_eq_add,
        Ray.mem_closedCarrier_ofAngle ⟨by linarith, by linarith⟩, not_or] at hnot0
      exact hnot0
    have hu0 : u ≠ 0 := hnot_ray0.1
    have hre_I : (I * w).im = u.re := by simp [u]
    have him_I : (I * w).re = 1 - u.im := by simp [u]
    have hu_im_lt2 : |u.im| < 2 := (abs_im_le_norm u).trans_lt hu_norm
    have harg_ne : arg u ≠ 0 ∧ arg u ≠ π / 2 ∧ arg u ≠ -(π / 4) ∧ arg u ≠ -(3 * π / 4) := by
      have hu_re_ne : u.re ≠ 0 := by rw [← hre_I]; exact pv_im_ne_zero hmem
      refine ⟨hnot_ray0.2, ?_, ?_, ?_⟩
      · intro heq
        exact hu_re_ne (by rw [← norm_mul_cos_arg u, heq, Real.cos_pi_div_two, mul_zero])
      · intro heq
        have h1 := (arg_log_I_mul_lt hu0 (by linarith)).1
        rw [heq] at h1
        have h2 := (pv_notMem (k := 1) hmem).2
        rw [pvBase, pvAngle] at h2
        change arg (I * w - 1) ≠ π / 4 at h2
        rw [hIu, h1] at h2; exact h2 (by ring)
      · intro heq
        have h1 := (arg_log_I_mul_lt hu0 (by linarith)).1
        rw [heq] at h1
        have h2 := (pv_notMem (k := 5) hmem).2
        rw [pvBase, pvAngle] at h2
        change arg (I * w - 1) ≠ -(π / 4) at h2
        rw [hIu, h1] at h2; exact h2 (by ring)
    rw [hIu, pvLocalRight]
    by_cases h1 : 0 < arg u ∧ arg u < π / 2
    · -- Region `VI`
      obtain ⟨ha, hl⟩ := arg_log_I_mul_lt hu0 h1.2
      have hre_pos : 0 < u.re := by
        rw [← norm_mul_cos_arg u]
        exact mul_pos (norm_pos_iff.2 hu0) (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1.2⟩)
      have him_pos : 0 < u.im := by
        rw [← norm_mul_sin_arg u]
        exact mul_pos (norm_pos_iff.2 hu0) (Real.sin_pos_of_pos_of_lt_pi h1.1 (by linarith))
      have hdel : ckDelta q (I * w) = ckDeltaM q := by
        have h2 : -1 < (I * w).re ∧ (I * w).re < 1 := by
          rw [him_I]; constructor <;> linarith [(abs_lt.1 hu_im_lt2).2]
        rw [ckDelta, ite_eq_right (fun hc ↦ by linarith), ite_eq_left ⟨by linarith, h2⟩]
      have hsec : sectorForm pvAngleRight (logPow q.α₂ (-pvMu q.α₂ q.c₂)) q.connRight (I * u) =
          logPow q.α₂ (-pvMu q.α₂ q.c₂) (log (I * u)) * pvConn q.α₂ q.c₂ :=
        sectorForm_isSectorial pvAngleRight_sector _ _ 2 (I * u) (mul_ne_zero I_ne_zero hu0)
          ⟨by change π / 4 < arg (I * u); linarith, by change arg (I * u) < π; linarith⟩
      have hlck : logCKNegI u = log u := ite_eq_left (by linarith)
      have hq : ckNegISector u = 1 := ite_eq_left h1
      rw [hsec, hdel, hl, ← hlck, Matrix.mul_assoc, hstep_neg.1, ← Matrix.mul_assoc,
        hP_eq u hu0, ckLocalNegI, hq]
      simp only [ckNegIConn, μCK, Matrix.mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one]
    · by_cases h2 : -(π / 4) < arg u ∧ arg u < 0
      · -- Region `V`
        obtain ⟨ha, hl⟩ := arg_log_I_mul_lt hu0 (by linarith)
        have him_neg : u.im < 0 := by
          rw [← norm_mul_sin_arg u]
          exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hu0)
            (Real.sin_neg_of_neg_of_neg_pi_lt h2.2 (by linarith))
        have hdel : ckDelta q (I * w) = ckDeltaE q := by
          rw [ckDelta, ite_eq_right (fun hc ↦ by rw [him_I] at hc; linarith),
            ite_eq_right (fun hc ↦ by rw [him_I] at hc; linarith)]
        have hsec : sectorForm pvAngleRight (logPow q.α₂ (-pvMu q.α₂ q.c₂)) q.connRight (I * u) =
            logPow q.α₂ (-pvMu q.α₂ q.c₂) (log (I * u)) * pvConn q.α₂ q.c₂ :=
          sectorForm_isSectorial pvAngleRight_sector _ _ 2 (I * u) (mul_ne_zero I_ne_zero hu0)
            ⟨by change π / 4 < arg (I * u); linarith, by change arg (I * u) < π; linarith⟩
        have hlck : logCKNegI u = log u := ite_eq_left (by linarith)
        have hq : ckNegISector u = 2 := by rw [ckNegISector, ite_eq_right h1, ite_eq_left h2]
        rw [hsec, hdel, hl, ← hlck, Matrix.mul_assoc, hstep_neg.2.1, hstep_neg.1,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_eq u hu0, ckLocalNegI, hq]
        simp only [ckNegIConn, μCK, Matrix.mul_assoc, Matrix.cons_val_zero, Matrix.cons_val]
      · by_cases h3 : -(3 * π / 4) < arg u ∧ arg u < -(π / 4)
        · -- Region `IV`
          obtain ⟨ha, hl⟩ := arg_log_I_mul_lt hu0 (by linarith)
          have him_neg : u.im < 0 := by
            rw [← norm_mul_sin_arg u]
            exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hu0)
              (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
          have hdel : ckDelta q (I * w) = ckDeltaE q := by
            rw [ckDelta, ite_eq_right (fun hc ↦ by rw [him_I] at hc; linarith),
              ite_eq_right (fun hc ↦ by rw [him_I] at hc; linarith)]
          have hsec : sectorForm pvAngleRight (logPow q.α₂ (-pvMu q.α₂ q.c₂)) q.connRight (I * u) =
              logPow q.α₂ (-pvMu q.α₂ q.c₂) (log (I * u)) * (pvConn q.α₂ q.c₂ * (q.J 1)⁻¹) :=
            sectorForm_isSectorial pvAngleRight_sector _ _ 1 (I * u) (mul_ne_zero I_ne_zero hu0)
              ⟨by change -(π / 4) < arg (I * u); linarith,
               by change arg (I * u) < π / 4; linarith⟩
          have hlck : logCKNegI u = log u := ite_eq_left h3.1
          have hq : ckNegISector u = 3 := by
            rw [ckNegISector, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          rw [hsec, hdel, hl, ← hlck, Matrix.mul_assoc, hstep_neg.2.2, hstep_neg.2.1, hstep_neg.1,
            ← Matrix.mul_assoc (logPow _ _ _), ← Matrix.mul_assoc (logPow _ _ _),
            ← Matrix.mul_assoc (logPow _ _ _), hP_eq u hu0, ckLocalNegI, hq]
          simp only [ckNegIConn, μCK, Matrix.mul_assoc, Matrix.cons_val_zero, Matrix.cons_val]
        · -- Region `III`: `π/2 < arg u ≤ π` or `-π < arg u < -3π/4`
          have hq : ckNegISector u = 0 := by
            rw [ckNegISector, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          have h_III : arg (I * u) ∈ Ioo (-π) (-(π / 4)) ∧
              log (I * u) = (logCKNegI u + (π / 2 : ℝ) * I) - 2 * π * I ∧ u.re < 0 := by
            by_cases hgt2 : π / 2 < arg u
            · obtain ⟨ha, hl⟩ := arg_log_I_mul_gt hu0 hgt2
              have hlck : logCKNegI u = log u := ite_eq_left (by linarith)
              have hre_neg : u.re < 0 := by
                rw [← norm_mul_cos_arg u]
                exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hu0)
                  (Real.cos_neg_of_pi_div_two_lt_of_lt hgt2 (by linarith [arg_le_pi u]))
              exact ⟨⟨by linarith, by linarith [arg_le_pi u]⟩,
                by rw [hl, hlck]; push_cast; ring, hre_neg⟩
            · have hlt34 : arg u < -(3 * π / 4) := by
                have hlt2 : arg u < π / 2 := lt_of_le_of_ne (not_lt.1 hgt2) harg_ne.2.1
                by_contra hge
                have hgt34 : -(3 * π / 4) < arg u :=
                  lt_of_le_of_ne (not_lt.1 hge) harg_ne.2.2.2.symm
                rcases lt_or_gt_of_ne harg_ne.1 with hlt0 | hgt0
                · rcases lt_or_gt_of_ne harg_ne.2.2.1 with hlt4 | hgt4
                  · exact h3 ⟨hgt34, hlt4⟩
                  · exact h2 ⟨hgt4, hlt0⟩
                · exact h1 ⟨hgt0, hlt2⟩
              obtain ⟨ha, hl⟩ := arg_log_I_mul_lt hu0 (by linarith)
              have hlck : logCKNegI u = log u + 2 * π * I := ite_eq_right (not_lt.2 hlt34.le)
              have hre_neg : u.re < 0 := by
                rw [← norm_mul_cos_arg u]
                have hcos : Real.cos (arg u) < 0 := by
                  rw [← Real.cos_neg]
                  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
                    (by linarith [neg_pi_lt_arg u])
                exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hu0) hcos
              exact ⟨⟨by linarith [neg_pi_lt_arg u], by linarith⟩,
                by rw [hl, hlck]; push_cast; ring, hre_neg⟩
          obtain ⟨hargIu, hl_eq, hre_neg⟩ := h_III
          have hdel : ckDelta q (I * w) = ckDeltaE q := by
            rw [ckDelta, ite_eq_right (fun hc ↦ by linarith), ite_eq_right (fun hc ↦ by linarith)]
          have hsec : sectorForm pvAngleRight (logPow q.α₂ (-pvMu q.α₂ q.c₂)) q.connRight (I * u) =
              logPow q.α₂ (-pvMu q.α₂ q.c₂) (log (I * u)) * q.connRight 0 :=
            sectorForm_isSectorial pvAngleRight_sector _ _ 0 (I * u) (mul_ne_zero I_ne_zero hu0)
              hargIu
          have hmu_case : -pvMu q.α₂ q.c₂ = 0 ∨ ∃ k : ℤ, 2 * q.α₂ = k := by
            by_cases hkk : ∃ k : ℤ, 2 * q.α₂ = k
            · exact Or.inr hkk
            · exact Or.inl (by simp [pvMu, ite_eq_right hkk])
          rw [hsec, hdel, hl_eq, logPow_sub hmu_case, Matrix.mul_assoc, Matrix.mul_assoc,
            ← Matrix.mul_assoc (logMonodromy q.α₂ _), hM_right,
            hP_eq u hu0, ckLocalNegI, hq]
          simp only [μCK, Matrix.mul_assoc]
  obtain ⟨H, hH, hH'⟩ := h.localBehavior.2
  have hcont_negI : Tendsto (fun w : ℂ ↦ I * w) (𝓝 (-I)) (𝓝 (1 : ℂ)) := by
    have hval : I * (-I) = 1 := by linear_combination -I_sq
    simpa [hval] using (continuous_const_mul I).tendsto (-I)
  have hcont_c : Tendsto (fun w : ℂ ↦ I * w)
      (𝓝[({w : ℂ | I * w ∈ (pvJumpData q).contour} ∪ (Ray.ofAngleAt (-I) 0).closedCarrier)ᶜ] (-I))
      (𝓝[(pvJumpData q).contourᶜ] (1 : ℂ)) :=
    hcont_negI.inf (tendsto_principal_principal.2 fun w hw hc ↦ hw (Or.inl hc))
  refine ⟨fun w ↦ ckLeft q s * H (I * w) * (Lα * !![d, 0; 0, d⁻¹] * P (w + I)), ?_, ?_⟩
  · filter_upwards [hcont_negI.eventually hH] with w hw
    have hP' : DifferentiableAt ℂ (fun z ↦ P (z + I)) w :=
      (hP_diff (w + I)).comp w (differentiableAt_id.add_const I)
    exact (((hw.comp w (differentiableAt_id.const_mul I)).const_mul _).mul
      (hP'.const_mul _))
  · filter_upwards [hcont_c.eventually hH',
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (-I) two_pos), self_mem_nhdsWithin]
      with w hw hball hwc
    change ckLeft q s * Ψ (I * w) * ckDiag (-ckDelta q (I * w)) = _
    rw [hw, Matrix.mul_assoc (ckLeft q s), Matrix.mul_assoc (H (I * w)),
      hlocal_pt w hball hwc]
    simp only [Matrix.mul_assoc]

/-- **Chapter 14 (`[ClaeysKrasovsky2015, (3.51)–(3.54)]`):** Exact `P_V` `σ`-form equivalence under
`s = -2i s_hor` (`s_hor = i s / 2`, `β_j^{hor} = -β_j^{CK}`): for any `IsPVFamily q U N Ψ C`,
the shifted function `σ(s) := pvSigma C (i s / 2) - q.α₁² - q.α₂² + q.β² / 2` satisfies
Chapter 14 eq. `(14.2.5)` verbatim with `θ₁ = -α₁ - q.β/2`, `θ₂ = α₁ - q.β/2`,
`θ₃ = α₂ + q.β/2`, `θ₄ = -α₂ + q.β/2` (matching `(β₁^{CK} + β₂^{CK})/2 = -q.β/2`). -/
theorem ck_pv_sigma_equiv {q : PVParam} {U : Set ℂ} {N : ℕ}
    {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsPVFamily q U N Ψ C) {s : ℂ} (hs : I * s / 2 ∈ U) :
    let σ : ℂ → ℂ := fun t ↦ pvSigma C (I * t / 2) - q.α₁ ^ 2 - q.α₂ ^ 2 + q.β ^ 2 / 2
    let θ₁ := -q.α₁ - q.β / 2
    let θ₂ := q.α₁ - q.β / 2
    let θ₃ := q.α₂ + q.β / 2
    let θ₄ := -q.α₂ + q.β / 2
    (s * deriv (deriv σ) s) ^ 2 =
      (σ s - s * deriv σ s + 2 * deriv σ s ^ 2) ^ 2 -
        4 * (deriv σ s - θ₁) * (deriv σ s - θ₂) * (deriv σ s - θ₃) * (deriv σ s - θ₄) := by
  intro σ θ₁ θ₂ θ₃ θ₄
  have hU : IsOpen {t : ℂ | I * t / 2 ∈ U} := h.isOpen.preimage (by fun_prop)
  have hlin : ∀ t : ℂ, HasDerivAt (fun w : ℂ ↦ I * w / 2) (I / 2) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul I).div_const 2
  have h1 : ∀ t : ℂ, I * t / 2 ∈ U → HasDerivAt σ (deriv (pvSigma C) (I * t / 2) * (I / 2)) t :=
    fun t ht ↦ by
      have hd := (h.hasDerivAt_sigma ht).differentiableAt.hasDerivAt
      exact (((hd.comp t (hlin t)).sub_const _).sub_const _).add_const _
  have h2 : HasDerivAt (deriv σ) (deriv (deriv (pvSigma C)) (I * s / 2) * (I / 2) * (I / 2)) s := by
    have hd2 := (h.hasDerivAt_deriv_sigma hs).differentiableAt.hasDerivAt
    refine ((hd2.comp s (hlin s)).mul_const (I / 2)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hs] with t ht using (h1 t ht).deriv
  have hsf := h.sigma_form hs
  rw [h2.deriv, (h1 s hs).deriv]
  simp only [σ, θ₁, θ₂, θ₃, θ₄]
  generalize pvSigma C (I * s / 2) = S at hsf ⊢
  generalize deriv (pvSigma C) (I * s / 2) = S1 at hsf ⊢
  generalize deriv (deriv (pvSigma C)) (I * s / 2) = S2 at hsf ⊢
  have hS2 : (s * (S2 * (I / 2) * (I / 2))) ^ 2 = -(1 / 4 : ℂ) * (I * s / 2 * S2) ^ 2 := by
    ring_nf; simp [I_sq]; ring
  rw [hS2, hsf]
  ring_nf; simp [I_sq]; ring

end PainleveVLit

/-! ### 4. Chapter 15 (Painlevé XXXIV): `[IKO2008, §1.2]` left-triangular freedom -/

section PainleveXXXIVLit

/-- The weaker right-normalized `[IKO2008, §1.2]` Painlevé XXXIV model RHP with
`(ζ^{-σ₃/4} M)⁻¹ Ψ(ζ) e^{θ(ζ; s) σ₃} = I + O(ζ^{-1/2})`. -/
noncomputable def iko2008WeakRHP (α b κ c s : ℂ) : ModelRHP (Fin 2) (Fin 4) where
  toJumpData := p34JumpData α b
  localBehavior Ψ := HasLocalForm (p34Local α b κ c) Ψ (p34JumpData α b).contour 0
  leftFactor := airyLeft
  rightFactor ζ := !![exp (-p34Phase s ζ), 0; 0, exp (p34Phase s ζ)]
  expansion _ := 1
  decay := 1 / 2

/-- Conjugating a lower-triangular matrix `[[1, 0], [η, 1]]` by `airyLeft ζ` introduces a
`ζ^{-1/2}` perturbation: `(airyLeft ζ)⁻¹ [[1, 0], [η, 1]] airyLeft ζ = I + (η/2) ζ^{-1/2} [[-i, 1], [1, i]]`. -/
theorem airyLeft_conj_lower (η : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (airyLeft ζ)⁻¹ * !![1, 0; η, 1] * airyLeft ζ =
      1 + (η / 2 * ζ ^ (-(1 / 2 : ℂ))) • !![-I, 1; 1, I] := by
  have hs2 := sqrt_two_inv_sq
  have hqm := quarter_mul hζ
  have hneg2 : ζ ^ (-1 / 4 : ℂ) * ζ ^ (-1 / 4 : ℂ) = ζ ^ (-(1 / 2 : ℂ)) := by
    rw [← cpow_add _ _ hζ]; congr 1; ring
  rw [airyLeft_inv hζ, airyLeft_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, -one_div]
  · linear_combination (2 * ζ ^ (1 / 4 : ℂ) * ζ ^ (-1 / 4 : ℂ)) * hs2 + hqm -
      ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (1 / 4 : ℂ) * ζ ^ (-1 / 4 : ℂ)) * I_sq -
      (I * η * ζ ^ (-1 / 4 : ℂ) * ζ ^ (-1 / 4 : ℂ)) * hs2 - (I * η / 2) * hneg2
  · linear_combination (η * ζ ^ (-1 / 4 : ℂ) * ζ ^ (-1 / 4 : ℂ)) * hs2 + (η / 2) * hneg2 -
      ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * η * ζ ^ (-1 / 4 : ℂ) * ζ ^ (-1 / 4 : ℂ)) * I_sq
  · linear_combination (η * ζ ^ (-1 / 4 : ℂ) * ζ ^ (-1 / 4 : ℂ)) * hs2 + (η / 2) * hneg2
  · linear_combination (2 * ζ ^ (-1 / 4 : ℂ) * ζ ^ (1 / 4 : ℂ)) * hs2 + hqm -
      ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (-1 / 4 : ℂ) * ζ ^ (1 / 4 : ℂ)) * I_sq +
      (I * η * ζ ^ (-1 / 4 : ℂ) * ζ ^ (-1 / 4 : ℂ)) * hs2 + (I * η / 2) * hneg2

private theorem isBigO_airyLeft_conj_lower (η : ℂ) {l : Filter ℂ} (hl : l ≤ cobounded ℂ) :
    (fun ζ ↦ (airyLeft ζ)⁻¹ * !![1, 0; η, 1] * airyLeft ζ - 1) =O[l]
      fun ζ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ)) := by
  have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := by
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl]
      with ζ hζ using norm_pos_iff.1 hζ
  have hpow : (fun ζ : ℂ ↦ (η / 2 * ζ ^ (-(1 / 2 : ℂ))) •
      (!![-I, 1; 1, I] : Matrix (Fin 2) (Fin 2) ℂ)) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ)) := by
    refine IsBigO.of_bound (‖η / 2‖ * ‖(!![-I, 1; 1, I] : Matrix (Fin 2) (Fin 2) ℂ)‖) ?_
    filter_upwards [h0] with ζ hζ
    rw [norm_smul, norm_mul,
      show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ζ) _)]
    exact le_of_eq (by ring)
  refine hpow.congr' ?_ .rfl
  filter_upwards [h0] with ζ hζ
  rw [airyLeft_conj_lower η hζ, add_sub_cancel_left]

/-- Every solution of the standard left-normalized `p34RHP` solves the weaker right-normalized
`iko2008WeakRHP`. -/
theorem p34_isSolution_iko2008Weak {α b κ c s : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (p34RHP α b κ c s).IsSolution Ψ) :
    (iko2008WeakRHP α b κ c s).IsSolution Ψ := by
  refine ⟨hΨ.differentiableOn, hΨ.hasJump, hΨ.localBehavior, ?_⟩
  set l := (iko2008WeakRHP α b κ c s).atInfinity
  have hl : l ≤ cobounded ℂ := inf_le_left
  obtain ⟨hAL, hALinv⟩ := isBigO_airyLeft hl
  have hG : (fun ζ ↦ Ψ ζ * (p34Gauge s ζ)⁻¹ - 1) =O[l] fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
    refine hΨ.isBigO.congr_left fun ζ ↦ ?_
    change (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * Ψ ζ * (p34Gauge s ζ)⁻¹ - 1 = _
    rw [inv_one, Matrix.one_mul]
  have hmul : (fun ζ ↦ (airyLeft ζ)⁻¹ * (Ψ ζ * (p34Gauge s ζ)⁻¹ - 1) * airyLeft ζ) =O[l]
      fun ζ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ)) := by
    have h1 := (hALinv.mul hG).mul hAL
    refine h1.congr' .rfl ?_
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl] with ζ hζ
    rw [← Real.rpow_add hζ, ← Real.rpow_add hζ]
    congr 1; norm_num
  have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := by
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl]
      with ζ hζ using norm_pos_iff.1 hζ
  refine hmul.congr' ?_ .rfl
  filter_upwards [h0] with ζ hζ
  have huL : IsUnit (airyLeft ζ).det := by rw [det_airyLeft hζ]; exact isUnit_one
  change (airyLeft ζ)⁻¹ * (Ψ ζ * (airyLeft ζ *
    !![exp (-p34Phase s ζ), 0; 0, exp (p34Phase s ζ)])⁻¹ - 1) * airyLeft ζ =
    (airyLeft ζ)⁻¹ * Ψ ζ * !![exp (-p34Phase s ζ), 0; 0, exp (p34Phase s ζ)]⁻¹ - 1
  rw [Matrix.mul_inv_rev, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.nonsing_inv_mul _ huL]
  simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul _ huL, Matrix.mul_one]

/-- **Chapter 15 (`[IKO2008, §1.2]` left-triangular freedom):**
1. Under the weaker right-side `(I + O(ζ^{-1/2}))` normalization `iko2008WeakRHP` of
   `[IKO2008, §1.2]`, left multiplication by `L_η = [[1, 0], [η, 1]]` preserves analyticity,
   all jumps, origin behavior, and right-side `I + O(ζ^{-1/2})` asymptotics (as an exact `↔`);
2. In particular, for any solution `Ψ` of `p34RHP α b κ c s` and any `η ∈ ℂ`, `ζ ↦ [[1, 0], [η, 1]] * Ψ ζ`
   solves `iko2008WeakRHP α b κ c s`! -/
theorem iko2008_left_freedom {α b κ c s : ℂ} (η : ℂ) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} :
    ((iko2008WeakRHP α b κ c s).IsSolution Ψ ↔
      (iko2008WeakRHP α b κ c s).IsSolution fun ζ ↦ !![1, 0; η, 1] * Ψ ζ) ∧
    ((p34RHP α b κ c s).IsSolution Ψ →
      (iko2008WeakRHP α b κ c s).IsSolution fun ζ ↦ !![1, 0; η, 1] * Ψ ζ) := by
  have hfwd : ∀ (η' : ℂ) (Φ : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (iko2008WeakRHP α b κ c s).IsSolution Φ →
      (iko2008WeakRHP α b κ c s).IsSolution fun ζ ↦ !![1, 0; η', 1] * Φ ζ := by
    intro η' Φ hΦ
    set L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; η', 1]
    set l := (iko2008WeakRHP α b κ c s).atInfinity
    have hl : l ≤ cobounded ℂ := inf_le_left
    refine ⟨hΦ.differentiableOn.const_mul L, ?_, ?_, ?_⟩
    · intro k z hz hzb
      obtain ⟨A, hR, hL⟩ := hΦ.hasJump k z hz hzb
      exact ⟨L * A, hR.const_mul L, by rw [Matrix.mul_assoc]; exact hL.const_mul L⟩
    · obtain ⟨H, hH, hH'⟩ := hΦ.localBehavior
      refine ⟨fun z ↦ L * H z, hH.mono fun z hz ↦ hz.const_mul L,
        hH'.mono fun z hz ↦ by dsimp only; rw [hz, Matrix.mul_assoc]⟩
    · set E : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun ζ ↦
        (airyLeft ζ)⁻¹ * Φ ζ * !![exp (-p34Phase s ζ), 0; 0, exp (p34Phase s ζ)]⁻¹ - 1
      set K : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun ζ ↦
        (airyLeft ζ)⁻¹ * L * airyLeft ζ - 1
      have hE : E =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ)) := hΦ.isBigO
      have hK : K =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ)) := isBigO_airyLeft_conj_lower η' hl
      have hE1 : (fun ζ ↦ 1 + E ζ) =O[l] fun _ ↦ (1 : ℝ) := by
        have hdecay : (fun ζ : ℂ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ))) =O[l] fun _ ↦ (1 : ℝ) := by
          refine IsBigO.of_bound 1 ?_
          filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono hl]
            with ζ hζ
          rw [norm_one, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ζ) _)]
          exact Real.rpow_le_one_of_one_le_of_nonpos hζ (by norm_num)
        exact (isBigO_const_const (1 : Matrix (Fin 2) (Fin 2) ℂ) one_ne_zero _).add
          (hE.trans hdecay)
      have hsum : (fun ζ ↦ K ζ * (1 + E ζ) + E ζ) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ)) := by
        have hKE : (fun ζ ↦ K ζ * (1 + E ζ)) =O[l] fun ζ ↦ ‖ζ‖ ^ (-(1 / 2 : ℝ)) := by
          simpa only [mul_one] using hK.mul hE1
        exact hKE.add hE
      have h0 : ∀ᶠ ζ in l, ζ ≠ 0 := by
        filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl]
          with ζ hζ using norm_pos_iff.1 hζ
      refine hsum.congr' ?_ .rfl
      filter_upwards [h0] with ζ hζ
      have huL : IsUnit (airyLeft ζ).det := by rw [det_airyLeft hζ]; exact isUnit_one
      have h1E : 1 + E ζ =
          (airyLeft ζ)⁻¹ * Φ ζ * !![exp (-p34Phase s ζ), 0; 0, exp (p34Phase s ζ)]⁻¹ := by
        simp only [E, add_sub_cancel]
      change K ζ * (1 + E ζ) + E ζ =
        (airyLeft ζ)⁻¹ * (L * Φ ζ) * !![exp (-p34Phase s ζ), 0; 0, exp (p34Phase s ζ)]⁻¹ - 1
      rw [h1E]
      simp only [K, E, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (airyLeft ζ) (airyLeft ζ)⁻¹, Matrix.mul_nonsing_inv _ huL,
        Matrix.one_mul]
      abel
  refine ⟨⟨hfwd η Ψ, fun hL ↦ ?_⟩, fun hΨ ↦ hfwd η Ψ (p34_isSolution_iko2008Weak hΨ)⟩
  have hback := hfwd (-η) (fun ζ ↦ !![1, 0; η, 1] * Ψ ζ) hL
  have hinv : (!![1, 0; -η, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; η, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have heq : (fun ζ ↦ !![1, 0; -η, 1] * (!![1, 0; η, 1] * Ψ ζ)) = Ψ := by
    funext ζ; rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  rwa [heq] at hback

end PainleveXXXIVLit

/-! ### 5. Chapter 19 (3×3 Painlevé IV): `[WangZhu2025, Appendix A]` exponential-in-jumps transform -/

section WangZhu2025M

/-- Wang–Zhu's normalized matrix `m^p_WZ(ζ; y) := Ψ(ζ; y) e^{-θ(ζ; y)}` of
`[WangZhu2025, Appendix A, RH problem A.3]`. -/
noncomputable def wangZhuM (y : ℂ) (Ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ) (ζ : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Ψ ζ * (p43Gauge y ζ)⁻¹

/-- Wang–Zhu's 6-ray exponential-in-jumps data on `Σ₁..Σ₆` (all oriented outward):
`v_k(ζ; y) = e^{θ(ζ; y)} J_k e^{-θ(ζ; y)}`. -/
noncomputable def wangZhuJumpData (s₁ s₂ s₃ s₄ y : ℂ) : JumpData (Fin 3) (Fin 6) where
  ray k := Ray.ofAngle (piiAngle k)
  jump k ζ := p43Gauge y ζ * p43Jump s₁ s₂ s₃ s₄ k * (p43Gauge y ζ)⁻¹

/-- Explicit diagonal form of `e^{-θ(ζ; y)} = (p43Gauge y ζ)⁻¹`. -/
theorem p43Gauge_inv_eq (y ζ : ℂ) :
    (p43Gauge y ζ)⁻¹ = Matrix.diagonal fun i ↦ exp (-p43Phase i y ζ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [p43Gauge, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [← exp_add]
  · simp [hij]

/-- **Chapter 19 (`[WangZhu2025, Appendix A]`):** If `Ψ` solves `p43RHP s₁ s₂ s₃ s₄ y`, then
`m^p_WZ(ζ; y) := Ψ(ζ; y) e^{-θ(ζ; y)}` satisfies all six outward jump relations
`m^p_{WZ,+} = m^p_{WZ,-} (e^{θ} J_k e^{-θ})` on `Σ₁..Σ₆`. -/
theorem wangZhu_m_hasJump {s₁ s₂ s₃ s₄ y : ℂ} {Ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (p43RHP s₁ s₂ s₃ s₄ y).IsSolution Ψ) :
    (wangZhuJumpData s₁ s₂ s₃ s₄ y).HasJump (wangZhuM y Ψ) := by
  have hcont_inv : Continuous fun ζ ↦ (p43Gauge y ζ)⁻¹ := by
    simp_rw [p43Gauge_inv_eq]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact Continuous.cexp (Continuous.neg (by unfold p43Phase; fun_prop))
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
  refine h.hasJump.mul_right_holo (D' := wangZhuJumpData s₁ s₂ s₃ s₄ y) rfl fun k z _ _ ↦ ?_
  refine ⟨(p43Gauge y z)⁻¹, p43Gauge y z, (p43Gauge y z)⁻¹, ?_,
    (hcont_inv.tendsto z).mono_left nhdsWithin_le_nhds,
    (hcont_inv.tendsto z).mono_left nhdsWithin_le_nhds, rfl⟩
  exact Matrix.nonsing_inv_mul _ (by rw [det_p43Gauge]; exact isUnit_one)

/-- **Chapter 19 (`[WangZhu2025, Appendix A]`):** If `Ψ` solves `p43RHP s₁ s₂ s₃ s₄ y`, then
`m^p_WZ(ζ; y) := Ψ(ζ; y) e^{-θ(ζ; y)}` satisfies `m^p_WZ(ζ; y) - I = O(‖ζ‖⁻¹)` and
`m^p_WZ(ζ; y) → I` as `ζ → ∞` off `Σ` (and is analytic on `offRays piiAngle 0` and bounded at `0`). -/
theorem wangZhu_m_asymptotics {s₁ s₂ s₃ s₄ y : ℂ} {Ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (p43RHP s₁ s₂ s₃ s₄ y).IsSolution Ψ) :
    (fun ζ ↦ wangZhuM y Ψ ζ - 1) =O[(p43RHP s₁ s₂ s₃ s₄ y).atInfinity] (fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ)) ∧
    Tendsto (wangZhuM y Ψ) (p43RHP s₁ s₂ s₃ s₄ y).atInfinity (𝓝 1) := by
  have hO : (fun ζ ↦ wangZhuM y Ψ ζ - 1) =O[(p43RHP s₁ s₂ s₃ s₄ y).atInfinity]
      fun ζ ↦ ‖ζ‖ ^ (-1 : ℝ) := by
    refine h.isBigO.congr_left fun ζ ↦ ?_
    change (1 : Matrix (Fin 3) (Fin 3) ℂ)⁻¹ * Ψ ζ * (p43Gauge y ζ)⁻¹ - 1 =
      Ψ ζ * (p43Gauge y ζ)⁻¹ - 1
    rw [inv_one, Matrix.one_mul]
  refine ⟨hO, ?_⟩
  have hrpow : Tendsto (fun ζ : ℂ ↦ ‖ζ‖ ^ (-1 : ℝ)) (p43RHP s₁ s₂ s₃ s₄ y).atInfinity (𝓝 0) :=
    ((tendsto_rpow_neg_atTop one_pos).comp tendsto_norm_cobounded_atTop).mono_left inf_le_left
  have hsub : Tendsto (fun ζ ↦ wangZhuM y Ψ ζ - 1) (p43RHP s₁ s₂ s₃ s₄ y).atInfinity (𝓝 0) :=
    hO.trans_tendsto hrpow
  simpa only [sub_add_cancel, zero_add] using hsub.add_const (1 : Matrix (Fin 3) (Fin 3) ℂ)

end WangZhu2025M

end RiemannHilbert
