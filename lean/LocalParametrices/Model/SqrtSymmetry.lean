module

public import LocalParametrices.Model.SqrtProblem
public import LocalParametrices.Model.PainleveXXXIVSymmetry

/-!
# Complex conjugation for problems with a square root at infinity

If the polynomial `p` is real for real `s`, and the reflection of the rays maps the jumps to
`σ₃ conj (J) ⁻¹ σ₃`, then the solution satisfies `σ₃ conj (Ψ (conj ζ)) σ₃ = Ψ ζ`.

* `sqrt_schwarz`: the symmetry of the solution.
* `sqrt_coeff_conj`: the symmetry of the coefficients at infinity.
* `sqrt_real`: `a₁` and `H = i b₁` are real, and `c₁` is imaginary.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {n : ℕ} {θ : Fin (n + 2) → ℝ} {J : Fin (n + 2) → Matrix (Fin 2) (Fin 2) ℂ}
  {p pz : ℂ → ℂ → ℂ} {s : ℂ}

/-- The reflection `e` of the rays, under which the jumps are symmetric. -/
structure IsSqrtReflection (θ : Fin (n + 2) → ℝ) (J : Fin (n + 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (e : Fin (n + 2) → Fin (n + 2)) : Prop where
  angle : ∀ j : Fin (n + 1), θ (e j.castSucc) = -θ j.castSucc
  last : e (Fin.last _) = Fin.last _
  jump : ∀ k, pauli₃ * (J (e k)).map conj * pauli₃ * J k = 1

theorem IsSqrtReflection.surjective (h : IsSectorAngles θ) {e : Fin (n + 2) → Fin (n + 2)}
    (he : IsSqrtReflection θ J e) : Function.Surjective e := by
  refine Finite.injective_iff_surjective.1 fun a b hab ↦ ?_
  have h1 : ∀ j : Fin (n + 1), e j.castSucc ≠ e (Fin.last _) := fun j hj ↦ by
    have h2 := he.angle j
    rw [hj, he.last, h.last] at h2
    linarith [(h.mem j.castSucc).1]
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast b => exact absurd hab.symm (h1 b)
  | cast a =>
    induction b using Fin.lastCases with
    | last => exact absurd hab (h1 a)
    | cast b =>
      have h2 := congrArg θ hab
      rw [he.angle, he.angle, neg_inj] at h2
      exact h.strictMono.injective h2

theorem sqrt_ray_refl (h : IsSectorAngles θ) {e : Fin (n + 2) → Fin (n + 2)}
    (he : IsSqrtReflection θ J e) (k) :
    (Ray.ofAngle (θ (e k))).dir = conj (Ray.ofAngle (θ k)).dir := by
  have h1 : ∀ x : ℝ, conj (exp (x * I)) = exp ((-x : ℝ) * I) := fun x ↦ by
    rw [← exp_conj]; simp
  rw [Ray.dir_ofAngle, Ray.dir_ofAngle, h1]
  induction k using Fin.lastCases with
  | cast j => rw [he.angle]
  | last =>
    rw [he.last, h.last, ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I]; norm_num

theorem sqrt_conj_mem (h : IsSectorAngles θ) {e : Fin (n + 2) → Fin (n + 2)}
    (he : IsSqrtReflection θ J e) {ζ : ℂ} (hζ : ζ ∈ (rayJumpData θ J).contourᶜ) :
    conj ζ ∈ (rayJumpData θ J).contourᶜ := by
  rw [h.mem_contour_compl fun _ ↦ rfl] at hζ ⊢
  obtain ⟨h0, h1⟩ := hζ
  have h2 : arg (conj ζ) = -arg ζ := by
    rw [arg_conj, ite_eq_right (show arg ζ ≠ π from h.last ▸ h1 (Fin.last _))]
  refine ⟨by simpa using h0, fun k ↦ ?_⟩
  rw [h2]
  induction k using Fin.lastCases with
  | cast j => exact fun h3 ↦ h1 _ ((neg_eq_iff_eq_neg.1 h3).trans (he.angle j).symm)
  | last =>
    intro h3
    rw [h.last] at h3
    linarith [neg_pi_lt_arg ζ]

theorem sqrtGauge_conj (hp : ∀ z, conj (p s (conj z)) = p s z) {ζ : ℂ} (h : ζ ∈ slitPlane) :
    pauli₃ * (sqrtGauge p s (conj ζ)).map conj * pauli₃ = sqrtGauge p s ζ := by
  have h1 := (mem_slitPlane_iff_arg.1 h).1
  have e : ∀ x : ℝ, conj ((conj ζ) ^ (x : ℂ)) = ζ ^ (x : ℂ) := fun x ↦ by
    rw [conj_cpow _ _ h1, conj_conj, conj_ofReal]
  have e1 := e (-1 / 4)
  have e2 := e (1 / 4)
  have e3 := e (1 / 2)
  push_cast at e1 e2 e3
  have e4 : conj (sqrtPhase p s (conj ζ)) = sqrtPhase p s ζ := by
    rw [sqrtPhase, map_mul, e3, hp, sqrtPhase]
  rw [sqrtGauge, sqrtGauge, airyLeft_eq, airyLeft_eq, Matrix.mul_fin_two, Matrix.mul_fin_two,
    pauli₃_map_conj]
  simp only [map_mul, mul_zero, add_zero, zero_add, ← exp_conj, map_neg, e4, e1, e2, conj_I,
    map_inv₀, conj_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Schwarz symmetry.** -/
theorem sqrt_schwarz (hD : IsSqrtData θ J p pz) {e : Fin (n + 2) → Fin (n + 2)}
    (he : IsSqrtReflection θ J e) (hp : ∀ z, conj (p s (conj z)) = p s z)
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : (sqrtRHP θ J p s).IsSolution Ψ) {ζ : ℂ}
    (hζ : ζ ∈ (rayJumpData θ J).contourᶜ) :
    pauli₃ * (Ψ (conj ζ)).map conj * pauli₃ = Ψ ζ := by
  have hpl := hD.isPiecewiseLinear
  -- the right factor is only symmetric off the negative axis
  have h1 : (sqrtRHP θ J p s).IsSolution fun ζ ↦ pauli₃ * (Ψ (conj ζ)).map conj * pauli₃ := by
    let R' : ModelRHP (Fin 2) (Fin (n + 2)) := { sqrtRHP θ J p s with
      rightFactor := fun z ↦ pauli₃ * (sqrtGauge p s (conj z)).map conj * pauli₃ }
    have key : R'.IsSolution fun ζ ↦ pauli₃ * (Ψ (conj ζ)).map conj * pauli₃ := by
      have h1 : 1 = pauli₃ * (1 : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ := by
        rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, pauli₃_mul_self]
      refine hΨ.comp_conj (R' := R') e (he.surjective hD.sector) (fun k ↦ (map_zero _).symm)
        (sqrt_ray_refl hD.sector he) (fun z ↦ sqrt_conj_mem hD.sector he)
        hpl.isClosed.isOpen_compl pauli₃_mul_self (fun k _ ↦ he.jump k) (fun z ↦ h1)
        (fun z ↦ rfl) (fun z ↦ h1) rfl ?_
      have ht0 : Tendsto (fun z : ℂ ↦ conj z) (𝓝 0) (𝓝 0) := by
        simpa using continuous_conj.tendsto (0 : ℂ)
      have ht : Tendsto (fun z : ℂ ↦ conj z) (𝓝[(rayJumpData θ J).contourᶜ] 0)
          (𝓝[(rayJumpData θ J).contourᶜ] 0) :=
        ht0.inf (tendsto_principal_principal.2 fun z hz ↦ sqrt_conj_mem hD.sector he hz)
      have h2 : Ψ =O[𝓝[(rayJumpData θ J).contourᶜ] 0] fun _ ↦ (1 : ℝ) := hΨ.localBehavior
      have h3 : (fun z ↦ (Ψ (conj z)).map conj) =O[𝓝[(rayJumpData θ J).contourᶜ] 0]
          fun _ ↦ (1 : ℝ) := by
        refine isBigO_matrix fun i j ↦ ?_
        refine (((isBigO_entry (g := fun _ ↦ 1) (h2.comp_tendsto ht) i j).norm_left).congr_left
          fun z ↦ ?_).of_norm_left
        exact (norm_conj _).symm
      change _ =O[𝓝[(rayJumpData θ J).contourᶜ] 0] fun _ ↦ (1 : ℝ)
      have h4 := ((isBigO_const_const pauli₃ (one_ne_zero (α := ℝ)) _).mul h3).mul
        (isBigO_const_const pauli₃ (one_ne_zero (α := ℝ)) _)
      simpa using h4
    refine ⟨key.differentiableOn, key.hasJump, key.localBehavior, key.isBigO.congr' ?_ .rfl⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    have e : R'.rightFactor z = sqrtGauge p s z := sqrtGauge_conj hp (hD.mem_slitPlane hz)
    rw [e]; rfl
  exact ((hD.admissible s).unique hΨ h1 ζ hζ).symm

variable {U : Set ℂ} {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The coefficients satisfy `σ₃ conj (Ψₖ) σ₃ = Ψₖ`. -/
theorem sqrt_coeff_conj (hD : IsSqrtData θ J p pz) {e : Fin (n + 2) → Fin (n + 2)}
    (he : IsSqrtReflection θ J e) (hp : ∀ z, conj (p s (conj z)) = p s z)
    (h : IsSqrtFamily θ J p U N Ψ C) (hU : IsOpen U) (hs : s ∈ U) {k : ℕ} (hk : k < N) :
    pauli₃ * (C k s).map conj * pauli₃ = C k s := by
  have hR := hD.isLaxProblem hU
  have := hR.neBot hs
  have hl : Tendsto (fun z : ℂ ↦ conj z) (cobounded ℂ ⊓ 𝓟 (rayJumpData θ J).contourᶜ)
      (cobounded ℂ ⊓ 𝓟 (rayJumpData θ J).contourᶜ) :=
    tendsto_conj_cobounded.inf
      (tendsto_principal_principal.2 fun z hz ↦ sqrt_conj_mem hD.sector he hz)
  have h1 := (h.expansion s hs).hasExpansion
  refine (((h1.comp_conj hl).const_mul pauli₃).mul_const pauli₃ |>.congr ?_
    fun _ _ ↦ rfl).unique inf_le_left h1 k hk
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  have e1 := sqrt_schwarz hD he hp (h.isSolution s hs) hz
  have e2 := sqrtGauge_conj hp (hD.mem_slitPlane hz)
  change pauli₃ * (Ψ s (conj z) * (sqrtGauge p s (conj z))⁻¹).map conj * pauli₃ =
    Ψ s z * (sqrtGauge p s z)⁻¹
  rw [← e1, ← e2, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv pauli₃_mul_self, map_conj_mul, ← map_conj_inv]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc pauli₃ pauli₃, pauli₃_mul_self, Matrix.one_mul]

/-- **Reality**: `a₁` and `H = i b₁` are real, and `b₁`, `c₁` are imaginary. -/
theorem sqrt_real (hD : IsSqrtData θ J p pz) {e : Fin (n + 2) → Fin (n + 2)}
    (he : IsSqrtReflection θ J e) (hp : ∀ z, conj (p s (conj z)) = p s z)
    (h : IsSqrtFamily θ J p U N Ψ C) (hU : IsOpen U) (hs : s ∈ U) (hN : 1 < N) :
    conj (sqrtA C s) = sqrtA C s ∧ conj (sqrtH C s) = sqrtH C s ∧
      conj (C 1 s 0 1) = -C 1 s 0 1 ∧ conj (C 1 s 1 0) = -C 1 s 1 0 := by
  have h1 := sqrt_coeff_conj hD he hp h hU hs hN
  rw [Matrix.eta_fin_two (C 1 s), pauli₃_map_conj] at h1
  have h2 := fun i j ↦ congrFun (congrFun h1 i) j
  have h3 : conj (C 1 s 0 1) = -C 1 s 0 1 := neg_eq_iff_eq_neg.1 (h2 0 1)
  refine ⟨h2 0 0, ?_, h3, neg_eq_iff_eq_neg.1 (h2 1 0)⟩
  rw [sqrtH, map_mul, h3, conj_I]; ring

end RiemannHilbert
