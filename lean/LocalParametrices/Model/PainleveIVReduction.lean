module

public import LocalParametrices.RiemannHilbert.Shift
public import LocalParametrices.Model.ParabolicCylinder
public import LocalParametrices.Model.PainleveIVLax

/-!
# The Painlevé IV model problem without a singularity at the origin

If `M = 1` and `ν = c₀ = 0`, `C₀ = 1`, the model problem is solved by parabolic cylinder functions
of `ξ + s`, for every `s`.

* `pivPC`: the parameters `s₁ = τ₊`, `s₂ = -e τ₋`, `s₄ = -e τ₊`, `s₅ = τ₋` with
  `e = exp (-2π p)`, and `κ = i p`.
* `pivPCSol`: the solution `exp (i s² σ₃ / 2) Q (ξ + s)`, with the matrix `Q` of chapter 10.
* `pivPC_isPIVFamily`: it is a family of solutions for all `s`, with the coefficients `pivPCCoeff`.
* `pivPC_exists`: the case of the chapter, `s₁ = r₀`, `s₅ = conj r₀`, for every complex `r₀`.
* `pivPC_residue`: `A₋₁ = 0`, and `p₁₁ = -κ s`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {p τp τm r t s : ℂ}

/-- The parameters with a trivial cyclic product. -/
noncomputable def pivPC (p τp τm : ℂ) : PIVParam where
  s₁ := τp
  s₂ := -τm * exp (-(2 * π * p))
  s₄ := -τp * exp (-(2 * π * p))
  s₅ := τm
  κ := I * p
  ν := 0
  c₀ := 0
  C₀ := 1

private theorem pivPC_exp (p : ℂ) : exp (2 * π * I * (I * p)) = exp (-(2 * π * p)) ∧
    exp (-(2 * π * I * (I * p))) = exp (2 * π * p) := by
  constructor <;> congr 1
  · linear_combination 2 * π * p * I_sq
  · linear_combination -(2 * π * p) * I_sq

theorem pivPC_J₃ : (pivPC p τp τm).J₃ = !![exp (-(2 * π * p)), 0; 0, exp (2 * π * p)] := by
  have h := pivPC_exp p
  change !![exp (2 * π * I * (I * p)), 0; 0, exp (-(2 * π * I * (I * p)))] = _
  rw [h.1, h.2]

/-- The cyclic product is the identity. -/
theorem pivPC_cyclic (h : τp * τm = exp (2 * π * p) - 1) : (pivPC p τp τm).cyclic = 1 := by
  obtain ⟨h1, h2⟩ := pivPC_exp p
  have e : exp (-(2 * π * p)) * exp (2 * π * p) = 1 := by rw [← exp_add]; simp
  rw [pivCyclic_eq, Matrix.one_fin_two]
  change !![exp (2 * π * I * (I * p)) + -τm * exp (-(2 * π * p)) * (-τp * exp (-(2 * π * p))) *
      exp (-(2 * π * I * (I * p))), exp (2 * π * I * (I * p)) * τm + -τm * exp (-(2 * π * p)) *
      (1 + -τp * exp (-(2 * π * p)) * τm) * exp (-(2 * π * I * (I * p)));
    τp * exp (2 * π * I * (I * p)) + -τp * exp (-(2 * π * p)) *
      (1 + τp * (-τm * exp (-(2 * π * p)))) * exp (-(2 * π * I * (I * p))),
      τp * τm * exp (2 * π * I * (I * p)) + (1 + τp * (-τm * exp (-(2 * π * p)))) *
      (1 + -τp * exp (-(2 * π * p)) * τm) * exp (-(2 * π * I * (I * p)))] = _
  rw [h1, h2]
  set x := exp (-(2 * π * p))
  set y := exp (2 * π * p)
  have h3 : τp * τm * x = 1 - x := by linear_combination x * h + e
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val', Fin.zero_eta,
    Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination (x * y) * h3 + (1 - x) * e
  · linear_combination (τm * x * y) * h3 - (τm * x) * e
  · linear_combination (τp * x * y) * h3 - (τp * x) * e
  · linear_combination (1 - 2 * y + y * τp * τm * x + y * (1 - x)) * h3 + (x - 1) * e + e

theorem pivPC_isData (h : τp * τm = exp (2 * π * p) - 1) : (pivPC p τp τm).IsData where
  det := Matrix.det_one
  log := .inl rfl
  «conj» := by
    rw [pivPC_cyclic h]
    change logMonodromy 0 0 * 1 = 1 * 1
    rw [logMonodromy_zero, Matrix.mul_one, Matrix.mul_one, Matrix.one_fin_two]; simp

/-! ### The solution -/

/-- `exp (i s² σ₃ / 2)`. -/
noncomputable def pivPCLeft (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (I * s ^ 2 / 2), 0; 0, exp (-(I * s ^ 2 / 2))]

/-- The entire matrices of the sectors, `exp (i s² σ₃ / 2) Q (ξ + s)`. -/
noncomputable def pivPCMat (p r t s : ℂ) (γ₁ γ₂ : ℝ) (ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pivPCLeft s * millerQ p r t γ₁ γ₂ (ξ + s)

/-- **The solution.** -/
noncomputable def pivPCSol (p r t s : ℂ) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  onSheets (pivPCMat p r t s)

theorem pivPCSol_isSectorial (p r t s : ℂ) : IsSectorial millerAngle (pivPCSol p r t s)
    fun k ↦ pivPCMat p r t s (millerSheet k).1 (millerSheet k).2 := onSheets_isSectorial _

set_option linter.flexible false in
private theorem exp_conj_lower (x y : ℂ) : !![exp (-(I * x ^ 2 / 2)), 0; 0, exp (I * x ^ 2 / 2)] *
    !![1, 0; y, 1] = !![1, 0; y * exp (I * x ^ 2), 1] *
      !![exp (-(I * x ^ 2 / 2)), 0; 0, exp (I * x ^ 2 / 2)] := by
  have e : exp (I * x ^ 2 / 2) = exp (I * x ^ 2) * exp (-(I * x ^ 2 / 2)) := by
    rw [← exp_add]; ring_nf
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  rw [e]; ring

set_option linter.flexible false in
private theorem exp_conj_upper (x y : ℂ) : !![exp (-(I * x ^ 2 / 2)), 0; 0, exp (I * x ^ 2 / 2)] *
    !![1, y; 0, 1] = !![1, y * exp (-(I * x ^ 2)); 0, 1] *
      !![exp (-(I * x ^ 2 / 2)), 0; 0, exp (I * x ^ 2 / 2)] := by
  have e : exp (-(I * x ^ 2 / 2)) = exp (-(I * x ^ 2)) * exp (I * x ^ 2 / 2) := by
    rw [← exp_add]; ring_nf
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  rw [e]; ring

/-- **The jump relations** between the entire matrices, at every point. -/
theorem pivPCMat_jump (h : MillerCoeff p τp τm r t) (s ξ : ℂ) :
    (∀ j : Fin 4, pivPCMat p r t s (millerSheet j.succ).1 (millerSheet j.succ).2 ξ =
      pivPCMat p r t s (millerSheet j.castSucc).1 (millerSheet j.castSucc).2 ξ *
        (pivPC p τp τm).jump j.castSucc) ∧
    pivPCMat p r t s (millerSheet 0).1 (millerSheet 0).2 ξ =
      pivPCMat p r t s (millerSheet 4).1 (millerSheet 4).2 ξ * (pivPC p τp τm).jump 4 := by
  obtain ⟨h1, h2⟩ := millerMat_jump h (ξ + s)
  constructor
  · intro j
    rw [pivPCMat, pivPCMat, millerQ, millerQ, h1 j, Matrix.mul_assoc (pivPCLeft s),
      Matrix.mul_assoc, Matrix.mul_assoc]
    congr 2
    match j with
    | 0 => exact (exp_conj_lower _ _).symm
    | 1 => exact (exp_conj_upper _ _).symm
    | 2 => exact (exp_conj_lower _ _).symm
    | 3 => exact (exp_conj_upper _ _).symm
  · rw [pivPCMat, pivPCMat, millerQ, millerQ, h2, Matrix.mul_assoc (pivPCLeft s),
      Matrix.mul_assoc, Matrix.mul_assoc]
    congr 2
    change !![exp (-(2 * π * p)), 0; 0, exp (2 * π * p)] * _ = _ * (pivPC p τp τm).J₃
    rw [pivPC_J₃, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp [mul_comm]

set_option linter.flexible false in
theorem differentiable_pivPCMat (p r t s : ℂ) (γ₁ γ₂ : ℝ) :
    Differentiable ℂ (pivPCMat p r t s γ₁ γ₂) := by
  have h1 : Differentiable ℂ fun ξ : ℂ ↦
      !![exp (-(I * ξ ^ 2 / 2)), 0; 0, exp (I * ξ ^ 2 / 2)] := by
    refine fun ξ ↦ differentiableWithinAt_univ.1 (ModelRHP.differentiableWithinAt_matrix
      fun i j ↦ DifferentiableAt.differentiableWithinAt ?_)
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have h2 : Differentiable ℂ (millerQ p r t γ₁ γ₂) := (differentiable_millerMat _ _ _ _ _).mul h1
  exact (h2.comp (differentiable_id.add_const s)).const_mul _

set_option linter.flexible false in
/-- Dependence on `s`. -/
theorem differentiable_pivPCMat_param (p r t ξ : ℂ) (γ₁ γ₂ : ℝ) :
    Differentiable ℂ fun s ↦ pivPCMat p r t s γ₁ γ₂ ξ := by
  have h1 : Differentiable ℂ pivPCLeft := by
    refine fun ξ ↦ differentiableWithinAt_univ.1 (ModelRHP.differentiableWithinAt_matrix
      fun i j ↦ DifferentiableAt.differentiableWithinAt ?_)
    fin_cases i <;> fin_cases j <;> simp [pivPCLeft] <;> fun_prop
  have h2 : Differentiable ℂ fun s ↦ millerQ p r t γ₁ γ₂ (ξ + s) := by
    have h3 := (differentiable_pivPCMat p r t 0 γ₁ γ₂).comp (differentiable_id.const_add ξ)
    have e : (fun s ↦ millerQ p r t γ₁ γ₂ (ξ + s)) =
        pivPCMat p r t 0 γ₁ γ₂ ∘ fun s ↦ ξ + id s := by
      funext s
      simp [pivPCMat, pivPCLeft, ← Matrix.one_fin_two]
    rw [e]; exact h3
  exact h1.mul h2

theorem pivPCSol_hasJump (h : MillerCoeff p τp τm r t) (s : ℂ) :
    (pivJumpData (pivPC p τp τm)).HasJump (pivPCSol p r t s) := by
  have hc := fun k z ↦ (differentiable_pivPCMat p r t s (millerSheet k).1
    (millerSheet k).2).continuous.continuousAt (x := z)
  exact (pivPCSol_isSectorial p r t s).hasJump millerAngle_isSectorAngles (fun _ ↦ rfl)
    (fun k z _ _ ↦ hc k z) (fun k z _ _ ↦ hc _ z) (fun z _ _ ↦ hc 0 z)
    (fun j z _ _ ↦ (pivPCMat_jump h s z).1 j) fun z _ _ ↦ (pivPCMat_jump h s z).2

/-- The solution is regular at the origin: `Ψ = H C k` with an entire function `H`. -/
theorem pivPCSol_local (h : MillerCoeff p τp τm r t) (s : ℂ) : HasLocalForm
    (pivLocal (pivPC p τp τm)) (pivPCSol p r t s) (pivJumpData (pivPC p τp τm)).contour 0 := by
  have hθ := millerAngle_isSectorAngles
  refine ⟨pivPCMat p r t s (millerSheet 2).1 (millerSheet 2).2,
    .of_forall fun z ↦ differentiable_pivPCMat _ _ _ _ _ _ z, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨h0, k, hk⟩ := hθ.exists_sector (pivRay _) hz
  have e : logPow (pivPC p τp τm).ν (pivPC p τp τm).c₀ (log z) = 1 := by
    change logPow 0 0 _ = 1
    rw [logPow, Matrix.one_fin_two]; simp
  rw [pivLocal, sectorForm_isSectorial hθ _ _ k z h0 hk, pivPCSol_isSectorial p r t s k z h0 hk]
  simp only [e, Matrix.one_mul]
  have h1 := (pivPCMat_jump h s z).1
  have e4 : ∀ x : ℂ, !![1, 0; x, 1] * !![1, 0; -x, 1] = 1 := fun x ↦ by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  have e5 : ∀ x : ℂ, !![1, x; 0, 1] * !![1, -x; 0, 1] = 1 := fun x ↦ by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  have m1 : pivPCMat p r t s (millerSheet 1).1 (millerSheet 1).2 z =
      pivPCMat p r t s (millerSheet 2).1 (millerSheet 2).2 z *
        !![1, -(pivPC p τp τm).s₅; 0, 1] := by
    have h2 : _ = _ * !![1, (pivPC p τp τm).s₅; 0, 1] := h1 1
    exact ((congrArg (· * _) h2).trans (by rw [Matrix.mul_assoc, e5, Matrix.mul_one]; rfl)).symm
  match k with
  | 0 =>
    change _ = _ * (1 * !![1, -(pivPC p τp τm).s₅; 0, 1] * !![1, 0; -(pivPC p τp τm).s₄, 1])
    have h2 : _ = _ * !![1, 0; (pivPC p τp τm).s₄, 1] := h1 0
    rw [Matrix.one_mul, ← Matrix.mul_assoc, ← m1]
    exact ((congrArg (· * _) h2).trans (by rw [Matrix.mul_assoc, e4, Matrix.mul_one]; rfl)).symm
  | 1 =>
    change _ = _ * (1 * !![1, -(pivPC p τp τm).s₅; 0, 1])
    rw [Matrix.one_mul]; exact m1
  | 2 => exact (Matrix.mul_one _).symm
  | 3 =>
    change _ = _ * (1 * !![1, 0; (pivPC p τp τm).s₁, 1])
    rw [Matrix.one_mul]; exact h1 2
  | 4 =>
    change _ = _ * (1 * !![1, 0; (pivPC p τp τm).s₁, 1] * !![1, (pivPC p τp τm).s₂; 0, 1])
    rw [Matrix.one_mul, ← Matrix.mul_assoc]
    exact (h1 3).trans (congrArg (· * _) (h1 2))

/-! ### The expansion at infinity -/

/-- The coefficients of the expansion: with `κ = i p`,
`p₁₁ = -κ s`, `p₁₂ = -i r exp (i s²) / 2`, `p₂₁ = i t exp (-i s²) / 2`,
`q₁₁ = iκ (κ + 1) / 4 + κ (κ + 1) s² / 2`, `q₂₂ = -iκ (κ - 1) / 4 + κ (κ - 1) s² / 2`,
`q₁₂ = (κ - 1) s p₁₂`, `q₂₁ = -(κ + 1) s p₂₁`. -/
noncomputable def pivPCCoeff (p r t : ℂ) : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | 1, s => !![-(I * p * s), -(I * r / 2) * exp (I * s ^ 2);
      I * t / 2 * exp (-(I * s ^ 2)), I * p * s]
  | 2, s => !![I * (I * p) * (I * p + 1) / 4 + I * p * (I * p + 1) / 2 * s ^ 2,
        (I * p - 1) * s * (-(I * r / 2) * exp (I * s ^ 2));
      -((I * p + 1) * s) * (I * t / 2 * exp (-(I * s ^ 2))),
        -(I * (I * p) * (I * p - 1) / 4) + I * p * (I * p - 1) / 2 * s ^ 2]
  | _ + 3, _ => 0

private theorem pow_bound {C x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    C * ‖x ^ (-((m + 3 : ℕ) : ℝ))‖ ≤ |C| * (x ^ 3)⁻¹ := by
  have h0 : 0 < x := by linarith
  rw [Real.rpow_neg h0.le, Real.rpow_natCast, Real.norm_of_nonneg (by positivity)]
  gcongr
  · exact le_abs_self C
  · omega

/-- The entries of the first column. -/
private theorem pivPC_columnU (p t : ℂ) {γ : ℝ} (hγ : exp (γ * I) ^ 2 = I) {S : Set ℂ}
    (hS : ∀ z ∈ S, |γ + arg z| ≤ π / 2) (s₀ : ℂ) :
    (fun q : ℂ × ℂ ↦ millerU p t γ (q.2 + q.1) 0 * exp (log q.2 * (I * p)) -
      (1 + (0 - I * p * q.1 * 1) * q.2⁻¹ + (-(p * (1 + I * p) / 4) - (I * p + 1) * q.1 * 0 +
        I * p * (I * p + 1) / 2 * q.1 ^ 2 * 1) * (q.2 ^ 2)⁻¹))
      =O[𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 S)] (fun q ↦ (‖q.2‖ ^ 3)⁻¹) ∧
    (fun q : ℂ × ℂ ↦ millerU p t γ (q.2 + q.1) 1 * exp (log q.2 * (I * p)) -
      (0 + (I * t / 2 - I * p * q.1 * 0) * q.2⁻¹ + (0 - (I * p + 1) * q.1 * (I * t / 2) +
        I * p * (I * p + 1) / 2 * q.1 ^ 2 * 0) * (q.2 ^ 2)⁻¹))
      =O[𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 S)] (fun q ↦ (‖q.2‖ ^ 3)⁻¹) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC⟩ := exists_millerU_bound p t hγ
  have hδ : π / 2 + π / 24 = 13 * π / 24 := by ring
  constructor
  · refine isBigO_shift (W := fun ξ ↦ millerU p t γ ξ 0) (κ := I * p)
      (A₀ := 1) (A₁ := 0) (A₂ := -(p * (1 + I * p) / 4)) (δ := π / 24) (C := |C|) (by positivity)
      (fun ξ ℓ h1 h2 h3 ↦ ?_) hS s₀
    refine (le_of_eq ?_).trans (((hC ξ ℓ h1 h2 (hδ ▸ h3)).1).trans ?_)
    · congr 1; ring
    · exact_mod_cast pow_bound h2 1
  · refine isBigO_shift (W := fun ξ ↦ millerU p t γ ξ 1) (κ := I * p)
      (A₀ := 0) (A₁ := I * t / 2) (A₂ := 0) (δ := π / 24)
      (C := |C| + ‖t * (1 + I * p) * (2 + I * p) / 8‖)
      (by positivity) (fun ξ ℓ h1 h2 h3 ↦ ?_) hS s₀
    have h4 := ((hC ξ ℓ h1 h2 (hδ ▸ h3)).2).trans (pow_bound (C := C) h2 2)
    calc _ = ‖(millerU p t γ ξ 1 * exp (ℓ * (I * p)) - (I * t / 2 * ξ⁻¹ -
          t * (1 + I * p) * (2 + I * p) / 8 * (ξ ^ 3)⁻¹)) -
          t * (1 + I * p) * (2 + I * p) / 8 * (ξ ^ 3)⁻¹‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ |C| * (‖ξ‖ ^ 3)⁻¹ + ‖t * (1 + I * p) * (2 + I * p) / 8‖ * (‖ξ‖ ^ 3)⁻¹ := by
        rw [norm_mul (_ / 8), norm_inv, norm_pow]
        gcongr
      _ = _ := by ring

/-- The entries of the second column. -/
private theorem pivPC_columnV (p r : ℂ) {γ : ℝ} (hγ : exp (γ * I) ^ 2 = -I) {S : Set ℂ}
    (hS : ∀ z ∈ S, |γ + arg z| ≤ π / 2) (s₀ : ℂ) :
    (fun q : ℂ × ℂ ↦ millerV p r γ (q.2 + q.1) 1 * exp (log q.2 * -(I * p)) -
      (1 + (0 - -(I * p) * q.1 * 1) * q.2⁻¹ + (-(p * (1 - I * p) / 4) - (-(I * p) + 1) * q.1 * 0 +
        -(I * p) * (-(I * p) + 1) / 2 * q.1 ^ 2 * 1) * (q.2 ^ 2)⁻¹))
      =O[𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 S)] (fun q ↦ (‖q.2‖ ^ 3)⁻¹) ∧
    (fun q : ℂ × ℂ ↦ millerV p r γ (q.2 + q.1) 0 * exp (log q.2 * -(I * p)) -
      (0 + (-(I * r / 2) - -(I * p) * q.1 * 0) * q.2⁻¹ +
        (0 - (-(I * p) + 1) * q.1 * -(I * r / 2) +
          -(I * p) * (-(I * p) + 1) / 2 * q.1 ^ 2 * 0) * (q.2 ^ 2)⁻¹))
      =O[𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 S)] (fun q ↦ (‖q.2‖ ^ 3)⁻¹) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC⟩ := exists_millerV_bound p r hγ
  have hδ : π / 2 + π / 24 = 13 * π / 24 := by ring
  constructor
  · refine isBigO_shift (W := fun ξ ↦ millerV p r γ ξ 1) (κ := -(I * p))
      (A₀ := 1) (A₁ := 0) (A₂ := -(p * (1 - I * p) / 4)) (δ := π / 24) (C := |C|) (by positivity)
      (fun ξ ℓ h1 h2 h3 ↦ ?_) hS s₀
    refine (le_of_eq ?_).trans (((hC ξ ℓ h1 h2 (hδ ▸ h3)).2).trans ?_)
    · congr 1; ring
    · exact_mod_cast pow_bound h2 1
  · refine isBigO_shift (W := fun ξ ↦ millerV p r γ ξ 0) (κ := -(I * p))
      (A₀ := 0) (A₁ := -(I * r / 2)) (A₂ := 0) (δ := π / 24)
      (C := |C| + ‖r * (1 - I * p) * (2 - I * p) / 8‖)
      (by positivity) (fun ξ ℓ h1 h2 h3 ↦ ?_) hS s₀
    have h4 := ((hC ξ ℓ h1 h2 (hδ ▸ h3)).1).trans (pow_bound (C := C) h2 2)
    calc _ = ‖(millerV p r γ ξ 0 * exp (ℓ * -(I * p)) - (-(I * r / 2) * ξ⁻¹ -
          r * (1 - I * p) * (2 - I * p) / 8 * (ξ ^ 3)⁻¹)) -
          r * (1 - I * p) * (2 - I * p) / 8 * (ξ ^ 3)⁻¹‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ |C| * (‖ξ‖ ^ 3)⁻¹ + ‖r * (1 - I * p) * (2 - I * p) / 8‖ * (‖ξ‖ ^ 3)⁻¹ := by
        rw [norm_mul (_ / 8), norm_inv, norm_pow]
        gcongr
      _ = _ := by ring

/-- `Ψ R⁻¹` on given sheets. -/
private theorem pivPCMat_mul_inv (p r t s : ℂ) (γ₁ γ₂ : ℝ) {ξ : ℂ} (h0 : ξ ≠ 0) :
    pivPCMat p r t s γ₁ γ₂ ξ * (pivRight (I * p) s ξ)⁻¹ =
      !![millerU p t γ₁ (ξ + s) 0 * exp (log ξ * (I * p)),
        exp (I * s ^ 2) * (millerV p r γ₂ (ξ + s) 0 * exp (log ξ * -(I * p)));
        exp (-(I * s ^ 2)) * (millerU p t γ₁ (ξ + s) 1 * exp (log ξ * (I * p))),
        millerV p r γ₂ (ξ + s) 1 * exp (log ξ * -(I * p))] := by
  have e : (pivRight (I * p) s ξ)⁻¹ = !![exp (log ξ * (I * p)) * exp (pivPhase s ξ), 0;
      0, exp (log ξ * -(I * p)) * exp (-pivPhase s ξ)] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [pivRight_eq h0, cpow_def_of_ne_zero h0, cpow_def_of_ne_zero h0, Matrix.mul_fin_two,
      Matrix.one_fin_two]
    simp only [← exp_add, mul_zero, zero_mul, add_zero, zero_add]
    congr <;> refine (congrArg exp ?_).trans exp_zero <;> ring
  have e1 : exp (I * s ^ 2 / 2) * (exp (-(I * (ξ + s) ^ 2 / 2)) * exp (pivPhase s ξ)) = 1 := by
    rw [← exp_add, ← exp_add, pivPhase]; refine (congrArg exp ?_).trans exp_zero; ring
  have e2 : exp (-(I * s ^ 2 / 2)) * (exp (I * (ξ + s) ^ 2 / 2) * exp (-pivPhase s ξ)) = 1 := by
    rw [← exp_add, ← exp_add, pivPhase]; refine (congrArg exp ?_).trans exp_zero; ring
  have e3 : exp (I * s ^ 2 / 2) * (exp (I * (ξ + s) ^ 2 / 2) * exp (-pivPhase s ξ)) =
      exp (I * s ^ 2) := by
    rw [← exp_add, ← exp_add, pivPhase]; congr 1; ring
  have e4 : exp (-(I * s ^ 2 / 2)) * (exp (-(I * (ξ + s) ^ 2 / 2)) * exp (pivPhase s ξ)) =
      exp (-(I * s ^ 2)) := by
    rw [← exp_add, ← exp_add, pivPhase]; congr 1; ring
  rw [e, pivPCMat, pivPCLeft, millerQ, millerMat]
  simp only [Matrix.mul_fin_two, mul_zero, zero_mul, add_zero, zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val', Fin.zero_eta,
    Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination (millerU p t γ₁ (ξ + s) 0 * exp (log ξ * (I * p))) * e1
  · linear_combination (millerV p r γ₂ (ξ + s) 0 * exp (log ξ * -(I * p))) * e3
  · linear_combination (millerU p t γ₁ (ξ + s) 1 * exp (log ξ * (I * p))) * e4
  · linear_combination (millerV p r γ₂ (ξ + s) 1 * exp (log ξ * -(I * p))) * e2

/-- **The expansion at infinity**, locally uniformly in `s`. -/
theorem pivPCSol_expansion (p τp τm r t s₀ : ℂ) : HasUniformExpansion s₀
    (cobounded ℂ ⊓ 𝓟 (pivJumpData (pivPC p τp τm)).contourᶜ) 3 (pivPCCoeff p r t)
    fun s ξ ↦ pivPCSol p r t s ξ * (pivRight (I * p) s ξ)⁻¹ := by
  have hθ := millerAngle_isSectorAngles
  let S : Fin 5 → Set ℂ := fun k ↦ {z | arg z ∈ Ioo (sectorLo millerAngle k) (millerAngle k)}
  refine isBigO_of_cover (S := fun k ↦ {q : ℂ × ℂ | q.2 ∈ S k}) (fun k ↦ ?_) ?_
  · have hle : 𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 (pivJumpData (pivPC p τp τm)).contourᶜ) ⊓
        𝓟 {q : ℂ × ℂ | q.2 ∈ S k} ≤ 𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 (S k)) := by
      refine tendsto_id'.1 (Tendsto.prodMk (tendsto_fst.mono_left inf_le_left)
        (tendsto_inf.2 ⟨(tendsto_snd.mono_right inf_le_left).mono_left inf_le_left, ?_⟩))
      exact tendsto_principal.2 (mem_inf_of_right (mem_principal_self _))
    refine IsBigO.mono ?_ hle
    obtain ⟨u0, u1⟩ := pivPC_columnU p t (millerSheet_sq k).1 (S := S k)
      (fun z hz ↦ (millerSheet_arg k hz).1) s₀
    obtain ⟨v1, v0⟩ := pivPC_columnV p r (millerSheet_sq k).2 (S := S k)
      (fun z hz ↦ (millerSheet_arg k hz).2) s₀
    have hc : ∀ ε : ℂ, (fun q : ℂ × ℂ ↦ exp (ε * q.1 ^ 2))
        =O[𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 (S k))] fun _ ↦ (1 : ℝ) := fun ε ↦ by
      have h1 : Continuous fun s : ℂ ↦ exp (ε * s ^ 2) := by fun_prop
      exact ((h1.tendsto s₀).comp tendsto_fst).isBigO_one ℝ
    have v0' := ((hc I).mul v0).congr_right fun _ ↦ one_mul _
    have u1' := ((hc (-I)).mul u1).congr_right fun _ ↦ one_mul _
    have hne : ∀ᶠ q : ℂ × ℂ in 𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 (S k)), q.2 ≠ 0 ∧ q.2 ∈ S k := by
      refine Filter.Eventually.prod_inr (p := fun z ↦ z ≠ 0 ∧ z ∈ S k)
        (Filter.Eventually.and ?_ ?_) (𝓝 s₀)
      · exact ((tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).mono
          fun z hz ↦ norm_pos_iff.1 hz).filter_mono inf_le_left
      · exact mem_inf_of_right (mem_principal_self _)
    refine isBigO_matrix fun i j ↦ ?_
    have key : ∀ᶠ q : ℂ × ℂ in 𝓝 s₀ ×ˢ (cobounded ℂ ⊓ 𝓟 (S k)),
        pivPCSol p r t q.1 q.2 * (pivRight (I * p) q.1 q.2)⁻¹ =
          !![millerU p t (millerSheet k).1 (q.2 + q.1) 0 * exp (log q.2 * (I * p)),
            exp (I * q.1 ^ 2) *
              (millerV p r (millerSheet k).2 (q.2 + q.1) 0 * exp (log q.2 * -(I * p)));
            exp (-(I * q.1 ^ 2)) *
              (millerU p t (millerSheet k).1 (q.2 + q.1) 1 * exp (log q.2 * (I * p))),
            millerV p r (millerSheet k).2 (q.2 + q.1) 1 * exp (log q.2 * -(I * p))] := by
      filter_upwards [hne] with q hq
      rw [pivPCSol_isSectorial p r t q.1 k q.2 hq.1 hq.2]
      exact pivPCMat_mul_inv p r t q.1 _ _ hq.1
    have hI := I_sq
    match i, j with
    | 0, 0 =>
      refine u0.congr' ?_ .rfl
      filter_upwards [key] with q hq
      rw [hq]
      simp [Finset.sum_range_succ, pivPCCoeff]
      linear_combination -(p * (I * p + 1) / 4 * (q.2 ^ 2)⁻¹) * hI
    | 0, 1 =>
      refine v0'.congr' ?_ .rfl
      filter_upwards [key] with q hq
      rw [hq]
      simp [Finset.sum_range_succ, pivPCCoeff]
      ring
    | 1, 0 =>
      refine u1'.congr' ?_ .rfl
      filter_upwards [key] with q hq
      rw [hq]
      simp [Finset.sum_range_succ, pivPCCoeff]
      ring
    | 1, 1 =>
      refine v1.congr' ?_ .rfl
      filter_upwards [key] with q hq
      rw [hq]
      simp [Finset.sum_range_succ, pivPCCoeff]
      linear_combination (p * (I * p - 1) / 4 * (q.2 ^ 2)⁻¹) * hI
  · refine Filter.Eventually.prod_inr (p := fun z ↦ ∃ k, z ∈ S k) ?_ (𝓝 s₀)
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    exact (hθ.exists_sector (pivRay _) hz).2

/-- **The parabolic cylinder solution** of the model problem, for every `s`. -/
theorem pivPCSol_isSolution (h : MillerCoeff p τp τm r t) (s : ℂ) :
    (pivRHP (pivPC p τp τm) s).IsSolution (pivPCSol p r t s) where
  differentiableOn := (pivPCSol_isSectorial p r t s).differentiableOn millerAngle_isSectorAngles
    (fun _ ↦ rfl) fun k z _ _ ↦ differentiable_pivPCMat _ _ _ _ _ _ z
  hasJump := pivPCSol_hasJump h s
  localBehavior := pivPCSol_local h s
  isBigO := by
    have h1 := ((pivPCSol_expansion p τp τm r t s).hasExpansion).mono (N' := 1) (by norm_num)
      inf_le_left
    refine IsBigO.congr h1 (fun z ↦ ?_) fun z ↦ ?_
    · simp [pivRHP, pivPCCoeff]; rfl
    · change _ = ‖z‖ ^ (-(1 : ℝ))
      rw [Real.rpow_neg_one, pow_one]

/-- It is the only solution. -/
theorem pivPC_unique (h : MillerCoeff p τp τm r t) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (pivRHP (pivPC p τp τm) s).IsSolution Ψ) :
    ∀ ξ ∈ (pivRHP (pivPC p τp τm) s).contourᶜ, Ψ ξ = pivPCSol p r t s ξ :=
  piv_unique Matrix.det_one hΨ (pivPCSol_isSolution h s)

/-- **A family of solutions** for all `s`: here the existence is proved. -/
theorem pivPC_isPIVFamily (h : MillerCoeff p τp τm r t) : IsPIVFamily (pivPC p τp τm) univ 0
    (pivPCSol p r t) (pivPCCoeff p r t) where
  isOpen := isOpen_univ
  isData := pivPC_isData h.compat
  pole := .inl rfl
  family := {
    isSolution := fun s _ ↦ pivPCSol_isSolution h s
    differentiableAt := fun s _ z hz ↦ by
      obtain ⟨h0, k, hk⟩ := millerAngle_isSectorAngles.exists_sector (pivRay _) hz
      refine ((differentiable_pivPCMat_param p r t z (millerSheet k).1
        (millerSheet k).2) s).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
      exact pivPCSol_isSectorial p r t s k z h0 hk
    expansion := fun s _ ↦ pivPCSol_expansion p τp τm r t s }

/-- **The case of the chapter**: `s₁ = r₀`, `s₅ = conj r₀` and `κ = i ν` with
`ν = log (1 + |r₀|²) / (2π)`. The problem is solvable for every `s`. -/
theorem pivPC_exists (r₀ : ℂ) : ∃ r t : ℂ, IsPIVFamily
    (pivPC (Real.log (1 + ‖r₀‖ ^ 2) / (2 * π) : ℝ) r₀ (starRingEnd ℂ r₀)) univ 0
    (pivPCSol (Real.log (1 + ‖r₀‖ ^ 2) / (2 * π) : ℝ) r t)
    (pivPCCoeff (Real.log (1 + ‖r₀‖ ^ 2) / (2 * π) : ℝ) r t) := by
  have hc : r₀ * starRingEnd ℂ r₀ =
      exp (2 * π * (Real.log (1 + ‖r₀‖ ^ 2) / (2 * π) : ℝ)) - 1 := by
    have e : (2 * π * (Real.log (1 + ‖r₀‖ ^ 2) / (2 * π) : ℝ) : ℂ) =
        (Real.log (1 + ‖r₀‖ ^ 2) : ℝ) := by
      have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast; field_simp
    rw [e, ← ofReal_exp, Real.exp_log (by positivity), mul_conj, normSq_eq_norm_sq]
    push_cast; ring
  obtain ⟨r, t, h⟩ := exists_millerCoeff hc (not_millerExceptional _ _ _)
  exact ⟨r, t, pivPC_isPIVFamily h⟩

/-- The residue at the origin vanishes, `z = u = v = 0`. -/
theorem pivPC_residue (h : MillerCoeff p τp τm r t) (s : ℂ) :
    pivRes (I * p) (pivPCCoeff p r t) s = 0 := by
  have e : exp (I * s ^ 2) * exp (-(I * s ^ 2)) = 1 := by rw [← exp_add]; simp
  have h1 := h.mul_eq
  have z0 : pivz (I * p) (pivPCCoeff p r t) s = 0 := by
    simp [pivz, pivPCCoeff]
    linear_combination (I ^ 3 * r * t / 2) * e + (I ^ 3 / 2) * h1 - I * p * I_sq
  have u0 : pivu (pivPCCoeff p r t) s = 0 := by simp [pivu, pivPCCoeff]; ring
  have v0 : pivv (pivPCCoeff p r t) s = 0 := by simp [pivv, pivPCCoeff]; ring
  rw [pivRes, z0, u0, v0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end RiemannHilbert
