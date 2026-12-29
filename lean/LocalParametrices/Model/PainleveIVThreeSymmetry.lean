module

public import LocalParametrices.Model.PainleveIVThree
public import LocalParametrices.Model.PainleveIIHomogeneous

/-!
# Symmetries of the three by three Painlevé IV model problem

* `ModelRHP.IsSolution.comp_rot`: rotation by a unimodular number `c`, for rays from the origin.
* `p43_rotation`: the threefold symmetry `Ψ ζ = A Ψ (ω ζ) A⁻¹`.
* `p43_coeff_one`: hence `Ψ₁` depends on three functions `φ₁, φ₂, φ₃` only.
* `p43_schwarz`: for real `y` and real data, `Ψ ζ = B conj (Ψ (conj ζ)) B`, and
  `p43_coeff_real`: then `φ₁ = conj φ₂`, and `φ₃` is real.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-! ### Rotations -/

section Rotation

variable {n ι ι' : Type*} [Fintype n] [DecidableEq n] {c : ℂ}

theorem conjugate_mul {A A' X Y : Matrix n n ℂ} (h : A' * A = 1) :
    A * X * A' * (A * Y * A') = A * (X * Y) * A' := by
  calc _ = A * X * (A' * A) * Y * A' := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem conjugate_inv {A A' X : Matrix n n ℂ} (h : A * A' = 1) :
    (A * X * A')⁻¹ = A * X⁻¹ * A' := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h,
    Matrix.inv_eq_left_inv h, Matrix.mul_assoc]

/-- The jump relation under `z ↦ c z`, `|c| = 1`, for rays from the origin. -/
theorem JumpData.HasJump.comp_rot {D : JumpData n ι} {D' : JumpData n ι'} {Ψ : ℂ → Matrix n n ℂ}
    (h : D.HasJump Ψ) (hc : c * conj c = 1) (e : ι' → ι)
    (hb : ∀ k, (D.ray k).base = 0) (hb' : ∀ k, (D'.ray k).base = 0)
    (hdir : ∀ k, (D.ray (e k)).dir = c * (D'.ray k).dir) {A A' : Matrix n n ℂ} (hA : A' * A = 1)
    (hJ : ∀ k z, D'.jump k z = A * D.jump (e k) (c * z) * A') :
    D'.HasJump fun z ↦ A * Ψ (c * z) * A' := by
  intro k z hz hzb
  have hsub : ∀ w : ℂ, (c * w - (D.ray (e k)).base) * conj (D.ray (e k)).dir =
      (w - (D'.ray k).base) * conj (D'.ray k).dir := by
    intro w; rw [hb, hb', hdir, map_mul]; linear_combination (w * conj (D'.ray k).dir) * hc
  have hz' : c * z ∈ (D.ray (e k)).carrier := by
    rw [Ray.mem_carrier_iff, hsub, ← Ray.mem_carrier_iff]; exact hz
  obtain ⟨X, hX, hX'⟩ := h (e k) (c * z) hz' (D.notMem_basePoints hb hz')
  have hn : Tendsto (fun w : ℂ ↦ c * w) (𝓝 z) (𝓝 (c * z)) := (continuous_const_mul c).tendsto z
  have hr : Tendsto (fun w : ℂ ↦ c * w) (𝓝[(D'.ray k).right] z) (𝓝[(D.ray (e k)).right] (c * z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hn.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w hw
      change ((c * w - _) * _).im < 0; rw [hsub]; exact hw⟩
  have hl : Tendsto (fun w : ℂ ↦ c * w) (𝓝[(D'.ray k).left] z) (𝓝[(D.ray (e k)).left] (c * z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hn.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w hw
      change 0 < ((c * w - _) * _).im; rw [hsub]; exact hw⟩
  refine ⟨A * X * A', ((hX.comp hr).const_mul A).mul_const A', ?_⟩
  rw [hJ, conjugate_mul hA]
  exact ((hX'.comp hl).const_mul A).mul_const A'

theorem tendsto_const_mul_cobounded' (hc : c ≠ 0) :
    Tendsto (fun z : ℂ ↦ c * z) (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_mul]
  exact tendsto_norm_cobounded_atTop.const_mul_atTop (norm_pos_iff.2 hc)

/-- **Rotation.** If the data of `R'` are those of `R` at `c z`, conjugated by `A`, then
`A Ψ(c z) A⁻¹` solves `R'`, provided that it satisfies the local condition. -/
theorem ModelRHP.IsSolution.comp_rot {R : ModelRHP n ι} {R' : ModelRHP n ι'}
    {Ψ : ℂ → Matrix n n ℂ} (h : R.IsSolution Ψ) (hc : c * conj c = 1) (e : ι' → ι)
    (hb : ∀ k, (R.ray k).base = 0) (hb' : ∀ k, (R'.ray k).base = 0)
    (hdir : ∀ k, (R.ray (e k)).dir = c * (R'.ray k).dir)
    (hΓ : ∀ z ∈ R'.contourᶜ, c * z ∈ R.contourᶜ) {A A' : Matrix n n ℂ} (hA : A' * A = 1)
    (hJ : ∀ k z, R'.jump k z = A * R.jump (e k) (c * z) * A')
    (hL : ∀ z, R'.leftFactor z = A * R.leftFactor (c * z) * A')
    (hR : ∀ z, R'.rightFactor z = A * R.rightFactor (c * z) * A')
    (hE : ∀ z, R'.expansion z = A * R.expansion (c * z) * A') (hdec : R'.decay = R.decay)
    (hloc : R'.localBehavior fun z ↦ A * Ψ (c * z) * A') :
    R'.IsSolution fun z ↦ A * Ψ (c * z) * A' where
  differentiableOn := ((h.differentiableOn.comp (differentiable_id.const_mul c).differentiableOn
    hΓ).const_mul A).mul_const A'
  hasJump := h.hasJump.comp_rot hc e hb hb' hdir hA hJ
  localBehavior := hloc
  isBigO := by
    have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hc
    have hn : ‖c‖ = 1 := by
      have h1 := congrArg norm hc
      rw [norm_mul, norm_conj, norm_one] at h1
      nlinarith [norm_nonneg c]
    have hA' := mul_eq_one_comm.1 hA
    have ht : Tendsto (fun z : ℂ ↦ c * z) R'.atInfinity R.atInfinity :=
      (tendsto_const_mul_cobounded' hc0).inf (tendsto_principal_principal.2 hΓ)
    have h1 := ((isBigO_const_const A (one_ne_zero (α := ℝ)) _).mul
      (h.isBigO.comp_tendsto ht)).mul (isBigO_const_const A' (one_ne_zero (α := ℝ)) _)
    refine h1.congr (fun z ↦ ?_) fun z ↦ ?_
    · rw [hL, hR, hE, conjugate_inv hA', conjugate_inv hA', conjugate_mul hA, conjugate_mul hA,
        Function.comp_apply, Matrix.mul_sub, Matrix.sub_mul]
    · simp [hdec, hn]

theorem HasExpansion.comp_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter ℂ} {N : ℕ} {a : ℕ → E} {M : ℂ → E} (h : HasExpansion l N a M)
    (hl : Tendsto (fun z : ℂ ↦ c * z) l l) :
    HasExpansion l N (fun k ↦ (c ^ k)⁻¹ • a k) fun z ↦ M (c * z) := by
  have h1 := IsBigO.comp_tendsto h hl
  refine (h1.trans (IsBigO.of_bound (‖c‖ ^ N)⁻¹ (.of_forall fun z ↦ ?_))).congr_left fun z ↦ ?_
  · simp [norm_mul, mul_pow, mul_comm]
  · simp only [Function.comp_apply, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_inv, mul_comm]

end Rotation

variable {s₁ s₂ s₃ s₄ y z ζ : ℂ} {Ψ Ψ' : ℂ → Matrix (Fin 3) (Fin 3) ℂ}

/-! ### The threefold symmetry -/

/-- The cyclic permutation matrix `A`. -/
def p43A : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The inverse of `A`. -/
def p43A' : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

theorem p43A'_mul : p43A' * p43A = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p43A, p43A']

theorem p43A_conj (X : Matrix (Fin 3) (Fin 3) ℂ) : p43A * X * p43A' =
    !![X 2 2, X 2 0, X 2 1; X 0 2, X 0 0, X 0 1; X 1 2, X 1 0, X 1 1] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [p43A, p43A']

theorem p43w_mul_conj : p43w * conj p43w = 1 := by
  rw [conj_p43w]; linear_combination p43w_cube

theorem p43_dir_rot (k : Fin 6) :
    (Ray.ofAngle (piiAngle (k + 2))).dir = p43w * (Ray.ofAngle (piiAngle k)).dir := by
  have key : ∀ a b : ℝ, (b = a + 2 * π / 3 ∨ b = a + 2 * π / 3 - 2 * π) →
      (Ray.ofAngle b).dir = p43w * (Ray.ofAngle a).dir := by
    intro a b h
    rw [Ray.dir_ofAngle, Ray.dir_ofAngle, p43w, ← exp_add]
    rcases h with rfl | rfl
    · congr 1; push_cast; ring
    · rw [show ((a + 2 * π / 3 - 2 * π : ℝ) : ℂ) * I =
        ((2 * π / 3 : ℝ) * I + a * I) - 2 * π * I by push_cast; ring, exp_sub, exp_two_pi_mul_I,
        div_one]
  refine key _ _ ?_
  fin_cases k
  · left; change -(π / 6) = -(5 * π / 6) + 2 * π / 3; ring
  · left; change π / 6 = -(π / 2) + 2 * π / 3; ring
  · left; change π / 2 = -(π / 6) + 2 * π / 3; ring
  · left; change 5 * π / 6 = π / 6 + 2 * π / 3; ring
  · right; change -(5 * π / 6) = π / 2 + 2 * π / 3 - 2 * π; ring
  · right; change -(π / 2) = 5 * π / 6 + 2 * π / 3 - 2 * π; ring

theorem p43_rot_mem (hζ : ζ ∈ offRays piiAngle 0) : p43w * ζ ∈ offRays piiAngle 0 := by
  rw [← p43Data_contour (s₁ := 0) (s₂ := 0) (s₃ := 0) (s₄ := 0)] at hζ ⊢
  intro h
  refine hζ ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  refine mem_iUnion.2 ⟨k + 4, ?_⟩
  have h1 := p43_dir_rot (k + 4)
  rw [show k + 4 + 2 = k by omega] at h1
  have e : (ζ - (Ray.ofAngle (piiAngle (k + 4))).base) * conj (Ray.ofAngle (piiAngle (k + 4))).dir =
      (p43w * ζ - (Ray.ofAngle (piiAngle k)).base) * conj (Ray.ofAngle (piiAngle k)).dir := by
    rw [h1, map_mul, Ray.base_ofAngle, Ray.base_ofAngle]
    linear_combination (-(ζ * conj (Ray.ofAngle (piiAngle (k + 4))).dir)) * p43w_mul_conj
  change 0 ≤ ((ζ - (Ray.ofAngle (piiAngle (k + 4))).base) *
    conj (Ray.ofAngle (piiAngle (k + 4))).dir).re ∧
    ((ζ - (Ray.ofAngle (piiAngle (k + 4))).base) *
      conj (Ray.ofAngle (piiAngle (k + 4))).dir).im = 0
  rw [e]; exact hk

theorem p43Phase_rot (y ζ : ℂ) : p43Phase 0 y ζ = p43Phase 2 y (p43w * ζ) ∧
    p43Phase 1 y ζ = p43Phase 0 y (p43w * ζ) ∧ p43Phase 2 y ζ = p43Phase 1 y (p43w * ζ) := by
  have c := p43w_cube
  refine ⟨?_, ?_, ?_⟩ <;> simp only [p43Phase, p43Lam] <;> simp
  · ring
  · ring
  · linear_combination (-(3 * y * ζ) - 27 / 4 * ζ ^ 2 * (p43w ^ 3 + 1)) * c

theorem p43Gauge_rot (y ζ : ℂ) : p43Gauge y ζ = p43A * p43Gauge y (p43w * ζ) * p43A' := by
  obtain ⟨h0, h1, h2⟩ := p43Phase_rot y ζ
  rw [p43A_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p43Gauge, h0, h1, h2]

theorem p43Jump_rot (k : Fin 6) :
    p43Jump s₁ s₂ s₃ s₄ k = p43A * p43Jump s₁ s₂ s₃ s₄ (k + 2) * p43A' := by
  rw [p43A_conj]
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [p43Jump]

theorem isBigO_conjugate {l : Filter ℂ} {F : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : F =O[l] fun _ ↦ (1 : ℝ)) (A A' : Matrix (Fin 3) (Fin 3) ℂ) :
    (fun z ↦ A * F z * A') =O[l] fun _ ↦ (1 : ℝ) := by
  simpa using ((isBigO_const_const A (one_ne_zero (α := ℝ)) _).mul h).mul
    (isBigO_const_const A' (one_ne_zero (α := ℝ)) _)

/-- **The threefold symmetry** `Ψ ζ = A Ψ (ω ζ) A⁻¹`. -/
theorem p43_rotation (hΨ : (p43RHP s₁ s₂ s₃ s₄ y).IsSolution Ψ) (hζ : ζ ∈ offRays piiAngle 0) :
    Ψ ζ = p43A * Ψ (p43w * ζ) * p43A' := by
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℂ) = p43A * 1 * p43A' := by
    rw [Matrix.mul_one, mul_eq_one_comm.1 p43A'_mul]
  have ht : Tendsto (fun z : ℂ ↦ p43w * z) (𝓝[offRays piiAngle 0] 0) (𝓝[offRays piiAngle 0] 0) := by
    have := ((continuous_const_mul p43w).tendsto (0 : ℂ)).inf
      (tendsto_principal_principal.2 fun z hz ↦ p43_rot_mem hz)
    rwa [mul_zero] at this
  refine p43_unique hΨ (hΨ.comp_rot (R' := p43RHP s₁ s₂ s₃ s₄ y) p43w_mul_conj (fun k ↦ k + 2)
    (fun _ ↦ rfl) (fun _ ↦ rfl) p43_dir_rot (fun z hz ↦ ?_) p43A'_mul (fun k _ ↦ p43Jump_rot k)
    (fun _ ↦ hone) (p43Gauge_rot y) (fun _ ↦ hone) rfl ?_) hζ
  · change z ∈ (p43Data s₁ s₂ s₃ s₄).contourᶜ at hz
    change _ ∈ (p43Data s₁ s₂ s₃ s₄).contourᶜ
    rw [p43Data_contour] at hz ⊢; exact p43_rot_mem hz
  · have hb : Ψ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ) := hΨ.localBehavior
    exact isBigO_conjugate (hb.comp_tendsto ht) _ _

/-- **The form of `Ψ₁`**: with `φ₁, φ₂, φ₃` the entries of its last row. -/
theorem p43_coeff_one (hΨ : (p43RHP s₁ s₂ s₃ s₄ y).IsSolution Ψ) {N : ℕ}
    {c : ℕ → Matrix (Fin 3) (Fin 3) ℂ}
    (hc : HasExpansion piiInf (N + 2) c fun z ↦ Ψ z * (p43Gauge y z)⁻¹) :
    c 1 = !![p43w ^ 2 * c 1 2 2, p43w ^ 2 * c 1 2 0, p43w ^ 2 * c 1 2 1;
      p43w * c 1 2 1, p43w * c 1 2 2, p43w * c 1 2 0; c 1 2 0, c 1 2 1, c 1 2 2] := by
  have hl : Tendsto (fun z : ℂ ↦ p43w * z) piiInf piiInf :=
    (tendsto_const_mul_cobounded' p43w_ne_zero).inf
      (tendsto_principal_principal.2 fun z hz ↦ p43_rot_mem hz)
  have h1 := ((hc.comp_const_mul hl).const_mul p43A).mul_const p43A'
  have h2 := h1.unique piiInf_le (hc.congr (by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
    rw [p43_rotation hΨ hζ, p43Gauge_rot y ζ, conjugate_inv (mul_eq_one_comm.1 p43A'_mul),
      conjugate_mul p43A'_mul]) fun _ _ ↦ rfl) 1 (by omega)
  have hw : p43w⁻¹ = p43w ^ 2 := inv_eq_of_mul_eq_one_right (by linear_combination p43w_cube)
  rw [pow_one, hw, p43A_conj] at h2
  have e : ∀ i j, c 1 i j = _ := fun i j ↦ (congrFun (congrFun h2 i) j).symm
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  simp at e00 e01 e02 e10 e11 e12
  have k := p43w_cube
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · exact e00
  · exact e01
  · exact e02
  · rw [e10, e02]; linear_combination p43w * c 1 2 1 * k
  · rw [e11, e00]; linear_combination p43w * c 1 2 2 * k
  · rw [e12, e01]; linear_combination p43w * c 1 2 0 * k

/-! ### The reflection -/

/-- The permutation matrix `B`. -/
def p43B : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

theorem p43B_mul_self : p43B * p43B = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p43B]

theorem p43B_conj (X : Matrix (Fin 3) (Fin 3) ℂ) : p43B * X * p43B =
    !![X 1 1, X 1 0, X 1 2; X 0 1, X 0 0, X 0 2; X 2 1, X 2 0, X 2 2] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [p43B]

theorem p43Phase_conj (hy : conj y = y) (ζ : ℂ) : conj (p43Phase 0 y ζ) = p43Phase 1 y (conj ζ) ∧
    conj (p43Phase 1 y ζ) = p43Phase 0 y (conj ζ) ∧
      conj (p43Phase 2 y ζ) = p43Phase 2 y (conj ζ) := by
  have c := p43w_cube
  have h : conj (27 / 4 : ℂ) = 27 / 4 := by
    rw [map_div₀]; simp only [map_ofNat]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [p43Phase, p43Lam, map_add, map_mul, map_pow, h, hy, map_ofNat] <;>
    simp [conj_p43w]
  linear_combination (3 * y * conj ζ * p43w +
    27 / 4 * conj ζ ^ 2 * p43w ^ 2 * (p43w ^ 3 + 1)) * c

theorem p43Gauge_conj (hy : conj y = y) (ζ : ℂ) :
    p43Gauge y ζ = p43B * (p43Gauge y (conj ζ)).map conj * p43B := by
  obtain ⟨h0, h1, h2⟩ := p43Phase_conj hy (conj ζ)
  rw [conj_conj] at h0 h1 h2
  rw [p43B_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p43Gauge, ← exp_conj, h0, h1, h2]

/-- **Schwarz symmetry.** For real `y` and real data, `Ψ ζ = B conj (Ψ (conj ζ)) B`. -/
theorem p43_schwarz (hΨ : (p43RHP s₁ s₂ s₃ s₄ y).IsSolution Ψ) (hy : conj y = y)
    (h2 : s₂ = -conj s₁) (h4 : s₄ = -conj s₃) (hζ : ζ ∈ offRays piiAngle 0) :
    Ψ ζ = p43B * (Ψ (conj ζ)).map conj * p43B := by
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℂ) = p43B * (1 : Matrix (Fin 3) (Fin 3) ℂ).map conj *
      p43B := by
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, p43B_mul_self]
  have ht : Tendsto (fun z : ℂ ↦ conj z) (𝓝[offRays piiAngle 0] 0) (𝓝[offRays piiAngle 0] 0) := by
    have := (continuous_conj.tendsto (0 : ℂ)).inf
      (tendsto_principal_principal.2 fun z hz ↦ conj_mem_offRays_pii hz)
    rwa [map_zero] at this
  refine p43_unique hΨ (hΨ.comp_conj (R' := p43RHP s₁ s₂ s₃ s₄ y) Fin.rev Fin.rev_surjective
    (fun k ↦ (map_zero _).symm) piiRay_dir_rev (fun z hz ↦ ?_) ?_ p43B_mul_self (fun k _ ↦ ?_)
    (fun _ ↦ hone) (p43Gauge_conj hy) (fun _ ↦ hone) rfl ?_) hζ
  · change z ∈ (p43Data s₁ s₂ s₃ s₄).contourᶜ at hz
    change _ ∈ (p43Data s₁ s₂ s₃ s₄).contourᶜ
    rw [p43Data_contour] at hz ⊢; exact conj_mem_offRays_pii hz
  · exact ((p43Data s₁ s₂ s₃ s₄).isPiecewiseLinear p43_disjoint).isClosed.isOpen_compl
  · change p43B * (p43Jump s₁ s₂ s₃ s₄ (Fin.rev k)).map conj * p43B * p43Jump s₁ s₂ s₃ s₄ k = 1
    rw [p43B_conj]
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [p43Jump, Fin.rev, Matrix.mul_apply, Fin.sum_univ_three, h2, h4]
  · have hb : Ψ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ) := hΨ.localBehavior
    refine isBigO_conjugate (F := fun z ↦ (Ψ (conj z)).map conj) ?_ _ _
    refine isBigO_matrix fun i j ↦ ?_
    have h5 := (isBigO_entry (hb.comp_tendsto ht) i j).norm_left
    exact (h5.congr_left fun z ↦ (norm_conj _).symm).of_norm_left

/-- For real `y` and real data, `φ₁ = conj φ₂` and `φ₃` is real. -/
theorem p43_coeff_real (hΨ : (p43RHP s₁ s₂ s₃ s₄ y).IsSolution Ψ) (hy : conj y = y)
    (h2 : s₂ = -conj s₁) (h4 : s₄ = -conj s₃) {N : ℕ} {c : ℕ → Matrix (Fin 3) (Fin 3) ℂ}
    (hc : HasExpansion piiInf (N + 2) c fun z ↦ Ψ z * (p43Gauge y z)⁻¹) :
    c 1 2 0 = conj (c 1 2 1) ∧ conj (c 1 2 2) = c 1 2 2 := by
  have hl : Tendsto (fun z : ℂ ↦ conj z) piiInf piiInf :=
    tendsto_conj_cobounded.inf (tendsto_principal_principal.2 fun z hz ↦ conj_mem_offRays_pii hz)
  have h1 := ((hc.comp_conj hl).const_mul p43B).mul_const p43B
  have h3 := h1.unique piiInf_le (hc.congr (by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
    rw [p43_schwarz hΨ hy h2 h4 hζ, p43Gauge_conj hy ζ, conjugate_inv p43B_mul_self,
      conjugate_mul p43B_mul_self, map_conj_mul, map_conj_inv]) fun _ _ ↦ rfl) 1 (by omega)
  rw [p43B_conj] at h3
  exact ⟨(congrFun (congrFun h3 2) 0).symm, congrFun (congrFun h3 2) 2⟩

end RiemannHilbert
