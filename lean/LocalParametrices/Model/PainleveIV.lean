module

public import LocalParametrices.Model.Miller
public import LocalParametrices.RiemannHilbert.ExpGauge

/-!
# The Painlevé IV model problem

The model problem of a saddle point which meets a regular singularity: five rays from the origin
with the angles `±π/4`, `±3π/4`, `π`, the phase `θ = i/2 (ξ² + 2sξ)`, the exponent `κ` at infinity
and the exponent `ν` at the origin.

* `PIVData`: the parameters `s₁, s₂, s₄, s₅, κ, ν`, the constant `c₀` and the connection matrix
  `C₀`, with the relation `C₀ M = M₀⁻¹ C₀` for the cyclic product `M = J₁ J₂ J₃ J₄ J₅`.
* `exists_pivData`: `C₀` and `c₀` exist if the parameters satisfy the monodromy equation.
* `pivRHP`: the model problem.
* `pivLocal_hasJump`: the local form at the origin has the jumps of the problem.
* `piv_det_eq_one`, `piv_unique`: determinant one and uniqueness, for all parameters.
* `piv_isLaxProblem`: the conditions for the Lax pair.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The data -/

/-- The parameters `s₁, s₂, s₄, s₅, κ, ν, c₀` and the connection matrix `C₀`. -/
structure PIVParam where
  /-- The entry of `J₁`. -/
  s₁ : ℂ
  /-- The entry of `J₂`. -/
  s₂ : ℂ
  /-- The entry of `J₄`. -/
  s₄ : ℂ
  /-- The entry of `J₅`. -/
  s₅ : ℂ
  /-- The exponent at infinity. -/
  κ : ℂ
  /-- The exponent at the origin. -/
  ν : ℂ
  /-- The coefficient of the logarithm. -/
  c₀ : ℂ
  /-- The connection matrix. -/
  C₀ : Matrix (Fin 2) (Fin 2) ℂ

variable {q : PIVParam} {s ξ : ℂ}

namespace PIVParam

/-- The jump on the negative axis, `exp (2πi κ σ₃)`. -/
noncomputable def J₃ (q : PIVParam) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (2 * π * I * q.κ), 0; 0, exp (-(2 * π * I * q.κ))]

/-- The jump matrices, in the order `J₄, J₅, J₁, J₂, J₃` of increasing angles. -/
noncomputable def jump (q : PIVParam) : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; q.s₄, 1], !![1, q.s₅; 0, 1], !![1, 0; q.s₁, 1], !![1, q.s₂; 0, 1], q.J₃]

/-- The cyclic product `M = J₁ J₂ J₃ J₄ J₅`. -/
noncomputable def cyclic (q : PIVParam) : Matrix (Fin 2) (Fin 2) ℂ :=
  q.jump 2 * q.jump 3 * q.jump 4 * q.jump 0 * q.jump 1

/-- The connection matrices `C₋₂, C₋₁, C₀, C₁, C₂` of the sectors, in the order of increasing
angles. -/
noncomputable def conn (q : PIVParam) : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![q.C₀ * !![1, -q.s₅; 0, 1] * !![1, 0; -q.s₄, 1], q.C₀ * !![1, -q.s₅; 0, 1], q.C₀,
    q.C₀ * !![1, 0; q.s₁, 1], q.C₀ * !![1, 0; q.s₁, 1] * !![1, q.s₂; 0, 1]]

/-- The conditions on `C₀` and `c₀`: here `logMonodromy ν c₀ = M₀⁻¹`. -/
structure IsData (q : PIVParam) : Prop where
  det : q.C₀.det = 1
  log : q.c₀ = 0 ∨ ∃ k : ℤ, 2 * q.ν = k
  conj : logMonodromy q.ν q.c₀ * q.C₀ = q.C₀ * q.cyclic

/-- The monodromy equation. -/
def Manifold (q : PIVParam) : Prop :=
  exp (2 * π * I * q.κ) * (1 + q.s₁ * q.s₅) + exp (-(2 * π * I * q.κ)) *
    ((1 + q.s₁ * q.s₂) * (1 + q.s₄ * q.s₅) + q.s₂ * q.s₄) = 2 * Complex.cos (2 * π * q.ν)

end PIVParam

/-- The phase `i/2 (ξ² + 2sξ)`. -/
noncomputable def pivPhase (s ξ : ℂ) : ℂ := I / 2 * (ξ ^ 2 + 2 * s * ξ)

/-- The right factor `ξ ^ (-κ σ₃) exp (-θ σ₃)`. -/
noncomputable def pivRight (κ : ℂ) : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  expRight ![-κ, κ] fun i s ξ ↦ ![-pivPhase s ξ, pivPhase s ξ] i

/-- The local form `ξ ^ (ν σ₃) [[1, c₀ log ξ], [0, 1]] C k` at the origin. -/
noncomputable def pivLocal (q : PIVParam) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  sectorForm millerAngle (logPow q.ν q.c₀) q.conn

/-- Rays and jumps. -/
noncomputable def pivJumpData (q : PIVParam) : JumpData (Fin 2) (Fin 5) where
  ray k := Ray.ofAngle (millerAngle k)
  jump k _ := q.jump k

/-- **The Painlevé IV model problem.** -/
noncomputable def pivRHP (q : PIVParam) (s : ℂ) : ModelRHP (Fin 2) (Fin 5) where
  toJumpData := pivJumpData q
  localBehavior Ψ := HasLocalForm (pivLocal q) Ψ (pivJumpData q).contour 0
  leftFactor _ := 1
  rightFactor := pivRight q.κ s
  expansion _ := 1
  decay := 1

/-! ### The jump matrices -/

theorem det_pivJump (k : Fin 5) : (q.jump k).det = 1 := by
  fin_cases k <;> simp [PIVParam.jump, PIVParam.J₃, Matrix.det_fin_two, ← exp_add]

theorem det_pivConn (h : q.C₀.det = 1) (k : Fin 5) : (q.conn k).det = 1 := by
  fin_cases k <;> simp [PIVParam.conn, Matrix.det_mul, h, Matrix.det_fin_two_of]

/-- The entries of the cyclic product, with `t = exp (2πi κ)`. -/
theorem pivCyclic_eq (q : PIVParam) : q.cyclic =
    !![exp (2 * π * I * q.κ) + q.s₂ * q.s₄ * exp (-(2 * π * I * q.κ)),
      exp (2 * π * I * q.κ) * q.s₅ + q.s₂ * (1 + q.s₄ * q.s₅) * exp (-(2 * π * I * q.κ));
      q.s₁ * exp (2 * π * I * q.κ) + q.s₄ * (1 + q.s₁ * q.s₂) * exp (-(2 * π * I * q.κ)),
      q.s₁ * q.s₅ * exp (2 * π * I * q.κ) +
        (1 + q.s₁ * q.s₂) * (1 + q.s₄ * q.s₅) * exp (-(2 * π * I * q.κ))] := by
  change !![1, 0; q.s₁, 1] * !![1, q.s₂; 0, 1] * q.J₃ * !![1, 0; q.s₄, 1] * !![1, q.s₅; 0, 1] = _
  rw [PIVParam.J₃]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The trace of the cyclic product is the left side of the monodromy equation. -/
theorem piv_manifold_iff (q : PIVParam) :
    q.Manifold ↔ q.cyclic.trace = 2 * Complex.cos (2 * π * q.ν) := by
  rw [PIVParam.Manifold, pivCyclic_eq, Matrix.trace_fin_two_of]
  refine Eq.congr ?_ rfl
  ring

theorem det_pivCyclic (q : PIVParam) : q.cyclic.det = 1 := by
  simp only [PIVParam.cyclic, Matrix.det_mul, det_pivJump, mul_one]

/-- The data can only be compatible if the monodromy equation holds. -/
theorem PIVParam.IsData.manifold (h : q.IsData) : q.Manifold := by
  have hu : IsUnit q.C₀.det := by rw [h.det]; exact isUnit_one
  have e : q.cyclic = q.C₀⁻¹ * (logMonodromy q.ν q.c₀ * q.C₀) := by
    rw [h.conj, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  rw [piv_manifold_iff, e, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
    Matrix.mul_one, trace_logMonodromy]

/-- **Existence of the connection matrix**, for all parameters on the monodromy manifold. The
constant `c₀` is zero or one, and it is zero if `2ν` is not an integer. -/
theorem exists_pivData (h : q.Manifold) : ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ),
    ({ q with C₀ := C, c₀ := c } : PIVParam).IsData ∧ (c = 0 ∨ c = 1 ∧ ∃ k : ℤ, 2 * q.ν = k) := by
  obtain ⟨C, c, h1, h2, h3⟩ := exists_connection (det_pivCyclic q) ((piv_manifold_iff q).1 h)
  exact ⟨C, c, ⟨h1, h2.imp_right And.right, h3⟩, h2⟩

/-! ### The local form -/

theorem pivRay (q : PIVParam) (k : Fin 5) :
    (pivJumpData q).ray k = Ray.ofAngle (millerAngle k) := rfl

/-- **Consistency of the local form.** It has the jumps of the model problem. -/
theorem pivLocal_hasJump (h : q.IsData) : (pivJumpData q).HasJump (pivLocal q) := by
  have h1 : ∀ a b : Matrix (Fin 2) (Fin 2) ℂ, a * b = 1 → ∀ X, X * a * b = X := fun a b e X ↦ by
    rw [Matrix.mul_assoc, e, Matrix.mul_one]
  have e4 : !![1, 0; -q.s₄, 1] * !![1, 0; q.s₄, 1] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  have e5 : !![1, -q.s₅; 0, 1] * !![1, q.s₅; 0, 1] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  have e4' : !![1, 0; q.s₄, 1] * !![1, 0; -q.s₄, 1] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  have e5' : !![1, q.s₅; 0, 1] * !![1, -q.s₅; 0, 1] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  refine logForm_hasJump millerAngle_isSectorAngles (pivRay q) (J := q.jump) (fun _ _ ↦ rfl)
    (fun j ↦ ?_) h.log ?_
  · match j with
    | 0 => exact (h1 _ _ e4 _).symm
    | 1 => exact (h1 _ _ e5 _).symm
    | 2 => rfl
    | 3 => rfl
  · change logMonodromy q.ν q.c₀ * (q.C₀ * !![1, -q.s₅; 0, 1] * !![1, 0; -q.s₄, 1]) =
      q.C₀ * !![1, 0; q.s₁, 1] * !![1, q.s₂; 0, 1] * q.J₃
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.conj]
    change q.C₀ * (!![1, 0; q.s₁, 1] * !![1, q.s₂; 0, 1] * q.J₃ * !![1, 0; q.s₄, 1] *
      !![1, q.s₅; 0, 1]) * _ * _ = _
    simp only [← Matrix.mul_assoc]
    rw [h1 _ _ e5', h1 _ _ e4']

/-! ### The right factor -/

private theorem piv_sum (κ : ℂ) : ∑ i, (![-κ, κ] : Fin 2 → ℂ) i = 0 := by simp

private theorem piv_sum_phase (s ξ : ℂ) :
    ∑ i, (![-pivPhase s ξ, pivPhase s ξ] : Fin 2 → ℂ) i = 0 := by simp

theorem det_pivRight (κ s ξ : ℂ) : (pivRight κ s ξ).det = 1 :=
  det_expRight (piv_sum κ) piv_sum_phase s ξ

/-- The right factor as in the chapter. -/
theorem pivRight_eq {κ : ℂ} (h : ξ ≠ 0) : pivRight κ s ξ =
    !![ξ ^ (-κ) * exp (-pivPhase s ξ), 0; 0, ξ ^ κ * exp (pivPhase s ξ)] := by
  rw [pivRight, expRight, cpow_def_of_ne_zero h, cpow_def_of_ne_zero h, ← exp_add, ← exp_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-! ### Uniqueness -/

theorem piv_admissible (h : q.C₀.det = 1) : (pivRHP q s).Admissible :=
  .of_sectorForm millerAngle_isSectorAngles (pivRay q) (fun ℓ ↦ det_logPow ℓ) (det_pivConn h)
    (fun k _ ↦ det_pivJump k) (fun _ ↦ rfl) (.of_forall fun ξ ↦ det_pivRight q.κ s ξ) (fun _ ↦ rfl)
    one_pos fun _ h ↦ h

/-- Every solution has determinant one. -/
theorem piv_det_eq_one (h : q.C₀.det = 1) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (pivRHP q s).IsSolution Ψ) : ∀ ξ ∈ (pivRHP q s).contourᶜ, (Ψ ξ).det = 1 :=
  (piv_admissible h).det_eq_one hΨ

/-- The problem has at most one solution. -/
theorem piv_unique (h : q.C₀.det = 1) {Ψ Ψ' : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (pivRHP q s).IsSolution Ψ) (hΨ' : (pivRHP q s).IsSolution Ψ') :
    ∀ ξ ∈ (pivRHP q s).contourᶜ, Ψ ξ = Ψ' ξ := (piv_admissible h).unique hΨ hΨ'

/-! ### The conditions for the Lax pair -/

theorem hasDerivAt_pivPhase (s ξ : ℂ) : HasDerivAt (pivPhase s) (I * (ξ + s)) ξ := by
  refine (((hasDerivAt_pow 2 ξ).add ((hasDerivAt_id ξ).const_mul (2 * s))).const_mul
    (I / 2)).congr_deriv ?_
  push_cast; ring

theorem hasDerivAt_pivPhase_param (s ξ : ℂ) : HasDerivAt (fun s ↦ pivPhase s ξ) (I * ξ) s := by
  refine ((((hasDerivAt_id s).const_mul 2).mul_const ξ).const_add (ξ ^ 2) |>.const_mul
    (I / 2)).congr_deriv ?_
  ring

/-- The matrix of `∂_ξ R = Q R`. -/
noncomputable def pivQ (κ s ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i ↦ (![-κ, κ] : Fin 2 → ℂ) i / ξ + ![-(I * (ξ + s)), I * (ξ + s)] i

/-- The matrix of `∂_s R = Q R`. -/
noncomputable def pivQs (ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i ↦ (![-(I * ξ), I * ξ] : Fin 2 → ℂ) i

private theorem miller_dir_sq (k : Fin 4) :
    (Ray.ofAngle (millerAngle k.castSucc)).dir ∈ slitPlane ∧
      (Ray.ofAngle (millerAngle k.castSucc)).dir ^ 2 = ![I, -I, I, -I] k := by
  have hθ := millerAngle_isSectorAngles
  constructor
  · rw [Ray.dir_ofAngle, mem_slitPlane_iff_arg]
    refine ⟨?_, exp_ne_zero _⟩
    rw [arg_exp_mul_I, (toIocMod_eq_self _).2
      ⟨(hθ.mem _).1, by linarith [(hθ.mem k.castSucc).2]⟩]
    exact (hθ.lt_pi k).ne
  · have h2 : exp (π / 2 * I) = I := exp_pi_div_two_mul_I
    have h3 : exp (-(π / 2) * I) = -I := by rw [neg_mul, exp_neg, h2, inv_I]
    rw [Ray.dir_ofAngle, ← exp_natCast_mul]
    match k with
    | 0 =>
      change exp ((2 : ℕ) * ((-(3 * π / 4) : ℝ) * I)) = I
      refine Eq.trans ?_ h2
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨-1, by push_cast; ring⟩
    | 1 =>
      change exp ((2 : ℕ) * ((-(π / 4) : ℝ) * I)) = -I
      refine Eq.trans ?_ h3
      congr 1; push_cast; ring
    | 2 =>
      change exp ((2 : ℕ) * ((π / 4 : ℝ) * I)) = I
      refine Eq.trans ?_ h2
      congr 1; push_cast; ring
    | 3 =>
      change exp ((2 : ℕ) * ((3 * π / 4 : ℝ) * I)) = -I
      refine Eq.trans ?_ h3
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨1, by push_cast; ring⟩

/-- A multiple `ε (κ log ξ + θ)` of the exponent is damped along a ray with direction `d`, if
`re (ε i d²) < 0`. -/
private theorem piv_decay {γ : Ray} (h0 : γ.base = 0) (hs : γ.dir ∈ slitPlane) {ε : ℂ}
    (hε : (ε * (I / 2) * γ.dir ^ 2).re < 0) (κ s : ℂ) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier),
      (ε * (κ * log w + pivPhase s w)).re ≤ -‖w‖ := by
  have hl : cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier) ≤ cobounded ℂ := inf_le_left
  have h1 : (fun w : ℂ ↦ w) =o[cobounded ℂ] fun w ↦ ‖w‖ ^ (2 : ℝ) := by
    simpa [Real.rpow_ofNat] using (isLittleO_pow_pow_cobounded_of_lt (R := ℂ) one_lt_two).norm_right
  have h3 : (fun w ↦ ε * κ * log w + ε * I * s * w) =o[cobounded ℂ] fun w ↦ ‖w‖ ^ (2 : ℝ) :=
    ((isLittleO_log_cobounded two_pos).const_mul_left _).add (h1.const_mul_left _)
  have h4 := Ray.re_le_of_isLittleO h0 1 hs (r := 2) (by norm_num) (c := ε * (I / 2))
    (by simpa using hε) (h3.mono hl)
  filter_upwards [h4] with w hw
  refine le_of_eq_of_le (congrArg re ?_) hw
  rw [pivPhase, ofReal_ofNat, cpow_ofNat]; ring

private theorem upper_cases {t : ℂ} {i j : Fin 2}
    (h : ((!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0 ∨
      ((!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ - 1) i j ≠ 0) : i = 0 ∧ j = 1 := by
  rw [upper_inv] at h
  fin_cases i <;> fin_cases j <;> simp at h ⊢

private theorem lower_cases {t : ℂ} {i j : Fin 2}
    (h : ((!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0 ∨
      ((!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ - 1) i j ≠ 0) : i = 1 ∧ j = 0 := by
  rw [lower_inv] at h
  fin_cases i <;> fin_cases j <;> simp at h ⊢

/-- The conditions for the Lax pair, on any open set of parameters `s`. -/
theorem piv_isLaxProblem (h : q.C₀.det = 1) {U : Set ℂ} (hU : IsOpen U) :
    IsLaxProblem (pivRHP q) (pivJumpData q) q.jump U (pivQ q.κ) fun _ ↦ pivQs := by
  refine isLaxProblem_expRight (n := 4) (a := ![-q.κ, q.κ])
    (φ := fun i s ξ ↦ ![-pivPhase s ξ, pivPhase s ξ] i)
    (φz := fun i s ξ ↦ ![-(I * (ξ + s)), I * (ξ + s)] i)
    (φs := fun i _ ξ ↦ ![-(I * ξ), I * ξ] i)
    millerAngle_isSectorAngles (pivRay q) hU (fun _ ↦ rfl) (fun _ _ ↦ piv_admissible h)
    (fun _ _ ↦ rfl) det_pivJump (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (piv_sum q.κ) piv_sum_phase ?_ ?_ ?_ ?_ ?_
  · intro i s ξ
    fin_cases i
    · exact (hasDerivAt_pivPhase s ξ).neg
    · exact hasDerivAt_pivPhase s ξ
  · intro i s ξ
    fin_cases i
    · exact (hasDerivAt_pivPhase_param s ξ).neg
    · exact hasDerivAt_pivPhase_param s ξ
  · have h1 : Continuous fun p : ℂ × ℂ ↦ pivPhase p.1 p.2 := by unfold pivPhase; fun_prop
    intro i
    fin_cases i
    · exact h1.neg
    · exact h1
  · change q.J₃ = _
    rw [PIVParam.J₃]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro s _ k i j hij
    obtain ⟨h1, h2⟩ := miller_dir_sq k
    have key := fun ε hε ↦ piv_decay (Ray.base_ofAngle _) h1 (ε := ε) hε q.κ s
    rw [h2] at key
    match k with
    | 0 =>
      obtain ⟨rfl, rfl⟩ := lower_cases (t := q.s₄) hij
      filter_upwards [key 2 (by simp)] with w hw
      refine le_of_eq_of_le (congrArg re ?_) hw
      simp; ring
    | 1 =>
      obtain ⟨rfl, rfl⟩ := upper_cases (t := q.s₅) hij
      filter_upwards [key (-2) (by simp)] with w hw
      refine le_of_eq_of_le (congrArg re ?_) hw
      simp; ring
    | 2 =>
      obtain ⟨rfl, rfl⟩ := lower_cases (t := q.s₁) hij
      filter_upwards [key 2 (by simp)] with w hw
      refine le_of_eq_of_le (congrArg re ?_) hw
      simp; ring
    | 3 =>
      obtain ⟨rfl, rfl⟩ := upper_cases (t := q.s₂) hij
      filter_upwards [key (-2) (by simp)] with w hw
      refine le_of_eq_of_le (congrArg re ?_) hw
      simp; ring

end RiemannHilbert
