module

public import LocalParametrices.Model.PainleveII
public import LocalParametrices.RiemannHilbert.EssentialForm
public import LocalParametrices.RiemannHilbert.ExpGauge
public import LocalParametrices.RiemannHilbert.RealAxis

/-!
# The three by three Painlevé IV model problem

The problem of Wang and Zhu for three merging saddle points with a threefold symmetry. The contour
consists of the six rays `arg ζ = ±π/6, ±π/2, ±5π/6`, oriented outward, and with
`ω = exp (2πi/3)`, `Λ = diag (ω, ω², 1)` the exponent is `θ = 3 y ζ Λ + 27/4 ζ² Λ²`.

* `p43Jump`, `p43RHP s₁ s₂ s₃ s₄ y`: the jump matrices and the problem, bounded at the origin.
* `p43_cyclic_iff`: the product of the six jumps is one if and only if `s₁ + s₄ + s₂ s₃ = 0` and
  `s₂ + s₃ + s₁² + s₁ s₂ s₃ = 0`.
* `p43_admissible`, `p43_det_eq_one`, `p43_unique`: determinant one and uniqueness.
* `p43_isLaxProblem`: decay of the jumps and the other conditions for the Lax pair.
* `p43_trivial`: the solution `exp θ` without jumps.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-! ### The cube root of unity -/

/-- `ω = exp (2πi/3)`. -/
noncomputable def p43w : ℂ := exp ((2 * π / 3 : ℝ) * I)

theorem p43w_eq : p43w = -1 / 2 + (√3 / 2 : ℝ) * I := by
  have h1 : Real.cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have h2 : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [p43w, exp_mul_I, ← ofReal_cos, ← ofReal_sin, h1, h2]
  push_cast; ring

theorem sqrt_three_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `1 + ω + ω² = 0`. -/
theorem p43w_sum : 1 + p43w + p43w ^ 2 = 0 := by
  rw [p43w_eq]; push_cast
  linear_combination (((√3 : ℝ) : ℂ) ^ 2 / 4) * I_sq - (1 / 4) * sqrt_three_sq

theorem p43w_cube : p43w ^ 3 = 1 := by linear_combination (p43w - 1) * p43w_sum

theorem p43w_ne_zero : p43w ≠ 0 := exp_ne_zero _

theorem conj_p43w : conj p43w = p43w ^ 2 := by
  have h : conj p43w = -1 - p43w := by
    rw [p43w_eq]; simp only [map_add, map_mul, conj_I, conj_ofReal, map_div₀, map_neg, map_one,
      map_ofNat]; ring
  rw [h]; linear_combination -p43w_sum

/-! ### The data -/

/-- The diagonal entries `ω, ω², 1` of `Λ`. -/
noncomputable def p43Lam : Fin 3 → ℂ := ![p43w, p43w ^ 2, 1]

/-- The jump matrices, in the order `J₄, J₅, J₆, J₁, J₂, J₃` of increasing angles. The angles are
`-5π/6, -π/2, -π/6, π/6, π/2, 5π/6`, as in `piiAngle`. -/
def p43Jump (s₁ s₂ s₃ s₄ : ℂ) : Fin 6 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![1, 0, 0; s₄, 1, s₂; 0, 0, 1], !![1, 0, 0; 0, 1, 0; s₃, s₁, 1], !![1, s₂, s₄; 0, 1, 0; 0, 0, 1],
    !![1, 0, 0; s₁, 1, s₃; 0, 0, 1], !![1, 0, 0; 0, 1, 0; s₂, s₄, 1], !![1, s₃, s₁; 0, 1, 0; 0, 0, 1]]

/-- The entries of `θ = 3 y ζ Λ + 27/4 ζ² Λ²`. -/
noncomputable def p43Phase (i : Fin 3) (y ζ : ℂ) : ℂ :=
  3 * y * ζ * p43Lam i + 27 / 4 * ζ ^ 2 * p43Lam i ^ 2

/-- The right factor `exp θ`. -/
noncomputable def p43Gauge (y ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i ↦ exp (p43Phase i y ζ)

/-- The rays with their jumps. -/
noncomputable def p43Data (s₁ s₂ s₃ s₄ : ℂ) : JumpData (Fin 3) (Fin 6) where
  ray k := Ray.ofAngle (piiAngle k)
  jump k _ := p43Jump s₁ s₂ s₃ s₄ k

/-- **The three by three Painlevé IV model problem.** -/
noncomputable def p43RHP (s₁ s₂ s₃ s₄ y : ℂ) : ModelRHP (Fin 3) (Fin 6) where
  toJumpData := p43Data s₁ s₂ s₃ s₄
  localBehavior Ψ := Ψ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor := p43Gauge y
  expansion _ := 1
  decay := 1

variable {s₁ s₂ s₃ s₄ y z ζ : ℂ} {Ψ Ψ' : ℂ → Matrix (Fin 3) (Fin 3) ℂ}

theorem sum_p43Lam : ∑ i, p43Lam i = 0 := by
  simp only [Fin.sum_univ_three, p43Lam, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linear_combination p43w_sum

theorem sum_p43Lam_sq : ∑ i, p43Lam i ^ 2 = 0 := by
  simp only [Fin.sum_univ_three, p43Lam, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linear_combination p43w * p43w_cube + p43w_sum

theorem sum_p43Phase (y ζ : ℂ) : ∑ i, p43Phase i y ζ = 0 := by
  simp only [p43Phase, Finset.sum_add_distrib, ← Finset.mul_sum, sum_p43Lam, sum_p43Lam_sq,
    mul_zero, add_zero]

theorem det_p43Gauge (y ζ : ℂ) : (p43Gauge y ζ).det = 1 := by
  rw [p43Gauge, Matrix.det_diagonal, ← exp_sum, sum_p43Phase, exp_zero]

theorem det_p43Jump (k : Fin 6) : (p43Jump s₁ s₂ s₃ s₄ k).det = 1 := by
  fin_cases k <;> simp [p43Jump, Matrix.det_fin_three]

theorem p43Data_contour : (p43Data s₁ s₂ s₃ s₄).contourᶜ = offRays piiAngle 0 :=
  contour_compl_eq_offRays piiAngle_mem' fun _ ↦ rfl

theorem p43_disjoint : Pairwise fun j k ↦
    Disjoint ((p43Data s₁ s₂ s₃ s₄).ray j).carrier ((p43Data s₁ s₂ s₃ s₄).ray k).carrier :=
  disjoint_of_angles piiAngle_strictMono piiAngle_mem' fun _ ↦ rfl

theorem p43_basePoints : (p43Data s₁ s₂ s₃ s₄).basePoints = {0} := basePoints_of_angles fun _ ↦ rfl

/-! ### The cyclic condition -/

/-- **The cyclic condition**: `J₁ J₂ J₃ J₄ J₅ J₆ = 1` if and only if `s₁ + s₄ + s₂ s₃ = 0` and
`s₂ + s₃ + s₁² + s₁ s₂ s₃ = 0`. -/
theorem p43_cyclic_iff : p43Jump s₁ s₂ s₃ s₄ 3 * p43Jump s₁ s₂ s₃ s₄ 4 * p43Jump s₁ s₂ s₃ s₄ 5 *
    p43Jump s₁ s₂ s₃ s₄ 0 * p43Jump s₁ s₂ s₃ s₄ 1 * p43Jump s₁ s₂ s₃ s₄ 2 = 1 ↔
    s₁ + s₄ + s₂ * s₃ = 0 ∧ s₂ + s₃ + s₁ ^ 2 + s₁ * s₂ * s₃ = 0 := by
  set K : Matrix (Fin 3) (Fin 3) ℂ := p43Jump s₁ (-s₂) (-s₃) (-s₄) 2 *
    (!![1, 0, 0; 0, 1, 0; -s₃, -s₁, 1] * !![1, 0, 0; -s₄, 1, -s₂; 0, 0, 1]) with hK
  have h1 : p43Jump s₁ s₂ s₃ s₄ 0 * p43Jump s₁ s₂ s₃ s₄ 1 * p43Jump s₁ s₂ s₃ s₄ 2 * K = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hK, p43Jump, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have h2 := mul_eq_one_comm.1 h1
  set A := p43Jump s₁ s₂ s₃ s₄ 3 * p43Jump s₁ s₂ s₃ s₄ 4 * p43Jump s₁ s₂ s₃ s₄ 5 with hA
  set B := p43Jump s₁ s₂ s₃ s₄ 0 * p43Jump s₁ s₂ s₃ s₄ 1 * p43Jump s₁ s₂ s₃ s₄ 2
  have h3 : A * p43Jump s₁ s₂ s₃ s₄ 0 * p43Jump s₁ s₂ s₃ s₄ 1 * p43Jump s₁ s₂ s₃ s₄ 2 = A * B := by
    simp only [B, Matrix.mul_assoc]
  have h4 : A * B = 1 ↔ A = K := by
    constructor
    · intro h
      calc A = A * (B * K) := by rw [h1, Matrix.mul_one]
        _ = K := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
    · intro h; rw [h]; exact h2
  rw [h3, h4]
  constructor
  · intro h
    have e1 := congrFun (congrFun h 1) 0
    have e2 := congrFun (congrFun h 1) 2
    simp [hA, hK, p43Jump] at e1 e2
    exact ⟨by linear_combination e1, by linear_combination e2⟩
  · rintro ⟨e1, e2⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hA, hK, p43Jump]
    · linear_combination -s₄ * (s₁ * e1 - e2)
    · linear_combination e2 - s₁ * e1
    · linear_combination e1 - s₂ * (e2 - s₁ * e1)
    · linear_combination e1
    · linear_combination s₃ * e1
    · linear_combination e2
    · linear_combination e2 - s₁ * e1
    · linear_combination e1
    · ring

/-- For real data, `s₃ (1 - |s₁|²) = conj s₁ - s₁²`. -/
theorem p43_real_relation (h1 : s₁ + s₄ + s₂ * s₃ = 0) (h2 : s₂ = -conj s₁) (h4 : s₄ = -conj s₃) :
    s₃ * (1 - s₁ * conj s₁) = conj s₁ - s₁ ^ 2 := by
  have h5 : conj s₁ - s₃ - s₁ * conj s₃ = 0 := by
    have := congrArg conj h1
    rw [h2, h4] at this
    simp only [map_add, map_mul, map_neg, conj_conj, map_zero] at this
    linear_combination this
  rw [h2, h4] at h1
  linear_combination s₁ * h1 - h5

/-! ### Determinant and uniqueness -/

theorem p43_admissible : (p43RHP s₁ s₂ s₃ s₄ y).Admissible := by
  refine .of_isBigO_one (F := fun _ ↦ 1) p43_disjoint p43_basePoints (fun k _ ↦ det_p43Jump k)
    (fun _ ↦ rfl) (.of_forall (det_p43Gauge y)) (fun _ ↦ rfl) one_pos (fun Ψ hΨ ↦ ?_)
    (.of_forall fun _ ↦ Matrix.det_one)
  simp only [inv_one, Matrix.mul_one]
  change Ψ =O[𝓝[(p43Data s₁ s₂ s₃ s₄).contourᶜ] 0] fun _ ↦ (1 : ℝ)
  rw [p43Data_contour]; exact hΨ

/-- **Every solution has determinant one.** -/
theorem p43_det_eq_one (h : (p43RHP s₁ s₂ s₃ s₄ y).IsSolution Ψ) (hζ : ζ ∈ offRays piiAngle 0) :
    (Ψ ζ).det = 1 :=
  p43_admissible.det_eq_one h ζ (by rw [← p43Data_contour] at hζ; exact hζ)

/-- **There is at most one solution.** -/
theorem p43_unique (h : (p43RHP s₁ s₂ s₃ s₄ y).IsSolution Ψ)
    (h' : (p43RHP s₁ s₂ s₃ s₄ y).IsSolution Ψ') (hζ : ζ ∈ offRays piiAngle 0) : Ψ ζ = Ψ' ζ :=
  p43_admissible.unique h h' ζ (by rw [← p43Data_contour] at hζ; exact hζ)

/-! ### Decay of the jumps -/

/-- The derivative of the phase in `ζ`. -/
noncomputable def p43PhaseZ (i : Fin 3) (y ζ : ℂ) : ℂ :=
  27 / 2 * ζ * p43Lam i ^ 2 + 3 * y * p43Lam i

theorem hasDerivAt_p43Phase (i : Fin 3) (y ζ : ℂ) :
    HasDerivAt (p43Phase i y) (p43PhaseZ i y ζ) ζ := by
  refine ((((hasDerivAt_id' ζ).const_mul (3 * y)).mul_const (p43Lam i)).add
    (((hasDerivAt_pow 2 ζ).const_mul (27 / 4 : ℂ)).mul_const (p43Lam i ^ 2))).congr_deriv ?_
  simp [p43PhaseZ]; ring

theorem hasDerivAt_p43Phase_param (i : Fin 3) (y ζ : ℂ) :
    HasDerivAt (fun y ↦ p43Phase i y ζ) (3 * ζ * p43Lam i) y := by
  refine (((((hasDerivAt_id' y).const_mul 3).mul_const ζ).mul_const (p43Lam i)).add_const
    (27 / 4 * ζ ^ 2 * p43Lam i ^ 2)).congr_deriv ?_
  ring

theorem hasDerivAt_p43Gauge (y ζ : ℂ) : HasDerivAt (p43Gauge y)
    (Matrix.diagonal (fun i ↦ p43PhaseZ i y ζ) * p43Gauge y ζ) ζ := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  simp only [p43Gauge, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    exact (hasDerivAt_p43Phase i y ζ).cexp.congr_deriv (mul_comm _ _)
  · simp only [Matrix.diagonal_apply_ne _ hij]; exact hasDerivAt_const ζ 0

/-- The squares of the directions: `-ω², -1, -ω` on the lines of `J₁, J₂, J₃`. -/
theorem p43_dir_sq (k : Fin 6) : (Ray.ofAngle (piiAngle k)).dir ^ 2 =
    ![-p43w ^ 2, -1, -p43w, -p43w ^ 2, -1, -p43w] k := by
  have e : ∀ θ : ℝ, (Ray.ofAngle θ).dir ^ 2 = Real.cos (2 * θ) + Real.sin (2 * θ) * I := by
    intro θ
    rw [Ray.dir_ofAngle, ← exp_natCast_mul, ofReal_cos, ofReal_sin, ← exp_mul_I]
    congr 1; push_cast; ring
  have hw : p43w ^ 2 = -1 / 2 - (√3 / 2 : ℝ) * I := by
    linear_combination p43w_sum - p43w_eq
  have c3 := Real.cos_pi_div_three
  have s3 := Real.sin_pi_div_three
  rw [e]
  fin_cases k
  · change (Real.cos (2 * -(5 * π / 6)) : ℂ) + Real.sin (2 * -(5 * π / 6)) * I = -p43w ^ 2
    rw [show 2 * -(5 * π / 6) = π / 3 - 2 * π by ring, Real.cos_sub_two_pi, Real.sin_sub_two_pi,
      c3, s3, hw]; push_cast; ring
  · change (Real.cos (2 * -(π / 2)) : ℂ) + Real.sin (2 * -(π / 2)) * I = -1
    rw [show 2 * -(π / 2) = -π by ring]; simp
  · change (Real.cos (2 * -(π / 6)) : ℂ) + Real.sin (2 * -(π / 6)) * I = -p43w
    rw [show 2 * -(π / 6) = -(π / 3) by ring, Real.cos_neg, Real.sin_neg, c3, s3, p43w_eq]
    push_cast; ring
  · change (Real.cos (2 * (π / 6)) : ℂ) + Real.sin (2 * (π / 6)) * I = -p43w ^ 2
    rw [show 2 * (π / 6) = π / 3 by ring, c3, s3, hw]; push_cast; ring
  · change (Real.cos (2 * (π / 2)) : ℂ) + Real.sin (2 * (π / 2)) * I = -1
    rw [show 2 * (π / 2) = π by ring]; simp
  · change (Real.cos (2 * (5 * π / 6)) : ℂ) + Real.sin (2 * (5 * π / 6)) * I = -p43w
    rw [show 2 * (5 * π / 6) = -(π / 3) + 2 * π by ring, Real.cos_add_two_pi,
      Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg, c3, s3, p43w_eq]
    push_cast; ring

/-- The difference of two exponents is damped, if its quadratic part is. -/
theorem p43_re_le {γ : Ray} (h0 : γ.base = 0) (hs : γ.dir ∈ slitPlane) (y : ℂ) (i j : Fin 3)
    (h : ((p43Lam i ^ 2 - p43Lam j ^ 2) * γ.dir ^ 2).re < 0) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier),
      (p43Phase i y w - p43Phase j y w).re ≤ -‖w‖ := by
  have h2 : ∀ w : ℂ, w ^ ((2 : ℝ) : ℂ) = w ^ 2 := fun w ↦ by
    rw [show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
  have hg : (fun w : ℂ ↦ 3 * y * (p43Lam i - p43Lam j) * w)
      =o[cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier)] fun w ↦ ‖w‖ ^ (2 : ℝ) := by
    have h4 : (fun w : ℂ ↦ w) =O[cobounded ℂ] fun w ↦ ‖w‖ ^ (1 : ℝ) :=
      IsBigO.of_bound 1 (.of_forall fun w ↦ by simp)
    exact ((h4.trans_isLittleO (isLittleO_norm_rpow (by norm_num) le_rfl)).const_mul_left _).mono
      inf_le_left
  have key := Ray.re_le_of_isLittleO h0 1 hs (r := 2) (by norm_num)
    (c := (27 / 4 : ℝ) * (p43Lam i ^ 2 - p43Lam j ^ 2)) (by
      rw [h2, mul_assoc, re_ofReal_mul]; exact mul_neg_of_pos_of_neg (by norm_num) h) hg
  filter_upwards [key] with w hw
  convert hw using 2
  rw [h2, p43Phase, p43Phase]; push_cast; ring

/-- The entries of the jumps. -/
theorem p43Jump_support {k : Fin 6} {i j : Fin 3}
    (h : (p43Jump s₁ s₂ s₃ s₄ k - 1) i j ≠ 0 ∨ ((p43Jump s₁ s₂ s₃ s₄ k)⁻¹ - 1) i j ≠ 0) :
    ((k = 0 ∨ k = 3) ∧ i = 1 ∧ (j = 0 ∨ j = 2)) ∨ ((k = 1 ∨ k = 4) ∧ i = 2 ∧ (j = 0 ∨ j = 1)) ∨
      ((k = 2 ∨ k = 5) ∧ i = 0 ∧ (j = 1 ∨ j = 2)) := by
  have h1 : p43Jump s₁ s₂ s₃ s₄ k * (1 - (p43Jump s₁ s₂ s₃ s₄ k - 1)) = 1 := by
    ext a b
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [p43Jump, Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : (p43Jump s₁ s₂ s₃ s₄ k)⁻¹ - 1 = -(p43Jump s₁ s₂ s₃ s₄ k - 1) := by
    rw [Matrix.inv_eq_right_inv h1]; abel
  rw [h2, Matrix.neg_apply, neg_ne_zero, or_self] at h
  revert h
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [p43Jump]

theorem p43_damped (y : ℂ) {k : Fin 6} {i j : Fin 3}
    (h : (p43Jump s₁ s₂ s₃ s₄ k - 1) i j ≠ 0 ∨ ((p43Jump s₁ s₂ s₃ s₄ k)⁻¹ - 1) i j ≠ 0) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle (piiAngle k)).carrier),
      (p43Phase i y w - p43Phase j y w).re ≤ -‖w‖ := by
  refine p43_re_le (Ray.base_ofAngle _) ?_ y i j ?_
  · have h2 : arg (exp (piiAngle k * I)) = piiAngle k := by
      rw [arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨(piiAngle_mem k).1, by linarith [(piiAngle_mem k).2]⟩
    rw [Ray.dir_ofAngle, mem_slitPlane_iff_arg, h2]
    exact ⟨(piiAngle_mem k).2.ne, exp_ne_zero _⟩
  · have c := p43w_cube
    have key : ∀ x : ℂ, x = p43w - 1 ∨ x = p43w ^ 2 - 1 → x.re < 0 := by
      have r1 : p43w.re = -1 / 2 := by
        rw [p43w_eq, show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, add_re, ofReal_re,
          re_ofReal_mul, I_re, mul_zero, add_zero]
      have r2 : (p43w ^ 2).re = -1 / 2 := by rw [← conj_p43w, conj_re, r1]
      rintro x (rfl | rfl)
      · rw [sub_re, r1, one_re]; norm_num
      · rw [sub_re, r2, one_re]; norm_num
    refine key _ ?_
    rw [p43_dir_sq]
    rcases p43Jump_support h with ⟨rfl | rfl, rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl, rfl | rfl⟩ |
      ⟨rfl | rfl, rfl, rfl | rfl⟩ <;> simp only [p43Lam] <;> simp
    · left; linear_combination (p43w - p43w ^ 3 - 1) * c
    · right; linear_combination (-p43w ^ 3 - 1) * c
    · left; linear_combination (p43w - p43w ^ 3 - 1) * c
    · right; linear_combination (-p43w ^ 3 - 1) * c
    · left; linear_combination p43w * c
    · left; linear_combination p43w * c
    · right; linear_combination (p43w ^ 2 - 1) * c
    · left; linear_combination -c
    · right; linear_combination (p43w ^ 2 - 1) * c
    · left; linear_combination -c

/-! ### The conditions for the Lax pair -/

/-- **The conditions for the Lax pair**: decay of the jumps, and the linear equations of `exp θ`. -/
theorem p43_isLaxProblem {U : Set ℂ} (hU : IsOpen U) :
    IsLaxProblem (p43RHP s₁ s₂ s₃ s₄) (p43Data s₁ s₂ s₃ s₄) (p43Jump s₁ s₂ s₃ s₄) U
      (fun y ζ ↦ Matrix.diagonal fun i ↦ p43PhaseZ i y ζ)
      fun _ ζ ↦ Matrix.diagonal fun i ↦ 3 * ζ * p43Lam i := by
  have hc : ∀ i, Continuous fun p : ℂ × ℂ ↦ p43Phase i p.1 p.2 := fun i ↦ by
    unfold p43Phase; fun_prop
  have hR : ∀ y, (p43RHP s₁ s₂ s₃ s₄ y).rightFactor = p43Gauge y := fun _ ↦ rfl
  refine ⟨hU, fun _ ↦ rfl, fun _ _ ↦ p43_admissible, .of_const (fun _ _ ↦ rfl) det_p43Jump,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, JumpData.separated_of_base_zero (fun _ ↦ rfl) p43_disjoint 1,
    fun y _ N k ↦ ?_, .of_forall fun z y _ ↦ det_p43Gauge y z, .of_forall fun z y _ ↦ ?_,
    .of_forall fun z y _ ↦ ?_, .of_forall fun z y _ ↦ ?_, fun y₀ _ ↦ ?_⟩
  · refine ⟨p43Gauge y, p43Gauge y, .of_exp (P := fun _ ↦ 1) (φ := fun i w ↦ p43Phase i y w)
      (b := 0) N (fun w ↦ by rw [Matrix.one_mul]; rfl) ?_ ?_ ?_ (.of_forall fun _ ↦ Matrix.det_one)
      (fun i j hij ↦ p43_damped y (Or.inl hij)) fun i j hij ↦ p43_damped y (Or.inr hij)⟩
    · exact .of_forall fun w ↦ ⟨(hasDerivAt_p43Gauge y w).differentiableAt, det_p43Gauge y w⟩
    · simp only [Real.rpow_zero]; exact isBigO_const_const _ one_ne_zero _
    · simp only [Real.rpow_zero]; exact isBigO_const_const _ one_ne_zero _
  · exact hasDerivAt_p43Gauge y z
  · refine hasDerivAt_matrix fun i j ↦ ?_
    simp only [hR, p43Gauge, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact (hasDerivAt_p43Phase_param i y z).cexp.congr_deriv (mul_comm _ _)
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact hasDerivAt_const y 0
  · refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
    simp only [hR, p43Gauge]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]; exact (hc i).cexp.continuousAt
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuousAt_const
  · refine exists_ratio_bound (P := fun _ ↦ 1) (φ := p43Phase) (b := 0)
      le_rfl (fun s w ↦ by rw [Matrix.one_mul]; rfl) ?_ ?_ fun r ↦ ?_
    · simp only [Real.rpow_zero]; exact isBigO_const_const _ one_ne_zero _
    · simp only [Real.rpow_zero]; exact isBigO_const_const _ one_ne_zero _
    · have hK : IsCompact (closedBall y₀ 1 ×ˢ closedBall (0 : ℂ) r) :=
        (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
      have h1 : ∀ i, ∃ C, ∀ p ∈ closedBall y₀ 1 ×ˢ closedBall (0 : ℂ) r,
          ‖p43Phase i p.1 p.2 - p43Phase i y₀ p.2‖ ≤ C := fun i ↦
        hK.exists_bound_of_continuousOn
          ((hc i).sub ((hc i).comp (continuous_const.prodMk continuous_snd))).continuousOn
      choose C hC using h1
      refine ⟨∑ i, |C i|, ?_⟩
      filter_upwards [closedBall_mem_nhds y₀ one_pos] with s hs i z hz
      refine (hC i (s, z) ⟨hs, by simpa using hz⟩).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-! ### Boundedness of the logarithmic derivative -/

/-- The products `1, J₄, J₄ J₅, …, J₄ J₅ J₆ J₁ J₂ J₃`. -/
def p43Partial (s₁ s₂ s₃ s₄ : ℂ) : Fin 7 → Matrix (Fin 3) (Fin 3) ℂ :=
  Fin.induction 1 fun j P ↦ P * p43Jump s₁ s₂ s₃ s₄ j

/-- The two equations between the constants `s₁, …, s₄`. -/
def IsP43Cyclic (s₁ s₂ s₃ s₄ : ℂ) : Prop :=
  s₁ + s₄ + s₂ * s₃ = 0 ∧ s₂ + s₃ + s₁ ^ 2 + s₁ * s₂ * s₃ = 0

theorem p43Partial_last (h : IsP43Cyclic s₁ s₂ s₃ s₄) :
    p43Partial s₁ s₂ s₃ s₄ (Fin.last 6) = 1 := by
  have h2 : (p43Jump s₁ s₂ s₃ s₄ 3 * p43Jump s₁ s₂ s₃ s₄ 4 * p43Jump s₁ s₂ s₃ s₄ 5) *
      (p43Jump s₁ s₂ s₃ s₄ 0 * p43Jump s₁ s₂ s₃ s₄ 1 * p43Jump s₁ s₂ s₃ s₄ 2) = 1 := by
    simpa only [Matrix.mul_assoc] using p43_cyclic_iff.2 h
  have h3 := mul_eq_one_comm.1 h2
  change 1 * p43Jump s₁ s₂ s₃ s₄ 0 * p43Jump s₁ s₂ s₃ s₄ 1 * p43Jump s₁ s₂ s₃ s₄ 2 *
    p43Jump s₁ s₂ s₃ s₄ 3 * p43Jump s₁ s₂ s₃ s₄ 4 * p43Jump s₁ s₂ s₃ s₄ 5 = 1
  rw [Matrix.one_mul]
  simpa only [Matrix.mul_assoc] using h3

theorem p43_powDiag_zero (z : ℂ) : powDiag (fun _ : Fin 3 ↦ (0 : ℂ)) z = 1 := by
  simp [powDiag]

/-- Under the cyclic condition, `Ψ' Ψ⁻¹` is bounded at the origin. -/
theorem p43_isBigO_logDeriv (h : IsP43Cyclic s₁ s₂ s₃ s₄)
    (hΨ : (p43RHP s₁ s₂ s₃ s₄ y).IsSolution Ψ) :
    (fun z ↦ deriv Ψ z * (Ψ z)⁻¹) =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ) := by
  have hb : Ψ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ) := hΨ.localBehavior
  obtain ⟨H, hH, -⟩ := exists_isFuchsian (θ := piiAngle) (J := p43Jump s₁ s₂ s₃ s₄)
    (a := fun _ ↦ (0 : ℂ)) (E := p43Partial s₁ s₂ s₃ s₄) (D := p43Data s₁ s₂ s₃ s₄)
    piiAngle_strictMono piiAngle_mem (fun _ ↦ rfl) (fun _ _ ↦ rfl) det_p43Jump (by simp)
    Matrix.det_one (fun _ ↦ rfl) (by
      rw [p43Partial_last h, Matrix.mul_one]
      change (1 : Matrix (Fin 3) (Fin 3) ℂ) = _
      simp) hΨ.differentiableOn hΨ.hasJump (p43_admissible.det_eq_one hΨ) (fun k ↦ by
      simp only [p43_powDiag_zero, Matrix.one_mul]
      have h1 : 𝓝[arc piiAngle k ∩ {0}ᶜ] (0 : ℂ) ≤ 𝓝[offRays piiAngle 0] 0 := by
        refine nhdsWithin_mono _ fun z hz ↦ ⟨hz.2, fun j ↦ ?_⟩
        rw [sub_zero]
        rcases lt_or_ge j.castSucc k with h | h
        · exact ((hz.1 j).1 h).ne'
        · exact ((hz.1 j).2 h).ne
      have h2 : (fun z ↦ Ψ z * (p43Partial s₁ s₂ s₃ s₄ k)⁻¹) =O[𝓝[arc piiAngle k ∩ {0}ᶜ] 0]
          fun _ ↦ (1 : ℝ) := by
        simpa using (hb.mono h1).mul (isBigO_const_const (p43Partial s₁ s₂ s₃ s₄ k)⁻¹
          (one_ne_zero (α := ℝ)) _)
      refine h2.trans_isLittleO ((isLittleO_one_left_iff ℝ).2 ?_)
      exact (tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero).mono_left
        (nhdsWithin_mono _ fun z hz ↦ hz.2))
  refine (hH.isBigO_logDeriv piiAngle_strictMono piiAngle_mem' det_p43Jump).congr_left fun z ↦ ?_
  simp

/-! ### The solution without jumps -/

/-- For `s₁ = s₂ = s₃ = s₄ = 0` the solution is `exp θ`. -/
theorem p43_trivial : (p43RHP 0 0 0 0 y).IsSolution (p43Gauge y) := by
  have h1 : Differentiable ℂ (p43Gauge y) := fun w ↦ (hasDerivAt_p43Gauge y w).differentiableAt
  refine ⟨h1.differentiableOn, fun k z _ _ ↦ ?_, ?_, ?_⟩
  · have h2 : (p43RHP 0 0 0 0 y).jump k z = 1 := by
      change p43Jump 0 0 0 0 k = 1
      ext i j
      fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [p43Jump]
    exact ⟨_, (h1.continuous.tendsto z).mono_left nhdsWithin_le_nhds, by
      rw [h2, Matrix.mul_one]; exact (h1.continuous.tendsto z).mono_left nhdsWithin_le_nhds⟩
  · exact ((h1.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  · refine (isBigO_zero _ _).congr_left fun z ↦ ?_
    have hu : IsUnit (p43Gauge y z).det := by rw [det_p43Gauge]; exact isUnit_one
    change 0 = (1 : Matrix (Fin 3) (Fin 3) ℂ)⁻¹ * p43Gauge y z * (p43Gauge y z)⁻¹ - 1
    rw [inv_one, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu, sub_self]

end RiemannHilbert
