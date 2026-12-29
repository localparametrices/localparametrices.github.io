module

public import LocalParametrices.Model.SqrtProblem

/-!
# The Painlevé I model problem

The contour consists of the six rays `arg ζ = 0, ±2π/5, ±4π/5, π`, oriented outward. The jumps are
the constant matrices `S₀, S₂, S₋₂` (upper triangular), `S₁, S₋₁` (lower triangular) and
`[[0, -1], [1, 0]]` on the negative axis. Solutions are bounded at the origin and normalized by
`ζ ^ (-σ₃/4) M exp (-θ σ₃)` with `θ = 4/5 ζ ^ (5/2) + s ζ ^ (1/2)`.

* `PIStokes`, `PIStokes.IsCyclic`: the Stokes multipliers and the cyclic relation.
* `PIStokes.isCyclic_iff`: the relation in terms of the multipliers.
* `IsKapaev`, `isCyclic_ofKapaev`: the symmetric coordinates `c k = i (1 + c (k + 2) c (k + 3))`.
* `IsKapaev.exists_chart`, `isKapaev_chart_iff`: the five charts, each with two free parameters.
* `isKapaev_tronquee_iff`, `isKapaev_tritronquee_iff`: one vanishing multiplier leaves one free
  parameter, two consecutive ones leave none.
* `piRHP`: the model problem. `pi_isSqrtData`, `pi_det_eq_one`, `pi_unique`: determinant one and
  uniqueness for all multipliers on the Stokes manifold.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### Stokes multipliers -/

/-- The Stokes multipliers. The chapter writes `s₋₂` for `t₂` and `s₋₁` for `t₁`. -/
@[ext]
structure PIStokes where
  /-- The multiplier on `arg ζ = 0`. -/
  s₀ : ℂ
  /-- The multiplier on `arg ζ = 2π/5`. -/
  s₁ : ℂ
  /-- The multiplier on `arg ζ = 4π/5`. -/
  s₂ : ℂ
  /-- The multiplier on `arg ζ = -4π/5`. -/
  t₂ : ℂ
  /-- The multiplier on `arg ζ = -2π/5`. -/
  t₁ : ℂ

/-- The angles of the six rays, in increasing order. -/
noncomputable def piAngle : Fin 6 → ℝ :=
  ![-(4 * π / 5), -(2 * π / 5), 0, 2 * π / 5, 4 * π / 5, π]

/-- The jump matrices, in the order `S₋₂, S₋₁, S₀, S₁, S₂, J₃`. -/
def piJump (q : PIStokes) : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, q.t₂; 0, 1], !![1, 0; q.t₁, 1], !![1, q.s₀; 0, 1], !![1, 0; q.s₁, 1], !![1, q.s₂; 0, 1],
    !![0, -1; 1, 0]]

namespace PIStokes

variable {q : PIStokes}

/-- The cyclic relation `S₀ S₁ S₂ J₃ S₋₂ S₋₁ = 1`. -/
def IsCyclic (q : PIStokes) : Prop :=
  !![1, q.s₀; 0, 1] * !![1, 0; q.s₁, 1] * !![1, q.s₂; 0, 1] * !![0, -1; 1, 0] * !![1, q.t₂; 0, 1] *
    !![1, 0; q.t₁, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem isCyclic_iff_mul : q.IsCyclic ↔
    !![q.s₀ + q.s₂ + q.s₀ * q.s₁ * q.s₂, -(1 + q.s₀ * q.s₁); 1 + q.s₁ * q.s₂, -q.s₁] =
      !![1, -q.t₂; -q.t₁, 1 + q.t₁ * q.t₂] := by
  have e1 : !![1, q.s₀; 0, 1] * !![1, 0; q.s₁, 1] * !![1, q.s₂; 0, 1] * !![0, -1; 1, 0] =
      !![q.s₀ + q.s₂ + q.s₀ * q.s₁ * q.s₂, -(1 + q.s₀ * q.s₁); 1 + q.s₁ * q.s₂, -q.s₁] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have e2 : (!![1, q.t₂; 0, 1] * !![1, 0; q.t₁, 1]) * !![1, -q.t₂; -q.t₁, 1 + q.t₁ * q.t₂] =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp; ring
  have e3 := mul_eq_one_comm.1 e2
  rw [IsCyclic, Matrix.mul_assoc _ !![1, q.t₂; 0, 1], e1]
  constructor
  · intro h
    rw [← Matrix.mul_one !![q.s₀ + q.s₂ + _, _; _, _], ← e2, ← Matrix.mul_assoc, h, Matrix.one_mul]
  · intro h
    rw [h, e3]

/-- **The Stokes manifold.** -/
theorem isCyclic_iff : q.IsCyclic ↔ q.t₂ = 1 + q.s₀ * q.s₁ ∧ q.t₁ = -(1 + q.s₁ * q.s₂) ∧
    q.s₀ = 1 - q.s₂ * q.t₂ ∧ q.s₁ = -(1 + q.t₂ * q.t₁) ∧ q.s₂ = 1 + q.t₁ * q.s₀ := by
  rw [isCyclic_iff_mul, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨by linear_combination h2, by linear_combination h3, ?_, by linear_combination -h4, ?_⟩
    · linear_combination h1 + q.s₂ * h2
    · linear_combination h1 - q.s₀ * h3
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨?_, by linear_combination h1⟩, by linear_combination h2, by linear_combination -h4⟩
    linear_combination h3 - q.s₂ * h1

theorem det_piJump (q : PIStokes) (k : Fin 6) : (piJump q k).det = 1 := by
  fin_cases k <;> simp [piJump, Matrix.det_fin_two]

/-- The product of the jumps, once around the origin. -/
theorem IsCyclic.partialProd (h : q.IsCyclic) :
    partialProd (piJump q) (Fin.last 5) * piJump q (Fin.last 5) = 1 := by
  have h1 : (!![1, q.s₀; 0, 1] * !![1, 0; q.s₁, 1] * !![1, q.s₂; 0, 1] * !![0, -1; 1, 0]) *
      (!![1, q.t₂; 0, 1] * !![1, 0; q.t₁, 1]) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← Matrix.mul_assoc]; exact h
  have h2 := mul_eq_one_comm.1 h1
  change 1 * !![1, q.t₂; 0, 1] * !![1, 0; q.t₁, 1] * !![1, q.s₀; 0, 1] * !![1, 0; q.s₁, 1] *
    !![1, q.s₂; 0, 1] * !![0, -1; 1, 0] = _
  rw [Matrix.one_mul, ← h2]
  simp only [Matrix.mul_assoc]

/-- The multipliers in terms of the symmetric coordinates. -/
noncomputable def ofKapaev (c : Fin 5 → ℂ) : PIStokes :=
  ⟨-I * c 0, I * c 1, -I * c 2, -I * c 3, I * c 4⟩

end PIStokes

/-- The symmetric form of the Stokes manifold, with indices modulo five. -/
def IsKapaev (c : Fin 5 → ℂ) : Prop := ∀ k, c k = I * (1 + c (k + 2) * c (k + 3))

variable {c : Fin 5 → ℂ}

theorem isKapaev_iff : IsKapaev c ↔ c 0 = I * (1 + c 2 * c 3) ∧ c 1 = I * (1 + c 3 * c 4) ∧
    c 2 = I * (1 + c 4 * c 0) ∧ c 3 = I * (1 + c 0 * c 1) ∧ c 4 = I * (1 + c 1 * c 2) := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ k
    fin_cases k
    exacts [h0, h1, h2, h3, h4]

/-- **The symmetric coordinates.** -/
theorem isCyclic_ofKapaev : (PIStokes.ofKapaev c).IsCyclic ↔ IsKapaev c := by
  rw [PIStokes.isCyclic_iff, isKapaev_iff]
  simp only [PIStokes.ofKapaev]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination I * h3 + (c 0 - c 2 * c 3 * I) * I_sq
    · linear_combination -I * h4 + (c 1 - c 3 * c 4 * I) * I_sq
    · linear_combination I * h5 + (c 2 - c 4 * c 0 * I) * I_sq
    · linear_combination I * h1 + (c 3 - c 0 * c 1 * I) * I_sq
    · linear_combination -I * h2 + (c 4 - c 1 * c 2 * I) * I_sq
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -I * h3 - I_sq
    · linear_combination I * h4 + I_sq
    · linear_combination -I * h0 - I_sq
    · linear_combination I * h1 + I_sq
    · linear_combination -I * h2 - I_sq

/-- The cyclic shift of the coordinates. -/
theorem IsKapaev.shift (h : IsKapaev c) : IsKapaev fun k ↦ c (k + 1) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := isKapaev_iff.1 h
  exact isKapaev_iff.2 ⟨h1, h2, h3, h4, h0⟩

/-- The five charts `1 + c k c (k + 1) ≠ 0` cover the Stokes manifold. -/
theorem IsKapaev.exists_chart (h : IsKapaev c) : ∃ k, 1 + c k * c (k + 1) ≠ 0 := by
  by_contra! H
  have h1 : ∀ k, c k = 0 := by
    intro k
    rw [h k, show k + 3 = k + 2 + 1 by fin_cases k <;> rfl, H, mul_zero]
  have := H 0
  rw [h1, zero_mul, add_zero] at this
  exact one_ne_zero this

/-- On the chart `1 + c 0 c 1 ≠ 0`, the first two coordinates are free and determine the others. -/
theorem isKapaev_chart_iff (h : 1 + c 0 * c 1 ≠ 0) : IsKapaev c ↔ c 3 = I * (1 + c 0 * c 1) ∧
    c 4 = (I - c 1) / (1 + c 0 * c 1) ∧ c 2 = I * (1 + I * c 0) / (1 + c 0 * c 1) := by
  rw [isKapaev_iff, eq_div_iff h, eq_div_iff h]
  constructor
  · rintro ⟨h0, h1, -, h3, -⟩
    refine ⟨h3, ?_, ?_⟩
    · linear_combination h1 + I * c 4 * h3 + c 4 * (1 + c 0 * c 1) * I_sq
    · linear_combination h0 + I * c 2 * h3 + (c 2 * (1 + c 0 * c 1) - c 0) * I_sq
  · rintro ⟨h3, h4, h2⟩
    refine ⟨?_, ?_, ?_, h3, ?_⟩
    · linear_combination h2 - I * c 2 * h3 + (-c 2 * (1 + c 0 * c 1) + c 0) * I_sq
    · linear_combination h4 - I * c 4 * h3 - c 4 * (1 + c 0 * c 1) * I_sq
    · refine mul_right_cancel₀ h ?_
      linear_combination h2 - I * c 0 * h4
    · refine mul_right_cancel₀ h ?_
      linear_combination h4 - I * c 1 * h2 - c 1 * (1 + c 0 * I) * I_sq

/-- **Tronquée solutions**: one vanishing multiplier leaves one free parameter. -/
theorem isKapaev_tronquee_iff (h0 : c 0 = 0) : IsKapaev c ↔ c 2 = I ∧ c 3 = I ∧ c 1 + c 4 = I := by
  rw [isKapaev_iff, h0]
  constructor
  · rintro ⟨-, h1, h2, h3, -⟩
    have e2 : c 2 = I := by linear_combination h2
    have e3 : c 3 = I := by linear_combination h3
    refine ⟨e2, e3, ?_⟩
    rw [e3] at h1
    linear_combination h1 + c 4 * I_sq
  · rintro ⟨h2, h3, h1⟩
    rw [h2, h3]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (-I) * I_sq
    · linear_combination h1 - c 4 * I_sq
    · ring
    · ring
    · linear_combination h1 - c 1 * I_sq

/-- **Tritronquée solutions**: two consecutive vanishing multipliers determine the others. -/
theorem isKapaev_tritronquee_iff (m : Fin 5) (h0 : c m = 0) (h1 : c (m + 1) = 0) :
    IsKapaev c ↔ c (m + 2) = I ∧ c (m + 3) = I ∧ c (m + 4) = I := by
  have e : I * (1 + I * I) = 0 := by rw [I_mul_I]; ring
  constructor
  · intro h
    have h2 := h (m + 2)
    have h3 := h (m + 3)
    have h4 := h (m + 4)
    rw [show m + 2 + 3 = m by fin_cases m <;> rfl, h0, mul_zero, add_zero, mul_one] at h2
    rw [show m + 3 + 2 = m by fin_cases m <;> rfl, h0, zero_mul, add_zero, mul_one] at h3
    rw [show m + 4 + 2 = m + 1 by fin_cases m <;> rfl, h1, zero_mul, add_zero, mul_one] at h4
    exact ⟨h2, h3, h4⟩
  · rintro ⟨e2, e3, e4⟩
    rw [isKapaev_iff]
    fin_cases m <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd, zero_add] at h0 h1 e2 e3 e4 <;> simp [h0, h1, e2, e3, e4]

/-- The coordinates of the tritronquée solution number `r` in the chapter's table. -/
noncomputable def tritronquee (r : Fin 5) (k : Fin 5) : ℂ :=
  if k + r = 2 ∨ k + r = 3 then 0 else I

theorem tritronquee_isKapaev (r : Fin 5) : IsKapaev (tritronquee r) := by
  rw [isKapaev_iff]
  fin_cases r <;> simp [tritronquee]

/-- The coordinates of the solution `r + 1` are the shifted ones of the solution `r`. -/
theorem tritronquee_shift (r : Fin 5) : (fun k ↦ tritronquee r (k + 1)) = tritronquee (r + 1) := by
  funext k
  simp only [tritronquee]
  rw [show k + 1 + r = k + (r + 1) by rw [add_assoc, add_comm 1 r]]

/-- The table of the five tritronquée points. -/
theorem ofKapaev_tritronquee : (fun r ↦ PIStokes.ofKapaev (tritronquee r)) =
    ![⟨1, -1, 0, 0, -1⟩, ⟨1, 0, 0, 1, -1⟩, ⟨0, 0, 1, 1, -1⟩, ⟨0, -1, 1, 1, 0⟩,
      ⟨1, -1, 1, 0, 0⟩] := by
  funext r
  fin_cases r <;> simp [PIStokes.ofKapaev, tritronquee]

/-! ### The model problem -/

/-- The polynomial in `θ = ζ ^ (1/2) (4/5 ζ² + s)`. -/
noncomputable def piPoly (s ζ : ℂ) : ℂ := 4 / 5 * ζ ^ 2 + s

/-- **The Painlevé I model problem.** -/
noncomputable def piRHP (q : PIStokes) (s : ℂ) : ModelRHP (Fin 2) (Fin 6) :=
  sqrtRHP piAngle (piJump q) piPoly s

variable {q : PIStokes} {s : ℂ}

/-- The phase is `4/5 ζ ^ (5/2) + s ζ ^ (1/2)`. -/
theorem sqrtPhase_piPoly {ζ : ℂ} (h : ζ ≠ 0) (s : ℂ) :
    sqrtPhase piPoly s ζ = 4 / 5 * ζ ^ (5 / 2 : ℂ) + s * ζ ^ (1 / 2 : ℂ) := by
  have e : ζ ^ (5 / 2 : ℂ) = ζ ^ (1 / 2 : ℂ) * ζ ^ 2 := by
    rw [← cpow_natCast, ← cpow_add _ _ h]; norm_num
  rw [sqrtPhase, piPoly, e]; ring

theorem piAngle_sector : IsSectorAngles piAngle where
  strictMono := by
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> simp [piAngle, Fin.succ, Fin.castSucc] <;> linarith [Real.pi_pos]
  neg_pi_lt := by simp [piAngle]; linarith [Real.pi_pos]
  last := rfl

private theorem pi_decay {φ : ℝ} (hφ : φ ∈ Ioo (-π) π) {a : ℂ}
    (ha : (a * (4 / 5) * exp ((5 / 2 * φ : ℝ) * I)).re < 0) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle φ).carrier),
      (a * sqrtPhase piPoly s w).re ≤ -‖w‖ := by
  refine sqrtPhase_re_le hφ (m := 2) (by norm_num) (c := 4 / 5) ?_ (by convert ha using 5; norm_num)
  simp only [piPoly, add_sub_cancel_left]
  exact isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)))

/-- The conditions on the data, for multipliers on the Stokes manifold. -/
theorem pi_isSqrtData (h : q.IsCyclic) :
    IsSqrtData piAngle (piJump q) piPoly fun _ ζ ↦ 8 / 5 * ζ where
  sector := piAngle_sector
  det_jump := q.det_piJump
  last := rfl
  cyclic := h.partialProd
  hasDerivAt s z := by
    refine (((hasDerivAt_pow 2 z).const_mul (4 / 5)).add_const s).congr_deriv ?_
    push_cast; ring
  hasDerivAt_param s z := (hasDerivAt_id s).const_add _
  continuous := by unfold piPoly; fun_prop
  decay s k i j hij := by
    have hπ := Real.pi_pos
    have e1 : exp ((5 / 2 * (4 * π / 5) : ℝ) * I) = 1 := by
      rw [show (5 / 2 * (4 * π / 5) : ℝ) = 2 * π by ring]; push_cast; exact exp_two_pi_mul_I
    have e2 : exp ((5 / 2 * -(4 * π / 5) : ℝ) * I) = 1 := by
      rw [mul_neg, ofReal_neg, neg_mul, exp_neg, e1, inv_one]
    have e3 : exp ((5 / 2 * (2 * π / 5) : ℝ) * I) = -1 := by
      rw [show (5 / 2 * (2 * π / 5) : ℝ) = π by ring, exp_pi_mul_I]
    have e4 : exp ((5 / 2 * -(2 * π / 5) : ℝ) * I) = -1 := by
      rw [mul_neg, ofReal_neg, neg_mul, exp_neg, e3]; norm_num
    match k with
    | 0 =>
      exact damped_upper (pi_decay (φ := -(4 * π / 5)) ⟨by linarith, by linarith⟩
        (by rw [e2]; norm_num)) i j hij
    | 1 =>
      exact damped_lower (pi_decay (φ := -(2 * π / 5)) ⟨by linarith, by linarith⟩
        (by rw [e4]; norm_num)) i j hij
    | 2 =>
      exact damped_upper (pi_decay (φ := 0) ⟨by linarith, by linarith⟩ (by norm_num)) i j hij
    | 3 =>
      exact damped_lower (pi_decay (φ := 2 * π / 5) ⟨by linarith, by linarith⟩
        (by rw [e3]; norm_num)) i j hij
    | 4 =>
      exact damped_upper (pi_decay (φ := 4 * π / 5) ⟨by linarith, by linarith⟩
        (by rw [e1]; norm_num)) i j hij

/-- Every solution has determinant one. -/
theorem pi_det_eq_one (h : q.IsCyclic) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (piRHP q s).IsSolution Ψ) : ∀ ζ ∈ (piRHP q s).contourᶜ, (Ψ ζ).det = 1 :=
  ((pi_isSqrtData h).admissible s).det_eq_one hΨ

/-- The problem has at most one solution. -/
theorem pi_unique (h : q.IsCyclic) {Ψ Ψ' : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (piRHP q s).IsSolution Ψ) (hΨ' : (piRHP q s).IsSolution Ψ') :
    ∀ ζ ∈ (piRHP q s).contourᶜ, Ψ ζ = Ψ' ζ :=
  ((pi_isSqrtData h).admissible s).unique hΨ hΨ'

end RiemannHilbert
