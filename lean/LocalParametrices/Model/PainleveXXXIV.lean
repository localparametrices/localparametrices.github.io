module

public import LocalParametrices.Model.Airy
public import LocalParametrices.RiemannHilbert.LaxFamily
public import LocalParametrices.RiemannHilbert.Fuchsian

/-!
# The Painlevé XXXIV model problem

The model problem of a soft edge which meets an algebraic singularity. The four rays
`arg ζ = 0, ±2π/3, π` are oriented outward and the behaviour at infinity is that of the Airy
problem, with the phase `θ = 2/3 ζ ^ (3/2) + s ζ ^ (1/2)`.

* `p34RHP α b κ c s`: the jump on the positive axis is `[[1, b], [0, 1]]`, and near the origin
  `Ψ = H ζ ^ (α/2 σ₃) [[1, κ log ζ + c], [0, 1]] C k` with `H` holomorphic. The chapter's problem is
  `p34RHP α 1 (p34Log α) (p34Const α) s`.
* `p34Local_hasJump`: this local form has the jumps of the problem, if `κ` and `c` satisfy
  `P34Rel α b κ c`; `p34Rel_std` and `p34Rel_int` give their values.
* `p34_admissible`: determinant one and uniqueness.
* `p34_monodromy`, `p34_monodromy_trace`: the product of the jump matrices.
* `p34_isLaxProblem`: the conditions for the Lax pair.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-! ### The data -/

/-- The angles of the four rays, in increasing order: `Σ₄, Σ₁, Σ₂, Σ₃`. -/
noncomputable def p34Angle : Fin 4 → ℝ := ![-(2 * π / 3), 0, 2 * π / 3, π]

/-- `exp (iπα)`. -/
noncomputable def p34Rho (α : ℂ) : ℂ := exp (π * α * I)

/-- The jump matrices, in the order `J₄, J₁, J₂, J₃`. The chapter has `b = 1`. -/
noncomputable def p34Jump (α b : ℂ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; -(p34Rho α)⁻¹, 1], !![1, b; 0, 1], !![1, 0; -p34Rho α, 1], !![0, -1; 1, 0]]

/-- The connection matrices `J₄⁻¹, 1, J₁, J₁ J₂` of the sectors `Ω₃, Ω₄, Ω₁, Ω₂`. -/
noncomputable def p34Conn (α b : ℂ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; (p34Rho α)⁻¹, 1], 1, !![1, b; 0, 1], !![1 - b * p34Rho α, b; -p34Rho α, 1]]

/-- `ζ ^ (α/2 σ₃) [[1, κ log ζ + c], [0, 1]]` in terms of `ℓ = log ζ`. -/
noncomputable def p34Pow (α κ c ℓ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (α / 2 * ℓ), exp (α / 2 * ℓ) * (κ * ℓ + c); 0, exp (-(α / 2 * ℓ))]

/-- The index of the sector of `ζ`. -/
noncomputable def p34Sector (ζ : ℂ) : Fin 4 :=
  if arg ζ < -(2 * π / 3) then 0 else if arg ζ < 0 then 1 else if arg ζ < 2 * π / 3 then 2 else 3

/-- The explicit local form at the origin. -/
noncomputable def p34Local (α b κ c ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  p34Pow α κ c (log ζ) * p34Conn α b (p34Sector ζ)

/-- The phase `2/3 ζ ^ (3/2) + s ζ ^ (1/2)`. -/
noncomputable def p34Phase (s ζ : ℂ) : ℂ := 2 / 3 * ζ ^ (3 / 2 : ℂ) + s * ζ ^ (1 / 2 : ℂ)

/-- The right factor `ζ ^ (-σ₃/4) M exp (-θ σ₃)` at infinity. -/
noncomputable def p34Gauge (s ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  airyLeft ζ * !![exp (-p34Phase s ζ), 0; 0, exp (p34Phase s ζ)]

/-- Rays and jumps. -/
noncomputable def p34JumpData (α b : ℂ) : JumpData (Fin 2) (Fin 4) where
  ray k := Ray.ofAngle (p34Angle k)
  jump k _ := p34Jump α b k

/-- **The Painlevé XXXIV model problem.** -/
noncomputable def p34RHP (α b κ c s : ℂ) : ModelRHP (Fin 2) (Fin 4) where
  toJumpData := p34JumpData α b
  localBehavior Ψ := HasLocalForm (p34Local α b κ c) Ψ (p34JumpData α b).contour 0
  leftFactor _ := 1
  rightFactor := p34Gauge s
  expansion _ := 1
  decay := 1

variable {α b κ c s : ℂ}

/-! ### The contour -/

theorem p34Angle_sector : IsSectorAngles p34Angle where
  strictMono := by
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> simp [p34Angle, Fin.succ, Fin.castSucc] <;> linarith [Real.pi_pos]
  neg_pi_lt := by simp [p34Angle]; linarith [Real.pi_pos]
  last := rfl

theorem p34_disjoint : Pairwise fun j k ↦
    Disjoint ((p34JumpData α b).ray j).carrier ((p34JumpData α b).ray k).carrier :=
  p34Angle_sector.disjoint

theorem p34_isPiecewiseLinear :
    IsPiecewiseLinear (p34JumpData α b).contour (p34JumpData α b).basePoints :=
  (p34JumpData α b).isPiecewiseLinear p34_disjoint

theorem p34_basePoints : (p34JumpData α b).basePoints = {0} :=
  basePoints_of_angles (θ := p34Angle) fun _ ↦ rfl

theorem p34_mem_slitPlane {ζ : ℂ} (h : ζ ∈ (p34JumpData α b).contourᶜ) : ζ ∈ slitPlane := by
  obtain ⟨h0, h1⟩ := (p34Angle_sector.mem_contour_compl fun _ ↦ rfl).1 h
  exact mem_slitPlane_iff_arg.2 ⟨h1 3, h0⟩

theorem det_p34Jump (k : Fin 4) : (p34Jump α b k).det = 1 := by
  fin_cases k <;> simp [p34Jump, Matrix.det_fin_two]

theorem p34Rho_ne_zero : p34Rho α ≠ 0 := exp_ne_zero _

private theorem im_pos_of_arg {ζ : ℂ} (h : 0 < arg ζ) (h' : arg ζ < π) : 0 < ζ.im := by
  refine lt_of_le_of_ne (arg_nonneg_iff.1 h.le) fun h3 ↦ ?_
  rcases le_or_gt 0 ζ.re with h4 | h4
  · exact h.ne' (arg_eq_zero_iff.2 ⟨h4, h3.symm⟩)
  · exact h'.ne (arg_eq_pi_iff.2 ⟨h4, h3.symm⟩)

/-! ### The local form -/

theorem det_p34Conn (k : Fin 4) : (p34Conn α b k).det = 1 := by
  fin_cases k <;> simp [p34Conn, Matrix.det_fin_two]

theorem det_p34Pow (ℓ : ℂ) : (p34Pow α κ c ℓ).det = 1 := by
  simp [p34Pow, Matrix.det_fin_two, ← exp_add]

theorem det_p34Local (ζ : ℂ) : (p34Local α b κ c ζ).det = 1 := by
  rw [p34Local, Matrix.det_mul, det_p34Pow, det_p34Conn, one_mul]

theorem p34Sector_eq {ζ : ℂ} {k : Fin 4} (h : arg ζ ∈ Ioo (sectorLo p34Angle k) (p34Angle k)) :
    p34Sector ζ = k := by
  have := Real.pi_pos
  unfold p34Sector
  match k with
  | 0 => rw [ite_eq_left (show arg ζ < -(2 * π / 3) from h.2)]
  | 1 =>
    have h1 : -(2 * π / 3) < arg ζ := h.1
    rw [ite_eq_right h1.not_gt, ite_eq_left (show arg ζ < 0 from h.2)]
  | 2 =>
    have h1 : 0 < arg ζ := h.1
    rw [ite_eq_right (by linarith), ite_eq_right h1.not_gt,
      ite_eq_left (show arg ζ < 2 * π / 3 from h.2)]
  | 3 =>
    have h1 : 2 * π / 3 < arg ζ := h.1
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right h1.not_gt]

/-- The local form, sector by sector. -/
theorem p34Local_sectorial : IsSectorial p34Angle (p34Local α b κ c)
    fun k ζ ↦ p34Pow α κ c (log ζ) * p34Conn α b k := fun k ζ _ h ↦ by
  rw [p34Local, p34Sector_eq h]

theorem hasDerivAt_p34Pow (ℓ : ℂ) : HasDerivAt (p34Pow α κ c)
    (!![α / 2, κ * exp (α * ℓ); 0, -(α / 2)] * p34Pow α κ c ℓ) ℓ := by
  have h1 : HasDerivAt (fun ℓ ↦ α / 2 * ℓ) (α / 2) ℓ := by
    simpa using (hasDerivAt_id ℓ).const_mul (α / 2)
  have h2 : HasDerivAt (fun ℓ ↦ κ * ℓ + c) κ ℓ := by
    simpa using ((hasDerivAt_id ℓ).const_mul κ).add_const c
  have e : exp (α * ℓ) * exp (-(α / 2 * ℓ)) = exp (α / 2 * ℓ) := by
    rw [← exp_add]; congr 1; ring
  refine hasDerivAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 => exact h1.cexp.congr_deriv (by simp [p34Pow]; ring)
  | 0, 1 =>
    refine (h1.cexp.mul h2).congr_deriv ?_
    simp only [p34Pow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (-κ) * e
  | 1, 0 => exact (hasDerivAt_const ℓ (0 : ℂ)).congr_deriv (by simp [p34Pow])
  | 1, 1 => exact h1.neg.cexp.congr_deriv (by simp [p34Pow]; ring)

theorem p34Local_hasDerivAt {ζ : ℂ} (h : ζ ∈ (p34JumpData α b).contourᶜ) :
    HasDerivAt (p34Local α b κ c) ((ζ⁻¹ • !![α / 2, κ * exp (α * log ζ); 0, -(α / 2)]) *
      p34Local α b κ c ζ) ζ := by
  obtain ⟨h0, k, hk⟩ := p34Angle_sector.exists_sector (fun _ ↦ rfl) h
  have h1 := ((hasDerivAt_p34Pow (α := α) (κ := κ) (c := c) (log ζ)).scomp ζ
    (hasDerivAt_log (p34_mem_slitPlane h))).mul_const (p34Conn α b k)
  rw [p34Local_sectorial k ζ h0 hk]
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_arg_mem (p34Angle_sector.mem k).2 h0 hk] with w hw
    exact p34Local_sectorial k w hw.1 hw.2
  · rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The relations which make the local form compatible with the jump on the negative axis. -/
structure P34Rel (α b κ c : ℂ) : Prop where
  log : (p34Rho α - (p34Rho α)⁻¹) * κ = 0
  const : I * π * κ * (p34Rho α + (p34Rho α)⁻¹) + c * (p34Rho α - (p34Rho α)⁻¹) =
    1 - b * p34Rho α

private theorem p34_cut (h : P34Rel α b κ c) (ℓ : ℂ) :
    p34Pow α κ c (ℓ - π * I) * p34Conn α b 0 =
      p34Pow α κ c (ℓ + π * I) * p34Conn α b 3 * p34Jump α b 3 := by
  set r := exp (α / 2 * (π * I)) with hr
  have hr0 : r ≠ 0 := exp_ne_zero _
  have hρ : p34Rho α = r ^ 2 := by
    rw [hr, ← exp_natCast_mul, p34Rho]; congr 1; push_cast; ring
  set e := exp (α / 2 * ℓ) with he
  have he0 : e ≠ 0 := exp_ne_zero _
  have e1 : exp (α / 2 * (ℓ + π * I)) = e * r := by rw [he, hr, ← exp_add]; congr 1; ring
  have e2 : exp (α / 2 * (ℓ - π * I)) = e * r⁻¹ := by
    rw [he, hr, ← exp_neg, ← exp_add]; congr 1; ring
  have h1 := h.log
  have h2 := h.const
  rw [hρ] at h1 h2
  have h3 : r ^ 2 * (κ * (ℓ + π * I) + c) - (r ^ 2)⁻¹ * (κ * (ℓ - π * I) + c) = 1 - b * r ^ 2 := by
    linear_combination h2 + ℓ * h1
  have h4 : r * (κ * (ℓ + π * I) + c) - r⁻¹ * (r ^ 2)⁻¹ * (κ * (ℓ - π * I) + c) =
      r⁻¹ - b * r := by
    have := congrArg (r⁻¹ * ·) h3
    field_simp at this ⊢
    linear_combination this
  rw [p34Pow, p34Pow, exp_neg, exp_neg, e1, e2]
  simp only [p34Conn, p34Jump, hρ]
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linear_combination (-e) * h4
  · have h5 : r⁻¹ * (κ * (ℓ - π * I) + c) =
        r ^ 2 * (r * (κ * (ℓ + π * I) + c) - (r⁻¹ - b * r)) := by
      rw [← h4]; field_simp; ring
    have h6 : r ^ 2 * r⁻¹ = r := by field_simp
    linear_combination e * h5 - e * h6
  · field_simp; ring
  · field_simp; ring

/-- **Consistency of the local form.** It has the jumps of the model problem. -/
theorem p34Local_hasJump (h : P34Rel α b κ c) :
    (p34JumpData α b).HasJump (p34Local α b κ c) := by
  have hπ := Real.pi_pos
  have hc : Continuous (p34Pow α κ c) :=
    continuous_iff_continuousAt.2 fun ℓ ↦ (hasDerivAt_p34Pow ℓ).continuousAt
  have hsl : ∀ {ζ : ℂ} (j : Fin 3), ζ ≠ 0 → arg ζ = p34Angle j.castSucc → ζ ∈ slitPlane :=
    fun j h0 ha ↦ mem_slitPlane_iff_arg.2 ⟨by rw [ha]; exact (p34Angle_sector.lt_pi j).ne, h0⟩
  have hneg : ∀ {ζ : ℂ}, ζ ≠ 0 → arg ζ = π → -ζ ∈ slitPlane := fun h0 ha ↦ by
    have := arg_eq_pi_iff.1 ha
    exact Or.inl (by rw [neg_re]; linarith [this.1])
  -- continuations of the logarithm across the negative axis
  let L : Fin 4 → ℂ → ℂ := ![fun ζ ↦ log (-ζ) - π * I, log, log, fun ζ ↦ log (-ζ) + π * I]
  have hsec : IsSectorial p34Angle (p34Local α b κ c)
      fun k ζ ↦ p34Pow α κ c (L k ζ) * p34Conn α b k := by
    intro k ζ h0 hk
    rw [p34Local_sectorial k ζ h0 hk]
    have : L k ζ = log ζ := by
      match k with
      | 0 =>
        have h1 : arg ζ < 0 := lt_trans (show arg ζ < -(2 * π / 3) from hk.2) (by linarith)
        have h2 : arg (-ζ) = arg ζ + π := arg_neg_eq_arg_add_pi_of_im_neg (arg_neg_iff.1 h1)
        change log (-ζ) - π * I = log ζ
        rw [log, log, h2, norm_neg]; push_cast; ring
      | 1 => rfl
      | 2 => rfl
      | 3 =>
        have h1 : 0 < arg ζ := lt_trans (by linarith) (show 2 * π / 3 < arg ζ from hk.1)
        have h1' : 0 < ζ.im := im_pos_of_arg h1 hk.2
        have h2 : arg (-ζ) = arg ζ - π := arg_neg_eq_arg_sub_pi_of_im_pos h1'
        change log (-ζ) + π * I = log ζ
        rw [log, log, h2, norm_neg]; push_cast; ring
    change _ = p34Pow α κ c (L k ζ) * _
    rw [this]
  have hcont : ∀ (k : Fin 4) {ζ : ℂ}, ContinuousAt (L k) ζ →
      ContinuousAt (fun ζ ↦ p34Pow α κ c (L k ζ) * p34Conn α b k) ζ := fun k ζ h ↦
    (ContinuousAt.comp (hc.continuousAt) h).mul continuousAt_const
  have hlog : ∀ {ζ : ℂ}, ζ ≠ 0 → arg ζ = π → ContinuousAt (fun ζ ↦ log (-ζ)) ζ := fun h0 ha ↦
    ContinuousAt.comp (continuousAt_clog (hneg h0 ha)) continuousAt_neg
  refine hsec.hasJump p34Angle_sector (fun _ ↦ rfl) ?_ ?_ ?_ ?_ ?_
  · intro k ζ h0 ha
    refine hcont k ?_
    match k with
    | 0 =>
      refine (ContinuousAt.comp (continuousAt_clog ?_) continuousAt_neg).sub continuousAt_const
      have h1 : arg ζ < 0 := by
        rw [ha]; change -(2 * π / 3) < 0; linarith
      exact Or.inr (by rw [neg_im]; exact (neg_pos.2 (arg_neg_iff.1 h1)).ne')
    | 1 => exact continuousAt_clog (hsl 1 h0 ha)
    | 2 => exact continuousAt_clog (hsl 2 h0 ha)
    | 3 => exact (hlog h0 ha).add continuousAt_const
  · intro j ζ h0 ha
    refine hcont j.succ ?_
    match j with
    | 0 => exact continuousAt_clog (hsl 0 h0 ha)
    | 1 => exact continuousAt_clog (hsl 1 h0 ha)
    | 2 =>
      refine (ContinuousAt.comp (continuousAt_clog ?_) continuousAt_neg).add continuousAt_const
      have h4 : arg ζ = 2 * π / 3 := ha
      exact Or.inr (by
        rw [neg_im, neg_ne_zero]
        exact (im_pos_of_arg (by rw [h4]; positivity) (by rw [h4]; linarith)).ne')
  · intro ζ h0 ha
    exact hcont 0 ((hlog h0 ha).sub continuousAt_const)
  · intro j ζ h0 ha
    match j with
    | 0 =>
      change p34Pow α κ c (log ζ) * p34Conn α b 1 =
        p34Pow α κ c (log (-ζ) - π * I) * p34Conn α b 0 * p34Jump α b 0
      have h1 : arg ζ < 0 := by
        rw [ha]; change -(2 * π / 3) < 0; linarith
      have h2 : arg (-ζ) = arg ζ + π := arg_neg_eq_arg_add_pi_of_im_neg (arg_neg_iff.1 h1)
      have h3 : log (-ζ) - π * I = log ζ := by
        rw [log, log, h2, norm_neg]; push_cast; ring
      rw [h3, Matrix.mul_assoc]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [p34Conn, p34Jump]
    | 1 =>
      change p34Pow α κ c (log ζ) * p34Conn α b 2 =
        p34Pow α κ c (log ζ) * p34Conn α b 1 * p34Jump α b 1
      rw [Matrix.mul_assoc]
      congr 1
      exact (Matrix.one_mul _).symm
    | 2 =>
      change p34Pow α κ c (log (-ζ) + π * I) * p34Conn α b 3 =
        p34Pow α κ c (log ζ) * p34Conn α b 2 * p34Jump α b 2
      have h4 : arg ζ = 2 * π / 3 := ha
      have h1 : 0 < ζ.im := im_pos_of_arg (by rw [h4]; positivity) (by rw [h4]; linarith)
      have h2 : arg (-ζ) = arg ζ - π := arg_neg_eq_arg_sub_pi_of_im_pos h1
      have h3 : log (-ζ) + π * I = log ζ := by
        rw [log, log, h2, norm_neg]; push_cast; ring
      rw [h3, Matrix.mul_assoc]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [p34Conn, p34Jump]; ring
  · intro ζ _ _
    exact p34_cut h (log (-ζ))

/-- The coefficient of the logarithm in the chapter: `i/π` if `exp (iπα) = -1`, else zero. -/
noncomputable def p34Log (α : ℂ) : ℂ := open Classical in if p34Rho α = -1 then I / π else 0

/-- The constant `c₀ = -exp (iπα/2) / (2 cos (πα/2))`, or zero if `exp (iπα) = -1`. -/
noncomputable def p34Const (α : ℂ) : ℂ := open Classical in
  if p34Rho α = -1 then 0 else -exp (π * α / 2 * I) / (2 * Complex.cos (π * α / 2))

/-- The chapter's choice of `E k` satisfies the relations, for every `α`. -/
theorem p34Rel_std (α : ℂ) : P34Rel α 1 (p34Log α) (p34Const α) := by
  by_cases h : p34Rho α = -1
  · constructor
    · rw [h]; norm_num
    · rw [p34Log, p34Const, ite_eq_left h, ite_eq_left h, h]
      have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
      linear_combination (-2 : ℂ) * I_sq
  · constructor
    · rw [p34Log, ite_eq_right h, mul_zero]
    · rw [p34Log, p34Const, ite_eq_right h, ite_eq_right h]
      set r := exp (π * α / 2 * I) with hr
      have hr0 : r ≠ 0 := exp_ne_zero _
      have hρ : p34Rho α = r ^ 2 := by
        rw [hr, ← exp_natCast_mul, p34Rho]; congr 1; push_cast; ring
      have hcos : 2 * Complex.cos (π * α / 2) = r + r⁻¹ := by
        rw [Complex.two_cos, hr, ← exp_neg]; congr 2; ring
      rw [hρ] at h ⊢
      have h1 : r ^ 2 + 1 ≠ 0 := fun h2 ↦ h (by linear_combination h2)
      rw [hcos]
      have h3 : r + r⁻¹ ≠ 0 := by
        intro h4; apply h1; field_simp at h4; simpa using h4
      field_simp
      ring

/-- For an integer `α` and arbitrary `b`, one can take `κ = ((-1) ^ α - b) / (2πi)`, `c = 0`. -/
theorem p34Rel_int (m : ℤ) (b : ℂ) : P34Rel m b (((-1) ^ m - b) / (2 * π * I)) 0 := by
  have h1 : p34Rho m = (-1) ^ m := by
    rw [p34Rho, show (π * m * I : ℂ) = m * (π * I) by ring, exp_intCast_mul, exp_pi_mul_I]
  have h2 : ((-1 : ℂ) ^ m)⁻¹ = (-1) ^ m := by
    rw [← inv_zpow]; norm_num
  have h3 : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by
    rw [← mul_zpow]; norm_num
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  constructor
  · rw [h1, h2]; ring
  · rw [h1, h2]
    field_simp
    linear_combination 2 * h3

/-- For real `α > -1` a logarithm only occurs if `α ≥ 1`. -/
theorem p34Log_cases {a : ℝ} (ha : -1 < a) :
    p34Log a = 0 ∨ (a : ℂ) = 0 ∨ 1 ≤ (a : ℂ).re := by
  by_cases h : p34Rho a = -1
  · refine Or.inr (Or.inr ?_)
    rw [ofReal_re]
    rw [p34Rho, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int] at h
    obtain ⟨m, hm⟩ := h
    have h1 : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
    have h2 : (a : ℂ) = 1 + 2 * m := by
      refine mul_left_cancel₀ h1 ?_
      linear_combination hm
    have h3 : a = 1 + 2 * m := by exact_mod_cast h2
    have h4 : (0 : ℤ) ≤ m := by
      have : (-1 : ℝ) < m := by linarith
      have : (-1 : ℤ) < m := by exact_mod_cast this
      omega
    have h5 : (0 : ℝ) ≤ m := by exact_mod_cast h4
    linarith
  · exact Or.inl (by rw [p34Log, ite_eq_right h])

/-! ### The product of the jump matrices -/

theorem p34_monodromy : p34Jump α b 1 * p34Jump α b 2 * p34Jump α b 3 * p34Jump α b 0 =
    !![(p34Rho α)⁻¹, b * p34Rho α - 1; 0, p34Rho α] := by
  have := p34Rho_ne_zero (α := α)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p34Jump] <;> field_simp <;> ring

theorem p34_monodromy_trace :
    (p34Jump α b 1 * p34Jump α b 2 * p34Jump α b 3 * p34Jump α b 0).trace =
      2 * Complex.cos (π * α) := by
  rw [p34_monodromy, Complex.two_cos, p34Rho, ← exp_neg, Matrix.trace_fin_two_of, add_comm]
  congr 2; ring

/-! ### The right factor -/

theorem p34Gauge_diag (s ζ : ℂ) : p34Gauge s ζ = airyLeft ζ *
    Matrix.diagonal fun i ↦ exp ((![-p34Phase s ζ, p34Phase s ζ] : Fin 2 → ℂ) i) := by
  rw [p34Gauge]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem det_p34Gauge {ζ : ℂ} (h : ζ ≠ 0) : (p34Gauge s ζ).det = 1 := by
  rw [p34Gauge, Matrix.det_mul, det_airyLeft h, Matrix.det_fin_two_of, ← exp_add]; simp

/-- The right factor in terms of `x = ζ ^ (1/4)`. -/
noncomputable def p34G (s x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt 2 : ℂ)⁻¹ * x⁻¹ * exp (-(2 / 3 * x ^ 6 + s * x ^ 2)),
    (Real.sqrt 2 : ℂ)⁻¹ * (I * x⁻¹) * exp (2 / 3 * x ^ 6 + s * x ^ 2);
    (Real.sqrt 2 : ℂ)⁻¹ * (I * x) * exp (-(2 / 3 * x ^ 6 + s * x ^ 2)),
    (Real.sqrt 2 : ℂ)⁻¹ * x * exp (2 / 3 * x ^ 6 + s * x ^ 2)]

theorem p34Phase_eq (s ζ : ℂ) :
    p34Phase s ζ = 2 / 3 * (ζ ^ (1 / 4 : ℂ)) ^ 6 + s * (ζ ^ (1 / 4 : ℂ)) ^ 2 := by
  rw [p34Phase, ← cpow_nat_mul, ← cpow_nat_mul]
  norm_num

theorem p34Gauge_eq (s ζ : ℂ) : p34Gauge s ζ = p34G s (ζ ^ (1 / 4 : ℂ)) := by
  have h : ζ ^ (-1 / 4 : ℂ) = (ζ ^ (1 / 4 : ℂ))⁻¹ := by rw [← cpow_neg]; norm_num
  rw [p34Gauge, p34Phase_eq, airyLeft_eq, h, p34G]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem det_p34G {x : ℂ} (h : x ≠ 0) : (p34G s x).det = 1 := by
  have e : exp (-(2 / 3 * x ^ 6 + s * x ^ 2)) * exp (2 / 3 * x ^ 6 + s * x ^ 2) = 1 := by
    rw [← exp_add]; simp
  have hx : x⁻¹ * x = 1 := inv_mul_cancel₀ h
  rw [p34G, Matrix.det_fin_two_of]
  linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * (1 - I ^ 2)) * (x⁻¹ * x) * e +
    ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * (1 - I ^ 2)) * hx + (1 - I ^ 2) * sqrt_two_inv_sq
      - (1 / 2) * I_sq

/-- The matrix of `∂_ζ R = Q R`. -/
noncomputable def p34Q (s ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(1 / 4) * ζ⁻¹, I + I * s / 2 * ζ⁻¹; -I * ζ - I * s / 2, 1 / 4 * ζ⁻¹]

/-- The matrix of `∂_s R = Q R`. -/
noncomputable def p34Qs (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, I; -I * ζ, 0]

theorem hasDerivAt_p34G {x : ℂ} (hx : x ≠ 0) :
    HasDerivAt (p34G s) ((4 * x ^ 3) • (p34Q s (x ^ 4) * p34G s x)) x := by
  have h1 : HasDerivAt (fun x ↦ 2 / 3 * x ^ 6 + s * x ^ 2) (4 * x ^ 5 + 2 * s * x) x := by
    refine (((hasDerivAt_pow 6 x).const_mul (2 / 3)).add
      ((hasDerivAt_pow 2 x).const_mul s)).congr_deriv ?_
    push_cast; ring
  have h1' : HasDerivAt (fun x ↦ -(2 / 3 * x ^ 6 + s * x ^ 2)) (-(4 * x ^ 5 + 2 * s * x)) x :=
    h1.neg
  have h2 := hasDerivAt_inv hx
  have h3 := hasDerivAt_id' x
  refine hasDerivAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    refine ((h2.const_mul (Real.sqrt 2 : ℂ)⁻¹).mul h1'.cexp).congr_deriv ?_
    simp only [p34Q, p34G, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  | 0, 1 =>
    refine (((h2.const_mul I).const_mul (Real.sqrt 2 : ℂ)⁻¹).mul h1.cexp).congr_deriv ?_
    simp only [p34Q, p34G, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    field_simp
    ring_nf
  | 1, 0 =>
    refine (((h3.const_mul I).const_mul (Real.sqrt 2 : ℂ)⁻¹).mul h1'.cexp).congr_deriv ?_
    simp only [p34Q, p34G, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    field_simp
    ring_nf
  | 1, 1 =>
    refine ((h3.const_mul (Real.sqrt 2 : ℂ)⁻¹).mul h1.cexp).congr_deriv ?_
    simp only [p34Q, p34G, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    field_simp
    ring_nf
    simp only [I_sq]
    ring

theorem hasDerivAt_p34G_param {x : ℂ} (hx : x ≠ 0) (s : ℂ) :
    HasDerivAt (fun s ↦ p34G s x) (p34Qs (x ^ 4) * p34G s x) s := by
  have h1 : HasDerivAt (fun s ↦ 2 / 3 * x ^ 6 + s * x ^ 2) (x ^ 2) s := by
    simpa using ((hasDerivAt_id s).mul_const (x ^ 2)).const_add (2 / 3 * x ^ 6)
  have h1' : HasDerivAt (fun s ↦ -(2 / 3 * x ^ 6 + s * x ^ 2)) (-x ^ 2) s := h1.neg
  refine hasDerivAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    refine (h1'.cexp.const_mul ((Real.sqrt 2 : ℂ)⁻¹ * x⁻¹)).congr_deriv ?_
    simp only [p34Qs, p34G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  | 0, 1 =>
    refine (h1.cexp.const_mul ((Real.sqrt 2 : ℂ)⁻¹ * (I * x⁻¹))).congr_deriv ?_
    simp only [p34Qs, p34G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring_nf
  | 1, 0 =>
    refine (h1'.cexp.const_mul ((Real.sqrt 2 : ℂ)⁻¹ * (I * x))).congr_deriv ?_
    simp only [p34Qs, p34G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring_nf
  | 1, 1 =>
    refine (h1.cexp.const_mul ((Real.sqrt 2 : ℂ)⁻¹ * x)).congr_deriv ?_
    simp only [p34Qs, p34G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring_nf
    simp only [I_sq]
    ring

theorem hasDerivAt_p34Gauge {ζ : ℂ} (h : ζ ∈ slitPlane) :
    HasDerivAt (p34Gauge s) (p34Q s ζ * p34Gauge s ζ) ζ := by
  have h0 := slitPlane_ne_zero h
  have hx := quarter_ne_zero h0
  have h4 := quarter_pow_four ζ
  have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ ^ (1 / 4 : ℂ)) (ζ ^ (1 / 4 : ℂ) / (4 * ζ)) ζ := by
    refine ((hasDerivAt_id ζ).cpow_const h).congr_deriv ?_
    rw [id, cpow_sub _ _ h0, cpow_one, mul_one]; field_simp
  have h2 := (hasDerivAt_p34G (s := s) hx).scomp ζ h1
  rw [funext (p34Gauge_eq s)]
  refine h2.congr_deriv ?_
  rw [h4, smul_smul]
  have : ζ ^ (1 / 4 : ℂ) / (4 * ζ) * (4 * (ζ ^ (1 / 4 : ℂ)) ^ 3) = 1 := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq (by simpa using h0)]
    linear_combination 4 * h4
  rw [this, one_smul]

theorem hasDerivAt_p34Gauge_param {ζ : ℂ} (h : ζ ≠ 0) (s : ℂ) :
    HasDerivAt (fun s ↦ p34Gauge s ζ) (p34Qs ζ * p34Gauge s ζ) s := by
  simp only [p34Gauge_eq]
  have := hasDerivAt_p34G_param (quarter_ne_zero h) s
  rwa [quarter_pow_four] at this

/-- Rotation of `x` by a quarter turn is multiplication by the jump on the negative axis. -/
theorem p34G_rotate (x : ℂ) : p34G s (-I * x) = p34G s x * !![0, -1; 1, 0] := by
  have e : 2 / 3 * (-I * x) ^ 6 + s * (-I * x) ^ 2 = -(2 / 3 * x ^ 6 + s * x ^ 2) := by
    have h2 : (-I * x) ^ 2 = -x ^ 2 := by linear_combination x ^ 2 * I_sq
    rw [show (-I * x) ^ 6 = ((-I * x) ^ 2) ^ 3 by ring, h2]; ring
  have h1 : (-I * x)⁻¹ = I * x⁻¹ := by
    rw [mul_inv, inv_neg, inv_I, neg_neg]
  rw [p34G, p34G, e, h1, neg_neg]
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨⟨by ring, ?_⟩, ?_, by ring⟩
  · linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * x⁻¹ * exp (-(2 / 3 * x ^ 6 + s * x ^ 2))) * I_sq
  · linear_combination (-(Real.sqrt 2 : ℂ)⁻¹ * x * exp (2 / 3 * x ^ 6 + s * x ^ 2)) * I_sq

/-! ### Uniqueness -/

/-- **Determinant one and uniqueness**, for all values of the parameters. -/
theorem p34_admissible : (p34RHP α b κ c s).Admissible := by
  refine .of_localForm (F := p34Local α b κ c) p34_disjoint p34_basePoints
    (fun k _ ↦ det_p34Jump k) (fun _ ↦ rfl) ?_ (fun _ ↦ rfl) one_pos (fun _ h ↦ h)
    (.of_forall det_p34Local)
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
  exact det_p34Gauge (slitPlane_ne_zero (p34_mem_slitPlane (α := α) (b := b) hζ))

/-- Every solution has determinant one. -/
theorem p34_det_eq_one {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : (p34RHP α b κ c s).IsSolution Ψ) :
    ∀ ζ ∈ (p34RHP α b κ c s).contourᶜ, (Ψ ζ).det = 1 := p34_admissible.det_eq_one h

/-- The problem has at most one solution. -/
theorem p34_unique {Ψ Ψ' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : (p34RHP α b κ c s).IsSolution Ψ)
    (h' : (p34RHP α b κ c s).IsSolution Ψ') : ∀ ζ ∈ (p34RHP α b κ c s).contourᶜ, Ψ ζ = Ψ' ζ :=
  p34_admissible.unique h h'

/-! ### The conditions for the Lax pair -/

/-- On the strip around a ray other than the negative axis, a multiple of the phase tends to minus
infinity if the leading term does. -/
theorem p34_phase_re_le {γ : Ray} (h0 : γ.base = 0) (ρ : ℝ) (hs : γ.dir ∈ slitPlane) (s a : ℂ)
    (ha : (a * (2 / 3 * γ.dir ^ (3 / 2 : ℂ))).re < 0) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier), (a * p34Phase s w).re ≤ -‖w‖ := by
  have hl : cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier) ≤ cobounded ℂ := inf_le_left
  have hn := (tendsto_norm_cobounded_atTop (E := ℂ)).mono_left hl
  have h1 := Ray.tendsto_cpow_div h0 ρ hs (3 / 2)
  have h2 := Ray.tendsto_cpow_div h0 ρ hs (1 / 2)
  push_cast at h1 h2
  have h3 : Tendsto (fun w : ℂ ↦ ((‖w‖⁻¹ : ℝ) : ℂ))
      (cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)) (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hn)
    rw [ofReal_zero] at this
    exact this
  have h4 := ((h1.const_mul (2 / 3)).add ((h2.mul h3).const_mul s)).const_mul a
  rw [mul_zero, mul_zero, add_zero] at h4
  refine eventually_re_le hl (a := 3 / 2) (by norm_num) (h4.congr' ?_) ha
  filter_upwards [hn.eventually_gt_atTop 0] with w hw
  have e : ‖w‖ ^ (3 / 2 : ℝ) = ‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ := by
    rw [← Real.rpow_add_one hw.ne']; norm_num
  have e1 : ((‖w‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hw _).ne'
  have e2 : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  simp only [p34Phase, e]
  push_cast at e1 ⊢
  field_simp

private theorem p34_dir_cpow {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    (Ray.ofAngle θ).dir ∈ slitPlane ∧
      (Ray.ofAngle θ).dir ^ (3 / 2 : ℂ) = exp ((3 / 2 * θ : ℝ) * I) := by
  have h1 : arg (exp (θ * I)) = θ := by
    rw [arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨hθ.1, by linarith [hθ.2]⟩
  have h2 : log (exp (θ * I)) = θ * I := by
    rw [log_exp] <;> simp [hθ.1, hθ.2.le]
  rw [Ray.dir_ofAngle]
  refine ⟨mem_slitPlane_iff_arg.2 ⟨by rw [h1]; exact hθ.2.ne, exp_ne_zero _⟩, ?_⟩
  rw [cpow_def_of_ne_zero (exp_ne_zero _), h2]
  congr 1; push_cast; ring

private theorem p34_gauge_exp {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) (m : ℝ) {J : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ i j, (J - 1) i j ≠ 0 → (((![-1, 1] : Fin 2 → ℂ) i - (![-1, 1] : Fin 2 → ℂ) j) *
      (2 / 3 * exp ((3 / 2 * θ : ℝ) * I))).re < 0)
    (h' : ∀ i j, (J⁻¹ - 1) i j ≠ 0 → (((![-1, 1] : Fin 2 → ℂ) i - (![-1, 1] : Fin 2 → ℂ) j) *
      (2 / 3 * exp ((3 / 2 * θ : ℝ) * I))).re < 0) :
    RayGauge (Ray.ofAngle θ) (p34Gauge s) J 1 m (p34Gauge s) (p34Gauge s) := by
  obtain ⟨hsl, hpow⟩ := p34_dir_cpow hθ
  have hs := Ray.eventually_slitPlane (Ray.base_ofAngle θ) 1 hsl
  obtain ⟨h1, h2⟩ := isBigO_airyLeft
    (l := cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle θ).carrier)) inf_le_left
  have key : ∀ i j, (((![-1, 1] : Fin 2 → ℂ) i - (![-1, 1] : Fin 2 → ℂ) j) *
      (2 / 3 * exp ((3 / 2 * θ : ℝ) * I))).re < 0 →
      ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle θ).carrier),
        ((![-p34Phase s w, p34Phase s w] : Fin 2 → ℂ) i -
          (![-p34Phase s w, p34Phase s w] : Fin 2 → ℂ) j).re ≤ -‖w‖ := by
    intro i j hij
    filter_upwards [p34_phase_re_le (Ray.base_ofAngle θ) 1 hsl s _ (by rwa [hpow])] with w hw
    have e : ∀ i : Fin 2, (![-p34Phase s w, p34Phase s w] : Fin 2 → ℂ) i =
        (![-1, 1] : Fin 2 → ℂ) i * p34Phase s w := by
      intro i; fin_cases i <;> simp
    rw [e, e, ← sub_mul]
    exact hw
  refine .of_exp (P := airyLeft) (φ := fun i w ↦ (![-p34Phase s w, p34Phase s w] : Fin 2 → ℂ) i)
    (b := 1 / 4) m (p34Gauge_diag s) ?_ h1 h2 ?_ (fun i j hij ↦ key i j (h i j hij))
    fun i j hij ↦ key i j (h' i j hij)
  · filter_upwards [hs] with w hw
    exact ⟨(hasDerivAt_p34Gauge hw).differentiableAt, det_p34Gauge (slitPlane_ne_zero hw)⟩
  · filter_upwards [hs] with w hw using det_airyLeft (slitPlane_ne_zero hw)

private theorem upper_cases {t : ℂ} {i j : Fin 2}
    (h : ((!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0) : i = 0 ∧ j = 1 := by
  fin_cases i <;> fin_cases j <;> simp at h ⊢

private theorem lower_cases {t : ℂ} {i j : Fin 2}
    (h : ((!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0) : i = 1 ∧ j = 0 := by
  fin_cases i <;> fin_cases j <;> simp at h ⊢

private theorem p34_gauge_pi (m : ℝ) : ∃ Rr Rl,
    RayGauge (Ray.ofAngle π) (p34Gauge s) !![0, -1; 1, 0] 1 m Rr Rl := by
  have hneg : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle π).carrier),
      -w ∈ slitPlane := by
    filter_upwards [Ray.eventually_strip (Ray.base_ofAngle π) 1 1] with w hw
    have h1 := hw.1
    rw [Ray.dir_ofAngle_pi, map_neg, map_one, mul_neg_one] at h1
    exact Or.inl (by linarith)
  set ε := exp ((π / 4 : ℂ) * I) with hε
  have hε0 : ε ≠ 0 := exp_ne_zero _
  have hε2 : ε⁻¹ = -I * ε := by
    have : ε * ε = I := by
      rw [hε, ← exp_add, show (π / 4 : ℂ) * I + π / 4 * I = π / 2 * I by ring,
        exp_pi_div_two_mul_I]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (-I) * this - I_sq
  have hd : ∀ {a : ℂ}, a ≠ 0 → ∀ {w : ℂ}, -w ∈ slitPlane →
      DifferentiableAt ℂ (fun w ↦ p34G s (a * (-w) ^ (1 / 4 : ℂ))) w ∧
        (p34G s (a * (-w) ^ (1 / 4 : ℂ))).det = 1 := by
    intro a ha w hw
    have h1 : a * (-w) ^ (1 / 4 : ℂ) ≠ 0 := mul_ne_zero ha (quarter_ne_zero (slitPlane_ne_zero hw))
    refine ⟨?_, det_p34G h1⟩
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ a * (-w) ^ (1 / 4 : ℂ)) w :=
      (differentiableAt_id.neg.cpow_const hw).const_mul a
    exact DifferentiableAt.comp (g := p34G s) w (hasDerivAt_p34G h1).differentiableAt h2
  refine ⟨fun w ↦ p34G s (ε * (-w) ^ (1 / 4 : ℂ)), fun w ↦ p34G s (ε⁻¹ * (-w) ^ (1 / 4 : ℂ)),
    .of_exact m (by simp [Matrix.det_fin_two]) ?_ ?_ ?_⟩
  · filter_upwards [hneg] with w hw
    refine ⟨(hd hε0 hw).1, (hd hε0 hw).2, fun h ↦ ?_⟩
    rw [p34Gauge_eq, neg_cpow_of_im_pos (Ray.mem_right_pi.1 h), ← mul_assoc, hε, ← exp_add]
    rw [show (π / 4 : ℂ) * I + -(π * (1 / 4) * I) = 0 by ring, exp_zero, one_mul]
  · filter_upwards [hneg] with w hw
    refine ⟨(hd (inv_ne_zero hε0) hw).1, (hd (inv_ne_zero hε0) hw).2, fun h ↦ ?_⟩
    have h1 : 0 < (-w).im := by rw [neg_im]; exact neg_pos.2 (Ray.mem_left_pi.1 h)
    have h2 := neg_cpow_of_im_pos h1 (1 / 4)
    rw [neg_neg] at h2
    change p34G s _ = _
    rw [p34Gauge_eq, h2, hε, ← exp_neg]
    congr 3; ring
  · refine .of_forall fun w ↦ ?_
    rw [← p34G_rotate, hε2, mul_assoc]

/-- The gauge condition on all four rays. -/
theorem p34_rayGauge (m : ℝ) (k : Fin 4) : ∃ Rr Rl,
    RayGauge ((p34JumpData α b).ray k) (p34Gauge s) (p34Jump α b k) 1 m Rr Rl := by
  have hπ := Real.pi_pos
  have h1 : exp ((3 / 2 * (2 * π / 3) : ℝ) * I) = -1 := by
    rw [show (3 / 2 * (2 * π / 3) : ℝ) = π by ring, exp_pi_mul_I]
  have h2 : exp ((3 / 2 * -(2 * π / 3) : ℝ) * I) = -1 := by
    rw [show (3 / 2 * -(2 * π / 3) : ℝ) = -π by ring, ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I]
    norm_num
  match k with
  | 0 =>
    refine ⟨_, _, p34_gauge_exp (θ := -(2 * π / 3)) (J := !![1, 0; -(p34Rho α)⁻¹, 1])
      ⟨by linarith, by linarith⟩ m (fun i j hij ↦ ?_) fun i j hij ↦ ?_⟩
    · obtain ⟨rfl, rfl⟩ := lower_cases hij
      rw [h2]; norm_num
    · rw [lower_inv] at hij
      obtain ⟨rfl, rfl⟩ := lower_cases hij
      rw [h2]; norm_num
  | 1 =>
    refine ⟨_, _, p34_gauge_exp (θ := 0) (J := !![1, b; 0, 1])
      ⟨by linarith, by linarith⟩ m (fun i j hij ↦ ?_) fun i j hij ↦ ?_⟩
    · obtain ⟨rfl, rfl⟩ := upper_cases hij
      norm_num
    · rw [upper_inv] at hij
      obtain ⟨rfl, rfl⟩ := upper_cases hij
      norm_num
  | 2 =>
    refine ⟨_, _, p34_gauge_exp (θ := 2 * π / 3) (J := !![1, 0; -p34Rho α, 1])
      ⟨by linarith, by linarith⟩ m (fun i j hij ↦ ?_) fun i j hij ↦ ?_⟩
    · obtain ⟨rfl, rfl⟩ := lower_cases hij
      rw [h1]; norm_num
    · rw [lower_inv] at hij
      obtain ⟨rfl, rfl⟩ := lower_cases hij
      rw [h1]; norm_num
  | 3 => exact p34_gauge_pi m

theorem p34Gauge_continuousAt (s : ℂ) {ζ : ℂ} (h : ζ ∈ slitPlane) :
    ContinuousAt (fun p : ℂ × ℂ ↦ p34Gauge p.1 p.2) (s, ζ) := by
  have h1 : ContinuousAt (fun p : ℂ × ℂ ↦ p.2 ^ (1 / 4 : ℂ)) (s, ζ) :=
    ContinuousAt.comp (f := Prod.snd) (continuousAt_cpow_const h) continuousAt_snd
  have h0 : (s, ζ).2 ^ (1 / 4 : ℂ) ≠ 0 := quarter_ne_zero (slitPlane_ne_zero h)
  simp only [p34Gauge_eq]
  refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [p34G, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
    Fin.mk_one] <;> fun_prop (disch := exact h0)

/-- The conditions for the Lax pair, on any open set of parameters `s`. -/
theorem p34_isLaxProblem {U : Set ℂ} (hU : IsOpen U) :
    IsLaxProblem (p34RHP α b κ c) (p34JumpData α b) (p34Jump α b) U p34Q fun _ ↦ p34Qs := by
  have hoff : ∀ᶠ ζ in cobounded ℂ ⊓ 𝓟 (p34JumpData α b).contourᶜ, ζ ∈ slitPlane := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ using p34_mem_slitPlane hζ
  refine ⟨hU, fun _ ↦ rfl, fun _ _ ↦ p34_admissible, .of_const (fun _ _ ↦ rfl) det_p34Jump,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, JumpData.separated_of_base_zero (fun _ ↦ rfl) p34_disjoint 1,
    fun s _ N k ↦ p34_rayGauge N k, ?_, ?_, ?_, ?_, fun s₀ _ ↦ ?_⟩
  · filter_upwards [hoff] with ζ hζ s _ using det_p34Gauge (slitPlane_ne_zero hζ)
  · filter_upwards [hoff] with ζ hζ s _ using hasDerivAt_p34Gauge hζ
  · filter_upwards [hoff] with ζ hζ s _ using hasDerivAt_p34Gauge_param (slitPlane_ne_zero hζ) s
  · filter_upwards [hoff] with ζ hζ s _ using p34Gauge_continuousAt s hζ
  · obtain ⟨h1, h2⟩ := isBigO_airyLeft
      (l := cobounded ℂ ⊓ 𝓟 (p34JumpData α b).contourᶜ) inf_le_left
    refine exists_ratio_bound (P := airyLeft)
      (φ := fun i s ζ ↦ (![-p34Phase s ζ, p34Phase s ζ] : Fin 2 → ℂ) i) (by norm_num)
      p34Gauge_diag h1 h2 fun r ↦ ⟨|r| ^ (1 / 2 : ℝ), ?_⟩
    filter_upwards [ball_mem_nhds s₀ one_pos] with s hs i z hz
    have h3 : ‖p34Phase s z - p34Phase s₀ z‖ ≤ |r| ^ (1 / 2 : ℝ) := by
      have e : p34Phase s z - p34Phase s₀ z = (s - s₀) * z ^ ((1 / 2 : ℝ) : ℂ) := by
        rw [p34Phase, p34Phase]; push_cast; ring
      rw [e, norm_mul, norm_cpow_real, ← one_mul (|r| ^ _)]
      gcongr
      · rw [← dist_eq_norm]; exact (mem_ball.1 hs).le
      · exact hz.trans (le_abs_self r)
    fin_cases i
    · change ‖-p34Phase s z - -p34Phase s₀ z‖ ≤ _
      rw [neg_sub_neg, norm_sub_rev]; exact h3
    · exact h3

end RiemannHilbert
