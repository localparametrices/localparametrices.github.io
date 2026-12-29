module

public import LocalParametrices.Model.PainleveXXXIVLax
public import LocalParametrices.Model.PainleveIIHomogeneous

/-!
# Reality of the Painlevé XXXIV model problem

For real `α`, `b`, `s` the solution of the model problem satisfies
`σ₃ conj (Ψ (conj ζ)) σ₃ = Ψ ζ` (`p34_schwarz`, and `p34_schwarz_std` for the constants of the
chapter). Hence `p`, `q`, `u`, `a` are real and `(Ψ₁)₂₁`, `d` are imaginary (`p34_real`).
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {a b s : ℝ} {κ c : ℂ}

theorem pauli₃_mul_self : pauli₃ * pauli₃ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli₃]

theorem pauli₃_map_conj (a b c d : ℂ) :
    pauli₃ * (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ =
      !![conj a, -conj b; -conj c, conj d] := by
  rw [map_conj_fin_two, pauli₃_sandwich]

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- If `H` is holomorphic at `conj z`, then `conj (H (conj z))` is holomorphic at `z`. -/
theorem differentiableAt_map_conj {n : Type*} [Fintype n] [DecidableEq n] {H : ℂ → Matrix n n ℂ}
    {z : ℂ} (h : DifferentiableAt ℂ H (conj z)) :
    DifferentiableAt ℂ (fun z ↦ (H (conj z)).map conj) z := by
  refine differentiableWithinAt_univ.1 (ModelRHP.differentiableWithinAt_matrix fun i j ↦ ?_)
  have h2 := (hasDerivAt_entry h.hasDerivAt i j).differentiableAt.conj_conj
  rw [conj_conj] at h2
  exact h2.differentiableWithinAt

theorem conj_p34Rho (a : ℝ) : conj (p34Rho a) = (p34Rho a)⁻¹ := by
  rw [p34Rho, ← exp_conj, ← exp_neg]
  congr 1
  simp

/-- The conditions on the constants of the local form. The difference `-(conj c + b) - c` is
allowed if `α` is a natural number. -/
structure P34Real (a b : ℝ) (κ c : ℂ) : Prop where
  log : conj κ = -κ
  const : conj c = -(c + b) ∨ ∃ m : ℕ, a = m

theorem p34Real_std (ha : -1 < a) : P34Real a 1 (p34Log a) (p34Const a) := by
  by_cases h : p34Rho a = -1
  · constructor
    · rw [p34Log, ite_eq_left h]; simp [neg_div]
    · rw [p34Rho, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int] at h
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
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h4
      exact Or.inr ⟨1 + 2 * j, by rw [h3]; push_cast; ring⟩
  · constructor
    · rw [p34Log, ite_eq_right h]; simp
    · refine Or.inl ?_
      rw [p34Const, ite_eq_right h]
      set r := exp (π * a / 2 * I) with hr
      have hr0 : r ≠ 0 := exp_ne_zero _
      have hρ : p34Rho a = r ^ 2 := by
        rw [hr, ← exp_natCast_mul, p34Rho]; congr 1; push_cast; ring
      have hc : conj r = r⁻¹ := by
        rw [hr, ← exp_conj, ← exp_neg]; congr 1
        simp [map_ofNat]
      have hcos : 2 * Complex.cos (π * a / 2) = r + r⁻¹ := by
        rw [Complex.two_cos, hr, ← exp_neg]; congr 2; ring
      have h3 : r + r⁻¹ ≠ 0 := by
        intro h4
        apply h
        rw [hρ]
        have : r * (r + r⁻¹) = r ^ 2 + 1 := by field_simp
        rw [h4, mul_zero] at this
        linear_combination -this
      rw [hcos, map_div₀, map_neg, map_add, map_inv₀, hc, inv_inv]
      rw [add_comm r⁻¹ r]
      have h5 := div_self h3
      rw [add_div] at h5
      push_cast
      linear_combination -h5

/-- The reflection of the four rays. -/
def p34Refl : Fin 4 → Fin 4 := ![2, 1, 0, 3]

theorem p34Ray_refl (k : Fin 4) : (Ray.ofAngle (p34Angle (p34Refl k))).dir =
    conj (Ray.ofAngle (p34Angle k)).dir := by
  have h : ∀ x : ℝ, conj (exp (x * I)) = exp ((-x : ℝ) * I) := fun x ↦ by
    rw [← exp_conj]; simp
  rw [Ray.dir_ofAngle, Ray.dir_ofAngle, h]
  match k with
  | 0 => simp [p34Refl, p34Angle]
  | 1 => simp [p34Refl, p34Angle]
  | 2 => simp [p34Refl, p34Angle]
  | 3 =>
    change exp ((π : ℝ) * I) = exp ((-π : ℝ) * I)
    rw [ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I]; norm_num

theorem p34_conj_mem {α β : ℂ} {ζ : ℂ} (h : ζ ∈ (p34JumpData α β).contourᶜ) :
    conj ζ ∈ (p34JumpData α β).contourᶜ := by
  rw [p34Angle_sector.mem_contour_compl fun _ ↦ rfl] at h ⊢
  obtain ⟨h0, h1⟩ := h
  have h2 : arg (conj ζ) = -arg ζ := by
    rw [arg_conj, ite_eq_right (show arg ζ ≠ π from h1 3)]
  refine ⟨by simpa using h0, fun k ↦ ?_⟩
  rw [h2]
  match k with
  | 0 => exact fun h ↦ h1 2 (neg_injective h)
  | 1 => exact fun h ↦ h1 1 (neg_injective (h.trans neg_zero.symm))
  | 2 => exact fun h ↦ h1 0 (neg_eq_iff_eq_neg.1 h)
  | 3 =>
    intro h
    have h3 : -arg ζ = π := h
    linarith [neg_pi_lt_arg ζ]

private theorem p34Conn_conj (k : Fin 4) :
    pauli₃ * (p34Conn a b (3 - k)).map conj * pauli₃ = !![1, -(b : ℂ); 0, 1] * p34Conn a b k := by
  have h := conj_p34Rho a
  match k with
  | 0 =>
    change pauli₃ * (!![1 - (b : ℂ) * p34Rho a, (b : ℂ); -p34Rho a, 1] :
      Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ = _ * !![1, 0; (p34Rho a)⁻¹, 1]
    rw [pauli₃_map_conj, Matrix.mul_fin_two]
    simp [h]; ring
  | 1 =>
    change pauli₃ * (!![1, (b : ℂ); 0, 1] :
      Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ = _ * 1
    rw [pauli₃_map_conj, Matrix.mul_one]
    simp
  | 2 =>
    change pauli₃ * (1 : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ = _ * !![1, (b : ℂ); 0, 1]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, pauli₃_mul_self,
      Matrix.mul_fin_two, Matrix.one_fin_two]
    simp
  | 3 =>
    change pauli₃ * (!![1, 0; (p34Rho a)⁻¹, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ =
      _ * !![1 - (b : ℂ) * p34Rho a, (b : ℂ); -p34Rho a, 1]
    rw [pauli₃_map_conj, Matrix.mul_fin_two]
    simp [h]

private theorem p34Sector_conj {ζ : ℂ} (h : ζ ∈ (p34JumpData a b).contourᶜ) :
    p34Sector (conj ζ) = 3 - p34Sector ζ := by
  have hπ := Real.pi_pos
  obtain ⟨h0, k, hk⟩ := p34Angle_sector.exists_sector (fun _ ↦ rfl) h
  have h1 := ((p34Angle_sector.mem_contour_compl fun _ ↦ rfl).1 h).2
  have h2 : arg (conj ζ) = -arg ζ := by
    rw [arg_conj, ite_eq_right (show arg ζ ≠ π from h1 3)]
  rw [p34Sector_eq hk]
  refine p34Sector_eq ?_
  rw [h2]
  match k with
  | 0 =>
    have h3 : arg ζ < -(2 * π / 3) := hk.2
    have h4 : -π < arg ζ := hk.1
    exact ⟨show 2 * π / 3 < _ by linarith, show _ < π by linarith⟩
  | 1 =>
    have h3 : arg ζ < 0 := hk.2
    have h4 : -(2 * π / 3) < arg ζ := hk.1
    exact ⟨show 0 < _ by linarith, show _ < 2 * π / 3 by linarith⟩
  | 2 =>
    have h3 : arg ζ < 2 * π / 3 := hk.2
    have h4 : 0 < arg ζ := hk.1
    exact ⟨show -(2 * π / 3) < _ by linarith, show _ < 0 by linarith⟩
  | 3 =>
    have h3 : arg ζ < π := hk.2
    have h4 : 2 * π / 3 < arg ζ := hk.1
    exact ⟨show -π < _ by linarith, show _ < -(2 * π / 3) by linarith⟩

/-- The local form under complex conjugation. -/
private theorem p34Local_conj (h : P34Real a b κ c) : ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
    ∀ ζ ∈ (p34JumpData a b).contourᶜ, pauli₃ * (p34Local a b κ c (conj ζ)).map conj * pauli₃ =
      !![1, E ζ; 0, 1] * p34Local a b κ c ζ := by
  obtain ⟨E, hE, hE'⟩ : ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ ζ : ℂ, ζ ≠ 0 →
      E ζ = (-(conj c + b) - c) * exp (a * log ζ) := by
    rcases h.const with h1 | ⟨m, rfl⟩
    · exact ⟨0, differentiable_const _, fun ζ _ ↦ by rw [h1]; simp⟩
    · refine ⟨fun ζ ↦ (-(conj c + b) - c) * ζ ^ m, by fun_prop, fun ζ h0 ↦ ?_⟩
      rw [ofReal_natCast, exp_natCast_mul, exp_log h0]
  refine ⟨E, hE, fun ζ hζ ↦ ?_⟩
  have h0 := slitPlane_ne_zero (p34_mem_slitPlane hζ)
  have hlog : conj (log (conj ζ)) = log ζ := by
    rw [log_conj _ (mem_slitPlane_iff_arg.1 (p34_mem_slitPlane hζ)).1, conj_conj]
  have hp : pauli₃ * (p34Pow a κ c (log (conj ζ))).map conj * pauli₃ * !![1, -(b : ℂ); 0, 1] =
      !![1, E ζ; 0, 1] * p34Pow a κ c (log ζ) := by
    rw [p34Pow, pauli₃_map_conj, p34Pow, Matrix.mul_fin_two, Matrix.mul_fin_two, hE' ζ h0]
    have e : exp (a * log ζ) * exp (-(a / 2 * log ζ)) = exp (a / 2 * log ζ) := by
      rw [← exp_add]; congr 1; ring
    simp only [map_mul, map_add, ← exp_conj, map_neg, map_div₀, conj_ofReal, hlog, h.log, map_ofNat,
      map_zero]
    ext i j
    match i, j with
    | 0, 0 => simp
    | 0, 1 =>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination (conj c + b + c) * e
    | 1, 0 => simp
    | 1, 1 => simp
  rw [p34Local, p34Local, p34Sector_conj hζ, map_conj_mul, ← Matrix.mul_assoc _ (p34Pow _ _ _ _),
    ← hp, Matrix.mul_assoc _ _ (p34Conn _ _ _), ← p34Conn_conj]
  have e : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      pauli₃ * (X * Y) * pauli₃ = pauli₃ * X * pauli₃ * (pauli₃ * Y * pauli₃) := fun X Y ↦ by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc pauli₃ pauli₃, pauli₃_mul_self, Matrix.one_mul]
  exact e _ _

theorem conj_p34Phase (s : ℝ) {ζ : ℂ} (h : ζ ∈ slitPlane) :
    conj (p34Phase s (conj ζ)) = p34Phase s ζ := by
  have h1 := (mem_slitPlane_iff_arg.1 h).1
  have e : ∀ x : ℝ, conj ((conj ζ) ^ (x : ℂ)) = ζ ^ (x : ℂ) := fun x ↦ by
    rw [conj_cpow _ _ h1, conj_conj, conj_ofReal]
  have e1 := e (3 / 2)
  have e2 := e (1 / 2)
  push_cast at e1 e2
  rw [p34Phase, map_add, map_mul, map_mul, e1, e2, conj_ofReal, map_div₀, map_ofNat, map_ofNat,
    p34Phase]

theorem p34Gauge_conj (s : ℝ) {ζ : ℂ} (h : ζ ∈ slitPlane) :
    pauli₃ * (p34Gauge s (conj ζ)).map conj * pauli₃ = p34Gauge s ζ := by
  have h1 := (mem_slitPlane_iff_arg.1 h).1
  have e : ∀ x : ℝ, conj ((conj ζ) ^ (x : ℂ)) = ζ ^ (x : ℂ) := fun x ↦ by
    rw [conj_cpow _ _ h1, conj_conj, conj_ofReal]
  have e1 := e (-1 / 4)
  have e2 := e (1 / 4)
  push_cast at e1 e2
  rw [p34Gauge, p34Gauge, airyLeft_eq, airyLeft_eq, Matrix.mul_fin_two, Matrix.mul_fin_two,
    pauli₃_map_conj]
  simp only [map_mul, mul_zero, add_zero, zero_add, ← exp_conj, map_neg,
    conj_p34Phase s h, e1, e2, conj_I, map_inv₀, conj_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Schwarz symmetry**, for real `α`, `b`, `s`. -/
theorem p34_schwarz (h : P34Real a b κ c) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (p34RHP a b κ c s).IsSolution Ψ) {ζ : ℂ} (hζ : ζ ∈ (p34JumpData a b).contourᶜ) :
    pauli₃ * (Ψ (conj ζ)).map conj * pauli₃ = Ψ ζ := by
  -- the solution is only prescribed off the contour, where the right factor is symmetric
  have h1 : (p34RHP a b κ c s).IsSolution fun ζ ↦ pauli₃ * (Ψ (conj ζ)).map conj * pauli₃ := by
    have hpl := p34_isPiecewiseLinear (α := a) (b := b)
    let R' : ModelRHP (Fin 2) (Fin 4) := { p34RHP a b κ c s with
      rightFactor := fun z ↦ pauli₃ * (p34Gauge s (conj z)).map conj * pauli₃ }
    have key : R'.IsSolution fun ζ ↦ pauli₃ * (Ψ (conj ζ)).map conj * pauli₃ := by
      refine hΨ.comp_conj (R' := R') p34Refl (by decide) (fun k ↦ (map_zero _).symm)
        p34Ray_refl (fun z ↦ p34_conj_mem) hpl.isClosed.isOpen_compl pauli₃_mul_self
        (fun k _ ↦ ?_) (fun z ↦ ?_) (fun z ↦ rfl) (fun z ↦ ?_) rfl ?_
      · change pauli₃ * (p34Jump a b (p34Refl k)).map conj * pauli₃ * p34Jump a b k = 1
        have h2 := conj_p34Rho a
        match k with
        | 0 =>
          change pauli₃ * (!![1, 0; -p34Rho a, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ *
            !![1, 0; -(p34Rho a)⁻¹, 1] = 1
          rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]
          simp [h2]
        | 1 =>
          change pauli₃ * (!![1, (b : ℂ); 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ *
            !![1, (b : ℂ); 0, 1] = 1
          rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]
          simp
        | 2 =>
          change pauli₃ * (!![1, 0; -(p34Rho a)⁻¹, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj *
            pauli₃ * !![1, 0; -p34Rho a, 1] = 1
          rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]
          simp [h2]
        | 3 =>
          change pauli₃ * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).map conj *
            pauli₃ * !![0, -1; 1, 0] = 1
          rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]
          simp
      · change 1 = pauli₃ * (1 : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃
        rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, pauli₃_mul_self]
      · change 1 = pauli₃ * (1 : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃
        rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, pauli₃_mul_self]
      · obtain ⟨H, hH, hH'⟩ := hΨ.localBehavior
        obtain ⟨E, hE, hE'⟩ := p34Local_conj h
        have ht0 : Tendsto (fun z : ℂ ↦ conj z) (𝓝 0) (𝓝 0) := by
          simpa using continuous_conj.tendsto (0 : ℂ)
        have ht : Tendsto (fun z : ℂ ↦ conj z) (𝓝[(p34JumpData a b).contourᶜ] 0)
            (𝓝[(p34JumpData a b).contourᶜ] 0) :=
          ht0.inf (tendsto_principal_principal.2 fun z hz ↦ p34_conj_mem hz)
        refine ⟨fun z ↦ pauli₃ * (H (conj z)).map conj * pauli₃ * !![1, E z; 0, 1], ?_, ?_⟩
        · filter_upwards [ht0.eventually hH] with z hz
          refine (((differentiableAt_map_conj hz).const_mul _).mul_const _).mul ?_
          refine differentiableWithinAt_univ.1
            (ModelRHP.differentiableWithinAt_matrix fun i j ↦ ?_)
          match i, j with
          | 0, 0 => exact differentiableWithinAt_const _
          | 0, 1 => exact (hE z).differentiableWithinAt
          | 1, 0 => exact differentiableWithinAt_const _
          | 1, 1 => exact differentiableWithinAt_const _
        · filter_upwards [ht.eventually hH', self_mem_nhdsWithin] with z hz hzΓ
          rw [hz, map_conj_mul, Matrix.mul_assoc _ _ (p34Local _ _ _ _ _), ← hE' z hzΓ]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc pauli₃ pauli₃, pauli₃_mul_self, Matrix.one_mul]
    refine ⟨key.differentiableOn, key.hasJump, key.localBehavior, key.isBigO.congr' ?_ .rfl⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    have e : R'.rightFactor z = p34Gauge s z := p34Gauge_conj s (p34_mem_slitPlane hz)
    rw [e]; rfl
  exact (p34_unique hΨ h1 ζ hζ).symm

/-- **Schwarz symmetry** for the problem of the chapter. -/
theorem p34_schwarz_std (ha : -1 < a) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (p34RHP a 1 (p34Log a) (p34Const a) s).IsSolution Ψ) {ζ : ℂ}
    (hζ : ζ ∈ (p34JumpData a 1).contourᶜ) : pauli₃ * (Ψ (conj ζ)).map conj * pauli₃ = Ψ ζ := by
  have h := p34Real_std ha
  rw [← ofReal_one] at hΨ hζ
  exact p34_schwarz h hΨ hζ

/-- The coefficients satisfy `σ₃ conj (Ψₖ) σ₃ = Ψₖ`. -/
theorem p34_coeff_conj (h : P34Real a b κ c) {U : Set ℂ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hf : IsP34Family a b κ c U Ψ C) (hU : IsOpen U)
    (hs : (s : ℂ) ∈ U) {k : ℕ} (hk : k < 3) : pauli₃ * (C k s).map conj * pauli₃ = C k s := by
  have hR := p34_isLaxProblem (α := a) (b := b) (κ := κ) (c := c) hU
  have := hR.neBot hs
  have hl : Tendsto (fun z : ℂ ↦ conj z) (cobounded ℂ ⊓ 𝓟 (p34JumpData a b).contourᶜ)
      (cobounded ℂ ⊓ 𝓟 (p34JumpData a b).contourᶜ) :=
    tendsto_conj_cobounded.inf (tendsto_principal_principal.2 fun z hz ↦ p34_conj_mem hz)
  have h1 := (hf.expansion s hs).hasExpansion
  refine (((h1.comp_conj hl).const_mul pauli₃).mul_const pauli₃ |>.congr ?_
    fun _ _ ↦ rfl).unique inf_le_left h1 k hk
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  have e1 := p34_schwarz h (hf.isSolution s hs) hz
  have e2 := p34Gauge_conj s (p34_mem_slitPlane hz)
  change pauli₃ * (Ψ s (conj z) * (p34Gauge s (conj z))⁻¹).map conj * pauli₃ =
    Ψ s z * (p34Gauge s z)⁻¹
  rw [← e1, ← e2, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv pauli₃_mul_self, map_conj_mul, ← map_conj_inv]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc pauli₃ pauli₃, pauli₃_mul_self, Matrix.one_mul]

/-- For real `α`, `b`, `s` the functions `p`, `q`, `u`, `a` are real and `(Ψ₁)₂₁`, `d` are
imaginary. -/
theorem p34_real (h : P34Real a b κ c) {U : Set ℂ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hf : IsP34Family a b κ c U Ψ C) (hU : IsOpen U)
    (hs : (s : ℂ) ∈ U) :
    conj (p34p C s) = p34p C s ∧ conj (p34q C s) = p34q C s ∧ conj (p34u C s) = p34u C s ∧
      conj (p34a C s) = p34a C s ∧ conj (C 1 s 1 0) = -C 1 s 1 0 ∧
      conj (p34d C s) = -p34d C s := by
  have key : ∀ k < 3, conj (C k s 0 0) = C k s 0 0 ∧ conj (C k s 0 1) = -C k s 0 1 ∧
      conj (C k s 1 0) = -C k s 1 0 ∧ conj (C k s 1 1) = C k s 1 1 := by
    intro k hk
    have h1 := p34_coeff_conj h hf hU hs hk
    rw [Matrix.eta_fin_two (C k s), pauli₃_map_conj] at h1
    have h2 := fun i j ↦ congrFun (congrFun h1 i) j
    exact ⟨h2 0 0, neg_eq_iff_eq_neg.1 (h2 0 1), neg_eq_iff_eq_neg.1 (h2 1 0), h2 1 1⟩
  obtain ⟨a1, a2, a3, a4⟩ := key 1 (by norm_num)
  obtain ⟨b1, b2, b3, b4⟩ := key 2 (by norm_num)
  have hp : conj (p34p C s) = p34p C s := a1
  have hq : conj (p34q C s) = p34q C s := by
    rw [p34q, map_mul, a2, map_neg, conj_I]; ring
  refine ⟨hp, hq, ?_, ?_, a3, ?_⟩
  · rw [p34u_eq hf hU hs]
    simp [hp, hq, map_ofNat]
  · simp [p34a, p34Res, p34A₀, p34Lead, Matrix.mul_apply, Matrix.vecMul, dotProduct, a1, a2, a3,
      b2, hq, map_ofNat]
    ring
  · simp [p34d, p34Res, p34A₀, p34Lead, Matrix.mul_apply, Matrix.vecMul, dotProduct, a1, a3,
      a4, b1, b4, hp, hq, map_ofNat]
    ring

end RiemannHilbert
