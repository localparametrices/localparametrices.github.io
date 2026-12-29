module

public import LocalParametrices.Model.PainleveIISymmetry

/-!
# The Lax pair of the Painlevé II equation

A solution `Ψ` of the Painlevé II model problem whose expansion at infinity extends to enough terms
satisfies `∂_ζ Ψ = A Ψ`. If it also depends holomorphically on `s`, then `∂_s Ψ = B Ψ`. Existence of
`Ψ` is a hypothesis throughout. The equation itself is in `PainleveIIEquation`.

* `pii_lax_zeta`, `IsPIIFamily.lax_param`: the two linear equations.
* `pii_zero_curvature`: the compatibility condition is equivalent to the equation.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {α s₁ s₂ s₃ s : ℂ}

/-- The matrix `A` of `∂_ζ Ψ = A Ψ`, with `v` in the place of `u'`. -/
noncomputable def piiA (α s u v ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-I * (4 * ζ ^ 2 + s + 2 * u ^ 2)) • pauli₃ + (4 * u * ζ) • pauli₁ - (2 * v) • pauli₂ +
    (α / ζ) • pauli₁

/-- The matrix `B` of `∂_s Ψ = B Ψ`. -/
noncomputable def piiB (u ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (-I * ζ) • pauli₃ + u • pauli₁

/-- **Zero curvature.** With `w` in the place of `u''`, the matrix `∂_s A - ∂_ζ B + [A, B]` is
`-2 (u'' - s u - 2 u³ + α) σ₂`. -/
theorem pii_zero_curvature (α s u v w ζ : ℂ) (hζ : ζ ≠ 0) :
    ((-I * (1 + 4 * u * v)) • pauli₃ + (4 * v * ζ) • pauli₁ - (2 * w) • pauli₂) - (-I) • pauli₃ +
      (piiA α s u v ζ * piiB u ζ - piiB u ζ * piiA α s u v ζ) =
    (-2 * (w - s * u - 2 * u ^ 3 + α)) • pauli₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piiA, piiB, pauli₁, pauli₂, pauli₃] <;>
    field_simp <;> ring_nf <;> simp only [I_sq] <;> ring

/-! ### The behaviour of the exponential factor near the rays -/

theorem hasDerivAt_piiGauge (ζ : ℂ) :
    HasDerivAt (piiGauge s) ((-I * (4 * ζ ^ 2 + s)) • (pauli₃ * piiGauge s ζ)) ζ := by
  have h1 : HasDerivAt (piiPhase s) (4 * ζ ^ 2 + s) ζ := by
    refine ((((hasDerivAt_id ζ).pow 3).const_mul (4 / 3)).add
      ((hasDerivAt_id ζ).const_mul s)).congr_deriv ?_
    simp; ring
  refine hasDerivAt_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · refine ((h1.const_mul (-I)).cexp).congr_deriv ?_
    simp [piiGauge, pauli₃]; ring
  · simpa [piiGauge, pauli₃] using hasDerivAt_const ζ (0 : ℂ)
  · simpa [piiGauge, pauli₃] using hasDerivAt_const ζ (0 : ℂ)
  · refine ((h1.const_mul I).cexp).congr_deriv ?_
    simp [piiGauge, pauli₃]; ring

theorem piiGauge_inv (ζ : ℂ) : (piiGauge s ζ)⁻¹ =
    !![exp (I * piiPhase s ζ), 0; 0, exp (-I * piiPhase s ζ)] := by
  rw [inv_eq_of_det_one (det_piiGauge ζ)]
  simp [piiGauge]

theorem hasDerivAt_piiGauge_inv (ζ : ℂ) :
    HasDerivAt (fun ζ ↦ (piiGauge s ζ)⁻¹)
      ((I * (4 * ζ ^ 2 + s)) • ((piiGauge s ζ)⁻¹ * pauli₃)) ζ := by
  have h : (fun ζ ↦ (piiGauge s ζ)⁻¹) = fun ζ ↦ (piiGauge s ζ).adjugate := by
    funext ζ; rw [Matrix.inv_def, det_piiGauge, Ring.inverse_one, one_smul]
  have h1 := hasDerivAt_piiGauge (s := s) ζ
  rw [h]
  refine hasDerivAt_matrix fun i j ↦ ?_
  have h2 : ∀ i j, HasDerivAt (fun ζ ↦ piiGauge s ζ i j)
      (((-I * (4 * ζ ^ 2 + s)) • (pauli₃ * piiGauge s ζ)) i j) ζ := fun i j ↦
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt
      ζ h1
  simp only [Matrix.adjugate_fin_two, piiGauge_inv]
  fin_cases i <;> fin_cases j
  · exact (h2 1 1).congr_deriv (by simp [piiGauge, pauli₃])
  · exact (h2 0 1).neg.congr_deriv (by simp [piiGauge, pauli₃])
  · exact (h2 1 0).neg.congr_deriv (by simp [piiGauge, pauli₃])
  · exact (h2 0 0).congr_deriv (by simp [piiGauge, pauli₃])

/-- In a strip around a ray, a cubic phase dominates. -/
theorem eventually_cubic_re_le {γ : Ray} (h0 : γ.base = 0) {ρ : ℝ} (hρ : 0 < ρ) {K : ℂ} {f : ℂ → ℂ}
    (hf : ∀ q, f (γ.dir * q) = -(8 / 3) * q ^ 3 + K * q) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier), (f w).re ≤ -‖w‖ := by
  filter_upwards [Ray.eventually_strip h0 ρ (1 + 2 * ρ + 32 * ρ ^ 2 + 2 * (‖K‖ + 1))]
    with w ⟨h1, h2, h3⟩
  set q := w * conj γ.dir
  have hq : ‖w‖ = ‖q‖ := by rw [h3, norm_mul, γ.norm_dir, one_mul]
  have hre : (q ^ 3).re = q.re ^ 3 - 3 * q.re * q.im ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im]; ring
  have h4 : ‖q‖ ≤ q.re + 2 * ρ := by
    have := norm_le_abs_re_add_abs_im q
    have hK := norm_nonneg K
    rw [abs_of_nonneg (by nlinarith [sq_nonneg ρ])] at this
    linarith
  have h5 : (K * q).re ≤ ‖K‖ * ‖q‖ := (re_le_norm _).trans (norm_mul_le _ _)
  have h6 : q.im ^ 2 ≤ 4 * ρ ^ 2 := by
    have := sq_le_sq' (by linarith [(abs_le.1 h2).1]) (abs_le.1 h2).2
    linarith
  have h7 : (f w).re = -(8 / 3) * (q.re ^ 3 - 3 * q.re * q.im ^ 2) + (K * q).re := by
    rw [h3, hf, add_re, ← hre]
    congr 1
    rw [show (-(8 / 3) : ℂ) = ((-(8 / 3) : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
  rw [h7, hq]
  have hK := norm_nonneg K
  have ha : 1 ≤ q.re := by nlinarith [sq_nonneg ρ]
  have h8 : ‖K‖ * ‖q‖ + ‖q‖ ≤ (‖K‖ + 1) * (2 * q.re) := by
    have : ‖q‖ ≤ 2 * q.re := by nlinarith [sq_nonneg ρ]
    nlinarith
  have h9 : 32 * ρ ^ 2 + 2 * (‖K‖ + 1) ≤ q.re ^ 2 := by nlinarith [sq_nonneg ρ]
  have h10 : q.re * q.im ^ 2 ≤ q.re * (4 * ρ ^ 2) := by gcongr
  have h11 : q.re * (32 * ρ ^ 2 + 2 * (‖K‖ + 1)) ≤ q.re * q.re ^ 2 := by gcongr
  nlinarith [pow_pos (show 0 < q.re by linarith) 3]

theorem piiAngle_cube (k : Fin 6) : (Ray.ofAngle (piiAngle k)).dir ^ 3 =
    ![-I, I, -I, I, -I, I] k := by
  have h : ∀ x : ℝ, exp (x * I) ^ 3 = exp ((3 * x : ℝ) * I) := fun x ↦ by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have h1 : exp (((π / 2 : ℝ) : ℂ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  have h2 : exp ((-(π / 2) : ℝ) * I) = -I := by
    rw [ofReal_neg, neg_mul, exp_neg, h1, inv_I]
  have h3 : ∀ (x : ℝ) (y : ℝ) (n : ℤ), 3 * x = y + n * (2 * π) →
      exp ((3 * x : ℝ) * I) = exp (y * I) := fun x y n hxy ↦ by
    rw [hxy, exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩
  rw [Ray.dir_ofAngle, h]
  fin_cases k
  · exact (h3 _ (-(π / 2)) (-1) (by simp [piiAngle]; ring)).trans h2
  · exact (h3 _ (π / 2) (-1) (by simp [piiAngle]; ring)).trans h1
  · exact (h3 _ (-(π / 2)) 0 (by simp [piiAngle]; ring)).trans h2
  · exact (h3 _ (π / 2) 0 (by simp [piiAngle]; ring)).trans h1
  · exact (h3 _ (-(π / 2)) 1 (by simp [piiAngle]; ring)).trans h2
  · exact (h3 _ (π / 2) 1 (by simp [piiAngle]; ring)).trans h1

/-- Triangularity of the jump on a ray matches the decay of the exponential there. -/
theorem piiStokes_cases (k : Fin 6) :
    (∃ t, (Ray.ofAngle (piiAngle k)).dir ^ 3 = I ∧ piiStokes s₁ s₂ s₃ k = !![1, 0; t, 1]) ∨
      ∃ t, (Ray.ofAngle (piiAngle k)).dir ^ 3 = -I ∧ piiStokes s₁ s₂ s₃ k = !![1, t; 0, 1] :=
  match k with
  | 0 => .inr ⟨s₁, piiAngle_cube 0, rfl⟩
  | 1 => .inl ⟨s₂, piiAngle_cube 1, rfl⟩
  | 2 => .inr ⟨s₃, piiAngle_cube 2, rfl⟩
  | 3 => .inl ⟨s₁, piiAngle_cube 3, rfl⟩
  | 4 => .inr ⟨s₂, piiAngle_cube 4, rfl⟩
  | 5 => .inl ⟨s₃, piiAngle_cube 5, rfl⟩

/-- The conjugated jump matrices are exponentially close to one near the rays. -/
theorem piiRayGauge {ρ : ℝ} (hρ : 0 < ρ) (m : ℝ) (k : Fin 6) :
    RayGauge (Ray.ofAngle (piiAngle k)) (piiGauge s) (piiStokes s₁ s₂ s₃ k) ρ m
      (piiGauge s) (piiGauge s) := by
  set l := cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) (Ray.ofAngle (piiAngle k)).carrier)
  have hl : l ≤ cobounded ℂ := inf_le_left
  -- lower triangular jumps
  have low : (Ray.ofAngle (piiAngle k)).dir ^ 3 = I → ∀ t : ℂ,
      (fun w ↦ piiGauge s w * !![1, 0; t, 1] * (piiGauge s w)⁻¹ - 1) =O[l] fun w ↦ ‖w‖ ^ (-m) := by
    intro h3 t
    have h1 := isBigO_exp_of_re_le hl (eventually_cubic_re_le (f := fun w ↦ 2 * I * piiPhase s w)
      (K := 2 * I * s * (Ray.ofAngle (piiAngle k)).dir) (Ray.base_ofAngle _) hρ fun q ↦ by
        simp only [piiPhase, mul_pow, h3]
        linear_combination (8 / 3 * q ^ 3) * I_sq) (-m)
    refine isBigO_matrix fun i j ↦ ?_
    simp only [piiGauge_inv]
    fin_cases i <;> fin_cases j
    · exact (isBigO_zero _ _).congr_left fun w ↦ by simp [piiGauge, ← exp_add]
    · exact (isBigO_zero _ _).congr_left fun w ↦ by simp [piiGauge]
    · refine (h1.const_mul_left t).congr_left fun w ↦ ?_
      have e : exp (2 * I * piiPhase s w) = exp (I * piiPhase s w) * exp (I * piiPhase s w) := by
        rw [← exp_add]; congr 1; ring
      rw [e]; simp [piiGauge]; ring
    · exact (isBigO_zero _ _).congr_left fun w ↦ by simp [piiGauge, ← exp_add]
  have up : (Ray.ofAngle (piiAngle k)).dir ^ 3 = -I → ∀ t : ℂ,
      (fun w ↦ piiGauge s w * !![1, t; 0, 1] * (piiGauge s w)⁻¹ - 1) =O[l] fun w ↦ ‖w‖ ^ (-m) := by
    intro h3 t
    have h1 := isBigO_exp_of_re_le hl (eventually_cubic_re_le (f := fun w ↦ -2 * I * piiPhase s w)
      (K := -2 * I * s * (Ray.ofAngle (piiAngle k)).dir) (Ray.base_ofAngle _) hρ fun q ↦ by
        simp only [piiPhase, mul_pow, h3]
        linear_combination (8 / 3 * q ^ 3) * I_sq) (-m)
    refine isBigO_matrix fun i j ↦ ?_
    simp only [piiGauge_inv]
    fin_cases i <;> fin_cases j
    · exact (isBigO_zero _ _).congr_left fun w ↦ by simp [piiGauge, ← exp_add]
    · refine (h1.const_mul_left t).congr_left fun w ↦ ?_
      have e : exp (-2 * I * piiPhase s w) =
          exp (-I * piiPhase s w) * exp (-I * piiPhase s w) := by
        rw [← exp_add]; congr 1; ring
      rw [e]; simp [piiGauge]; ring
    · exact (isBigO_zero _ _).congr_left fun w ↦ by simp [piiGauge]
    · exact (isBigO_zero _ _).congr_left fun w ↦ by simp [piiGauge, ← exp_add]
  have lowi : ∀ t : ℂ, (!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1, 0; -t, 1] := fun t ↦ by
    rw [inv_eq_of_det_one (by simp [Matrix.det_fin_two])]; simp
  have upi : ∀ t : ℂ, (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1, -t; 0, 1] := fun t ↦ by
    rw [inv_eq_of_det_one (by simp [Matrix.det_fin_two])]; simp
  have hR : Differentiable ℂ (piiGauge s) := fun w ↦ (hasDerivAt_piiGauge w).differentiableAt
  rcases piiStokes_cases (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) k with ⟨t, h3, hJ⟩ | ⟨t, h3, hJ⟩
  · rw [hJ]
    exact .of_differentiable hR det_piiGauge (by rw [lowi]; exact low h3 _) (low h3 _)
  · rw [hJ]
    exact .of_differentiable hR det_piiGauge (by rw [upi]; exact up h3 _) (up h3 _)

/-! ### Comparison of coefficients -/

section Expansion

variable {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {N : ℕ} {c : ℕ → Matrix (Fin 2) (Fin 2) ℂ}

/-- Neighbourhoods of infinity off the six rays. -/
noncomputable def piiInf : Filter ℂ := cobounded ℂ ⊓ 𝓟 (offRays piiAngle 0)

theorem piiInf_eq : piiInf = cobounded ℂ ⊓ 𝓟 (piiRHP α s₁ s₂ s₃ s).contourᶜ := by
  rw [piiRHP_contour, piiInf]

theorem piiInf_le : piiInf ≤ cobounded ℂ := inf_le_left

instance : piiInf.NeBot := by
  rw [piiInf_eq (α := 0) (s₁ := 0) (s₂ := 0) (s₃ := 0) (s := 0)]
  exact piiRHP_isPiecewiseLinear.neBot_infinity

/-- The normalized solution `M = Ψ exp (iθ σ₃)`. -/
noncomputable def piiM (s : ℂ) (Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := Ψ ζ * (piiGauge s ζ)⁻¹

/-- The expansion of `M` may be differentiated. -/
theorem pii_expansion_deriv (hΨ : (piiRHP α s₁ s₂ s₃ s).IsSolution Ψ)
    (hc : HasExpansion piiInf N c (piiM s Ψ)) :
    HasExpansion piiInf N (derivCoeff c) (deriv (piiM s Ψ)) := by
  rw [piiInf_eq (α := α) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s := s)] at hc ⊢
  refine hc.deriv_of_gauge (J := piiStokes s₁ s₂ s₃) one_pos piiRHP_disjoint
    (.of_const (fun _ _ ↦ rfl) det_piiStokes) hΨ.differentiableOn hΨ.hasJump
    (JumpData.separated_of_base_zero (fun _ ↦ rfl) piiRHP_disjoint 1)
    (fun k ↦ ⟨_, _, piiRayGauge one_pos N k⟩)
    (.of_forall fun z ↦ ⟨(hasDerivAt_piiGauge z).differentiableAt, det_piiGauge z⟩)

/-- The parity of the coefficients. -/
theorem pii_coeff_parity (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hΨ : (piiRHP α s₁ s₂ s₃ s).IsSolution Ψ) (hc : HasExpansion piiInf N c (piiM s Ψ)) :
    ∀ k < N, (-1 : ℂ) ^ k • c k = pauli₁ * c k * pauli₁ := by
  have hl : Tendsto (fun z : ℂ ↦ -z) piiInf piiInf := by
    rw [piiInf_eq (α := α) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s := s)]
    exact Filter.tendsto_neg_cobounded.inf (tendsto_principal_principal.2 fun z hz ↦
      neg_mem_piiRHP_contour_compl hz)
  refine (hc.comp_neg hl).unique piiInf_le (((hc.const_mul pauli₁).mul_const pauli₁).congr ?_
    fun _ _ ↦ rfl)
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
  rw [← piiRHP_contour (α := α) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s := s)] at hζ
  have h1 : (piiGauge s (-ζ))⁻¹ = pauli₁ * (piiGauge s ζ)⁻¹ * pauli₁ := by
    have := piiGauge_neg (s := s) (-ζ)
    rw [neg_neg] at this
    rw [this, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv pauli₁_mul_self,
      Matrix.mul_assoc]
  rw [piiM, piiM, pii_parity hα hΨ hζ, h1]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc pauli₁ pauli₁, pauli₁_mul_self, Matrix.one_mul]

/-- The entries of the coefficients which are related by parity. -/
theorem pii_coeff_entries (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hΨ : (piiRHP α s₁ s₂ s₃ s).IsSolution Ψ) (hc : HasExpansion piiInf N c (piiM s Ψ)) {k : ℕ}
    (hk : k < N) : c k 1 1 = (-1) ^ k * c k 0 0 ∧ c k 1 0 = (-1) ^ k * c k 0 1 := by
  have h := pii_coeff_parity hα hΨ hc k hk
  have h1 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 0) 1
  simp only [pauli₁, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul, zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem pii_coeff_zero (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hΨ : (piiRHP α s₁ s₂ s₃ s).IsSolution Ψ) (hc : HasExpansion piiInf (N + 1) c (piiM s Ψ)) :
    c 0 = 1 := by
  have h1 := hΨ.tendsto_one (pii_admissible hα)
  rw [ModelRHP.atInfinity, ← piiInf_eq] at h1
  refine tendsto_nhds_unique (hc.tendsto piiInf_le) (h1.congr fun ζ ↦ ?_)
  change (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * Ψ ζ * (piiGauge s ζ)⁻¹ = _
  rw [inv_one, Matrix.one_mul, piiM]

/-- The defect of the equation `∂_ζ Ψ = A Ψ`, divided by `ζ ^ 2` and multiplied by
`exp (iθ σ₃)`. -/
noncomputable def piiDefect (α s u v : ℂ) (M M' : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ζ⁻¹ • ζ⁻¹ • (M' ζ - (I * s) • (M ζ * pauli₃) -
      ((-I * (s + 2 * u ^ 2)) • pauli₃ - (2 * v) • pauli₂) * M ζ) -
    (4 * I) • (M ζ * pauli₃) + (4 * I) • (pauli₃ * M ζ) - ζ⁻¹ • ((4 * u) • (pauli₁ * M ζ)) -
    ζ⁻¹ • ζ⁻¹ • ζ⁻¹ • (α • (pauli₁ * M ζ))

/-- Its coefficients. -/
noncomputable def piiDefectCoeff (α s u v : ℂ) (c c' : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  shiftCoeff (shiftCoeff fun k ↦ c' k - (I * s) • (c k * pauli₃) -
      ((-I * (s + 2 * u ^ 2)) • pauli₃ - (2 * v) • pauli₂) * c k) k -
    (4 * I) • (c k * pauli₃) + (4 * I) • (pauli₃ * c k) -
    shiftCoeff (fun k ↦ (4 * u) • (pauli₁ * c k)) k -
    shiftCoeff (shiftCoeff (shiftCoeff fun k ↦ α • (pauli₁ * c k))) k

theorem piiDefect_expansion (α s u v : ℂ) {c c' : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    {M M' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hc : HasExpansion piiInf N c M)
    (hc' : HasExpansion piiInf N c' M') :
    HasExpansion piiInf N (piiDefectCoeff α s u v c c') (piiDefect α s u v M M') := by
  have hl := piiInf_le
  exact ((((((hc'.sub ((hc.mul_const pauli₃).const_smul (I * s))).sub
    (hc.const_mul _)).shift.shift.mono (by omega) hl).sub
      ((hc.mul_const pauli₃).const_smul (4 * I))).add
        ((hc.const_mul pauli₃).const_smul (4 * I))).sub
          (((hc.const_mul pauli₁).const_smul (4 * u)).shift.mono (by omega) hl)).sub
            (((hc.const_mul pauli₁).const_smul α).shift.shift.shift.mono (by omega) hl)

private theorem piiDefect_algebra (α s u v : ℂ) {ζ : ℂ} (h0 : ζ ≠ 0)
    {M M' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (h : M' ζ = X + (I * (4 * ζ ^ 2 + s)) • (M ζ * pauli₃)) :
    ζ ^ 2 • piiDefect α s u v M M' ζ = X - piiA α s u v ζ * M ζ := by
  ext i j
  rw [piiDefect, h, piiA]
  fin_cases i <;> fin_cases j <;>
    simp [pauli₁, pauli₂, pauli₃, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- The defect in terms of `Ψ`. -/
theorem piiDefect_eq (hΨ : (piiRHP α s₁ s₂ s₃ s).IsSolution Ψ) (u v : ℂ) {ζ : ℂ}
    (hζ : ζ ∈ offRays piiAngle 0) : ζ ^ 2 • piiDefect α s u v (piiM s Ψ) (deriv (piiM s Ψ)) ζ =
      (deriv Ψ ζ - piiA α s u v ζ * Ψ ζ) * (piiGauge s ζ)⁻¹ := by
  have hΓo : IsOpen (piiRHP α s₁ s₂ s₃ s).contourᶜ :=
    piiRHP_isPiecewiseLinear.isClosed.isOpen_compl
  have hd : DifferentiableAt ℂ Ψ ζ := hΨ.differentiableOn.differentiableAt
    (hΓo.mem_nhds (by rw [piiRHP_contour]; exact hζ))
  have h1 : deriv (piiM s Ψ) ζ = deriv Ψ ζ * (piiGauge s ζ)⁻¹ +
      Ψ ζ * ((I * (4 * ζ ^ 2 + s)) • ((piiGauge s ζ)⁻¹ * pauli₃)) :=
    (hd.hasDerivAt.mul (hasDerivAt_piiGauge_inv ζ)).deriv
  have h0 : ζ ≠ 0 := hζ.1
  have h2 : piiM s Ψ ζ = Ψ ζ * (piiGauge s ζ)⁻¹ := rfl
  rw [Matrix.sub_mul, Matrix.mul_assoc (piiA _ _ _ _ _), ← h2]
  refine piiDefect_algebra _ _ _ _ h0 ?_
  rw [h1, Matrix.mul_smul, ← Matrix.mul_assoc, ← h2]

/-- The first coefficients of the defect vanish by the choice of `u` and `v`. -/
theorem piiDefectCoeff_eq_zero (α s : ℂ) {c c' : ℕ → Matrix (Fin 2) (Fin 2) ℂ} (h0 : c 0 = 1)
    (h0' : c' 0 = 0) (h1 : c 1 1 1 = -c 1 0 0) (h1' : c 1 1 0 = -c 1 0 1)
    (h2 : c 2 1 1 = c 2 0 0) (h2' : c 2 1 0 = c 2 0 1) :
    ∀ k < 3, piiDefectCoeff α s (2 * I * c 1 0 1) (4 * (c 2 0 1 + c 1 0 0 * c 1 0 1)) c c' k =
      0 := by
  intro k hk
  match k with
  | 0 =>
    ext i j
    simp only [piiDefectCoeff, shiftCoeff, h0]
    simp
  | 1 =>
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, piiDefectCoeff, shiftCoeff, h0, pauli₁, pauli₃, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul,
      Matrix.zero_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, h1, h1',
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  | 2 =>
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, piiDefectCoeff, shiftCoeff, h0, h0', pauli₁, pauli₂, pauli₃,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      smul_eq_mul, Matrix.zero_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, h1, h1', h2, h2',
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination (8 * I * c 1 0 1 ^ 2) * I_sq
    · ring
    · ring
    · linear_combination (-8 * I * c 1 0 1 ^ 2) * I_sq

/-- `M` tends to one, and so does its inverse. -/
theorem pii_tendsto_inv (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hΨ : (piiRHP α s₁ s₂ s₃ s).IsSolution Ψ) :
    Tendsto (fun ζ ↦ piiGauge s ζ * (Ψ ζ)⁻¹) piiInf (𝓝 1) := by
  have h1 := hΨ.tendsto_one (pii_admissible hα)
  rw [ModelRHP.atInfinity, ← piiInf_eq] at h1
  have h2 := (ModelRHP.differentiable_adjugate.continuous.tendsto _).comp h1
  rw [Matrix.adjugate_one] at h2
  refine h2.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
  rw [← piiRHP_contour (α := α) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s := s)] at hζ
  have hd := (pii_admissible hα).det_eq_one hΨ ζ hζ
  change ((1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * Ψ ζ * (piiGauge s ζ)⁻¹).adjugate = _
  have h3 : ((piiGauge s ζ)⁻¹).adjugate = piiGauge s ζ := by
    rw [piiGauge_inv, Matrix.adjugate_fin_two]; simp [piiGauge]
  rw [inv_one, Matrix.one_mul, Matrix.adjugate_mul_distrib, h3, Matrix.inv_def, hd,
    Ring.inverse_one, one_smul]

/-- **The Lax equation in `ζ`.** If the expansion at infinity extends to the order `ζ ^ (-2)` with
coefficients `Ψ₁ = c 1`, `Ψ₂ = c 2`, then `∂_ζ Ψ = A Ψ`, where `A` contains `u = 2i (Ψ₁)₁₂` and
`v = 4 ((Ψ₂)₁₂ + (Ψ₁)₁₁ (Ψ₁)₁₂)`. -/
theorem pii_lax_zeta (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hs : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    (hΨ : (piiRHP α s₁ s₂ s₃ s).IsSolution Ψ) (hc : HasExpansion piiInf 3 c (piiM s Ψ)) :
    ∀ ζ ∈ (piiRHP α s₁ s₂ s₃ s).contourᶜ, HasDerivAt Ψ
      (piiA α s (2 * I * c 1 0 1) (4 * (c 2 0 1 + c 1 0 0 * c 1 0 1)) ζ * Ψ ζ) ζ := by
  set u := 2 * I * c 1 0 1
  set v := 4 * (c 2 0 1 + c 1 0 0 * c 1 0 1)
  have hreg : Continuous fun ζ : ℂ ↦ (-I * (4 * ζ ^ 2 + s + 2 * u ^ 2)) • pauli₃ +
      (4 * u * ζ) • pauli₁ - (2 * v) • pauli₂ := by fun_prop
  have hdet := (pii_admissible hα).det_eq_one hΨ
  refine hasDerivAt_of_tendsto (J := piiStokes s₁ s₂ s₃) piiRHP_disjoint
    (.of_const (fun _ _ ↦ rfl) det_piiStokes) hΨ.differentiableOn hΨ.hasJump hdet ?_ ?_ ?_
  · rw [piiRHP_basePoints]
    intro ζ hζ
    have : ζ ≠ 0 := hζ
    unfold piiA
    fun_prop (disch := assumption)
  · intro z hz
    obtain rfl : z = 0 := by rwa [piiRHP_basePoints] at hz
    have : (𝓝[(piiRHP α s₁ s₂ s₃ s).contourᶜ] (0 : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (piiRHP_isPiecewiseLinear.dense_compl 0)
    refine .of_isBigO_one zero_mem_piiRHP_contour (((pii_residue hα hs hΨ).sub
      ((hreg.tendsto 0).mono_left nhdsWithin_le_nhds |>.isBigO_one ℝ)).congr_left fun ζ ↦ ?_)
    rw [piiA]; abel
  · rw [← piiInf_eq]
    have hp := fun k hk ↦ pii_coeff_entries hα hΨ hc (k := k) hk
    have h1 := (piiDefect_expansion α s u v hc (pii_expansion_deriv hΨ hc)).isBigO
      (piiDefectCoeff_eq_zero α s (pii_coeff_zero hα hΨ hc) rfl (by simpa using (hp 1 (by simp)).1)
        (by simpa using (hp 1 (by simp)).2) (by simpa using (hp 2 (by simp)).1)
        (by simpa using (hp 2 (by simp)).2))
    have h2 : Tendsto (fun ζ : ℂ ↦ ‖ζ‖⁻¹) piiInf (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop.mono_left piiInf_le)
    have h3 : Tendsto (fun ζ ↦ ζ ^ 2 • piiDefect α s u v (piiM s Ψ) (deriv (piiM s Ψ)) ζ) piiInf
        (𝓝 0) := by
      refine IsBigO.trans_tendsto ?_ h2
      have h4 := ((isBigO_refl (fun ζ : ℂ ↦ ζ ^ 2) piiInf).norm_norm.mul h1.norm_left)
      refine (h4.congr_left fun ζ ↦ (norm_smul _ _).symm).of_norm_left.trans
        (.of_bound 1 (.of_forall fun ζ ↦ ?_))
      by_cases h0 : ζ = 0
      · simp [h0]
      · have : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.2 h0
        refine le_of_eq ?_
        rw [one_mul, norm_pow]
        congr 1
        field_simp
    have h5 := h3.mul (pii_tendsto_inv hα hΨ)
    rw [zero_mul] at h5
    refine h5.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
    have hdζ := hdet ζ (by rw [piiRHP_contour]; exact hζ)
    have hu : IsUnit (piiGauge s ζ).det := by rw [det_piiGauge]; exact isUnit_one
    have hu' : IsUnit (Ψ ζ).det := by rw [hdζ]; exact isUnit_one
    rw [piiDefect_eq hΨ u v hζ, Matrix.mul_assoc, ← Matrix.mul_assoc _ (piiGauge s ζ),
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu', Matrix.mul_one]

end Expansion

/-! ### Dependence on `s` -/

/-- A family of solutions of the Painlevé II model problem, holomorphic in `s ∈ U`, whose expansion
`Ψ exp (iθ σ₃) = 1 + Ψ₁ / ζ + Ψ₂ / ζ² + Ψ₃ / ζ³ + O(ζ⁻⁴)` is locally uniform in `s`. Here
`c k s = Ψ_k(s)`. -/
structure IsPIIFamily (α s₁ s₂ s₃ : ℂ) (U : Set ℂ) (Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (c : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  isOpen : IsOpen U
  isSolution : ∀ s ∈ U, (piiRHP α s₁ s₂ s₃ s).IsSolution (Ψ s)
  differentiableAt : ∀ s ∈ U, ∀ ζ ∈ offRays piiAngle 0, DifferentiableAt ℂ (fun s ↦ Ψ s ζ) s
  expansion : ∀ s ∈ U, HasUniformExpansion s piiInf 4 c fun s ↦ piiM s (Ψ s)

/-- `u = 2i (Ψ₁)₁₂`. -/
noncomputable def piiU (c : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ := 2 * I * c 1 s 0 1

/-- `v = 4 ((Ψ₂)₁₂ + (Ψ₁)₁₁ (Ψ₁)₁₂)`, which turns out to be `u'`. -/
noncomputable def piiV (c : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ :=
  4 * (c 2 s 0 1 + c 1 s 0 0 * c 1 s 0 1)

/-- The defect of the equation `∂_s Ψ = B Ψ`, divided by `ζ` and multiplied by `exp (iθ σ₃)`. -/
noncomputable def piiDefectB (u : ℂ) (M M' : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ζ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ζ⁻¹ • (M' ζ - u • (pauli₁ * M ζ)) - I • (M ζ * pauli₃) + I • (pauli₃ * M ζ)

/-- Its coefficients. -/
noncomputable def piiDefectBCoeff (u : ℂ) (c c' : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  shiftCoeff (fun k ↦ c' k - u • (pauli₁ * c k)) k - I • (c k * pauli₃) + I • (pauli₃ * c k)

theorem piiDefectB_expansion (u : ℂ) {N : ℕ} {c c' : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    {M M' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hc : HasExpansion piiInf N c M)
    (hc' : HasExpansion piiInf N c' M') :
    HasExpansion piiInf N (piiDefectBCoeff u c c') (piiDefectB u M M') :=
  (((hc'.sub ((hc.const_mul pauli₁).const_smul u)).shift.mono (by omega) piiInf_le).sub
    ((hc.mul_const pauli₃).const_smul I)).add ((hc.const_mul pauli₃).const_smul I)

theorem hasDerivAt_piiGauge_inv_param (s ζ : ℂ) :
    HasDerivAt (fun s ↦ (piiGauge s ζ)⁻¹) ((I * ζ) • ((piiGauge s ζ)⁻¹ * pauli₃)) s := by
  have h1 : HasDerivAt (fun s ↦ piiPhase s ζ) ζ s := by
    simpa [piiPhase] using ((hasDerivAt_id s).mul_const ζ).const_add (4 / 3 * ζ ^ 3)
  simp only [piiGauge_inv]
  refine hasDerivAt_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · refine ((h1.const_mul I).cexp).congr_deriv ?_
    simp [pauli₃]; ring
  · simpa [pauli₃] using hasDerivAt_const s (0 : ℂ)
  · simpa [pauli₃] using hasDerivAt_const s (0 : ℂ)
  · refine ((h1.const_mul (-I)).cexp).congr_deriv ?_
    simp [pauli₃]; ring

theorem piiGauge_mul_inv (s s₀ ζ : ℂ) : piiGauge s ζ * (piiGauge s₀ ζ)⁻¹ =
    !![exp (-I * ((s - s₀) * ζ)), 0; 0, exp (I * ((s - s₀) * ζ))] := by
  rw [piiGauge_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [piiGauge, ← exp_add, piiPhase] <;> congr 1 <;> ring

set_option linter.flexible false in
/-- The exponential factor is holomorphic in `s`. -/
theorem piiGauge_param_differentiableAt (s ζ : ℂ) :
    DifferentiableAt ℂ (fun s ↦ piiGauge s ζ) s := by
  refine (ModelRHP.differentiableWithinAt_matrix (s := univ) fun i j ↦ ?_).differentiableAt univ_mem
  fin_cases i <;> fin_cases j <;> simp [piiGauge, piiPhase] <;> fun_prop

set_option linter.flexible false in
/-- Ratios of the exponential factors are bounded on discs, locally uniformly in `s`. -/
theorem piiGauge_ratio_bound (s : ℂ) (r : ℝ) :
    ∃ C, ∀ᶠ t in 𝓝 s, ∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖piiGauge t ζ * (piiGauge s ζ)⁻¹‖ ≤ C := by
  have hc : Continuous fun p : ℂ × ℂ ↦ piiGauge p.1 p.2 * (piiGauge s p.2)⁻¹ := by
    simp only [piiGauge_mul_inv]
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s 1).prod
    (isCompact_closedBall (0 : ℂ) r)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, ?_⟩
  filter_upwards [closedBall_mem_nhds s one_pos] with t ht ζ hζ
  exact hC (t, ζ) ⟨ht, mem_closedBall_zero_iff.2 hζ⟩

private theorem piiDefectB_algebra (u : ℂ) {ζ : ℂ} (h0 : ζ ≠ 0)
    {M M' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (h : M' ζ = X + (I * ζ) • (M ζ * pauli₃)) :
    ζ • piiDefectB u M M' ζ = X - piiB u ζ * M ζ := by
  ext i j
  rw [piiDefectB, h, piiB]
  fin_cases i <;> fin_cases j <;>
    simp [pauli₁, pauli₃, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem piiDefectBCoeff_eq_zero {c c' : ℕ → Matrix (Fin 2) (Fin 2) ℂ} (h0 : c 0 = 1)
    (h0' : c' 0 = 0) (h1' : c 1 1 0 = -c 1 0 1) :
    ∀ k < 2, piiDefectBCoeff (2 * I * c 1 0 1) c c' k = 0 := by
  intro k hk
  match k with
  | 0 => simp only [piiDefectBCoeff, shiftCoeff, h0]; simp
  | 1 =>
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, piiDefectBCoeff, shiftCoeff, h0, h0', pauli₁, pauli₃,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      smul_eq_mul, Matrix.zero_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, h1',
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

/-- `ζ` times a function of order `ζ⁻²` tends to zero. -/
theorem tendsto_smul_of_isBigO {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : F =O[piiInf] fun ζ ↦ (‖ζ‖ ^ 2)⁻¹) : Tendsto (fun ζ ↦ ζ • F ζ) piiInf (𝓝 0) := by
  have h2 : Tendsto (fun ζ : ℂ ↦ ‖ζ‖⁻¹) piiInf (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop.mono_left piiInf_le)
  refine IsBigO.trans_tendsto ?_ h2
  have h4 := (isBigO_refl (fun ζ : ℂ ↦ ‖ζ‖) piiInf).mul h.norm_left
  refine (h4.congr_left fun ζ ↦ (norm_smul _ _).symm).of_norm_left.trans
    (.of_bound 1 (.of_forall fun ζ ↦ ?_))
  by_cases h0 : ζ = 0
  · simp [h0]
  · have : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine le_of_eq ?_
    rw [one_mul]
    congr 1
    field_simp

namespace IsPIIFamily

variable {U : Set ℂ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {c : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

theorem eventually_differentiableAt (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) :
    ∀ᶠ p in 𝓝 s ×ˢ piiInf, DifferentiableAt ℂ (fun s ↦ piiM s (Ψ s) p.2) p.1 := by
  have h1 : ∀ᶠ ζ in piiInf, ζ ∈ offRays piiAngle 0 := mem_inf_of_right (mem_principal_self _)
  have h2 : ∀ᶠ t in 𝓝 s, t ∈ U := h.isOpen.mem_nhds hs
  filter_upwards [h2.prod_mk h1] with p hp
  exact (h.differentiableAt p.1 hp.1 p.2 hp.2).mul
    (hasDerivAt_piiGauge_inv_param p.1 p.2).differentiableAt

/-- The defect of the equation in `s`, in terms of `Ψ`. -/
theorem defectB_eq (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) (u : ℂ) {ζ : ℂ}
    (hζ : ζ ∈ offRays piiAngle 0) :
    ζ • piiDefectB u (piiM s (Ψ s)) (fun ζ ↦ deriv (fun s ↦ piiM s (Ψ s) ζ) s) ζ =
      (deriv (fun s ↦ Ψ s ζ) s - piiB u ζ * Ψ s ζ) * (piiGauge s ζ)⁻¹ := by
  have h1 : deriv (fun s ↦ piiM s (Ψ s) ζ) s = deriv (fun s ↦ Ψ s ζ) s * (piiGauge s ζ)⁻¹ +
      (I * ζ) • (piiM s (Ψ s) ζ * pauli₃) := by
    refine ((h.differentiableAt s hs ζ hζ).hasDerivAt.mul
      (hasDerivAt_piiGauge_inv_param s ζ)).deriv.trans ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc]; rfl
  have h0 : ζ ≠ 0 := hζ.1
  have h2 : piiM s (Ψ s) ζ = Ψ s ζ * (piiGauge s ζ)⁻¹ := rfl
  rw [Matrix.sub_mul, Matrix.mul_assoc (piiB _ _), ← h2]
  exact piiDefectB_algebra u h0 h1

/-- The expansion of the defect of the equation in `s`. -/
theorem defectB_expansion (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) (u : ℂ) :
    HasExpansion piiInf 4 (piiDefectBCoeff u (fun k ↦ c k s) fun k ↦ deriv (c k) s)
      (piiDefectB u (piiM s (Ψ s)) fun ζ ↦ deriv (fun s ↦ piiM s (Ψ s) ζ) s) :=
  piiDefectB_expansion u (h.expansion s hs).hasExpansion
    ((h.expansion s hs).deriv piiInf_le (h.eventually_differentiableAt hs))

theorem coeff_zero (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k) (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c)
    (hs : s ∈ U) : c 0 s = 1 :=
  pii_coeff_zero (N := 3) hα (h.isSolution s hs) (h.expansion s hs).hasExpansion

theorem deriv_coeff_zero (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k) (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c)
    (hs : s ∈ U) : deriv (c 0) s = 0 := by
  have h1 : c 0 =ᶠ[𝓝 s] fun _ ↦ 1 := by
    filter_upwards [h.isOpen.mem_nhds hs] with t ht using h.coeff_zero hα ht
  exact h1.deriv_eq.trans (deriv_const s 1)

/-- **The Lax equation in `s`**: `∂_s Ψ = B Ψ` with `B = -iζ σ₃ + u σ₁`. -/
theorem lax_param (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k) (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c)
    (hs : s ∈ U) : ∀ ζ ∈ (piiRHP α s₁ s₂ s₃ s).contourᶜ,
      HasDerivAt (fun s ↦ Ψ s ζ) (piiB (piiU c s) ζ * Ψ s ζ) s := by
  have hU := h.isOpen.mem_nhds hs
  have hdet := (pii_admissible hα).det_eq_one (h.isSolution s hs)
  have hexp := h.expansion s hs
  rw [piiInf_eq (α := α) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s := s)] at hexp
  refine hasDerivAt_param_of_expansion (D := (piiRHP α s₁ s₂ s₃ s).toJumpData) (R := piiGauge)
    piiRHP_disjoint (fun k _ ↦ det_piiStokes k) ?_ hdet ?_ ?_ ?_ hexp ?_ ?_
  · filter_upwards [hU] with t ht
    exact ⟨(h.isSolution t ht).differentiableOn, (h.isSolution t ht).hasJump,
      (pii_admissible (s := s) hα).weak_mul_adjugate _ _ (h.isSolution t ht).localBehavior
        (h.isSolution s hs).localBehavior⟩
  · filter_upwards [hU] with t ht ζ hζ
    exact h.differentiableAt t ht ζ (by rwa [piiRHP_contour] at hζ)
  · exact .of_forall fun p ↦ ⟨det_piiGauge _, piiGauge_param_differentiableAt _ _⟩
  · refine .of_forall fun r ↦ ?_
    obtain ⟨C, hC⟩ := piiGauge_ratio_bound s (r + 1)
    exact ⟨C, hC.mono fun t ht ζ _ _ hζ ↦ ht ζ hζ.le⟩
  · unfold piiB; fun_prop
  · rw [← piiInf_eq]
    have h0 : c 1 s 1 0 = -c 1 s 0 1 := by
      have := (pii_coeff_entries (c := fun k ↦ c k s) (k := 1) hα (h.isSolution s hs)
        (h.expansion s hs).hasExpansion (by norm_num)).2
      simpa using this
    have he : HasExpansion piiInf 2 _ _ :=
      (h.defectB_expansion hs (piiU c s)).mono (by omega) piiInf_le
    have hz : ∀ k < 2, piiDefectBCoeff (piiU c s) (fun k ↦ c k s) (fun k ↦ deriv (c k) s) k = 0 :=
      piiDefectBCoeff_eq_zero (c := fun k ↦ c k s) (h.coeff_zero hα hs)
        (h.deriv_coeff_zero hα hs) h0
    have h1 := he.isBigO hz
    have h5 := (tendsto_smul_of_isBigO h1).mul (pii_tendsto_inv hα (h.isSolution s hs))
    rw [zero_mul] at h5
    refine h5.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
    have hdζ := hdet ζ (by rw [piiRHP_contour]; exact hζ)
    have hu : IsUnit (piiGauge s ζ).det := by rw [det_piiGauge]; exact isUnit_one
    have hu' : IsUnit (Ψ s ζ).det := by rw [hdζ]; exact isUnit_one
    rw [h.defectB_eq hs _ hζ, Matrix.mul_assoc, ← Matrix.mul_assoc _ (piiGauge s ζ),
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu', Matrix.mul_one]

/-- All coefficients of the two equations vanish. -/
theorem coeff_relations (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hσ : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) :
    (∀ k < 4, piiDefectCoeff α s (piiU c s) (piiV c s) (fun k ↦ c k s)
      (derivCoeff fun k ↦ c k s) k = 0) ∧
    ∀ k < 4, piiDefectBCoeff (piiU c s) (fun k ↦ c k s) (fun k ↦ deriv (c k) s) k = 0 := by
  have hsol := h.isSolution s hs
  have hexp := (h.expansion s hs).hasExpansion
  have hoff : ∀ᶠ ζ in piiInf, ζ ∈ offRays piiAngle 0 := mem_inf_of_right (mem_principal_self _)
  constructor
  · refine HasExpansion.eq_zero piiInf_le ((piiDefect_expansion α s _ _ hexp
      (pii_expansion_deriv hsol hexp)).congr ?_ fun _ _ ↦ rfl)
    filter_upwards [hoff] with ζ hζ
    have h1 := (pii_lax_zeta hα hσ hsol (hexp.mono (by omega) piiInf_le) ζ
      (by rw [piiRHP_contour]; exact hζ)).deriv
    have h2 := piiDefect_eq hsol (piiU c s) (piiV c s) hζ
    rw [h1, show piiA α s (2 * I * c 1 s 0 1) (4 * (c 2 s 0 1 + c 1 s 0 0 * c 1 s 0 1)) ζ =
      piiA α s (piiU c s) (piiV c s) ζ from rfl, sub_self, Matrix.zero_mul] at h2
    exact (smul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hζ.1)
  · refine HasExpansion.eq_zero piiInf_le ((h.defectB_expansion hs _).congr ?_ fun _ _ ↦ rfl)
    filter_upwards [hoff] with ζ hζ
    have h1 := (h.lax_param hα hs ζ (by rw [piiRHP_contour]; exact hζ)).deriv
    have h2 := h.defectB_eq hs (piiU c s) hζ
    rw [h1, sub_self, Matrix.zero_mul] at h2
    exact (smul_eq_zero.1 h2).resolve_left hζ.1

end IsPIIFamily

end RiemannHilbert
