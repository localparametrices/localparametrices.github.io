module

public import LocalParametrices.RiemannHilbert.RealAxis
public import LocalParametrices.SpecialFunctions.HermiteWeight

/-!
# Chapter 19: the birth-of-a-cut (Hermite) local parametrix

For a natural number `k`:

* `hermiteRHP k`: the model Riemann-Hilbert problem, with the coefficients of `ζ⁻¹` and `ζ⁻²`.
* `hermiteWeakRHP k`: the same problem with only `Y ζ^(-k σ₃) = 1 + O(ζ⁻¹)` at infinity.
* `hermiteY k`: the explicit solution, in terms of monic Hermite polynomials and their Cauchy
  transforms.
* `hermite_existsUnique`, `hermiteWeak_existsUnique`: existence and uniqueness for both problems.
* `hermite_det_eq_one`: every solution has determinant one.
* `hermitePsi_hasJump`: `Ψ = Y exp (-ζ² σ₃ / 2)` has constant jumps.
* `hasDerivAt_hermitePsi`: the differential equation `Ψ' = A Ψ`.
* `hermiteY_conj`, `hermiteY_neg`: the two symmetries.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

/-! ### The model problem -/

/-- Rays and jumps of the Hermite problem. Both rays are oriented outward. -/
noncomputable def hermiteJumpData : JumpData (Fin 2) (Fin 2) where
  ray := realRays
  jump := ![fun ζ ↦ !![1, exp (-ζ ^ 2); 0, 1], fun ζ ↦ !![1, -exp (-ζ ^ 2); 0, 1]]

/-- `ζ ^ (k σ₃)`. -/
noncomputable def hermiteRight (k : ℕ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ζ ^ k, 0; 0, (ζ ^ k)⁻¹]

/-- The coefficient of `ζ⁻¹`. -/
noncomputable def hermiteYOne : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, I / (2 * (√π : ℂ)); 0, 0]
  | k + 1 => !![0, I * hermiteNorm (k + 1) / (2 * π); -(2 * π * I) / hermiteNorm k, 0]

/-- The coefficient of `ζ⁻²`. -/
noncomputable def hermiteYTwo (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(k * (k - 1) / 4), 0; 0, k * (k + 1) / 4]

/-- **The Hermite model Riemann-Hilbert problem.** -/
noncomputable def hermiteRHP (k : ℕ) : ModelRHP (Fin 2) (Fin 2) where
  toJumpData := hermiteJumpData
  localBehavior Y := Y =O[𝓝[hermiteJumpData.contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor := hermiteRight k
  expansion ζ := 1 + ζ⁻¹ • hermiteYOne k + (ζ ^ 2)⁻¹ • hermiteYTwo k
  decay := 3

/-- The Hermite problem with the weaker normalization `Y ζ^(-k σ₃) = 1 + O(ζ⁻¹)`. -/
noncomputable def hermiteWeakRHP (k : ℕ) : ModelRHP (Fin 2) (Fin 2) where
  toJumpData := hermiteJumpData
  localBehavior Y := Y =O[𝓝[hermiteJumpData.contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor := hermiteRight k
  expansion _ := 1
  decay := 1

variable {k : ℕ} {ζ : ℂ}

theorem hermite_contour : hermiteJumpData.contour = {ζ | ζ.im = 0} := iUnion_realRays

theorem mem_hermite_contour_compl : ζ ∈ hermiteJumpData.contourᶜ ↔ ζ.im ≠ 0 := by
  rw [hermite_contour]; rfl

theorem det_hermiteRight (h : ζ ≠ 0) : (hermiteRight k ζ).det = 1 := by
  rw [hermiteRight, Matrix.det_fin_two_of, mul_inv_cancel₀ (pow_ne_zero _ h)]; simp

theorem hermiteRight_inv (h : ζ ≠ 0) : (hermiteRight k ζ)⁻¹ = !![(ζ ^ k)⁻¹, 0; 0, ζ ^ k] := by
  rw [inv_eq_of_det_one (det_hermiteRight h), hermiteRight]; simp

theorem det_hermiteJump (j : Fin 2) (z : ℂ) : (hermiteJumpData.jump j z).det = 1 := by
  fin_cases j <;> simp [hermiteJumpData, Matrix.det_fin_two]

theorem hermiteWeakRHP_admissible (k : ℕ) : (hermiteWeakRHP k).Admissible := by
  refine .of_bounded realRays_base realRays_disjoint (fun _ h ↦ h) (fun _ ↦ rfl)
    (fun j z _ ↦ det_hermiteJump j z) ?_ tendsto_const_nhds one_pos
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
  exact det_hermiteRight hz

/-- The problem with prescribed coefficients is a refinement of the weak problem. -/
theorem hermite_isSolution_weak {Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (hermiteRHP k).IsSolution Y) : (hermiteWeakRHP k).IsSolution Y where
  differentiableOn := h.differentiableOn
  hasJump := h.hasJump
  localBehavior := h.localBehavior
  isBigO := by
    have hl : (hermiteRHP k).atInfinity ≤ cobounded ℂ := inf_le_left
    have h1 : (fun z : ℂ ↦ ‖z‖ ^ (-3 : ℝ)) =O[(hermiteRHP k).atInfinity]
        fun z ↦ ‖z‖ ^ (-1 : ℝ) := (isLittleO_norm_rpow (by norm_num) hl).isBigO
    have h2 : (fun z : ℂ ↦ z⁻¹ • hermiteYOne k) =O[(hermiteRHP k).atInfinity]
        fun z ↦ ‖z‖ ^ (-1 : ℝ) := by
      refine IsBigO.of_bound ‖hermiteYOne k‖ (.of_forall fun z ↦ ?_)
      rw [norm_smul, norm_inv, Real.rpow_neg_one, norm_inv, norm_norm, mul_comm]
    have h3 : (fun z : ℂ ↦ (z ^ 2)⁻¹ • hermiteYTwo k) =O[(hermiteRHP k).atInfinity]
        fun z ↦ ‖z‖ ^ (-1 : ℝ) := by
      have h4 : (fun z : ℂ ↦ (z ^ 2)⁻¹ • hermiteYTwo k) =O[(hermiteRHP k).atInfinity]
          fun z ↦ ‖z‖ ^ (-2 : ℝ) := by
        refine IsBigO.of_bound ‖hermiteYTwo k‖ (.of_forall fun z ↦ ?_)
        rw [norm_smul, norm_inv, norm_pow, Real.rpow_neg (norm_nonneg z), Real.rpow_ofNat, norm_inv,
          norm_pow, norm_norm, mul_comm]
      exact h4.trans (isLittleO_norm_rpow (by norm_num) hl).isBigO
    refine (((h.isBigO.trans h1).add h2).add h3).congr_left fun z ↦ ?_
    simp only [hermiteRHP, hermiteWeakRHP]
    abel

/-! ### The explicit solution -/

/-- **The Hermite parametrix**, in terms of the monic Hermite polynomials and the Cauchy transforms
of `π_n exp (-s²)`. -/
noncomputable def hermiteY : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, ζ => !![1, hermiteCauchy 0 ζ; 0, 1]
  | k + 1, ζ => !![(hermiteMonic (k + 1)).eval ζ, hermiteCauchy (k + 1) ζ;
      -(2 * π * I) / hermiteNorm k * (hermiteMonic k).eval ζ,
      -(2 * π * I) / hermiteNorm k * hermiteCauchy k ζ]

/-- The solution extends continuously to the real axis from both sides. -/
theorem exists_hermiteY_boundary (k : ℕ) : ∃ U L : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
    Continuous U ∧ Continuous L ∧ (∀ ζ, 0 < ζ.im → hermiteY k ζ = U ζ) ∧
    (∀ ζ, ζ.im < 0 → hermiteY k ζ = L ζ) ∧
    ∀ x : ℝ, U x = L x * !![1, exp (-(x : ℂ) ^ 2); 0, 1] := by
  cases k with
  | zero =>
    obtain ⟨U, L, hU, hL, h1, h2, h3⟩ := exists_hermiteCauchy_boundary 0
    refine ⟨fun ζ ↦ !![1, U ζ; 0, 1], fun ζ ↦ !![1, L ζ; 0, 1], ?_, ?_,
      fun ζ h ↦ by simp only [hermiteY, h1 ζ h], fun ζ h ↦ by simp only [hermiteY, h2 ζ h],
      fun x ↦ ?_⟩
    · exact continuous_fin_two (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    · exact continuous_fin_two (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h3 x, add_comm]
  | succ k =>
    obtain ⟨U, L, hU, hL, h1, h2, h3⟩ := exists_hermiteCauchy_boundary (k + 1)
    obtain ⟨U', L', hU', hL', h1', h2', h3'⟩ := exists_hermiteCauchy_boundary k
    set c := -(2 * π * I) / hermiteNorm k with hc
    have hP := fun n ↦ (Polynomial.differentiable (𝕜 := ℂ) (hermiteMonic n)).continuous
    refine ⟨fun ζ ↦ !![(hermiteMonic (k + 1)).eval ζ, U ζ; c * (hermiteMonic k).eval ζ, c * U' ζ],
      fun ζ ↦ !![(hermiteMonic (k + 1)).eval ζ, L ζ; c * (hermiteMonic k).eval ζ, c * L' ζ],
      ?_, ?_, fun ζ h ↦ by simp only [hermiteY, h1 ζ h, h1' ζ h, hc],
      fun ζ h ↦ by simp only [hermiteY, h2 ζ h, h2' ζ h, hc], fun x ↦ ?_⟩
    · exact continuous_fin_two (hP _) (by fun_prop) (continuous_const.mul (hP _)) (by fun_prop)
    · exact continuous_fin_two (hP _) (by fun_prop) (continuous_const.mul (hP _)) (by fun_prop)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h3 x, h3' x] <;> ring

theorem hermiteY_differentiableOn (k : ℕ) :
    DifferentiableOn ℂ (hermiteY k) hermiteJumpData.contourᶜ := by
  intro ζ hζ
  have h := mem_hermite_contour_compl.1 hζ
  have hC : ∀ n, DifferentiableAt ℂ (hermiteCauchy n) ζ := fun n ↦
    (hasDerivAt_hermiteCauchy n h).differentiableAt
  have hP : ∀ n, DifferentiableAt ℂ (fun ζ ↦ (hermiteMonic n).eval ζ) ζ := fun n ↦
    (hermiteMonic n).differentiableAt
  refine ModelRHP.differentiableWithinAt_matrix fun i j ↦ DifferentiableAt.differentiableWithinAt ?_
  cases k with
  | zero =>
    match i, j with
    | 0, 0 => exact differentiableAt_const _
    | 0, 1 => exact hC 0
    | 1, 0 => exact differentiableAt_const _
    | 1, 1 => exact differentiableAt_const _
  | succ k =>
    match i, j with
    | 0, 0 => exact hP _
    | 0, 1 => exact hC _
    | 1, 0 => exact (hP k).const_mul _
    | 1, 1 => exact (hC k).const_mul _

theorem hermiteY_hasJump (k : ℕ) : hermiteJumpData.HasJump (hermiteY k) := by
  obtain ⟨U, L, hU, hL, h1, h2, h3⟩ := exists_hermiteY_boundary k
  refine hasJump_realRays rfl hU hL h1 h2 (fun x _ ↦ h3 x) fun x _ ↦ ?_
  rw [h3 x, Matrix.mul_assoc]
  simp [hermiteJumpData, Matrix.one_fin_two.symm]

theorem hermiteY_isBigO_one (k : ℕ) :
    hermiteY k =O[𝓝[hermiteJumpData.contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
  obtain ⟨U, L, hU, hL, h1, h2, -⟩ := exists_hermiteY_boundary k
  have hU' := ((hU.tendsto 0).norm.eventually (Iic_mem_nhds (lt_add_one _))).filter_mono
    (nhdsWithin_le_nhds (s := hermiteJumpData.contourᶜ))
  have hL' := ((hL.tendsto 0).norm.eventually (Iic_mem_nhds (lt_add_one _))).filter_mono
    (nhdsWithin_le_nhds (s := hermiteJumpData.contourᶜ))
  refine IsBigO.of_bound (max (‖U 0‖ + 1) (‖L 0‖ + 1)) ?_
  filter_upwards [hU', hL', self_mem_nhdsWithin] with ζ hu hl hζ
  rw [norm_one, mul_one]
  rcases lt_or_gt_of_ne (mem_hermite_contour_compl.1 hζ) with h | h
  · rw [h2 ζ h]; exact le_max_of_le_right hl
  · rw [h1 ζ h]; exact le_max_of_le_left hu

set_option linter.flexible false in
/-- The expansion at infinity. -/
theorem hermiteY_isBigO (k : ℕ) : (fun ζ ↦ hermiteY k ζ * (hermiteRight k ζ)⁻¹ -
    (1 + ζ⁻¹ • hermiteYOne k + (ζ ^ 2)⁻¹ • hermiteYTwo k))
      =O[cobounded ℂ ⊓ 𝓟 {ζ | ζ.im ≠ 0}] fun ζ ↦ ‖ζ‖ ^ (-3 : ℝ) := by
  have e3 : ∀ ζ : ℂ, ‖(ζ ^ 3)⁻¹‖ = ‖ζ‖ ^ (-3 : ℝ) := fun ζ ↦ by
    rw [Real.rpow_neg (norm_nonneg ζ), Real.rpow_ofNat, norm_inv, norm_pow]
  set l := cobounded ℂ ⊓ 𝓟 {ζ : ℂ | ζ.im ≠ 0}
  have h0 : ∀ᶠ ζ : ℂ in l, ζ ≠ 0 := (eventually_ne_cobounded 0).filter_mono inf_le_left
  have hinv : (fun ζ : ℂ ↦ ζ⁻¹) =O[l] fun _ ↦ (1 : ℂ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono
      (inf_le_left : l ≤ _)] with ζ h
    rw [norm_inv, norm_one, mul_one]; exact inv_le_one_of_one_le₀ h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have hs : (√π : ℂ) * √π = π := by rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hs0 : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hP : ∀ n, _ =O[l] _ := fun n ↦
    ((hermiteMonic_isBigO n).mono (inf_le_left : l ≤ _)).norm_right
  have hP' : ∀ n, _ =O[l] _ := fun n ↦
    (((hermiteMonic_isBigO n).mono (inf_le_left : l ≤ _)).mul hinv).norm_right
  have hC : ∀ n, _ =O[l] _ := fun n ↦ (hermiteCauchy_isBigO n).norm_right
  have hC' : ∀ n, _ =O[l] _ := fun n ↦ ((hermiteCauchy_isBigO n).mul hinv).norm_right
  have hcub : ∀ c : ℂ, (fun ζ : ℂ ↦ c * (ζ ^ 3)⁻¹) =O[l] fun ζ ↦ ‖(ζ ^ 3)⁻¹‖ := fun c ↦
    ((isBigO_refl _ _).const_mul_left c).norm_right
  simp only [mul_one, e3] at hP hP' hC hC' hcub
  refine isBigO_matrix fun i j ↦ ?_
  cases k with
  | zero =>
    match i, j with
    | 0, 0 =>
      refine (isBigO_zero _ _).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [hermiteY, hermiteYOne, hermiteYTwo]
    | 0, 1 =>
      refine ((hC' 0).add (hcub (I / (2 * (√π : ℂ)) * (1 / 2)))).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]
      simp [hermiteY, hermiteYOne, hermiteYTwo, hermiteNorm]
      rw [← hs]
      field_simp
      linear_combination (8 * ζ ^ 2 + 4 : ℂ) * I_sq
    | 1, 0 =>
      refine (isBigO_zero _ _).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [hermiteY, hermiteYOne, hermiteYTwo]
    | 1, 1 =>
      refine (isBigO_zero _ _).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [hermiteY, hermiteYOne, hermiteYTwo]
  | succ k =>
    have hn := hermiteNorm_ne_zero k
    match i, j with
    | 0, 0 =>
      refine (hP (k + 1)).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [hermiteY, hermiteYOne, hermiteYTwo]; ring
    | 0, 1 =>
      refine ((hC' (k + 1)).add (hcub (I * hermiteNorm (k + 1) / (2 * π) *
        ((k + 2) * (k + 3) / 4)))).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [hermiteY, hermiteYOne, hermiteYTwo]
      field_simp
      ring_nf
      simp only [I_sq]
      ring
    | 1, 0 =>
      refine (((hP' k).const_mul_left (-(2 * π * I) / hermiteNorm k)).add
        (hcub (-(2 * π * I) / hermiteNorm k * (-(k * (k - 1) / 4))))).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [hermiteY, hermiteYOne, hermiteYTwo]
      field_simp
      ring
    | 1, 1 =>
      refine ((hC k).const_mul_left (-(2 * π * I) / hermiteNorm k)).congr' ?_ .rfl
      filter_upwards [h0] with ζ h
      rw [hermiteRight_inv h]; simp [hermiteY, hermiteYOne, hermiteYTwo]
      field_simp
      ring

/-! ### Existence, uniqueness, determinant -/

/-- **Existence** for the Hermite problem. -/
theorem hermiteY_isSolution (k : ℕ) : (hermiteRHP k).IsSolution (hermiteY k) where
  differentiableOn := hermiteY_differentiableOn k
  hasJump := hermiteY_hasJump k
  localBehavior := hermiteY_isBigO_one k
  isBigO := by
    have e : (hermiteRHP k).atInfinity = cobounded ℂ ⊓ 𝓟 {ζ | ζ.im ≠ 0} := by
      change cobounded ℂ ⊓ 𝓟 hermiteJumpData.contourᶜ = _
      rw [hermite_contour]; rfl
    rw [e]
    simpa [hermiteRHP] using hermiteY_isBigO k

/-- Every solution, even of the weak problem, has determinant one. -/
theorem hermite_det_eq_one {Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (hermiteWeakRHP k).IsSolution Y) : ∀ ζ : ℂ, ζ.im ≠ 0 → (Y ζ).det = 1 := fun ζ hζ ↦
  (hermiteWeakRHP_admissible k).det_eq_one h ζ (mem_hermite_contour_compl.2 hζ)

theorem hermiteY_det (h : ζ.im ≠ 0) : (hermiteY k ζ).det = 1 :=
  hermite_det_eq_one (hermite_isSolution_weak (hermiteY_isSolution k)) ζ h

/-- **Uniqueness**, already under the weak normalization `1 + O(ζ⁻¹)`. -/
theorem hermite_unique {Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (hermiteWeakRHP k).IsSolution Y) : ∀ ζ : ℂ, ζ.im ≠ 0 → Y ζ = hermiteY k ζ := fun ζ hζ ↦
  (hermiteWeakRHP_admissible k).unique h (hermite_isSolution_weak (hermiteY_isSolution k)) ζ
    (mem_hermite_contour_compl.2 hζ)

/-- **Existence and uniqueness** for the Hermite problem. -/
theorem hermite_existsUnique (k : ℕ) : (hermiteRHP k).IsSolution (hermiteY k) ∧
    ∀ Y, (hermiteRHP k).IsSolution Y → ∀ ζ : ℂ, ζ.im ≠ 0 → Y ζ = hermiteY k ζ :=
  ⟨hermiteY_isSolution k, fun _ h ↦ hermite_unique (hermite_isSolution_weak h)⟩

/-- Existence and uniqueness with the weak normalization. -/
theorem hermiteWeak_existsUnique (k : ℕ) : (hermiteWeakRHP k).IsSolution (hermiteY k) ∧
    ∀ Y, (hermiteWeakRHP k).IsSolution Y → ∀ ζ : ℂ, ζ.im ≠ 0 → Y ζ = hermiteY k ζ :=
  ⟨hermite_isSolution_weak (hermiteY_isSolution k), fun _ h ↦ hermite_unique h⟩

/-! ### Symmetries -/

theorem conj_hermiteNorm (n : ℕ) : conj (hermiteNorm n) = hermiteNorm n := by
  simp [hermiteNorm, conj_ofReal, map_ofNat]

/-- The Schwarz reflection symmetry. -/
theorem hermiteY_conj (k : ℕ) (ζ : ℂ) : hermiteY k ζ =
    !![1, 0; 0, -1] * (hermiteY k (conj ζ)).map (starRingEnd ℂ) * !![1, 0; 0, -1] := by
  rw [Matrix.eta_fin_two (Matrix.map _ _)]
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hermiteY, hermiteCauchy_conj, conj_eval_hermiteMonic, conj_hermiteNorm, conj_ofReal,
      map_ofNat, neg_div]

/-- The parity symmetry. -/
theorem hermiteY_neg (k : ℕ) (ζ : ℂ) : hermiteY k (-ζ) =
    (-1 : ℂ) ^ k • (!![1, 0; 0, -1] * hermiteY k ζ * !![1, 0; 0, -1]) := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hermiteY, hermiteCauchy_neg, eval_neg_hermiteMonic, pow_succ] <;> ring

/-! ### The form with constant jumps, and the differential equation -/

/-- `Ψ = Y exp (-ζ² σ₃ / 2)`. -/
noncomputable def hermitePsi (k : ℕ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermiteY k ζ * !![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)]

/-- The constant jumps of `Ψ`. -/
noncomputable def hermitePsiJumpData : JumpData (Fin 2) (Fin 2) where
  ray := realRays
  jump := ![fun _ ↦ !![1, 1; 0, 1], fun _ ↦ !![1, -1; 0, 1]]

theorem hermitePsi_hasJump (k : ℕ) : hermitePsiJumpData.HasJump (hermitePsi k) := by
  obtain ⟨U, L, hU, hL, h1, h2, h3⟩ := exists_hermiteY_boundary k
  have hc : Continuous fun ζ : ℂ ↦ !![exp (-ζ ^ 2 / 2), 0; 0, exp (ζ ^ 2 / 2)] := 
    continuous_fin_two (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have key : ∀ x : ℝ, !![1, exp (-(x : ℂ) ^ 2); 0, 1] *
      !![exp (-(x : ℂ) ^ 2 / 2), 0; 0, exp ((x : ℂ) ^ 2 / 2)] =
      !![exp (-(x : ℂ) ^ 2 / 2), 0; 0, exp ((x : ℂ) ^ 2 / 2)] * !![1, 1; 0, 1] := by
    intro x
    have h : exp (-(x : ℂ) ^ 2) * exp ((x : ℂ) ^ 2 / 2) = exp (-(x : ℂ) ^ 2 / 2) := by
      rw [← exp_add]; congr 1; ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
  have h0 : ∀ x : ℝ, U x * !![exp (-(x : ℂ) ^ 2 / 2), 0; 0, exp ((x : ℂ) ^ 2 / 2)] =
      L x * !![exp (-(x : ℂ) ^ 2 / 2), 0; 0, exp ((x : ℂ) ^ 2 / 2)] * !![1, 1; 0, 1] := by
    intro x
    rw [h3 x, Matrix.mul_assoc, key, Matrix.mul_assoc]
  refine hasJump_realRays rfl (hU.mul hc) (hL.mul hc) (fun ζ h ↦ by rw [hermitePsi, h1 ζ h]; rfl)
    (fun ζ h ↦ by rw [hermitePsi, h2 ζ h]; rfl) (fun x _ ↦ h0 x) fun x _ ↦ ?_
  change _ = U x * !![exp (-(x : ℂ) ^ 2 / 2), 0; 0, exp ((x : ℂ) ^ 2 / 2)] * _
  rw [h0 x, Matrix.mul_assoc _ !![1, 1; 0, 1]]
  simp [hermitePsiJumpData, Matrix.one_fin_two.symm]

theorem hermitePsi_det (h : ζ.im ≠ 0) : (hermitePsi k ζ).det = 1 := by
  rw [hermitePsi, Matrix.det_mul, hermiteY_det h, Matrix.det_fin_two_of, ← exp_add]
  simp [neg_div]

/-- The coefficient matrix of the differential equation. -/
noncomputable def hermiteA : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, ζ => !![-ζ, I / (√π : ℂ); 0, ζ]
  | k + 1, ζ => !![-ζ, I * hermiteNorm (k + 1) / π; 4 * π * I / hermiteNorm k, ζ]

/-- `A = -ζ σ₃ + [σ₃, Y₁]`. -/
theorem hermiteA_eq (k : ℕ) (ζ : ℂ) : hermiteA k ζ = -ζ • !![1, 0; 0, -1] +
    (!![1, 0; 0, -1] * hermiteYOne k - hermiteYOne k * !![1, 0; 0, -1]) := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [hermiteA, hermiteYOne] <;> ring

set_option linter.flexible false in
/-- **The differential equation** `Ψ' = A Ψ`. -/
theorem hasDerivAt_hermitePsi (k : ℕ) (h : ζ.im ≠ 0) :
    HasDerivAt (hermitePsi k) (hermiteA k ζ * hermitePsi k ζ) ζ := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have he : HasDerivAt (fun ζ : ℂ ↦ exp (-ζ ^ 2 / 2)) (-ζ * exp (-ζ ^ 2 / 2)) ζ := by
    refine (((hasDerivAt_pow 2 ζ).fun_neg.div_const 2).cexp).congr_deriv ?_
    push_cast; ring
  have he' : HasDerivAt (fun ζ : ℂ ↦ exp (ζ ^ 2 / 2)) (ζ * exp (ζ ^ 2 / 2)) ζ := by
    refine (((hasDerivAt_pow 2 ζ).div_const 2).cexp).congr_deriv ?_
    push_cast; ring
  have hC := fun n ↦ (hasDerivAt_hermiteCauchy n h).mul he'
  have hP := fun n ↦ ((hermiteMonic n).hasDerivAt ζ).mul he
  have rP : ∀ n, (Polynomial.derivative (hermiteMonic n)).eval ζ =
      2 * ζ * (hermiteMonic n).eval ζ - 2 * (hermiteMonic (n + 1)).eval ζ := fun n ↦ by
    rw [hermiteMonic_succ]; simp; ring
  refine hasDerivAt_matrix fun i j ↦ ?_
  cases k with
  | zero =>
    match i, j with
    | 0, 0 => simpa [hermitePsi, hermiteY, hermiteA] using he
    | 0, 1 =>
      have h1 := hC 0
      rw [zero_add, hermiteCauchy_one h] at h1
      simp [hermitePsi, hermiteY, hermiteA]
      refine h1.congr_deriv ?_
      ring
    | 1, 0 => simpa [hermitePsi, hermiteY, hermiteA] using hasDerivAt_const ζ (0 : ℂ)
    | 1, 1 => simpa [hermitePsi, hermiteY, hermiteA] using he'
  | succ k =>
    have hn := hermiteNorm_ne_zero k
    match i, j with
    | 0, 0 =>
      simp [hermitePsi, hermiteY, hermiteA]
      refine (hP (k + 1)).congr_deriv ?_
      rw [rP, hermiteMonic_add_two, hermiteNorm_succ]
      simp
      field_simp
      ring_nf
      simp only [I_sq]
      ring
    | 0, 1 =>
      simp [hermitePsi, hermiteY, hermiteA]
      refine (hC (k + 1)).congr_deriv ?_
      rw [hermiteCauchy_add_two k h, hermiteNorm_succ]
      field_simp
      ring_nf
      simp only [I_sq]
      ring
    | 1, 0 =>
      simp [hermitePsi, hermiteY, hermiteA, mul_assoc]
      refine ((hP k).const_mul _).congr_deriv ?_
      rw [rP]
      field_simp
      ring
    | 1, 1 =>
      simp [hermitePsi, hermiteY, hermiteA, mul_assoc]
      refine ((hC k).const_mul _).congr_deriv ?_
      field_simp
      ring

end RiemannHilbert
