module

public import LocalParametrices.Model.PainleveIIILax
public import Mathlib.Analysis.Complex.Liouville

/-!
# The Painlevé III (D₇) equation

* `IsPIIIFamily.trace_A₁_mul_A₂`: the second invariant `tr (A₁ A₂) = β s / 2`.
* `IsPIIIFamily.hasDerivAt_deriv_coeff`: the compatibility condition
  `s Ψ₁'' = A₁ Ψ₁' - Ψ₁' A₁`.
* `piiiY`: the function `y = a₁'`, where `a₁` is the upper left entry of `A₁`. The upper right entry
  of `A₂` is `i s y`.
* `IsPIIIFamily.painleveIII`: `y'' = y'² / y - y' / s + 2 y² / s - β / s² - 1 / (s² y)`, where
  `y ≠ 0`.
* `IsPIIIFamily.painleveIII_canonical`: `w(t) = t y(t²)` satisfies the Painlevé III equation
  `w'' = w'² / w - w' / t + (8 w² - 4 β) / t - 4 / w`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {α β s : ℂ} {E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ} {N : ℕ}
  {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {Q : ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-! ### The second invariant -/

theorem piii_mem_of_re_pos {ζ : ℂ} (h : 0 < ζ.re) : ζ ∈ (piiiJumpData α).contourᶜ := by
  have hπ := Real.pi_pos
  rw [piiiAngle_sector.mem_contour_compl fun _ ↦ rfl]
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h))
  refine ⟨fun h0 ↦ by simp [h0] at h, fun k ↦ ?_⟩
  fin_cases k
  · change arg ζ ≠ -(2 * π / 3); exact fun e ↦ by linarith [h1.1]
  · change arg ζ ≠ 2 * π / 3; exact fun e ↦ by linarith [h1.2]
  · change arg ζ ≠ π; exact fun e ↦ by linarith [h1.2]

/-- The positive axis near the origin. -/
noncomputable def posZero : Filter ℂ := map (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0)

instance : posZero.NeBot := map_neBot

theorem posZero_le : posZero ≤ 𝓝[(piiiJumpData α).contourᶜ] 0 := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact piii_mem_of_re_pos (by simpa using hx)

/-- On the positive axis, the derivative of `M = Q + O(ζ)` is bounded. -/
theorem isBigO_deriv_posZero {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hd : ∀ z ∈ (piiiJumpData α).contourᶜ, DifferentiableAt ℂ M z)
    (hQ : (fun z ↦ M z - Q) =O[𝓝[(piiiJumpData α).contourᶜ] 0] fun z ↦ ‖z‖) :
    deriv M =O[posZero] fun _ ↦ (1 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := hQ.exists_nonneg
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhdsWithin_iff.1 hK.bound
  refine .of_bound (3 * K) (eventually_map.2 ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (half_pos hε))] with x hx hxε
  have hx : 0 < x := hx
  have key : ∀ z ∈ closedBall (x : ℂ) (x / 2), z ∈ (piiiJumpData α).contourᶜ ∧ ‖z‖ ≤ 3 / 2 * x := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : |(z - x).re| ≤ x / 2 := (abs_re_le_norm _).trans hz
    rw [sub_re, ofReal_re] at h1
    refine ⟨piii_mem_of_re_pos (by linarith [(abs_le.1 h1).1]), ?_⟩
    calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ x / 2 + x := (norm_add_le _ _).trans (by
        gcongr; rw [norm_real, Real.norm_of_nonneg hx.le])
      _ = _ := by ring
  have h2 := norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun z ↦ M z - Q) (c := (x : ℂ))
    (R := x / 2) (C := K * (3 / 2 * x)) (by positivity) ?_ fun z hz ↦ ?_
  · rw [deriv_sub_const] at h2
    refine h2.trans (le_of_eq ?_)
    rw [norm_one]; field_simp
  · refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [closure_ball _ (by positivity)] at hz
    exact ((hd z (key z hz).1).sub_const Q).differentiableWithinAt
  · obtain ⟨h3, h4⟩ := key z (sphere_subset_closedBall hz)
    have h5 := hε' ⟨mem_ball_zero_iff.2 (by linarith), h3⟩
    refine (show ‖M z - Q‖ ≤ K * ‖‖z‖‖ from h5).trans ?_
    rw [norm_norm]
    gcongr

theorem trace_sq_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ((X + Y) * (X + Y)).trace = (X * X).trace + 2 * (X * Y).trace + (Y * Y).trace := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_mul_comm Y X]
  ring

theorem isBigO_trace {l : Filter ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : F =O[l] fun _ ↦ (1 : ℝ)) : (fun z ↦ (F z).trace) =O[l] fun _ ↦ (1 : ℝ) := by
  simp only [Matrix.trace_fin_two]
  exact (isBigO_entry h 0 0).add (isBigO_entry h 1 1)

namespace IsPIIIFamily

section Invariant

variable (h : IsPIIIFamily α β E U N Ψ C Q)
include h

/-- **The second invariant.** -/
theorem trace_A₁_mul_A₂ (hs : s ∈ U) : (piiiA₁ C s * piiiA₂ C s).trace = β * s / 2 := by
  have hR := h.isLaxProblem hs
  have h1 := h.det_eq_one hs
  have hE := (h.isData s hs).det_E
  have hΓo : IsOpen (piiiJumpData α).contourᶜ :=
    ((piiiJumpData α).isPiecewiseLinear piii_disjoint).isClosed.isOpen_compl
  set F := piiiForm β E s with hF
  set M : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ Ψ s z * (F z)⁻¹ with hM
  have hFd : ∀ z ∈ (piiiJumpData α).contourᶜ, HasDerivAt F
      (Matrix.diagonal (fun i ↦ (![β / 2, -(β / 2)] : Fin 2 → ℂ) i / z -
        (![-(s / 2), s / 2] : Fin 2 → ℂ) i / z ^ 2) * F z) z := fun z hz ↦
    hasDerivAt_essForm piiiAngle_sector (fun _ ↦ rfl) hz
  have hMd : ∀ z ∈ (piiiJumpData α).contourᶜ, DifferentiableAt ℂ M z := fun z hz ↦
    ((h.family.differentiableOn hR hs).differentiableAt (hΓo.mem_nhds hz)).mul
      ((hFd z hz).differentiableAt.matrix_inv_of_ne (by
        rw [det_piiiForm hE]; exact one_ne_zero))
  have hQ := (h.origin s hs).isBigO
  have hM' := isBigO_deriv_posZero hMd hQ
  have hdet : ∀ z ∈ (piiiJumpData α).contourᶜ, (M z).det = 1 := fun z hz ↦ by
    rw [hM, Matrix.det_mul, h1 z hz, Matrix.det_nonsing_inv, det_piiiForm hE, Ring.inverse_one,
      one_mul]
  -- the polynomials `Λ` and the bounded functions
  set Λ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
    Matrix.diagonal ![(β * z + s) / 2, -((β * z + s) / 2)]
  have hid : Tendsto (fun z : ℂ ↦ z) posZero (𝓝 0) :=
    (posZero_le (α := α)).trans nhdsWithin_le_nhds
  have hΛ : (fun z ↦ Λ z - Λ 0) =O[posZero] fun z ↦ ‖z‖ := by
    refine ((isBigO_refl (fun z : ℂ ↦ z) _).norm_right.smul
      (isBigO_const_const (Matrix.diagonal ![β / 2, -(β / 2)]) (one_ne_zero (α := ℝ)) _)).congr
      (fun z ↦ ?_) fun z ↦ by simp
    simp only [Λ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  obtain ⟨-, hinv, hY⟩ := isBigO_conj_sub hid (hQ.mono posZero_le)
    ((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := (piiiJumpData α).contourᶜ)).filter_mono
      posZero_le |>.mono hdet) hΛ
  have hn : (fun z : ℂ ↦ ‖z‖) =O[posZero] fun _ ↦ (1 : ℝ) := (hid.isBigO_one ℝ).norm_left
  set X : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ deriv M z * (M z)⁻¹
  set Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ M z * Λ z * (M z)⁻¹
  have hX1 : X =O[posZero] fun _ ↦ (1 : ℝ) := by simpa using hM'.mul hinv
  have hY1 : Y =O[posZero] fun _ ↦ (1 : ℝ) :=
    ((hY.trans hn).add (isBigO_const_const _ one_ne_zero _)).congr_left fun z ↦ sub_add_cancel _ _
  have hz1 : (fun z : ℂ ↦ z) =O[posZero] fun _ ↦ (1 : ℝ) := hid.isBigO_one ℝ
  have hc : ∀ x : ℂ, (fun _ : ℂ ↦ x) =O[posZero] fun _ ↦ (1 : ℝ) := fun x ↦
    isBigO_const_const _ one_ne_zero _
  -- the error term
  set r : ℂ → ℂ := fun z ↦ β ^ 2 / 2 + z * z * (X z * X z).trace + 2 * (X z * Y z).trace -
    ((piiiA₁ C s * piiiA₁ C s).trace + 2 * (piiiLead * piiiA₂ C s).trace) -
    z * (2 * (piiiLead * piiiA₁ C s).trace)
  have hr : r =O[posZero] fun _ ↦ (1 : ℝ) := by
    have i1 : (fun z ↦ (X z * X z).trace) =O[posZero] fun _ ↦ (1 : ℝ) :=
      isBigO_trace (by simpa using hX1.mul hX1)
    have i2 : (fun z ↦ (X z * Y z).trace) =O[posZero] fun _ ↦ (1 : ℝ) :=
      isBigO_trace (by simpa using hX1.mul hY1)
    have i3 := (hz1.mul hz1).mul i1
    have i4 := (hc 2).mul i2
    have i5 := hz1.mul (hc (2 * (piiiLead * piiiA₁ C s).trace))
    simp only [mul_one] at i3 i4 i5
    exact ((((hc _).add i3).add i4).sub (hc _)).sub i5
  have key : ∀ᶠ z in posZero, 2 * (piiiA₁ C s * piiiA₂ C s).trace - β * s = z * r z := by
    filter_upwards [(eventually_mem_nhdsWithin (a := (0 : ℂ))
      (s := (piiiJumpData α).contourᶜ)).filter_mono posZero_le] with z hz
    have h0 : z ≠ 0 := slitPlane_ne_zero (piii_mem_slitPlane hz)
    have hu : IsUnit (Ψ s z).det := by rw [h1 z hz]; exact isUnit_one
    have huM : IsUnit (M z).det := by rw [hdet z hz]; exact isUnit_one
    have j1 := logDeriv_eq (h.lax_zeta hs z hz) (hFd z hz) (det_piiiForm hE z) (h1 z hz)
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] at j1
    have j2 : z ^ 2 • piiiA C s z = z ^ 2 • X z + Y z := by
      rw [j1, smul_add]
      congr 1
      have e : Λ z = z ^ 2 • Matrix.diagonal (fun i ↦ (![β / 2, -(β / 2)] : Fin 2 → ℂ) i / z -
          (![-(s / 2), s / 2] : Fin 2 → ℂ) i / z ^ 2) := by
        simp only [Λ]
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
      simp only [Y, e, Matrix.mul_smul, Matrix.smul_mul]
      rfl
    have j3 : z ^ 2 • piiiA C s z = z ^ 2 • piiiLead + (z • piiiA₁ C s + piiiA₂ C s) := by
      rw [piiiA, smul_add, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 h0),
        one_smul, add_assoc, show z ^ 2 * z⁻¹ = z by field_simp]
    have j4 : (Y z * Y z).trace = (β * z + s) ^ 2 / 2 := by
      have e : Y z * Y z = M z * (Λ z * Λ z) * (M z)⁻¹ := by
        simp only [Y, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (M z)⁻¹ (M z), Matrix.nonsing_inv_mul _ huM, Matrix.one_mul]
      rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huM,
        Matrix.one_mul]
      simp only [Λ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp
      ring
    have j5 : (piiiA₂ C s * piiiA₂ C s).trace = s ^ 2 / 2 := by
      have i1 := h.det_A₂ hs
      have i2 := h.trace_A₂ hs
      rw [Matrix.det_fin_two] at i1
      rw [Matrix.trace_fin_two] at i2 ⊢
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (piiiA₂ C s 0 0 + piiiA₂ C s 1 1) * i2 - 2 * i1
    have j6 : (piiiLead * piiiLead).trace = 0 := by simp [piiiLead, Matrix.trace_fin_two]
    have j7 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ (A * A).trace) (j3.symm.trans j2)
    simp only [trace_sq_add] at j7
    simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_add, smul_eq_mul, j4, j5, j6] at j7
    have j8 : z * (2 * (piiiA₁ C s * piiiA₂ C s).trace - β * s) = z * (z * r z) := by
      simp only [r]
      linear_combination j7
    exact mul_left_cancel₀ h0 j8
  have h2 : Tendsto (fun z ↦ z * r z) posZero (𝓝 0) := by
    have h3 := (isBigO_refl (fun z : ℂ ↦ z) posZero).norm_right.mul hr
    refine h3.trans_tendsto ?_
    simpa using hid.norm
  have h3 := tendsto_nhds_unique (tendsto_const_nhds.congr' key) h2
  linear_combination h3 / 2

end Invariant

/-! ### The compatibility condition -/

section Compatibility

variable (h : IsPIIIFamily α β E U (N + 1) Ψ C Q)
include h

theorem coeff_two_param (hs : s ∈ U) : deriv (C 2) s = deriv (C 1) s * C 1 s := by
  have hp : HasExpansion (cobounded ℂ ⊓ 𝓟 (piiiJumpData α).contourᶜ) (N + 1 + 2)
      (coeffs [0, deriv (C 1) s]) fun z ↦ (z ^ 0)⁻¹ • (z⁻¹ • deriv (C 1) s) :=
    .of_list inf_le_left _ 0 _ (.of_forall fun z _ ↦ by simp [Finset.sum_range_succ, coeffs])
  have hq : HasExpansion (cobounded ℂ ⊓ 𝓟 (piiiJumpData α).contourᶜ) (N + 1 + 2)
      (coeffs [0]) fun z ↦ (z ^ 0)⁻¹ • sqrtQs 0 z :=
    .of_list inf_le_left _ 0 _ (.of_forall fun z _ ↦ by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coeffs, sqrtQs])
  have h1 := h.family.coeff_s (h.isLaxProblem hs) hs hp hq (h.lax_s_aux hs).1 2 (by omega)
  change deriv (C 2) s + mulCoeff _ _ 2 - mulCoeff _ _ 2 = 0 at h1
  simp only [mulCoeff_two, coeffs_zero, coeffs_succ, coeffs_nil, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add] at h1
  exact sub_eq_zero.1 h1

/-- `A₂` in terms of the coefficients at infinity. -/
theorem A₂_eq_coeff (hs : s ∈ U) : piiiA₂ C s = -C 1 s + C 1 s * !![-(1 / 4), -I; 0, 1 / 4] +
    C 2 s * piiiLead - piiiLead * C 2 s - piiiA₁ C s * C 1 s := by
  have h1 := h.family.coeff_z (h.isLaxProblem hs) hs (piiiA_expansion inf_le_left _)
    (sqrtQ_expansion inf_le_left _) (h.lax_zeta hs) 2 (by omega)
  have e : defectCoeff 0 (coeffs [piiiLead, piiiA₁ C s, piiiA₂ C s])
      (coeffs [piiiLead, !![-(1 / 4), -I; 0, 1 / 4]]) (fun k ↦ C k s)
      (derivCoeff fun k ↦ C k s) 2 = (-((1 : ℕ) : ℂ)) • C 1 s +
      mulCoeff (fun k ↦ C k s) (coeffs [piiiLead, !![-(1 / 4), -I; 0, 1 / 4]]) 2 -
      mulCoeff (coeffs [piiiLead, piiiA₁ C s, piiiA₂ C s]) (fun k ↦ C k s) 2 := rfl
  rw [e] at h1
  simp only [mulCoeff_two, coeffs_zero, coeffs_succ, coeffs_nil, Matrix.mul_zero, zero_add,
    h.coeff_zero hs, Matrix.mul_one, Nat.cast_one, neg_smul, one_smul] at h1
  rw [← sub_eq_zero, ← neg_eq_zero, ← h1]
  abel

theorem differentiableOn_coeff_one : DifferentiableOn ℂ (C 1) U := fun _ hs ↦
  (h.differentiableAt_coeff hs (by omega)).differentiableWithinAt

theorem differentiableAt_deriv_coeff (hs : s ∈ U) : DifferentiableAt ℂ (deriv (C 1)) s :=
  (h.differentiableOn_coeff_one.deriv h.isOpen).differentiableAt (h.isOpen.mem_nhds hs)

theorem hasDerivAt_A₁ (hs : s ∈ U) : HasDerivAt (piiiA₁ C)
    (deriv (C 1) s * piiiLead - piiiLead * deriv (C 1) s) s := by
  have h1 := fun i j ↦ hasDerivAt_entry (h.differentiableAt_coeff hs (k := 1) (by omega)).hasDerivAt
    i j
  have ht : deriv (C 1) s 1 1 = -deriv (C 1) s 0 0 := by
    refine (h1 1 1).unique ((h1 0 0).neg.congr_of_eventuallyEq ?_)
    filter_upwards [h.mem_nhds hs] with t ht using h.coeff_trace ht
  rw [Matrix.eta_fin_two (deriv (C 1) s), ht]
  refine hasDerivAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    refine (((h1 0 1).const_mul I).const_add (-(1 / 4))).congr_deriv ?_
    simp [piiiLead, mul_comm]
  | 0, 1 =>
    refine (hasDerivAt_const s (-I)).congr_deriv ?_
    simp [piiiLead]
  | 1, 0 =>
    refine ((h1 0 0).const_mul (2 * I)).neg.congr_deriv ?_
    simp [piiiLead]; ring
  | 1, 1 =>
    refine (((h1 0 1).const_mul I).const_sub (1 / 4)).congr_deriv ?_
    simp [piiiLead]

/-- **The compatibility condition** `s Ψ₁'' = [A₁, Ψ₁']`. -/
theorem hasDerivAt_deriv_coeff (hs : s ∈ U) : HasDerivAt (deriv (C 1))
    (s⁻¹ • (piiiA₁ C s * deriv (C 1) s - deriv (C 1) s * piiiA₁ C s)) s := by
  have h0 := h.ne_zero s hs
  have h1 := (h.differentiableAt_coeff hs (k := 1) (by omega)).hasDerivAt
  have h2 := (h.differentiableAt_coeff hs (k := 2) (by omega)).hasDerivAt
  have h3 := (h.differentiableAt_deriv_coeff hs).hasDerivAt
  have h4 := h.hasDerivAt_A₁ hs
  rw [h.coeff_two_param hs] at h2
  have h5 := (((h1.neg.add (h1.mul_const !![-(1 / 4), -I; 0, 1 / 4])).add
    (h2.mul_const piiiLead)).sub (h2.const_mul piiiLead)).sub (h4.mul h1)
  have h6 := (hasDerivAt_neg s).smul h3
  have h7 := h6.unique (h5.congr_of_eventuallyEq (by
    filter_upwards [h.mem_nhds hs] with t ht using h.A₂_eq_coeff ht))
  have e : piiiA₁ C s = !![-(1 / 4), -I; 0, 1 / 4] + (C 1 s * piiiLead - piiiLead * C 1 s) := by
    rw [Matrix.eta_fin_two (C 1 s), h.coeff_trace hs, piiiA₁, piiiLead]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have h8 : s • deriv (deriv (C 1)) s =
      piiiA₁ C s * deriv (C 1) s - deriv (C 1) s * piiiA₁ C s := by
    have h9 : s • deriv (deriv (C 1)) s = -(-s • deriv (deriv (C 1)) s + (-1 : ℂ) • deriv (C 1) s) -
        deriv (C 1) s := by module
    rw [h9, h7]
    nth_rewrite 3 [e]
    noncomm_ring
  refine h3.congr_deriv ?_
  rw [← h8, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-! ### The Painlevé equation -/

/-- `y = a₁'`, where `a₁` is the upper left entry of `A₁`. -/
noncomputable def _root_.RiemannHilbert.piiiY (C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : ℂ :=
  I * deriv (C 1) s 0 1

theorem hasDerivAt_a₁ (hs : s ∈ U) : HasDerivAt (fun s ↦ piiiA₁ C s 0 0) (piiiY C s) s := by
  refine (hasDerivAt_entry (h.hasDerivAt_A₁ hs) 0 0).congr_deriv ?_
  rw [Matrix.eta_fin_two (deriv (C 1) s)]
  simp [piiiLead, piiiY, mul_comm]

omit h in
/-- The upper right entry of `A₂` is `i s y`. -/
theorem A₂_apply (s : ℂ) : piiiA₂ C s 0 1 = I * s * piiiY C s := by
  simp only [piiiA₂, piiiY, Matrix.smul_apply, smul_eq_mul]
  linear_combination (-s * deriv (C 1) s 0 1) * I_sq

theorem deriv_coeff_trace (hs : s ∈ U) : deriv (C 1) s 1 1 = -deriv (C 1) s 0 0 := by
  have h1 := h.trace_A₂ hs
  rw [Matrix.trace_fin_two] at h1
  simp only [piiiA₂, Matrix.smul_apply, smul_eq_mul] at h1
  have h2 : s * (deriv (C 1) s 1 1 + deriv (C 1) s 0 0) = 0 := by linear_combination -h1
  linear_combination (mul_eq_zero.1 h2).resolve_left (h.ne_zero s hs)

/-- The invariants in terms of `a₁`, `y`, `Ψ₁` and `Ψ₁'`. -/
theorem invariants (hs : s ∈ U) :
    deriv (C 1) s 0 0 ^ 2 + piiiY C s * (-I * deriv (C 1) s 1 0) = 1 / 4 ∧
    -I * deriv (C 1) s 1 0 + 2 * piiiA₁ C s 0 0 * deriv (C 1) s 0 0 -
      2 * C 1 s 0 0 * piiiY C s = -β / 2 := by
  have h0 := h.ne_zero s hs
  have h1 := h.det_A₂ hs
  have h2 := h.trace_A₁_mul_A₂ hs
  have ht := h.deriv_coeff_trace hs
  rw [Matrix.det_fin_two] at h1
  rw [Matrix.trace_fin_two] at h2
  simp only [piiiA₂, Matrix.smul_apply, smul_eq_mul, ht] at h1
  simp only [piiiA₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, ht] at h2
  constructor
  · refine mul_left_cancel₀ (pow_ne_zero 2 h0) ?_
    rw [piiiY]
    linear_combination (-s ^ 2 * deriv (C 1) s 0 1 * deriv (C 1) s 1 0) * I_sq - h1
  · refine mul_left_cancel₀ h0 ?_
    simp only [piiiA₁, piiiY, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2 ⊢
    linear_combination -h2

/-- `s y' = 2 a₁ y - 2 (Ψ₁)₁₁'`. -/
theorem hasDerivAt_y (hs : s ∈ U) : HasDerivAt (piiiY C)
    (s⁻¹ * (2 * piiiA₁ C s 0 0 * piiiY C s - 2 * deriv (C 1) s 0 0)) s := by
  refine ((hasDerivAt_entry (h.hasDerivAt_deriv_coeff hs) 0 1).const_mul I).congr_deriv ?_
  have ht := h.deriv_coeff_trace hs
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul,
    ht, piiiA₁, piiiY, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination (2 * s⁻¹ * deriv (C 1) s 0 0) * I_sq

/-- `s (Ψ₁)₁₁'' = -i (Ψ₁)₂₁' + 2 (Ψ₁)₁₁ y`. -/
theorem hasDerivAt_deriv_coeff_apply (hs : s ∈ U) : HasDerivAt (fun s ↦ deriv (C 1) s 0 0)
    (s⁻¹ * (-I * deriv (C 1) s 1 0 + 2 * C 1 s 0 0 * piiiY C s)) s := by
  refine (hasDerivAt_entry (h.hasDerivAt_deriv_coeff hs) 0 0).congr_deriv ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul,
    piiiA₁, piiiY, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- **The Painlevé III (D₇) equation.** -/
theorem painleveIII (hs : s ∈ U) (hy : piiiY C s ≠ 0) : HasDerivAt (deriv (piiiY C))
    (deriv (piiiY C) s ^ 2 / piiiY C s - deriv (piiiY C) s / s + 2 * piiiY C s ^ 2 / s -
      β / s ^ 2 - 1 / (s ^ 2 * piiiY C s)) s := by
  have h0 := h.ne_zero s hs
  obtain ⟨i1, i2⟩ := h.invariants hs
  have h1 := h.hasDerivAt_y hs
  have h2 : deriv (piiiY C) =ᶠ[𝓝 s]
      fun s ↦ s⁻¹ * (2 * (piiiA₁ C s 0 0 * piiiY C s) - 2 * deriv (C 1) s 0 0) := by
    filter_upwards [h.mem_nhds hs] with t ht
    rw [(h.hasDerivAt_y ht).deriv]; ring
  have h3 := (hasDerivAt_inv h0).mul ((((h.hasDerivAt_a₁ hs).mul h1).const_mul 2).sub
    ((h.hasDerivAt_deriv_coeff_apply hs).const_mul 2))
  refine (h3.congr_of_eventuallyEq h2).congr_deriv ?_
  rw [h1.deriv]
  simp only [Pi.sub_apply, Pi.mul_apply]
  set y := piiiY C s
  field_simp
  linear_combination 2 * y * i2 - 4 * i1

/-- **The canonical form.** `w(t) = t y(t²)` satisfies the Painlevé III equation with the parameters
`(8, -4β, 0, -4)`. -/
theorem painleveIII_canonical {t : ℂ} (ht : t ^ 2 ∈ U) (hy : piiiY C (t ^ 2) ≠ 0) :
    HasDerivAt (deriv fun t ↦ t * piiiY C (t ^ 2))
      (deriv (fun t ↦ t * piiiY C (t ^ 2)) t ^ 2 / (t * piiiY C (t ^ 2)) -
        deriv (fun t ↦ t * piiiY C (t ^ 2)) t / t +
        (8 * (t * piiiY C (t ^ 2)) ^ 2 - 4 * β) / t - 4 / (t * piiiY C (t ^ 2))) t := by
  have h0 : t ≠ 0 := fun e ↦ h.ne_zero _ ht (by rw [e]; ring)
  have hsq : ∀ t : ℂ, HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  have h1 : ∀ᶠ u in 𝓝 t, u ^ 2 ∈ U := (hsq t).continuousAt.eventually_mem (h.isOpen.mem_nhds ht)
  have h2 : ∀ u : ℂ, u ^ 2 ∈ U → HasDerivAt (fun t ↦ t * piiiY C (t ^ 2))
      (piiiY C (u ^ 2) + 2 * (u ^ 2 * deriv (piiiY C) (u ^ 2))) u := fun u hu ↦ by
    have h3 := (h.hasDerivAt_y hu).differentiableAt.hasDerivAt
    refine ((hasDerivAt_id' u).mul
      (HasDerivAt.comp (h := fun t : ℂ ↦ t ^ 2) u h3 (hsq u))).congr_deriv ?_
    simp only [Function.comp_apply]; ring
  have h3 := (h.hasDerivAt_y ht).differentiableAt.hasDerivAt
  have h4 := h.painleveIII ht hy
  have h5 := (HasDerivAt.comp (h := fun t : ℂ ↦ t ^ 2) t h3 (hsq t)).add
    (((hsq t).mul (HasDerivAt.comp (h := fun t : ℂ ↦ t ^ 2) t h4 (hsq t))).const_mul 2)
  refine (h5.congr_of_eventuallyEq (h1.mono fun u hu ↦ (h2 u hu).deriv)).congr_deriv ?_
  rw [(h2 t ht).deriv]
  simp only [Function.comp_apply]
  field_simp
  ring

end Compatibility

end IsPIIIFamily

end RiemannHilbert
