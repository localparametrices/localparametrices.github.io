module

public import LocalParametrices.Model.GeneralMeijerOrigin

/-!
# Chapter 16: estimates at infinity

* `meijerMode_sheet`: the entries of the Wronskian matrix in terms of the normalized functions in
  the variable `t = ξ k ζ ^ (1 / q)`, which stays off the negative axis.
* `meijer_formal`: the partial sums of the expansions form the matrix
  `(C₀ + C₁ / ζ + C₂ / ζ²) P₀ L₀`.
* `exists_meijer_sheet_bounds`: the error of this approximation in the sector `Ω₁`, uniformly up to
  the negative axis.
* `norm_exp_phase_two`, `norm_exp_phase_zero`: in the sectors `Ω₂` and `Ω₃` one exponential is
  larger than the others.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {r : ℕ}

/-! ### The variable `ζ ^ (1 / q)` -/

/-- The root `ζ ^ (1 / q)`. -/
noncomputable def qRoot (r : ℕ) (ζ : ℂ) : ℂ := ζ ^ (1 / (r + 1) : ℂ)

theorem natCast_add_one_ne_zero' (r : ℕ) : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast r.succ_ne_zero

theorem qRoot_pow (r : ℕ) (ζ : ℂ) : qRoot r ζ ^ (r + 1) = ζ := by
  rw [qRoot, ← cpow_nat_mul]
  push_cast
  rw [mul_one_div_cancel (natCast_add_one_ne_zero' r), cpow_one]

theorem qRoot_ne_zero {ζ : ℂ} (h : ζ ≠ 0) : qRoot r ζ ≠ 0 := fun h0 ↦ h (by
  rw [← qRoot_pow r ζ, h0, zero_pow r.succ_ne_zero])

theorem norm_qRoot_pow (r : ℕ) (ζ : ℂ) : ‖qRoot r ζ‖ ^ (r + 1) = ‖ζ‖ := by
  rw [← norm_pow, qRoot_pow]

theorem qRoot_eq {ζ : ℂ} (h : ζ ≠ 0) : qRoot r ζ = exp (log ζ / (r + 1)) := by
  rw [qRoot, cpow_def_of_ne_zero h]; congr 1; ring

/-- The saddle point `t k = ξ k ζ ^ (1 / q)`. -/
theorem meijerXi_mul_qRoot {ζ : ℂ} (h : ζ ≠ 0) (k : ℕ) : meijerXi r k * qRoot r ζ =
    exp ((log ζ + I * π * (2 * k - r)) / (r + 1)) := by
  rw [qRoot_eq h, meijerXi, ← exp_add]; congr 1; ring

/-- The argument of the saddle point. -/
noncomputable def meijerArg (r k : ℕ) (ζ : ℂ) : ℝ := (arg ζ + π * (2 * k - r)) / (r + 1)

theorem meijerArg_im (k : ℕ) (ζ : ℂ) :
    ((log ζ + I * π * (2 * k - r)) / (r + 1)).im = meijerArg r k ζ := by
  have h1 : (log ζ + I * π * (2 * k - r)) / (r + 1) =
      ((Real.log ‖ζ‖ / (r + 1) : ℝ) : ℂ) + (meijerArg r k ζ : ℝ) * I := by
    rw [log, meijerArg]; push_cast; ring
  rw [h1, add_im, ofReal_im, im_ofReal_mul, I_im]; ring

theorem abs_meijerArg_lt {k : ℕ} (hk : k ≤ r) {ζ : ℂ} (h : arg ζ ≠ π) :
    |meijerArg r k ζ| < π := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hπ := Real.pi_pos
  have h1 := neg_pi_lt_arg ζ
  have h2 := lt_of_le_of_ne (arg_le_pi ζ) h
  have h3 : (k : ℝ) ≤ r := by exact_mod_cast hk
  have h4 : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [meijerArg, abs_lt, lt_div_iff₀ hr, div_lt_iff₀ hr]
  constructor <;> nlinarith

theorem log_meijerXi_mul_qRoot {ζ : ℂ} (h0 : ζ ≠ 0) (h : arg ζ ≠ π) {k : ℕ} (hk : k ≤ r) :
    log (meijerXi r k * qRoot r ζ) = (log ζ + I * π * (2 * k - r)) / (r + 1) := by
  have h1 := abs_lt.1 (abs_meijerArg_lt hk h)
  rw [meijerXi_mul_qRoot h0, log_exp]
  · rw [meijerArg_im]; exact h1.1
  · rw [meijerArg_im]; exact h1.2.le

theorem meijerXi_mul_qRoot_mem {ζ : ℂ} (h0 : ζ ≠ 0) (h : arg ζ ≠ π) {k : ℕ} (hk : k ≤ r) :
    meijerXi r k * qRoot r ζ ∈ slitPlane := by
  refine mem_slitPlane_of_arg ?_ ?_
  · rw [meijerXi_mul_qRoot h0]; exact exp_ne_zero _
  · rw [← log_im, log_meijerXi_mul_qRoot h0 h hk, meijerArg_im]
    exact (abs_lt.1 (abs_meijerArg_lt hk h)).2.ne

theorem norm_meijerXi_mul_qRoot (k : ℕ) (ζ : ℂ) : ‖meijerXi r k * qRoot r ζ‖ = ‖qRoot r ζ‖ := by
  rw [norm_mul, norm_meijerXi, one_mul]

/-- The power `ζ ^ (-r / (2 q))`. -/
noncomputable def meijerPref (r : ℕ) (ζ : ℂ) : ℂ := ζ ^ (-(r / (2 * (r + 1))) : ℂ)

theorem meijerPref_ne_zero {ζ : ℂ} (h : ζ ≠ 0) : meijerPref r ζ ≠ 0 := by
  rw [meijerPref, cpow_def_of_ne_zero h]; exact exp_ne_zero _

theorem meijerP0_apply {ζ : ℂ} (h : ζ ≠ 0) (j : Fin (r + 1)) :
    ζ ^ ((2 * (j : ℕ) - r) / (2 * (r + 1)) : ℂ) = meijerPref r ζ * qRoot r ζ ^ (j : ℕ) := by
  have h1 := natCast_add_one_ne_zero' r
  rw [meijerPref, qRoot_eq h, cpow_def_of_ne_zero h, cpow_def_of_ne_zero h, ← exp_natCast_mul,
    ← exp_add]
  congr 1; field_simp; ring

/-! ### The entries of the Wronskian matrix -/

/-- The number `w k = -i ξ k ζ ^ (1 / q)`. -/
noncomputable def meijerw (r k : ℕ) (ζ : ℂ) : ℂ := -I * (meijerXi r k * qRoot r ζ)

theorem meijerw_ne_zero {ζ : ℂ} (h : ζ ≠ 0) (k : ℕ) : meijerw r k ζ ≠ 0 :=
  mul_ne_zero (neg_ne_zero.2 I_ne_zero) (by rw [meijerXi_mul_qRoot h]; exact exp_ne_zero _)

theorem I_mul_meijerw (k : ℕ) (ζ : ℂ) : I * meijerw r k ζ = meijerXi r k * qRoot r ζ := by
  rw [meijerw]; linear_combination (-(meijerXi r k * qRoot r ζ)) * I_sq

theorem norm_meijerw (k : ℕ) (ζ : ℂ) : ‖meijerw r k ζ‖ = ‖qRoot r ζ‖ := by
  rw [meijerw, norm_mul, norm_neg, norm_I, one_mul, norm_meijerXi_mul_qRoot]

theorem iteratedDeriv_meijerSheet (b : Fin (r + 1) → ℝ) (k j : ℕ) (ℓ : ℂ) :
    iteratedDeriv j (meijerSheet b k) ℓ = exp (-(I * π * (2 * k - r) * meijerShift b)) *
      iteratedDeriv j (meijerG b Finset.univ) (ℓ + I * π * (2 * k - r)) := by
  have h1 : meijerSheet b k = fun ℓ ↦ exp (-(I * π * (2 * k - r) * meijerShift b)) *
    (fun ℓ ↦ meijerG b Finset.univ (ℓ + I * π * (2 * k - r))) ℓ := rfl
  rw [h1, iteratedDeriv_const_mul_field, iteratedDeriv_comp_add_const]

/-- **The entries in terms of the normalized functions.** -/
theorem meijerFrame_sheet (b : Fin (r + 1) → ℝ) {ζ : ℂ} (h0 : ζ ≠ 0) (h : arg ζ ≠ π)
    (j k : Fin (r + 1)) : meijerW b 1 (log ζ) j k * exp (-meijerPhase r k ζ) =
      ((√(2 * π) : ℂ) ^ r)⁻¹ * (meijerPref r ζ * meijerw r k ζ ^ (j : ℕ) *
        meijerMode b j (meijerXi r k * qRoot r ζ)) := by
  have hk := Nat.lt_succ_iff.1 k.isLt
  have hr := natCast_add_one_ne_zero' r
  set t := meijerXi r k * qRoot r ζ with ht
  have ht0 : t ≠ 0 := by rw [ht, meijerXi_mul_qRoot h0]; exact exp_ne_zero _
  have h1 : (r + 1) * log t = log ζ + I * π * (2 * (k : ℕ) - r) := by
    rw [ht, log_meijerXi_mul_qRoot h0 h hk]; field_simp
  have h2 : (meijerGamma b : ℂ) = (r + 1) * meijerShift b := by
    rw [meijerShift]; push_cast; field_simp
  have h3 : meijerPhase r k ζ = -((r + 1) * t) := by rw [meijerPhase, ht, qRoot]; ring
  have h4 : meijerPref r ζ = exp (meijerSigma b * log ζ) * exp (meijerShift b * log ζ) := by
    have h5 := congrArg (ofReal : ℝ → ℂ) (meijerSigma_eq b)
    push_cast at h5
    rw [meijerPref, cpow_def_of_ne_zero h0, ← exp_add, h5]; congr 1; ring
  have h5 : meijerw r k ζ ^ (j : ℕ) * (-t)⁻¹ ^ (j : ℕ) = I ^ (j : ℕ) := by
    rw [← mul_pow]; congr 1
    rw [meijerw, ← ht, inv_neg]; field_simp
  have h6 : exp ((r + 1) * t - meijerGamma b * log t) = exp ((r + 1) * t) *
      (exp (-(I * π * (2 * (k : ℕ) - r) * meijerShift b)) * exp (-(meijerShift b * log ζ))) := by
    rw [← exp_add, ← exp_add]; congr 1
    rw [h2]; linear_combination -(meijerShift b : ℂ) * h1
  have h7 : exp (meijerShift b * log ζ) * exp (-(meijerShift b * log ζ)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  change ((√(2 * π) : ℂ) ^ r)⁻¹ * I ^ (j : ℕ) * exp (meijerSigma b * log ζ) *
    iteratedDeriv j (meijerSheet b k) (log ζ) * _ = _
  rw [iteratedDeriv_meijerSheet, h3, neg_neg, meijerMode, Fintype.card_fin]
  push_cast
  rw [h6, h1, h4, ← h5]
  linear_combination (-(((√(2 * π) : ℂ) ^ r)⁻¹ * meijerw r k ζ ^ (j : ℕ) * (-t)⁻¹ ^ (j : ℕ) *
    exp (meijerSigma b * log ζ) * exp (-(I * π * (2 * (k : ℕ) - r) * meijerShift b)) *
    iteratedDeriv j (meijerG b Finset.univ) (log ζ + I * π * (2 * (k : ℕ) - r)) *
    exp ((r + 1) * t))) * h7

/-! ### The formal expansion -/

theorem meijerw_pow {ζ : ℂ} (k : ℕ) :
    (-1) ^ r * I ^ (r + 1) * meijerw r k ζ ^ (r + 1) = ζ := by
  have hr := natCast_add_one_ne_zero' r
  have h1 : meijerXi r k ^ (r + 1) = (-1) ^ r := by
    rw [meijerXi, ← exp_natCast_mul]
    have : ((r + 1 : ℕ) : ℂ) * (I * π * (2 * k - r) / (r + 1)) =
        k * (2 * π * I) + -(r * (π * I)) := by push_cast; field_simp; ring
    rw [this, exp_add, exp_neg, exp_natCast_mul, exp_natCast_mul, exp_two_pi_mul_I, one_pow,
      one_mul, exp_pi_mul_I, ← inv_pow]
    norm_num
  rw [meijerw, mul_pow, mul_pow, h1, qRoot_pow]
  have h2 : I ^ (r + 1) * (-I) ^ (r + 1) = 1 := by rw [← mul_pow]; simp
  have h3 : ((-1 : ℂ) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
  linear_combination ζ * ((-1 : ℂ) ^ r * (-1) ^ r) * h2 + ζ * h3

theorem meijer_formal_scalar (b : Fin (r + 1) → ℝ) {ζ w : ℂ} (hw : w ≠ 0)
    (h : (-1) ^ r * I ^ (r + 1) * w ^ (r + 1) = ζ) (j : Fin (r + 1)) :
    w ^ (j : ℕ) * cyclicSum r (meijerGamma b) (meijerCoeff b) (j + 2 * (r + 1) + 1) j (I * w) =
      ∑ l : Fin (r + 1), (meijerC b 0 + ζ⁻¹ • meijerC b 1 + ζ⁻¹ ^ 2 • meijerC b 2) j l *
        w ^ (l : ℕ) := by
  have hj := Nat.lt_succ_iff.1 j.isLt
  obtain ⟨κ, hκd⟩ : ∃ κ : ℂ, κ = (-1) ^ r * I ^ (r + 1) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = r + 1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (j : ℕ) + 2 * (r + 1) := ⟨_, rfl⟩
  rw [← hκd, ← hq] at h
  have hκ : κ ≠ 0 := hκd ▸ mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (pow_ne_zero _ I_ne_zero)
  have hκw : κ * ζ⁻¹ = w⁻¹ ^ q := by rw [← h, mul_inv, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul,
    inv_pow]
  -- the summand, in terms of the distance to the last term
  set g : ℕ → ℂ := fun p ↦ if p ≤ M then
    (-I) ^ (M - p) * meijerQ b j (M - p) * (w ^ p * w⁻¹ ^ (2 * q)) else 0
  have h1 : w ^ (j : ℕ) * cyclicSum r (meijerGamma b) (meijerCoeff b) (M + 1) j (I * w) =
      ∑ p ∈ Finset.range (3 * q), g p := by
    have h2 : Finset.range (M + 1) ⊆ Finset.range (3 * q) :=
      Finset.range_subset_range.2 (by omega)
    rw [← Finset.sum_subset h2 fun p _ hp ↦ ite_eq_right (by simpa using hp), cyclicSum,
      ← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' : p ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    have e1 : M + 1 - 1 - p = M - p := by omega
    have e2 : (I * w)⁻¹ ^ (M - p) = (-I) ^ (M - p) * w⁻¹ ^ (M - p) := by
      rw [mul_inv, inv_I, mul_pow]
    have e3 : w ^ (j : ℕ) * w⁻¹ ^ (M - p) = w ^ p * w⁻¹ ^ (2 * q) := by
      have e4 : M - p + p = j + 2 * q := by omega
      have e5 : w ^ p * w⁻¹ ^ p = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw, one_pow]
      have e6 : w ^ (j : ℕ) * w⁻¹ ^ (j : ℕ) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw, one_pow]
      have e7 : w⁻¹ ^ (M - p) * w⁻¹ ^ p = w⁻¹ ^ (j : ℕ) * w⁻¹ ^ (2 * q) := by
        rw [← pow_add, ← pow_add, e4]
      linear_combination (-(w ^ (j : ℕ) * w⁻¹ ^ (M - p))) * e5 + w ^ (j : ℕ) * w ^ p * e7 +
        w ^ p * w⁻¹ ^ (2 * q) * e6
    rw [ite_eq_left hp', e1, e2, ← e3, meijerQ]; ring
  have h2 : ∀ m ≤ 2, ∀ l : Fin (r + 1), ζ⁻¹ ^ m * meijerC b m j l * w ^ (l : ℕ) =
      g (q * (2 - m) + l) := by
    intro m hm l
    have hl := l.isLt
    have e0 : M - (q * (2 - m) + l) = j + q * m - l := by
      interval_cases m <;> omega
    have e1 : (l : ℕ) ≤ j + q * m ↔ q * (2 - m) + l ≤ M := by
      interval_cases m <;> omega
    simp only [g, meijerC, Matrix.of_apply, e0, ← e1, ← hκd]
    simp only [← hq]
    split_ifs
    · have e2 : ζ⁻¹ ^ m * κ ^ m = w⁻¹ ^ (q * m) := by
        rw [← mul_pow, mul_comm, hκw, pow_mul]
      have e3 : w ^ (q * (2 - m) + l) * w⁻¹ ^ (2 * q) = w ^ (l : ℕ) * w⁻¹ ^ (q * m) := by
        have e4 : 2 * q = q * (2 - m) + q * m := by
          interval_cases m <;> omega
        have e5 : w ^ (q * (2 - m)) * w⁻¹ ^ (q * (2 - m)) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hw, one_pow]
        rw [e4, pow_add, pow_add]
        linear_combination w ^ (l : ℕ) * w⁻¹ ^ (q * m) * e5
      rw [e3]
      linear_combination (-I) ^ (j + q * m - l) * meijerQ b j (j + q * m - l) * w ^ (l : ℕ) * e2
    · ring
  have h3 : 3 * q = (r + 1) + ((r + 1) + (r + 1)) := by omega
  rw [← hM, h1, h3, Finset.sum_range_add g (r + 1) (r + 1 + (r + 1)),
    Finset.sum_range_add (fun x ↦ g (r + 1 + x)) (r + 1) (r + 1), ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range (fun x ↦ g (r + 1 + x)),
    ← Fin.sum_univ_eq_sum_range (fun x ↦ g (r + 1 + (r + 1 + x))), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have a0 := h2 0 (by omega) l
  have a1 := h2 1 (by omega) l
  have a2 := h2 2 le_rfl l
  have c0 : q * (2 - 0) + (l : ℕ) = r + 1 + (r + 1 + l) := by omega
  have c1 : q * (2 - 1) + (l : ℕ) = r + 1 + l := by omega
  have c2 : q * (2 - 2) + (l : ℕ) = l := by omega
  rw [c0] at a0
  rw [c1] at a1
  rw [c2] at a2
  rw [← a0, ← a1, ← a2]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The formal expansion.** -/
theorem meijer_formal (b : Fin (r + 1) → ℝ) {ζ : ℂ} (h : ζ ≠ 0) (j k : Fin (r + 1)) :
    ((meijerC b 0 + ζ⁻¹ • meijerC b 1 + ζ⁻¹ ^ 2 • meijerC b 2) *
      (meijerP0 r ζ * meijerL0 r)) j k = (√(r + 1) : ℂ)⁻¹ * (meijerPref r ζ *
        (meijerw r k ζ ^ (j : ℕ) * cyclicSum r (meijerGamma b) (meijerCoeff b)
          (j + 2 * (r + 1) + 1) j (meijerXi r k * qRoot r ζ))) := by
  rw [← I_mul_meijerw, meijer_formal_scalar b (meijerw_ne_zero h k) (meijerw_pow k) j,
    Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : (meijerP0 r ζ * meijerL0 r) l k =
      (√(r + 1) : ℂ)⁻¹ * meijerPref r ζ * meijerw r k ζ ^ (l : ℕ) := by
    rw [meijerP0, Matrix.diagonal_mul, meijerP0_apply h, meijerL0, Matrix.of_apply, meijerw,
      ← mul_assoc (-I), mul_pow (-I * meijerXi r k)]
    ring
  rw [h1]; ring

/-! ### Estimates -/

/-- The normalized functions are close to their partial sums, and bounded. -/
theorem exists_meijerMode_bounds (hr : 0 < r) (b : Fin (r + 1) → ℝ) (j : Fin (r + 1)) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ t ∈ slitPlane, R ≤ ‖t‖ →
      ‖meijerMode b j t - meijerConst (r + 1) * cyclicSum r (meijerGamma b) (meijerCoeff b)
        (j + 2 * (r + 1) + 1) j t‖ ≤ C / ‖t‖ ^ ((j : ℕ) + 2 * (r + 1)) ∧
      ‖meijerMode b j t‖ ≤ C := by
  set N := (j : ℕ) + 2 * (r + 1) + 1
  obtain ⟨C, R, hC, h1⟩ := exists_norm_meijerMode_sub_le (Fintype.card_fin (r + 1)) hr b
    (N := N) (by omega)
  set S := ∑ n ∈ Finset.range N, ‖cyclicQ r (meijerGamma b) (meijerCoeff b) n j‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨C + ‖(meijerConst (r + 1) : ℂ)‖ * S, max R 1, by positivity, le_max_right _ _,
    fun t ht htR ↦ ?_⟩
  have h2 := h1 t ht ((le_max_left _ _).trans htR) j (Nat.lt_succ_iff.1 j.isLt)
  have ht1 : 1 ≤ ‖t‖ := (le_max_right _ _).trans htR
  have h3 : 0 ≤ ‖(meijerConst (r + 1) : ℂ)‖ * S := by positivity
  have h4 : ‖cyclicSum r (meijerGamma b) (meijerCoeff b) N j t‖ ≤ S := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, norm_pow, norm_inv]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht1))
  constructor
  · refine h2.trans ?_
    have h5 : ‖t‖ ^ ((j : ℕ) + 2 * (r + 1)) ≤ ‖t‖ ^ N := pow_le_pow_right₀ ht1 (Nat.le_succ _)
    gcongr
    linarith
  · have h5 : C / ‖t‖ ^ N ≤ C := div_le_self hC (one_le_pow₀ ht1)
    have h6 := norm_add_le (meijerMode b j t - meijerConst (r + 1) *
      cyclicSum r (meijerGamma b) (meijerCoeff b) N j t) (meijerConst (r + 1) *
      cyclicSum r (meijerGamma b) (meijerCoeff b) N j t)
    rw [sub_add_cancel, norm_mul] at h6
    have h7 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (meijerConst (r + 1) : ℂ))
    linarith

/-- The matrix `(C₀ + C₁ / ζ + C₂ / ζ²) P₀ L₀`. -/
noncomputable def meijerFormal (b : Fin (r + 1) → ℝ) (ζ : ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  (meijerC b 0 + ζ⁻¹ • meijerC b 1 + ζ⁻¹ ^ 2 • meijerC b 2) * (meijerP0 r ζ * meijerL0 r)

theorem meijerConst_mul (r : ℕ) :
    ((√(2 * π) : ℂ) ^ r)⁻¹ * meijerConst (r + 1) = (√(r + 1) : ℂ)⁻¹ := by
  have h : (√(2 * π) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < 2 * π)).ne'
  rw [meijerConst, Nat.add_sub_cancel]
  push_cast
  field_simp

theorem exists_meijer_sheet_bounds (hr : 0 < r) (b : Fin (r + 1) → ℝ) :
    ∃ K R : ℝ, 0 ≤ K ∧ 1 ≤ R ∧ ∀ ζ : ℂ, ζ ≠ 0 → arg ζ ≠ π → R ≤ ‖qRoot r ζ‖ →
      ∀ j k : Fin (r + 1),
      ‖meijerW b 1 (log ζ) j k * exp (-meijerPhase r k ζ) - meijerFormal b ζ j k‖ ≤
        K * (‖meijerPref r ζ‖ * (‖qRoot r ζ‖ ^ (2 * (r + 1)))⁻¹) ∧
      ‖meijerW b 1 (log ζ) j k * exp (-meijerPhase r k ζ)‖ ≤
        K * (‖meijerPref r ζ‖ * ‖qRoot r ζ‖ ^ r) := by
  choose C R hC hR h1 using exists_meijerMode_bounds hr b
  set n₀ := ‖((√(2 * π) : ℂ) ^ r)⁻¹‖
  have hsum : ∀ j, C j ≤ ∑ j, C j := fun j ↦
    Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ j)
  have hsum' : ∀ j, R j ≤ ∑ j, R j := fun j ↦
    Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (hR j)) (Finset.mem_univ j)
  refine ⟨n₀ * ∑ j, C j, ∑ j, R j, mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦ hC j),
    (hR 0).trans (hsum' 0), fun ζ h0 hπ hζ j k ↦ ?_⟩
  have hk := Nat.lt_succ_iff.1 k.isLt
  have hj := Nat.lt_succ_iff.1 j.isLt
  set t := meijerXi r k * qRoot r ζ with ht
  have htn : ‖t‖ = ‖qRoot r ζ‖ := norm_meijerXi_mul_qRoot _ _
  obtain ⟨h2, h3⟩ := h1 j t (meijerXi_mul_qRoot_mem h0 hπ hk) (htn ▸ (hsum' j).trans hζ)
  have hx : 1 ≤ ‖qRoot r ζ‖ := (hR j).trans ((hsum' j).trans hζ)
  have hx0 : 0 < ‖qRoot r ζ‖ := by linarith
  rw [htn] at h2
  rw [meijerFrame_sheet b h0 hπ]
  constructor
  · have h4 : ((√(2 * π) : ℂ) ^ r)⁻¹ * (meijerPref r ζ * meijerw r k ζ ^ (j : ℕ) *
        meijerMode b j t) - meijerFormal b ζ j k = ((√(2 * π) : ℂ) ^ r)⁻¹ * (meijerPref r ζ *
        meijerw r k ζ ^ (j : ℕ) * (meijerMode b j t - meijerConst (r + 1) *
          cyclicSum r (meijerGamma b) (meijerCoeff b) (j + 2 * (r + 1) + 1) j t)) := by
      rw [meijerFormal, meijer_formal b h0, ← meijerConst_mul]; ring
    rw [h4, norm_mul, norm_mul, norm_mul, norm_pow, norm_meijerw]
    calc _ ≤ n₀ * (‖meijerPref r ζ‖ * ‖qRoot r ζ‖ ^ (j : ℕ) *
          (C j / ‖qRoot r ζ‖ ^ ((j : ℕ) + 2 * (r + 1)))) := by gcongr
      _ = n₀ * C j * (‖meijerPref r ζ‖ * (‖qRoot r ζ‖ ^ (2 * (r + 1)))⁻¹) := by
        rw [pow_add]; field_simp
      _ ≤ _ := by gcongr; exact hsum j
  · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_meijerw]
    calc _ ≤ n₀ * (‖meijerPref r ζ‖ * ‖qRoot r ζ‖ ^ r * ∑ j, C j) := by
          gcongr
          exact h3.trans (hsum j)
      _ = _ := by ring

/-! ### Dominance -/

theorem sin_le_sin_of_mem {δ x : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ x) (h2 : x ≤ π - δ) :
    Real.sin δ ≤ Real.sin x := by
  rcases le_total x (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

theorem re_meijerPhase (k : ℕ) {ζ : ℂ} (h : ζ ≠ 0) :
    (meijerPhase r k ζ).re = -((r + 1) * ‖qRoot r ζ‖ * Real.cos (meijerArg r k ζ)) := by
  have h1 : meijerXi r k * qRoot r ζ =
      (‖qRoot r ζ‖ : ℂ) * exp ((meijerArg r k ζ : ℝ) * I) := by
    have h2 := norm_mul_exp_arg_mul_I (exp ((log ζ + I * π * (2 * k - r)) / (r + 1)))
    have h3 : exp ((log ζ + I * π * (2 * k - r)) / (r + 1)) =
        ‖exp ((log ζ + I * π * (2 * k - r)) / (r + 1))‖ * exp ((meijerArg r k ζ : ℝ) * I) := by
      rw [norm_exp, ofReal_exp, ← exp_add, ← meijerArg_im, re_add_im]
    rw [← meijerXi_mul_qRoot h, norm_meijerXi_mul_qRoot] at h3
    exact h3
  have h2 : meijerPhase r k ζ =
      ((-((r + 1) * ‖qRoot r ζ‖) : ℝ) : ℂ) * exp ((meijerArg r k ζ : ℝ) * I) := by
    rw [meijerPhase, mul_assoc, ← qRoot, h1]; push_cast; ring
  rw [h2, re_ofReal_mul, exp_ofReal_mul_I_re]; ring

/-- The constant in the exponential bound. -/
noncomputable def meijerGap (r : ℕ) (φ : ℝ) : ℝ := 2 * (r + 1) * Real.sin (φ / (r + 1)) ^ 2

theorem meijerGap_pos (hr : 0 < r) {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) : 0 < meijerGap r φ := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have : 0 < Real.sin (φ / (r + 1)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ (by positivity)).2 ?_)
    nlinarith [Real.pi_pos]
  rw [meijerGap]; positivity

theorem norm_exp_phase_le {φ : ℝ} (h0 : 0 < φ) {ζ : ℂ} (hζ : ζ ≠ 0) {k l : ℕ}
    (h1 : φ / (r + 1) ≤ (meijerArg r l ζ + meijerArg r k ζ) / 2)
    (h1' : (meijerArg r l ζ + meijerArg r k ζ) / 2 ≤ π - φ / (r + 1))
    (h2 : φ / (r + 1) ≤ (meijerArg r l ζ - meijerArg r k ζ) / 2)
    (h2' : (meijerArg r l ζ - meijerArg r k ζ) / 2 ≤ π - φ / (r + 1)) :
    ‖exp (meijerPhase r k ζ - meijerPhase r l ζ)‖ ≤
      Real.exp (-(meijerGap r φ * ‖qRoot r ζ‖)) := by
  have hδ : 0 ≤ φ / (r + 1) := by positivity
  have h3 := sin_le_sin_of_mem hδ h1 h1'
  have h4 := sin_le_sin_of_mem hδ h2 h2'
  have h5 : 0 ≤ Real.sin (φ / (r + 1)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ (by linarith)
  rw [norm_exp, sub_re, re_meijerPhase k hζ, re_meijerPhase l hζ]
  refine Real.exp_le_exp.2 ?_
  have h6 : Real.cos (meijerArg r k ζ) - Real.cos (meijerArg r l ζ) =
      2 * (Real.sin ((meijerArg r l ζ + meijerArg r k ζ) / 2) *
        Real.sin ((meijerArg r l ζ - meijerArg r k ζ) / 2)) := by
    rw [Real.cos_sub_cos, add_comm (meijerArg r k ζ)]
    have : (meijerArg r k ζ - meijerArg r l ζ) / 2 =
        -((meijerArg r l ζ - meijerArg r k ζ) / 2) := by ring
    rw [this, Real.sin_neg]; ring
  have h7 : Real.sin (φ / (r + 1)) ^ 2 ≤ Real.sin ((meijerArg r l ζ + meijerArg r k ζ) / 2) *
      Real.sin ((meijerArg r l ζ - meijerArg r k ζ) / 2) := by
    rw [sq]; exact mul_le_mul h3 h4 h5 (h5.trans h3)
  have h8 : 0 ≤ (r + 1) * ‖qRoot r ζ‖ * 2 := by positivity
  have h9 := mul_le_mul_of_nonneg_left h7 h8
  rw [meijerGap]
  linear_combination h9 - (r + 1) * ‖qRoot r ζ‖ * h6

theorem norm_exp_phase_two {φ : ℝ} (h0 : 0 < φ) {ζ : ℂ} (hζ : ζ ≠ 0) (h : φ < arg ζ) {k : ℕ}
    (hk : k < r) : ‖exp (meijerPhase r k ζ - meijerPhase r r ζ)‖ ≤
      Real.exp (-(meijerGap r φ * ‖qRoot r ζ‖)) := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hkr : (k : ℝ) + 1 ≤ r := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hπ := Real.pi_pos
  have h1 := arg_le_pi ζ
  have e1 : (meijerArg r r ζ + meijerArg r k ζ) / 2 = (arg ζ + π * k) / (r + 1) := by
    rw [meijerArg, meijerArg]; ring
  have e2 : (meijerArg r r ζ - meijerArg r k ζ) / 2 = π * (r - k) / (r + 1) := by
    rw [meijerArg, meijerArg]; ring
  have e3 : π - φ / (r + 1) = (π * (r + 1) - φ) / (r + 1) := by field_simp
  refine norm_exp_phase_le h0 hζ ?_ ?_ ?_ ?_
  all_goals
    simp only [e1, e2, e3]
    refine (div_le_div_iff_of_pos_right hr).2 ?_
    nlinarith [mul_nonneg hπ.le hk0, mul_le_mul_of_nonneg_left hkr hπ.le]

theorem norm_exp_phase_zero {φ : ℝ} (h0 : 0 < φ) {ζ : ℂ} (hζ : ζ ≠ 0) (h : arg ζ < -φ) {k : ℕ}
    (hk : 0 < k) (hkr : k ≤ r) : ‖exp (meijerPhase r k ζ - meijerPhase r 0 ζ)‖ ≤
      Real.exp (-(meijerGap r φ * ‖qRoot r ζ‖)) := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hkr' : (k : ℝ) ≤ r := by exact_mod_cast hkr
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hπ := Real.pi_pos
  have h1 := neg_pi_lt_arg ζ
  -- the formula is symmetric under a change of sign of all arguments
  have hδ : 0 ≤ φ / (r + 1) := by positivity
  have e1 : (meijerArg r 0 ζ + meijerArg r k ζ) / 2 = -((-arg ζ + π * (r - k)) / (r + 1)) := by
    rw [meijerArg, meijerArg]; push_cast; ring
  have e2 : (meijerArg r 0 ζ - meijerArg r k ζ) / 2 = -(π * k / (r + 1)) := by
    rw [meijerArg, meijerArg]; push_cast; ring
  have e3 : π - φ / (r + 1) = (π * (r + 1) - φ) / (r + 1) := by field_simp
  have b1 : φ / (r + 1) ≤ (-arg ζ + π * (r - k)) / (r + 1) := by
    refine (div_le_div_iff_of_pos_right hr).2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hkr' hπ.le]
  have b1' : (-arg ζ + π * (r - k)) / (r + 1) ≤ π - φ / (r + 1) := by
    rw [e3]; refine (div_le_div_iff_of_pos_right hr).2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hk0 hπ.le]
  have b2 : φ / (r + 1) ≤ π * k / (r + 1) := by
    refine (div_le_div_iff_of_pos_right hr).2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hk0 hπ.le]
  have b2' : π * k / (r + 1) ≤ π - φ / (r + 1) := by
    rw [e3]; refine (div_le_div_iff_of_pos_right hr).2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hkr' hπ.le]
  have h3 := sin_le_sin_of_mem hδ b1 b1'
  have h4 := sin_le_sin_of_mem hδ b2 b2'
  have h5 : 0 ≤ Real.sin (φ / (r + 1)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ (by linarith)
  rw [norm_exp, sub_re, re_meijerPhase k hζ, re_meijerPhase 0 hζ]
  refine Real.exp_le_exp.2 ?_
  have h6 : Real.cos (meijerArg r k ζ) - Real.cos (meijerArg r 0 ζ) =
      2 * (Real.sin ((-arg ζ + π * (r - k)) / (r + 1)) * Real.sin (π * k / (r + 1))) := by
    rw [Real.cos_sub_cos, add_comm (meijerArg r k ζ), e1, Real.sin_neg]
    have : (meijerArg r k ζ - meijerArg r 0 ζ) / 2 = π * k / (r + 1) := by linear_combination -e2
    rw [this]; ring
  have h7 : Real.sin (φ / (r + 1)) ^ 2 ≤
      Real.sin ((-arg ζ + π * (r - k)) / (r + 1)) * Real.sin (π * k / (r + 1)) := by
    rw [sq]; exact mul_le_mul h3 h4 h5 (h5.trans h3)
  have h8 : 0 ≤ (r + 1) * ‖qRoot r ζ‖ * 2 := by positivity
  have h9 := mul_le_mul_of_nonneg_left h7 h8
  rw [meijerGap]
  linear_combination h9 - (r + 1) * ‖qRoot r ζ‖ * h6

theorem exp_neg_mul_pow_le {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (n : ℕ) :
    Real.exp (-(c * x)) ≤ n.factorial / c ^ n * (x ^ n)⁻¹ := by
  have h1 := Real.pow_div_factorial_le_exp (c * x) (by positivity) n
  have h2 : 0 < (c * x) ^ n / n.factorial := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h2 h1).trans (le_of_eq ?_)
  rw [mul_pow]; field_simp

end RiemannHilbert
