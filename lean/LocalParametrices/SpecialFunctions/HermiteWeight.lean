module

public import LocalParametrices.SpecialFunctions.CauchyTransform
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Monic Hermite polynomials and their Cauchy transforms

* `hermiteMonic n`: the monic polynomial `π_n = 2⁻ⁿ H_n`, orthogonal for the weight `exp (-s²)`. It
  is obtained by rescaling Mathlib's probabilists' polynomial `Polynomial.hermite n`.
* `integral_hermiteMonic_mul`: orthogonality, with norms `hermiteNorm n = √π n! / 2ⁿ`.
* `hermiteCauchy n`: the Cauchy transform of `π_n exp (-s²)`, with its recurrence, its derivative,
  and its expansion at infinity.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Polynomial Asymptotics Bornology
open scoped Real ComplexConjugate

/-! ### The polynomials -/

/-- The monic Hermite polynomials `π_n = 2⁻ⁿ H_n`, orthogonal for the weight `exp (-s²)`. -/
noncomputable def hermiteMonic (n : ℕ) : ℂ[X] :=
  C ((√2 : ℂ)⁻¹ ^ n) * ((Polynomial.hermite n).map (Int.castRingHom ℂ)).comp (C (√2 : ℂ) * X)

theorem sqrt_two_mul_self : (√2 : ℂ) * √2 = 2 := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem sqrt_two_ne_zero : (√2 : ℂ) ≠ 0 := by
  intro h; simpa [h] using sqrt_two_mul_self

@[simp] theorem hermiteMonic_zero : hermiteMonic 0 = 1 := by simp [hermiteMonic]

theorem hermiteMonic_succ (n : ℕ) :
    hermiteMonic (n + 1) = X * hermiteMonic n - C (1 / 2) * derivative (hermiteMonic n) := by
  have h1 : (C (√2 : ℂ)⁻¹ : ℂ[X]) * C (√2 : ℂ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ sqrt_two_ne_zero, C_1]
  have h2 : (C (1 / 2 : ℂ) : ℂ[X]) * C (√2 : ℂ) = C (√2 : ℂ)⁻¹ := by
    rw [← C_mul]; congr 1
    have := sqrt_two_ne_zero
    field_simp
    exact (pow_two _).trans sqrt_two_mul_self
  simp only [hermiteMonic, Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X,
    sub_comp, mul_comp, X_comp, ← derivative_map, derivative_mul, derivative_C, derivative_comp,
    derivative_X, pow_succ, C_mul]
  generalize ((Polynomial.hermite n).map (Int.castRingHom ℂ)).comp (C (√2 : ℂ) * X) = p
  generalize (derivative ((Polynomial.hermite n).map (Int.castRingHom ℂ))).comp
    (C (√2 : ℂ) * X) = q
  generalize (C ((√2 : ℂ)⁻¹ ^ n) : ℂ[X]) = c
  linear_combination c * X * p * h1 + c * q * h2

theorem derivative_hermiteMonic_succ (n : ℕ) :
    derivative (hermiteMonic (n + 1)) = C (n + 1 : ℂ) * hermiteMonic n := by
  induction n with
  | zero => simp [hermiteMonic_succ]
  | succ n ih =>
    rw [hermiteMonic_succ (n + 1), derivative_sub, derivative_mul, derivative_C_mul, ih,
      derivative_C_mul, derivative_X, one_mul]
    have h := hermiteMonic_succ n
    have h2 : (C (n + 1 + 1 : ℂ) : ℂ[X]) = C (n + 1 : ℂ) + 1 := by rw [C_add, C_1]
    push_cast
    rw [h2]
    linear_combination -C (n + 1 : ℂ) * h

/-- The three-term recurrence. -/
theorem hermiteMonic_add_two (n : ℕ) :
    hermiteMonic (n + 2) = X * hermiteMonic (n + 1) - C ((n + 1) / 2 : ℂ) * hermiteMonic n := by
  rw [hermiteMonic_succ (n + 1), derivative_hermiteMonic_succ, ← mul_assoc, ← C_mul]
  congr 3; ring

@[simp] theorem hermiteMonic_one : hermiteMonic 1 = X := by simp [hermiteMonic_succ]

/-- The leading coefficient is one, and the degree is `n`. -/
theorem hermiteMonic_monic (n : ℕ) : (hermiteMonic n).Monic ∧ (hermiteMonic n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (X * hermiteMonic n).Monic := monic_X.mul ih.1
    have h2 : (X * hermiteMonic n).natDegree = n + 1 := by
      rw [monic_X.natDegree_mul ih.1, natDegree_X, ih.2, add_comm]
    have h3 : (C (1 / 2 : ℂ) * derivative (hermiteMonic n)).degree <
        (X * hermiteMonic n).degree := by
      rw [degree_eq_natDegree h1.ne_zero, h2]
      rw [degree_C_mul (by norm_num)]
      refine degree_derivative_le.trans_lt ?_
      rw [degree_eq_natDegree ih.1.ne_zero, ih.2]
      exact_mod_cast n.lt_succ_self
    rw [hermiteMonic_succ]
    refine ⟨h1.sub_of_left h3, ?_⟩
    rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt h3), h2]

theorem eval_neg_hermiteMonic (n : ℕ) (ζ : ℂ) :
    (hermiteMonic n).eval (-ζ) = (-1) ^ n * (hermiteMonic n).eval ζ := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h1 h2 =>
    simp only [hermiteMonic_add_two, eval_sub, eval_mul, eval_X, eval_C, h1, h2]; ring

theorem conj_eval_hermiteMonic (n : ℕ) (ζ : ℂ) :
    conj ((hermiteMonic n).eval ζ) = (hermiteMonic n).eval (conj ζ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h1 h2 =>
    simp only [hermiteMonic_add_two, eval_sub, eval_mul, eval_X, eval_C, map_sub, map_mul, h1, h2]
    simp [map_ofNat]

/-! ### The Gaussian weight -/

/-- A polynomial times the weight `exp (-s²)`, on the real line. -/
noncomputable def polyGauss (p : ℂ[X]) (s : ℝ) : ℂ := p.eval (s : ℂ) * exp (-(s : ℂ) ^ 2)

theorem polyGauss_add (p q : ℂ[X]) (s : ℝ) :
    polyGauss (p + q) s = polyGauss p s + polyGauss q s := by simp [polyGauss, add_mul]

theorem polyGauss_C_mul (c : ℂ) (p : ℂ[X]) (s : ℝ) :
    polyGauss (C c * p) s = c * polyGauss p s := by simp [polyGauss, mul_assoc]

theorem polyGauss_X_pow_mul (j : ℕ) (p : ℂ[X]) (s : ℝ) :
    polyGauss (X ^ j * p) s = (s : ℂ) ^ j * polyGauss p s := by simp [polyGauss, mul_assoc]

theorem polyGauss_X_mul (p : ℂ[X]) (s : ℝ) :
    polyGauss (X * p) s = (s : ℂ) * polyGauss p s := by simp [polyGauss, mul_assoc]

theorem exists_polyGauss_le (p : ℂ[X]) : ∃ K : ℝ, ∀ s, ‖polyGauss p s‖ ≤ K := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨K, hK⟩ := hp
    obtain ⟨L, hL⟩ := hq
    exact ⟨K + L, fun s ↦ by
      rw [polyGauss_add]; exact (norm_add_le _ _).trans (add_le_add (hK s) (hL s))⟩
  | monomial n a =>
    refine ⟨‖a‖ * (n.factorial * Real.exp 1), fun s ↦ ?_⟩
    have h1 := Real.pow_div_factorial_le_exp |s| (abs_nonneg s) n
    rw [div_le_iff₀' (by positivity)] at h1
    have h2 : ‖exp (-(s : ℂ) ^ 2)‖ = Real.exp (-s ^ 2) := by
      rw [norm_exp]; congr 1; rw [← ofReal_pow, ← ofReal_neg, ofReal_re]
    rw [polyGauss, eval_monomial, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, h2,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
    calc |s| ^ n * Real.exp (-s ^ 2) ≤ n.factorial * Real.exp |s| * Real.exp (-s ^ 2) := by gcongr
      _ = n.factorial * Real.exp (|s| - s ^ 2) := by rw [mul_assoc, ← Real.exp_add]; rfl
      _ ≤ _ := by
        gcongr
        nlinarith [sq_abs s, sq_nonneg (|s| - 1), abs_nonneg s]

theorem hasDerivAt_polyGauss (p : ℂ[X]) (s : ℝ) :
    HasDerivAt (polyGauss p) (polyGauss (derivative p - C 2 * (X * p)) s) s := by
  have h1 : HasDerivAt (fun z : ℂ ↦ p.eval z * exp (-z ^ 2))
      (polyGauss (derivative p - C 2 * (X * p)) s) (s : ℂ) := by
    refine ((p.hasDerivAt _).mul ((hasDerivAt_pow 2 (s : ℂ)).fun_neg.cexp)).congr_deriv ?_
    simp [polyGauss]; ring
  exact h1.comp_ofReal

theorem exists_isCauchyDensity_polyGauss (p : ℂ[X]) : ∃ K, IsCauchyDensity (polyGauss p) K := by
  obtain ⟨K, hK⟩ := exists_polyGauss_le ((1 + X ^ 2) * p)
  obtain ⟨L, hL⟩ := exists_polyGauss_le (derivative p - C 2 * (X * p))
  refine ⟨max K L, fun s ↦ ?_, fun s t ↦ ?_⟩
  · have h1 : polyGauss ((1 + X ^ 2) * p) s = ((1 + s ^ 2 : ℝ) : ℂ) * polyGauss p s := by
      simp [polyGauss, mul_assoc]
    have h2 : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have h3 := hK s
    rw [h1, norm_mul, norm_real, Real.norm_of_nonneg h2.le] at h3
    rw [← div_eq_mul_inv, le_div_iff₀' h2]
    exact h3.trans (le_max_left _ _)
  · have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := polyGauss p) (C := L)
      (fun x _ ↦ (hasDerivAt_polyGauss p x).hasDerivWithinAt) (fun x _ ↦ hL x) (mem_univ t)
      (mem_univ s)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

theorem integrable_polyGauss (p : ℂ[X]) : Integrable (polyGauss p) :=
  (exists_isCauchyDensity_polyGauss p).choose_spec.integrable

/-- Integration by parts. -/
theorem integral_polyGauss_derivative (p : ℂ[X]) :
    ∫ s, polyGauss (derivative p) s = 2 * ∫ s, polyGauss (X * p) s := by
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_polyGauss p)
    (integrable_polyGauss _) (integrable_polyGauss p)
  have e : ∀ s, polyGauss (derivative p - C 2 * (X * p)) s =
      polyGauss (derivative p) s - 2 * polyGauss (X * p) s := fun s ↦ by
    simp [polyGauss, sub_mul, mul_assoc]
  simp only [e] at h
  rw [integral_sub (integrable_polyGauss _) ((integrable_polyGauss _).const_mul 2),
    integral_const_mul] at h
  exact sub_eq_zero.1 h

theorem integral_hermiteMonic_succ_mul (n : ℕ) (q : ℂ[X]) :
    ∫ s, polyGauss (hermiteMonic (n + 1) * q) s =
      1 / 2 * ∫ s, polyGauss (hermiteMonic n * derivative q) s := by
  have h := integral_polyGauss_derivative (hermiteMonic n * q)
  have e1 : ∀ s, polyGauss (derivative (hermiteMonic n * q)) s =
      polyGauss (derivative (hermiteMonic n) * q) s + polyGauss (hermiteMonic n * derivative q) s :=
    fun s ↦ by rw [derivative_mul, polyGauss_add]
  have e2 : ∀ s, polyGauss (hermiteMonic (n + 1) * q) s = polyGauss (X * (hermiteMonic n * q)) s -
      1 / 2 * polyGauss (derivative (hermiteMonic n) * q) s := fun s ↦ by
    rw [hermiteMonic_succ]
    simp only [polyGauss, eval_mul, eval_sub, eval_X, eval_C]; ring
  simp only [e1] at h
  rw [integral_add (integrable_polyGauss _) (integrable_polyGauss _)] at h
  simp only [e2]
  rw [integral_sub (integrable_polyGauss _) ((integrable_polyGauss _).const_mul _),
    integral_const_mul]
  linear_combination -h / 2

/-- Integrating against `π_n` means differentiating `n` times. -/
theorem integral_hermiteMonic_mul_eq (n : ℕ) (q : ℂ[X]) :
    ∫ s, polyGauss (hermiteMonic n * q) s =
      (1 / 2) ^ n * ∫ s, polyGauss (derivative^[n] q) s := by
  induction n generalizing q with
  | zero => simp
  | succ n ih => rw [integral_hermiteMonic_succ_mul, ih, Function.iterate_succ_apply]; ring

theorem integral_polyGauss_one : ∫ s, polyGauss 1 s = (√π : ℂ) := by
  have h := integral_gaussian 1
  rw [div_one] at h
  rw [← h, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp [polyGauss]

theorem integral_polyGauss_X : ∫ s, polyGauss X s = 0 := by
  have h := integral_polyGauss_derivative 1
  simpa [polyGauss] using h

theorem integral_polyGauss_X_sq : ∫ s, polyGauss (X ^ 2) s = (√π : ℂ) / 2 := by
  have h := integral_polyGauss_derivative X
  rw [derivative_X, integral_polyGauss_one, ← pow_two] at h
  linear_combination -h / 2

/-- The squared norms `h_n = √π n! / 2ⁿ`. -/
noncomputable def hermiteNorm (n : ℕ) : ℂ := (√π : ℂ) * n.factorial / 2 ^ n

theorem hermiteNorm_ne_zero (n : ℕ) : hermiteNorm n ≠ 0 := by
  have h1 : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  exact div_ne_zero (mul_ne_zero h1 h2) (by positivity)

theorem hermiteNorm_succ (n : ℕ) : hermiteNorm (n + 1) = (n + 1) / 2 * hermiteNorm n := by
  rw [hermiteNorm, hermiteNorm, Nat.factorial_succ]; push_cast; field_simp; ring

/-- The moments of `π_n exp (-s²)`. -/
theorem integral_pow_mul_hermiteMonic (n j : ℕ) :
    ∫ s : ℝ, (s : ℂ) ^ j * polyGauss (hermiteMonic n) s =
      (1 / 2) ^ n * (j.descFactorial n * ∫ s, polyGauss (X ^ (j - n)) s) := by
  have h := integral_hermiteMonic_mul_eq n (X ^ j)
  rw [iterate_derivative_X_pow_eq_C_mul] at h
  simp only [polyGauss_C_mul] at h
  rw [integral_const_mul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  rw [mul_comm (hermiteMonic n), polyGauss_X_pow_mul]

theorem integral_pow_mul_hermiteMonic_of_lt {n j : ℕ} (h : j < n) :
    ∫ s : ℝ, (s : ℂ) ^ j * polyGauss (hermiteMonic n) s = 0 := by
  rw [integral_pow_mul_hermiteMonic, Nat.descFactorial_of_lt h]; simp

theorem integral_pow_mul_hermiteMonic_self (n : ℕ) :
    ∫ s : ℝ, (s : ℂ) ^ n * polyGauss (hermiteMonic n) s = hermiteNorm n := by
  rw [integral_pow_mul_hermiteMonic, Nat.descFactorial_self, Nat.sub_self, pow_zero,
    integral_polyGauss_one, hermiteNorm, one_div, inv_pow]
  ring

theorem integral_pow_mul_hermiteMonic_add_one (n : ℕ) :
    ∫ s : ℝ, (s : ℂ) ^ (n + 1) * polyGauss (hermiteMonic n) s = 0 := by
  rw [integral_pow_mul_hermiteMonic, Nat.add_sub_cancel_left, pow_one, integral_polyGauss_X]; simp

theorem integral_pow_mul_hermiteMonic_add_two (n : ℕ) :
    ∫ s : ℝ, (s : ℂ) ^ (n + 2) * polyGauss (hermiteMonic n) s =
      hermiteNorm n * ((n + 1) * (n + 2) / 4) := by
  have h : 2 * (n + 2).descFactorial n = (n + 2) * ((n + 1) * n.factorial) := by
    have := Nat.factorial_mul_descFactorial (show n ≤ n + 2 by omega)
    simpa [Nat.factorial_succ] using this
  have h' : (2 : ℂ) * (n + 2).descFactorial n = (n + 2) * ((n + 1) * n.factorial) := by
    exact_mod_cast h
  rw [integral_pow_mul_hermiteMonic, Nat.add_sub_cancel_left, integral_polyGauss_X_sq, hermiteNorm,
    one_div, inv_pow]
  linear_combination ((2 : ℂ) ^ n)⁻¹ * (√π : ℂ) / 4 * h'

/-- **Orthogonality** of the monic Hermite polynomials. -/
theorem integral_hermiteMonic_mul (m n : ℕ) :
    ∫ s, polyGauss (hermiteMonic m * hermiteMonic n) s = if m = n then hermiteNorm n else 0 := by
  have key : ∀ m n, m < n → ∫ s, polyGauss (hermiteMonic n * hermiteMonic m) s = 0 := by
    intro m n h
    rw [integral_hermiteMonic_mul_eq,
      iterate_derivative_eq_zero (by rwa [(hermiteMonic_monic m).2])]
    simp [polyGauss]
  have hd : ∀ n, derivative^[n] (hermiteMonic n) = C (n.factorial : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, derivative_hermiteMonic_succ, iterate_derivative_C_mul, ih,
        ← C_mul, Nat.factorial_succ]
      push_cast; rfl
  split_ifs with h
  · subst h
    have e : ∀ s, polyGauss (C (m.factorial : ℂ)) s = m.factorial * polyGauss 1 s := fun s ↦ by
      rw [← polyGauss_C_mul, mul_one]
    rw [integral_hermiteMonic_mul_eq, hd]
    simp only [e]
    rw [integral_const_mul, integral_polyGauss_one, hermiteNorm, one_div, inv_pow]; ring
  · rcases lt_or_gt_of_ne h with h | h
    · rw [mul_comm]; exact key m n h
    · exact key n m h

/-! ### The Cauchy transforms -/

/-- The Cauchy transform of `π_n exp (-s²)`. -/
noncomputable def hermiteCauchy (n : ℕ) : ℂ → ℂ := cauchyTransform (polyGauss (hermiteMonic n))

variable {ζ : ℂ}

theorem hermiteCauchy_one (h : ζ.im ≠ 0) :
    hermiteCauchy 1 ζ = ζ * hermiteCauchy 0 ζ - I / (2 * (√π : ℂ)) := by
  have h1 := cauchyTransform_mul_id (integrable_polyGauss (hermiteMonic 0)) h
  have e : polyGauss (hermiteMonic 1) = fun s : ℝ ↦ (s : ℂ) * polyGauss (hermiteMonic 0) s := by
    funext s; rw [← polyGauss_X_mul]; simp
  have hs : (√π : ℂ) * √π = π := by rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have h0 : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [hermiteCauchy, e, h1, hermiteCauchy, hermiteMonic_zero, integral_polyGauss_one, ← hs]
  have := I_ne_zero
  field_simp
  linear_combination I_sq

theorem hermiteCauchy_add_two (n : ℕ) (h : ζ.im ≠ 0) : hermiteCauchy (n + 2) ζ =
    ζ * hermiteCauchy (n + 1) ζ - (n + 1) / 2 * hermiteCauchy n ζ := by
  have h1 := cauchyTransform_mul_id (integrable_polyGauss (hermiteMonic (n + 1))) h
  have h2 : ∫ s, polyGauss (hermiteMonic (n + 1)) s = 0 := by
    simpa using integral_pow_mul_hermiteMonic_of_lt n.succ_pos
  have e : polyGauss (hermiteMonic (n + 2)) = fun s : ℝ ↦
      (s : ℂ) * polyGauss (hermiteMonic (n + 1)) s +
        -((n + 1) / 2) * polyGauss (hermiteMonic n) s := by
    funext s
    rw [hermiteMonic_add_two]
    simp only [polyGauss, eval_sub, eval_mul, eval_X, eval_C]; ring
  rw [h2, mul_zero, add_zero] at h1
  have i : Integrable fun s : ℝ ↦ (s : ℂ) * polyGauss (hermiteMonic (n + 1)) s := by
    simpa only [← polyGauss_X_mul] using integrable_polyGauss _
  rw [hermiteCauchy, e, cauchyTransform_add i ((integrable_polyGauss _).const_mul _) h, h1,
    cauchyTransform_const_mul, hermiteCauchy, hermiteCauchy]
  ring

theorem hasDerivAt_hermiteCauchy (n : ℕ) (h : ζ.im ≠ 0) :
    HasDerivAt (hermiteCauchy n) (-2 * hermiteCauchy (n + 1) ζ) ζ := by
  refine (hasDerivAt_cauchyTransform (hasDerivAt_polyGauss (hermiteMonic n))
    (integrable_polyGauss _) (integrable_polyGauss _) h).congr_deriv ?_
  rw [hermiteCauchy, ← cauchyTransform_const_mul]
  congr 1
  funext s
  rw [hermiteMonic_succ]
  simp only [polyGauss, eval_sub, eval_mul, eval_X, eval_C]; ring

theorem hermiteCauchy_neg (n : ℕ) (ζ : ℂ) :
    hermiteCauchy n (-ζ) = -((-1) ^ n * hermiteCauchy n ζ) := by
  rw [hermiteCauchy, cauchyTransform_neg, ← cauchyTransform_const_mul]
  congr 2
  funext s
  rw [polyGauss, polyGauss, ofReal_neg, eval_neg_hermiteMonic, neg_sq, mul_assoc]

theorem hermiteCauchy_conj (n : ℕ) (ζ : ℂ) :
    hermiteCauchy n (conj ζ) = -conj (hermiteCauchy n ζ) := by
  rw [hermiteCauchy, cauchyTransform_conj]
  congr 3
  funext s
  rw [polyGauss, map_mul, conj_eval_hermiteMonic, ← exp_conj]
  simp

/-! ### Behaviour at infinity -/

/-- The expansion of `π_n` at infinity. -/
theorem hermiteMonic_isBigO (n : ℕ) :
    (fun ζ : ℂ ↦ (hermiteMonic n).eval ζ * (ζ ^ n)⁻¹ - (1 - n * (n - 1) / 4 * (ζ ^ 2)⁻¹))
      =O[cobounded ℂ] fun ζ ↦ (ζ ^ 3)⁻¹ := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using isBigO_zero _ _
  | one =>
    refine (isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_ne_cobounded 0] with ζ h
    simp [h]
  | more n h1 h2 =>
    have h3 : (fun ζ : ℂ ↦ (ζ ^ 2)⁻¹) =O[cobounded ℂ] fun _ ↦ (1 : ℂ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with ζ h
      rw [norm_inv, norm_pow, norm_one, mul_one]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ h)
    have h4 : (fun ζ : ℂ ↦ (ζ ^ 4)⁻¹) =O[cobounded ℂ] fun ζ ↦ (ζ ^ 3)⁻¹ := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with ζ h
      rw [norm_inv, norm_pow, norm_inv, norm_pow, one_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h (by norm_num))
    have h5 := (h1.mul h3).const_mul_left (-(n + 1) / 2 : ℂ)
    simp only [mul_one] at h5
    refine ((h2.add h5).add
      (h4.const_mul_left ((n + 1) / 2 * (n * (n - 1) / 4) : ℂ))).congr' ?_ .rfl
    filter_upwards [eventually_ne_cobounded 0] with ζ h
    rw [hermiteMonic_add_two]
    simp only [eval_sub, eval_mul, eval_X, eval_C]
    push_cast
    field_simp
    ring

/-- The boundary values and the Sokhotski-Plemelj formula. -/
theorem exists_hermiteCauchy_boundary (n : ℕ) : ∃ U L : ℂ → ℂ, Continuous U ∧ Continuous L ∧
    (∀ ζ, 0 < ζ.im → hermiteCauchy n ζ = U ζ) ∧ (∀ ζ, ζ.im < 0 → hermiteCauchy n ζ = L ζ) ∧
    ∀ x : ℝ, U x = L x + (hermiteMonic n).eval (x : ℂ) * exp (-(x : ℂ) ^ 2) := by
  obtain ⟨K, hK⟩ := exists_isCauchyDensity_polyGauss (hermiteMonic n)
  obtain ⟨U, L, h1, h2, h3, h4, h5, -⟩ := exists_cauchyTransform_boundary hK
  exact ⟨U, L, h1, h2, h3, h4, fun x ↦ by rw [← sub_eq_iff_eq_add', h5]; rfl⟩

theorem exists_norm_cauchyTransform_polyGauss_le (p : ℂ[X]) :
    ∃ K : ℝ, ∀ ζ : ℂ, ζ.im ≠ 0 → ‖cauchyTransform (polyGauss p) ζ‖ ≤ K := by
  obtain ⟨K, hK⟩ := exists_isCauchyDensity_polyGauss p
  obtain ⟨U, L, -, -, h3, h4, -, h6⟩ := exists_cauchyTransform_boundary hK
  refine ⟨4 * K, fun ζ h ↦ ?_⟩
  rcases lt_or_gt_of_ne h with h | h
  · rw [h4 ζ h]; exact (h6 ζ).2
  · rw [h3 ζ h]; exact (h6 ζ).1

/-- The expansion of the Cauchy transform at infinity, uniformly up to the real axis. -/
theorem hermiteCauchy_isBigO (n : ℕ) :
    (fun ζ : ℂ ↦ hermiteCauchy n ζ * ζ ^ (n + 1) -
        -hermiteNorm n / (2 * π * I) * (1 + (n + 1) * (n + 2) / 4 * (ζ ^ 2)⁻¹))
      =O[cobounded ℂ ⊓ 𝓟 {ζ | ζ.im ≠ 0}] fun ζ ↦ (ζ ^ 3)⁻¹ := by
  obtain ⟨K, hK⟩ := exists_norm_cauchyTransform_polyGauss_le (X ^ (n + 4) * hermiteMonic n)
  set m := ∫ s : ℝ, (s : ℂ) ^ (n + 3) * polyGauss (hermiteMonic n) s
  refine IsBigO.of_bound (‖(2 * π * I : ℂ)⁻¹ * m‖ + K) ?_
  rw [eventually_inf_principal]
  filter_upwards [eventually_ne_cobounded 0] with ζ h0 h
  have hi : ∀ j : ℕ, Integrable fun s : ℝ ↦ (s : ℂ) ^ j * polyGauss (hermiteMonic n) s := fun j ↦ by
    simpa only [← polyGauss_X_pow_mul] using integrable_polyGauss _
  have h1 := cauchyTransform_expansion hi h (n + 4)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero fun j hj ↦ by
      rw [integral_pow_mul_hermiteMonic_of_lt (Finset.mem_range.1 hj), zero_mul],
    integral_pow_mul_hermiteMonic_self, integral_pow_mul_hermiteMonic_add_one,
    integral_pow_mul_hermiteMonic_add_two] at h1
  have e4 : (fun s : ℝ ↦ (s : ℂ) ^ (n + 4) * polyGauss (hermiteMonic n) s) =
      polyGauss (X ^ (n + 4) * hermiteMonic n) := by funext s; rw [polyGauss_X_pow_mul]
  rw [e4] at h1
  have e : hermiteCauchy n ζ * ζ ^ (n + 1) -
      -hermiteNorm n / (2 * π * I) * (1 + (n + 1) * (n + 2) / 4 * (ζ ^ 2)⁻¹) =
      (-((2 * π * I : ℂ)⁻¹ * m) +
        cauchyTransform (polyGauss (X ^ (n + 4) * hermiteMonic n)) ζ) * (ζ ^ 3)⁻¹ := by
    have := I_ne_zero
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hermiteCauchy, h1]
    simp only [m]
    field_simp
    ring
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_neg]
  exact add_le_add le_rfl (hK ζ h)
