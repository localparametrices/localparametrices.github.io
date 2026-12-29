module

public import LocalParametrices.SpecialFunctions.AiryIntegral

/-!
# The full asymptotic expansions of `Ai` and `Ai'`

With `z = t²`, `0 < re t`, the integral representations of `Ai` and `Ai'` are Gaussian integrals
against `cos (v³/3)` and `sin (v³/3)`. Replacing these by their Taylor polynomials gives the
expansions [DLMF 9.7.5, 9.7.6] to every order, with the coefficients `u_k`, `v_k`
of [DLMF 9.7.2].
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Nat

/-! ### Taylor polynomials of `cos` and `sin` -/

namespace Real

/-- The remainders of `cos` and `sin` are bounded by the first omitted term. -/
theorem abs_cos_sin_sub_taylor_le (n : ℕ) : ∀ x : ℝ, 0 ≤ x →
    |cos x - ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k) / (2 * k)!| ≤ x ^ (2 * n) / (2 * n)! ∧
    |sin x - ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1)!| ≤
      x ^ (2 * n + 1) / (2 * n + 1)! := by
  have hpow : ∀ (m : ℕ) (c x : ℝ), HasDerivAt (fun x : ℝ ↦ c * x ^ (m + 1) / (m + 1)!)
      (c * x ^ m / m !) x := by
    intro m c x
    refine (((hasDerivAt_pow (m + 1) x).const_mul c).div_const _).congr_deriv ?_
    rw [Nat.factorial_succ]; push_cast
    have : (m ! : ℝ) ≠ 0 := by positivity
    field_simp
  -- comparison: a function vanishing at `0` whose derivative is bounded by `x^m/m!`
  have step : ∀ (m : ℕ) (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → f 0 = 0 →
      (∀ x, 0 ≤ x → |f' x| ≤ x ^ m / m !) → ∀ x, 0 ≤ x → |f x| ≤ x ^ (m + 1) / (m + 1)! := by
    intro m f f' hf h0 hb x hx
    have hB : ∀ y, HasDerivAt (fun x : ℝ ↦ x ^ (m + 1) / (m + 1)!) (y ^ m / m !) y := by
      intro y; simpa using hpow m 1 y
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
      (fun y _ ↦ (hf y).continuousAt.continuousWithinAt) (fun y _ ↦ (hf y).hasDerivWithinAt)
      (by simp [h0]) hB (fun y hy ↦ hb y hy.1) (right_mem_Icc.2 hx)
  have dS : ∀ (n : ℕ) (x : ℝ), HasDerivAt
      (fun x : ℝ ↦ sin x - ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1)!)
      (cos x - ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k) / (2 * k)!) x := fun n x ↦
    (hasDerivAt_sin x).sub (HasDerivAt.fun_sum fun k _ ↦ hpow (2 * k) _ x)
  have dC : ∀ (n : ℕ) (x : ℝ), HasDerivAt
      (fun x : ℝ ↦ cos x - ∑ k ∈ Finset.range (n + 1), (-1) ^ k * x ^ (2 * k) / (2 * k)!)
      (-(sin x - ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1)!)) x := by
    intro n x
    simp only [Finset.sum_range_succ']
    have h := (hasDerivAt_cos x).sub ((HasDerivAt.fun_sum (u := Finset.range n)
      fun k _ ↦ hpow (2 * k + 1) ((-1) ^ (k + 1)) x).add_const
        ((-1) ^ 0 * x ^ (2 * 0) / ((2 * 0)! : ℝ)))
    refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_deriv ?_
    · simp [mul_add]
    · rw [neg_sub', sub_neg_eq_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ (-1 : ℝ) k]; ring
  induction n with
  | zero =>
    intro x hx
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    refine ⟨by simpa using abs_cos_le_one x, ?_⟩
    have := abs_sin_le_abs (x := x)
    rw [abs_of_nonneg hx] at this
    simpa using this
  | succ n ih =>
    have hC := step (2 * n + 1) _ _ (dC n) (by simp [Finset.sum_range_succ'])
      (fun x hx ↦ by rw [abs_neg]; exact (ih x hx).2)
    have hS := step (2 * n + 2) _ _ (dS (n + 1)) (by simp) (fun x hx ↦ hC x hx)
    exact fun x hx ↦ ⟨hC x hx, hS x hx⟩

end Real

namespace Complex

/-! ### Moments of the complex Gaussian -/

theorem integrableOn_pow_mul_cexp (n : ℕ) {t : ℂ} (ht : 0 < t.re) :
    IntegrableOn (fun v : ℝ ↦ exp (-t * (v : ℂ) ^ 2) * ((v ^ n : ℝ) : ℂ)) (Ioi 0) := by
  obtain ⟨C, -, hC⟩ := integral_pow_mul_gaussian n
  exact (gaussian_perturbation hC (f := fun v ↦ v ^ n) (by fun_prop)
    (fun v hv ↦ by rw [abs_of_nonneg (by positivity)]) ht).1

theorem gaussian_moment_succ (m : ℕ) {t : ℂ} (ht : 0 < t.re) :
    2 * t * ∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) * ((v ^ (2 * (m + 1)) : ℝ) : ℂ) =
      (2 * m + 1) * ∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) * ((v ^ (2 * m) : ℝ) : ℂ) := by
  have i1 := integrableOn_pow_mul_cexp (2 * m) ht
  have i2 := integrableOn_pow_mul_cexp (2 * (m + 1)) ht
  have hd : ∀ v : ℝ, HasDerivAt
      (fun v : ℝ ↦ exp (-t * (v : ℂ) ^ 2) * ((v ^ (2 * m + 1) : ℝ) : ℂ))
      ((2 * m + 1) * (exp (-t * (v : ℂ) ^ 2) * ((v ^ (2 * m) : ℝ) : ℂ)) -
        2 * t * (exp (-t * (v : ℂ) ^ 2) * ((v ^ (2 * (m + 1)) : ℝ) : ℂ))) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℂ ↦ exp (-t * v ^ 2) * v ^ (2 * m + 1))
        (exp (-t * (v : ℂ) ^ 2) * (-t * (2 * v)) * (v : ℂ) ^ (2 * m + 1) +
          exp (-t * (v : ℂ) ^ 2) * ((2 * m + 1 : ℕ) * (v : ℂ) ^ (2 * m))) (v : ℂ) := by
      have a1 : HasDerivAt (fun v : ℂ ↦ v ^ 2) (2 * v) (v : ℂ) := by
        simpa using hasDerivAt_pow 2 (v : ℂ)
      have a2 : HasDerivAt (fun v : ℂ ↦ v ^ (2 * m + 1)) ((2 * m + 1 : ℕ) * (v : ℂ) ^ (2 * m))
          (v : ℂ) := by simpa using hasDerivAt_pow (2 * m + 1) (v : ℂ)
      exact (a1.const_mul (-t)).cexp.mul a2
    refine (h1.comp_ofReal.congr_of_eventuallyEq (.of_forall fun v ↦ ?_)).congr_deriv ?_
    · simp
    · push_cast; ring
  have i3 : IntegrableOn (fun v : ℝ ↦ (2 * m + 1) * (exp (-t * (v : ℂ) ^ 2) *
      ((v ^ (2 * m) : ℝ) : ℂ)) - 2 * t * (exp (-t * (v : ℂ) ^ 2) *
      ((v ^ (2 * (m + 1)) : ℝ) : ℂ))) (Ioi 0) := (i1.const_mul _).sub (i2.const_mul _)
  have h0 : Tendsto (fun v : ℝ ↦ exp (-t * (v : ℂ) ^ 2) * ((v ^ (2 * m + 1) : ℝ) : ℂ)) atTop
      (𝓝 0) := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
        (fun v _ ↦ hd v) i3 (integrableOn_pow_mul_cexp (2 * m + 1) ht)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (hd 0).continuousAt.continuousWithinAt (fun v _ ↦ hd v) i3 h0
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at h
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    ofReal_zero, mul_zero, sub_zero] at h
  linear_combination -h

/-- `2 t^(1/2) ∫₀^∞ e^(-t v²) v^(2m) dv = Γ(m + 1/2) t^(-m)`. -/
theorem gaussian_moment (m : ℕ) {t : ℂ} (ht : 0 < t.re) :
    2 * t ^ (1 / 2 : ℂ) * ∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) * ((v ^ (2 * m) : ℝ) : ℂ) =
      (Real.Gamma (m + 1 / 2) : ℝ) * (t ^ m)⁻¹ := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  induction m with
  | zero =>
    have h := (gaussian_leading ht).2
    have e : Real.Gamma ((0 : ℕ) + 1 / 2) = Real.sqrt Real.pi := by
      rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
    rw [e, ← h]; simp
  | succ m ih =>
    have h := gaussian_moment_succ m ht
    have e : Real.Gamma ((m + 1 : ℕ) + 1 / 2) = (m + 1 / 2) * Real.Gamma (m + 1 / 2) := by
      rw [show (((m + 1 : ℕ) : ℝ) + 1 / 2) = (m + 1 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    rw [e, pow_succ]
    rw [ofReal_mul, ofReal_add, ofReal_natCast, show (((1 / 2 : ℝ)) : ℂ) = 1 / 2 by push_cast; rfl]
    generalize ∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) * ((v ^ (2 * (m + 1)) : ℝ) : ℂ) = J at *
    generalize ∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) * ((v ^ (2 * m) : ℝ) : ℂ) = J' at *
    generalize ((Real.Gamma (m + 1 / 2) : ℝ) : ℂ) = G at *
    generalize t ^ (1 / 2 : ℂ) = q at *
    field_simp at ih ⊢
    linear_combination t ^ m * q * h * 2 + (2 * m + 1) * ih

/-! ### The coefficients -/

/-- `u_k` [DLMF 9.7.2]. -/
noncomputable def airyU (k : ℕ) : ℝ :=
  Real.Gamma (3 * k + 1 / 2) / (54 ^ k * k ! * Real.Gamma (k + 1 / 2))

/-- `v_k` [DLMF 9.7.2]. -/
noncomputable def airyV (k : ℕ) : ℝ := -((6 * k + 1) / (6 * k - 1)) * airyU k

/-- `c_k = (-1)^k (3/2)^k u_k`, the coefficients of `Ai` in powers of `z^(-3/2)`. -/
noncomputable def airyC (k : ℕ) : ℝ := (-(3 / 2)) ^ k * airyU k

/-- `d_k = (-1)^k (3/2)^k v_k`, the coefficients of `Ai'` in powers of `z^(-3/2)`. -/
noncomputable def airyD (k : ℕ) : ℝ := (-(3 / 2)) ^ k * airyV k

theorem Gamma_half_pos (k : ℕ) : 0 < Real.Gamma (k + 1 / 2) :=
  Real.Gamma_pos_of_pos (by positivity)

@[simp] theorem airyU_zero : airyU 0 = 1 := by
  have := (Gamma_half_pos 0).ne'
  simp only [Nat.cast_zero, zero_add] at this
  simp [airyU]; simpa using this

@[simp] theorem airyV_zero : airyV 0 = 1 := by simp [airyV]

@[simp] theorem airyC_zero : airyC 0 = 1 := by simp [airyC]

@[simp] theorem airyD_zero : airyD 0 = 1 := by simp [airyD]

theorem factorial_two_mul_sqrt_pi (k : ℕ) :
    ((2 * k)! : ℝ) * Real.sqrt Real.pi = 4 ^ k * k ! * Real.Gamma (k + 1 / 2) := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]; simp
  | succ k ih =>
    have e : Real.Gamma ((k + 1 : ℕ) + 1 / 2) = (k + 1 / 2) * Real.Gamma (k + 1 / 2) := by
      rw [show (((k + 1 : ℕ) : ℝ) + 1 / 2) = (k + 1 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    rw [e, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    linear_combination (2 * (k : ℝ) + 1 + 1) * (2 * k + 1) * ih

theorem airyC_eq (k : ℕ) : airyC k * Real.sqrt Real.pi =
    (-1) ^ k * Real.Gamma (3 * k + 1 / 2) / (9 ^ k * (2 * k)!) := by
  have h := factorial_two_mul_sqrt_pi k
  have h1 := (Gamma_half_pos k).ne'
  have h2 : ((2 * k)! : ℝ) ≠ 0 := by positivity
  have e1 : (-(3 / 2) : ℝ) ^ k = (-1) ^ k * 3 ^ k / 2 ^ k := by
    rw [show (-(3 / 2) : ℝ) = -1 * 3 / 2 by ring, div_pow, mul_pow]
  have e2 : (54 : ℝ) ^ k = 2 ^ k * 3 ^ k * 9 ^ k := by rw [← mul_pow, ← mul_pow]; norm_num
  have e3 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [e3] at h
  rw [airyC, airyU, e1, e2]
  generalize Real.Gamma ((k : ℝ) + 1 / 2) = G at *
  field_simp
  linear_combination h

theorem airyD_succ_eq (k : ℕ) : (airyD (k + 1) - airyC (k + 1)) * Real.sqrt Real.pi =
    (-1) ^ k * Real.Gamma ((3 * k + 2 : ℕ) + 1 / 2) / (3 * 9 ^ k * (2 * k + 1)!) := by
  have h := airyC_eq (k + 1)
  have hd : airyD (k + 1) = -((6 * (k + 1 : ℕ) + 1) / (6 * (k + 1 : ℕ) - 1)) * airyC (k + 1) := by
    rw [airyD, airyV, airyC]; ring
  have hk : (6 * ((k : ℝ) + 1) - 1) ≠ 0 := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have e : Real.Gamma (3 * (k + 1 : ℕ) + 1 / 2) =
      ((3 * k + 2 : ℕ) + 1 / 2) * Real.Gamma ((3 * k + 2 : ℕ) + 1 / 2) := by
    rw [show (3 * ((k + 1 : ℕ) : ℝ) + 1 / 2) = ((3 * k + 2 : ℕ) + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  have e2 : ((2 * (k + 1))! : ℝ) = (2 * k + 2) * (2 * k + 1)! := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have h2 : ((2 * k + 1)! : ℝ) ≠ 0 := by positivity
  rw [e, e2] at h
  rw [hd]
  have h3 : (-((6 * ((k + 1 : ℕ) : ℝ) + 1) / (6 * (k + 1 : ℕ) - 1)) * airyC (k + 1) -
      airyC (k + 1)) * Real.sqrt Real.pi =
      -(12 * (k + 1) / (6 * (k + 1) - 1)) * (airyC (k + 1) * Real.sqrt Real.pi) := by
    push_cast; field_simp; ring
  rw [h3, h]
  generalize Real.Gamma (((3 * k + 2 : ℕ) : ℝ) + 1 / 2) = G
  rw [show (((3 * k + 2 : ℕ) : ℝ) + 1 / 2) = (6 * ((k : ℝ) + 1) - 1) / 2 by push_cast; ring,
    pow_succ, pow_succ]
  generalize 6 * ((k : ℝ) + 1) - 1 = q at hk ⊢
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [show 2 * (k : ℝ) + 2 = 2 * (k + 1) by ring]
  field_simp
  ring

/-! ### The expansions -/

/-- `C s^(-(n+1)/2)` in terms of `‖t‖`, in the sector `‖t‖ ≤ 2 re t`. -/
private theorem re_rpow_le {t : ℂ} (h1 : 0 < t.re) (h2 : ‖t‖ ≤ 2 * t.re) {a : ℝ} (ha : 0 ≤ a) :
    t.re ^ (-a) ≤ 2 ^ a * ‖t‖ ^ (-a) := by
  have hn : 0 < ‖t‖ := h1.trans_le (re_le_norm t)
  have h3 : (‖t‖ / 2) ^ (-a) = 2 ^ a * ‖t‖ ^ (-a) := by
    rw [Real.div_rpow hn.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  rw [← h3]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- A Gaussian integral against a function with a polynomial approximation. -/
private theorem gaussian_expansion (N : ℕ) (a : ℕ → ℝ) (m : ℕ → ℕ) (p : ℕ) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hb : ∀ v, 0 ≤ v → |f v - ∑ k ∈ Finset.range N, a k * v ^ (2 * m k)| ≤ v ^ (2 * p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, 0 < t.re → ‖t‖ ≤ 2 * t.re →
      IntegrableOn (fun v : ℝ ↦ exp (-t * (v : ℂ) ^ 2) * (f v : ℂ)) (Ioi 0) ∧
      ‖2 * t ^ (1 / 2 : ℂ) * (∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) * (f v : ℂ)) -
        ∑ k ∈ Finset.range N, ((a k * Real.Gamma (m k + 1 / 2) : ℝ) : ℂ) * (t ^ m k)⁻¹‖ ≤
        C / ‖t‖ ^ p := by
  obtain ⟨C, hC0, hC⟩ := integral_pow_mul_gaussian (2 * p)
  refine ⟨2 * C * 2 ^ ((p : ℝ) + 1 / 2), by positivity, fun t ht ht2 ↦ ?_⟩
  have hn : 0 < ‖t‖ := ht.trans_le (re_le_norm t)
  obtain ⟨i1, l1⟩ := gaussian_perturbation hC
    (f := fun v ↦ f v - ∑ k ∈ Finset.range N, a k * v ^ (2 * m k)) (by fun_prop) hb ht
  have i2 : ∀ k ∈ Finset.range N, IntegrableOn (fun v : ℝ ↦
      (a k : ℂ) * (exp (-t * (v : ℂ) ^ 2) * ((v ^ (2 * m k) : ℝ) : ℂ))) (Ioi 0) := fun k _ ↦
    (integrableOn_pow_mul_cexp _ ht).const_mul _
  have e : ∀ v : ℝ, exp (-t * (v : ℂ) ^ 2) * (f v : ℂ) =
      exp (-t * (v : ℂ) ^ 2) * ((f v - ∑ k ∈ Finset.range N, a k * v ^ (2 * m k) : ℝ) : ℂ) +
      ∑ k ∈ Finset.range N,
        (a k : ℂ) * (exp (-t * (v : ℂ) ^ 2) * ((v ^ (2 * m k) : ℝ) : ℂ)) := by
    intro v
    have : ∑ k ∈ Finset.range N, (a k : ℂ) * (exp (-t * (v : ℂ) ^ 2) * ((v ^ (2 * m k) : ℝ) : ℂ)) =
        exp (-t * (v : ℂ) ^ 2) * ((∑ k ∈ Finset.range N, a k * v ^ (2 * m k) : ℝ) : ℂ) := by
      rw [ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [this, ofReal_sub]; ring
  have i3 := integrable_finsetSum _ i2
  refine ⟨(i1.add i3).congr (.of_forall fun v ↦ (e v).symm), ?_⟩
  have h : 2 * t ^ (1 / 2 : ℂ) * (∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) * (f v : ℂ)) -
      ∑ k ∈ Finset.range N, ((a k * Real.Gamma (m k + 1 / 2) : ℝ) : ℂ) * (t ^ m k)⁻¹ =
      2 * t ^ (1 / 2 : ℂ) * ∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) *
        ((f v - ∑ k ∈ Finset.range N, a k * v ^ (2 * m k) : ℝ) : ℂ) := by
    simp only [e]
    rw [integral_add i1 i3, integral_finsetSum _ i2, mul_add, Finset.mul_sum, add_sub_assoc,
      add_eq_left, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    push_cast
    have := gaussian_moment (m k) ht
    push_cast at this
    linear_combination (a k : ℂ) * this
  have hhalf : ‖t ^ (1 / 2 : ℂ)‖ = ‖t‖ ^ (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  have e2 : -(((2 * p : ℕ) : ℝ) + 1) / 2 = -((p : ℝ) + 1 / 2) := by push_cast; ring
  rw [e2] at l1
  rw [h, norm_mul, norm_mul, hhalf, show ‖(2 : ℂ)‖ = 2 by simp]
  calc _ ≤ 2 * ‖t‖ ^ (1 / 2 : ℝ) * (C * (2 ^ ((p : ℝ) + 1 / 2) * ‖t‖ ^ (-((p : ℝ) + 1 / 2)))) := by
        refine mul_le_mul_of_nonneg_left (l1.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (re_rpow_le ht ht2 (by positivity)) hC0
    _ = _ := by
        have : ‖t‖ ^ (1 / 2 : ℝ) * ‖t‖ ^ (-((p : ℝ) + 1 / 2)) = (‖t‖ ^ p)⁻¹ := by
          rw [← Real.rpow_add hn, ← Real.rpow_natCast, ← Real.rpow_neg hn.le]; congr 1; ring
        rw [div_eq_mul_inv _ (‖t‖ ^ p), ← this]; ring

private theorem cos_part (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, 0 < t.re → ‖t‖ ≤ 2 * t.re →
    IntegrableOn (fun v : ℝ ↦ exp (-t * (v : ℂ) ^ 2) * (Real.cos (v ^ 3 / 3) : ℝ)) (Ioi 0) ∧
    ‖2 * t ^ (1 / 2 : ℂ) * (∫ v in Ioi (0 : ℝ),
      exp (-t * (v : ℂ) ^ 2) * (Real.cos (v ^ 3 / 3) : ℝ)) -
      ∑ k ∈ Finset.range (M + 1), ((airyC k * Real.sqrt Real.pi : ℝ) : ℂ) * ((t ^ 3) ^ k)⁻¹‖ ≤
      C / ‖t‖ ^ (3 * (M + 1)) := by
  obtain ⟨C, hC0, hC⟩ := gaussian_expansion (M + 1) (fun k ↦ (-1) ^ k / (9 ^ k * (2 * k)!))
    (fun k ↦ 3 * k) (3 * (M + 1)) (f := fun v ↦ Real.cos (v ^ 3 / 3)) (by fun_prop) (by
      intro v hv
      have h := (Real.abs_cos_sin_sub_taylor_le (M + 1) (v ^ 3 / 3) (by positivity)).1
      have e : ∀ k : ℕ, (v ^ 3 / 3) ^ (2 * k) = v ^ (2 * (3 * k)) / 9 ^ k := by
        intro k
        rw [div_pow, ← pow_mul, pow_mul 3 2 k]; norm_num; congr 1; ring
      simp only [e] at h
      refine (le_of_eq ?_).trans (h.trans ?_)
      · congr 2
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp
      · rw [div_div]
        refine div_le_self (by positivity) ?_
        have h1 : (1 : ℝ) ≤ 9 ^ (M + 1) := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ ((2 * (M + 1))! : ℕ) := by exact_mod_cast Nat.factorial_pos _
        exact one_le_mul_of_one_le_of_one_le h1 h2)
  refine ⟨C, hC0, fun t ht ht2 ↦ ⟨(hC t ht ht2).1, ?_⟩⟩
  refine (le_of_eq ?_).trans (hC t ht ht2).2
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [airyC_eq, ← pow_mul]
  congr 2
  push_cast; ring

private theorem sin_part (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, 0 < t.re → ‖t‖ ≤ 2 * t.re →
    IntegrableOn (fun v : ℝ ↦ exp (-t * (v : ℂ) ^ 2) * ((v * Real.sin (v ^ 3 / 3) : ℝ) : ℂ))
      (Ioi 0) ∧
    ‖2 * t ^ (1 / 2 : ℂ) * (∫ v in Ioi (0 : ℝ),
      exp (-t * (v : ℂ) ^ 2) * ((v * Real.sin (v ^ 3 / 3) : ℝ) : ℂ)) -
      ∑ k ∈ Finset.range M, (((airyD (k + 1) - airyC (k + 1)) * Real.sqrt Real.pi : ℝ) : ℂ) *
        (t ^ (3 * k + 2))⁻¹‖ ≤ C / ‖t‖ ^ (3 * M + 2) := by
  obtain ⟨C, hC0, hC⟩ := gaussian_expansion M (fun k ↦ (-1) ^ k / (3 * 9 ^ k * (2 * k + 1)!))
    (fun k ↦ 3 * k + 2) (3 * M + 2) (f := fun v ↦ v * Real.sin (v ^ 3 / 3)) (by fun_prop) (by
      intro v hv
      have h := (Real.abs_cos_sin_sub_taylor_le M (v ^ 3 / 3) (by positivity)).2
      have e : ∀ k : ℕ, (v ^ 3 / 3) ^ (2 * k + 1) = v ^ (2 * (3 * k) + 3) / (3 * 9 ^ k) := by
        intro k
        rw [div_pow, ← pow_mul, pow_succ 3 (2 * k), pow_mul 3 2 k, mul_comm (3 : ℝ)]
        norm_num; congr 1; ring
      simp only [e] at h
      have h1 : ∀ x y : ℝ, |x| ≤ y → |v * x| ≤ v * y := fun x y hxy ↦ by
        rw [abs_mul, abs_of_nonneg hv]; exact mul_le_mul_of_nonneg_left hxy hv
      replace h1 := h1 _ _ h
      rw [mul_sub, Finset.mul_sum] at h1
      refine (le_of_eq ?_).trans (h1.trans ?_)
      · congr 2
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show 2 * (3 * k + 2) = 2 * (3 * k) + 3 + 1 by ring, pow_succ v (2 * (3 * k) + 3)]
        field_simp
      · rw [show 2 * (3 * M + 2) = 2 * (3 * M) + 3 + 1 by ring, pow_succ v (2 * (3 * M) + 3),
          mul_comm v]
        refine mul_le_mul_of_nonneg_right ?_ hv
        rw [div_div]
        refine div_le_self (by positivity) ?_
        have h1 : (1 : ℝ) ≤ 9 ^ M := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ ((2 * M + 1)! : ℕ) := by exact_mod_cast Nat.factorial_pos _
        exact one_le_mul_of_one_le_of_one_le (by linarith) h2)
  refine ⟨C, hC0, fun t ht ht2 ↦ ⟨(hC t ht ht2).1, ?_⟩⟩
  refine (le_of_eq ?_).trans (hC t ht ht2).2
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [airyD_succ_eq]
  congr 2
  ring

/-- The truncated series `∑_{k ≤ M} a_k x^(-k)`. -/
noncomputable def invSum (a : ℕ → ℝ) (M : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (M + 1), (a k : ℂ) * (x ^ k)⁻¹

/-- **Expansion of `Ai`** to every order [DLMF 9.7.5], with `z = t²`. -/
theorem exists_airyAi_expansion (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, 0 < t.re → ‖t‖ ≤ 2 * t.re →
    ‖2 * (Real.sqrt Real.pi : ℝ) * t ^ (1 / 2 : ℂ) * exp (2 / 3 * t ^ 3) * airyAi (t ^ 2) -
      invSum airyC M (t ^ 3)‖ ≤ C / ‖t‖ ^ (3 * (M + 1)) := by
  obtain ⟨C, hC0, hC⟩ := cos_part M
  refine ⟨C, hC0, fun t ht ht2 ↦ ?_⟩
  obtain ⟨-, l⟩ := hC t ht ht2
  have hpi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = Real.pi := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsp : (1 : ℝ) ≤ Real.sqrt Real.pi := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  have hsp0 : (Real.sqrt Real.pi : ℂ) ≠ 0 := by rw [ne_eq, ofReal_eq_zero]; linarith
  have hS : ∑ k ∈ Finset.range (M + 1), ((airyC k * Real.sqrt Real.pi : ℝ) : ℂ) * ((t ^ 3) ^ k)⁻¹ =
      Real.sqrt Real.pi * invSum airyC M (t ^ 3) := by
    rw [invSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  rw [← airyAi_sq ht, hS] at l
  have key : 2 * (Real.sqrt Real.pi : ℝ) * t ^ (1 / 2 : ℂ) * exp (2 / 3 * t ^ 3) * airyAi (t ^ 2) -
      invSum airyC M (t ^ 3) = (2 * t ^ (1 / 2 : ℂ) * (Real.pi * exp (2 / 3 * t ^ 3) *
        airyAi (t ^ 2)) - Real.sqrt Real.pi * invSum airyC M (t ^ 3)) /
          (Real.sqrt Real.pi : ℝ) := by
    rw [← hpi]; field_simp
  rw [key, norm_div, norm_real, Real.norm_of_nonneg (by positivity)]
  exact (div_le_self (norm_nonneg _) hsp).trans l

/-- **Expansion of `Ai'`** to every order [DLMF 9.7.6], with `z = t²`. -/
theorem exists_deriv_airyAi_expansion (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, 0 < t.re →
    ‖t‖ ≤ 2 * t.re → ‖-(2 * (Real.sqrt Real.pi : ℝ) * t ^ (1 / 2 : ℂ) / t * exp (2 / 3 * t ^ 3) *
      deriv airyAi (t ^ 2)) - invSum airyD M (t ^ 3)‖ ≤ C / ‖t‖ ^ (3 * (M + 1)) := by
  obtain ⟨C, hC0, hC⟩ := cos_part M
  obtain ⟨D, hD0, hD⟩ := sin_part M
  refine ⟨C + D, by positivity, fun t ht ht2 ↦ ?_⟩
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  obtain ⟨i1, l1⟩ := hC t ht ht2
  obtain ⟨i2, l2⟩ := hD t ht ht2
  have hpi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = Real.pi := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsp : (1 : ℝ) ≤ Real.sqrt Real.pi := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  have hsp0 : (Real.sqrt Real.pi : ℂ) ≠ 0 := by rw [ne_eq, ofReal_eq_zero]; linarith
  have h := deriv_airyAi_sq ht
  have hsum : ∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) *
      (t * (Real.cos (v ^ 3 / 3) : ℝ) + v * (Real.sin (v ^ 3 / 3) : ℝ)) =
      t * (∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) * (Real.cos (v ^ 3 / 3) : ℝ)) +
      ∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) * ((v * Real.sin (v ^ 3 / 3) : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_add (i1.const_mul t) i2]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    push_cast; ring
  rw [hsum] at h
  set S₁ := ∑ k ∈ Finset.range (M + 1), ((airyC k * Real.sqrt Real.pi : ℝ) : ℂ) * ((t ^ 3) ^ k)⁻¹
    with hS₁
  set S₂ := ∑ k ∈ Finset.range M, (((airyD (k + 1) - airyC (k + 1)) * Real.sqrt Real.pi : ℝ) : ℂ) *
        (t ^ (3 * k + 2))⁻¹ with hS₂
  set I₁ := ∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) * (Real.cos (v ^ 3 / 3) : ℝ)
  set I₂ := ∫ v in Ioi (0 : ℝ), exp (-t * (v : ℂ) ^ 2) * ((v * Real.sin (v ^ 3 / 3) : ℝ) : ℂ)
  have hS : (Real.sqrt Real.pi : ℂ) * invSum airyD M (t ^ 3) = S₁ + t⁻¹ * S₂ := by
    rw [invSum, hS₁, hS₂, Finset.sum_range_succ', Finset.sum_range_succ', mul_add, Finset.mul_sum,
      Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have e : ((t ^ 3) ^ (k + 1))⁻¹ = t⁻¹ * (t ^ (3 * k + 2))⁻¹ := by
        rw [← mul_inv, ← pow_succ', ← pow_mul, show 3 * (k + 1) = 3 * k + 2 + 1 by ring]
      rw [e]; push_cast; ring
    · simp
  have key : -(2 * (Real.sqrt Real.pi : ℝ) * t ^ (1 / 2 : ℂ) / t * exp (2 / 3 * t ^ 3) *
      deriv airyAi (t ^ 2)) - invSum airyD M (t ^ 3) =
      ((2 * t ^ (1 / 2 : ℂ) * I₁ - S₁) + t⁻¹ * (2 * t ^ (1 / 2 : ℂ) * I₂ - S₂)) /
        (Real.sqrt Real.pi : ℝ) := by
    rw [eq_div_iff hsp0]
    generalize exp (2 / 3 * t ^ 3) = X at h ⊢
    have hS' := hS
    field_simp at hS' ⊢
    linear_combination 2 * t ^ (1 / 2 : ℂ) * h - hS' -
      2 * t ^ (1 / 2 : ℂ) * X * deriv airyAi (t ^ 2) * hpi
  rw [key, norm_div, norm_real, Real.norm_of_nonneg (by positivity)]
  refine (div_le_self (norm_nonneg _) hsp).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_inv, add_div]
  refine add_le_add l1 ?_
  calc _ ≤ ‖t‖⁻¹ * (D / ‖t‖ ^ (3 * M + 2)) := by gcongr
    _ = _ := by
      rw [show 3 * (M + 1) = 3 * M + 2 + 1 by ring, pow_succ ‖t‖ (3 * M + 2)]; field_simp

end Complex
