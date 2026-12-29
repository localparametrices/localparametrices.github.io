module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import LocalParametrices.SpecialFunctions.Kummer
public import LocalParametrices.SpecialFunctions.GaussLaplace
public import LocalParametrices.SpecialFunctions.Powers
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Parabolic cylinder functions

* `parabolicU a z`: Weber's parabolic cylinder function `U(a, z)` [DLMF 12.2], for all complex `a`
  and `z`. It is entire in `z`.
* `weberH s z = exp (z² / 4) U(s - 1/2, z)`: the same function without its exponential factor. It
  solves `y'' = z y' + s y`, it is a polynomial if `-s` is a natural number, and it is the more
  convenient form in Riemann-Hilbert problems.
* `weberH_connection`: the connection formula [DLMF 12.2.19].
* `hasDerivAt_weberH`, `weberH_recurrence`: the derivative and the recurrence [DLMF 12.8].
* `exists_weberH_asymptotics`: the expansion at infinity, uniformly in `|arg z| ≤ 13 π / 24`
  [DLMF 12.9.1].
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace Complex

/-! ### The equation `y'' = z y' + s y` -/

/-- `y` is a solution of `y'' = z y' + s y` on the whole plane, with derivative `y'`. -/
def IsWeber (s : ℂ) (y y' : ℂ → ℂ) : Prop :=
  (∀ z, HasDerivAt y (y' z) z) ∧ ∀ z, HasDerivAt y' (z * y' z + s * y z) z

namespace IsWeber

variable {s : ℂ} {y y' u u' : ℂ → ℂ}

theorem derivative (h : IsWeber s y y') : IsWeber (s + 1) y' fun z ↦ z * y' z + s * y z := by
  refine ⟨h.2, fun z ↦ ?_⟩
  refine (((hasDerivAt_id z).mul (h.2 z)).add ((h.1 z).const_mul s)).congr_deriv ?_
  simp only [id]; ring

theorem add (h : IsWeber s y y') (hu : IsWeber s u u') :
    IsWeber s (fun z ↦ y z + u z) fun z ↦ y' z + u' z :=
  ⟨fun z ↦ (h.1 z).add (hu.1 z), fun z ↦ ((h.2 z).add (hu.2 z)).congr_deriv (by ring)⟩

theorem const_mul (h : IsWeber s y y') (c : ℂ) :
    IsWeber s (fun z ↦ c * y z) fun z ↦ c * y' z :=
  ⟨fun z ↦ (h.1 z).const_mul c, fun z ↦ ((h.2 z).const_mul c).congr_deriv (by ring)⟩

private theorem iteratedDeriv_zero (n : ℕ) : ∀ (s : ℂ) (y y' : ℂ → ℂ), IsWeber s y y' → y 0 = 0 →
    y' 0 = 0 → iteratedDeriv n y 0 = 0 := by
  induction n with
  | zero => intro s y y' _ h0 _; simpa using h0
  | succ n ih =>
    intro s y y' h h0 h1
    have e : deriv y = y' := funext fun z ↦ (h.1 z).deriv
    rw [iteratedDeriv_succ', e]
    exact ih _ _ _ h.derivative h1 (by simp [h0])

/-- A solution is determined by its value and its derivative at the origin. -/
theorem unique (h : IsWeber s y y') (hu : IsWeber s u u') (h0 : y 0 = u 0) (h1 : y' 0 = u' 0) :
    y = u := by
  have h2 := h.add (hu.const_mul (-1))
  have hd : Differentiable ℂ fun z ↦ y z + -1 * u z := fun z ↦ (h2.1 z).differentiableAt
  funext z
  have h3 := taylorSeries_eq_of_entire' (c := 0) (z := z) hd
  simp only [iteratedDeriv_zero _ s _ _ h2 (by simp [h0]) (by simp [h1]), mul_zero, zero_mul,
    tsum_zero] at h3
  linear_combination -h3

end IsWeber

/-! ### The function `weberH` -/

/-- The entire function `exp (z² / 4) U(s - 1/2, z)`, where `U` is Weber's parabolic cylinder
function. If `s = -n` it is the probabilists' Hermite polynomial of degree `n`. -/
noncomputable def weberH (s z : ℂ) : ℂ :=
  π * 2 ^ (-(s / 2)) * (Gamma ((s + 1) / 2))⁻¹ * regularizedHGFun {s / 2} {1 / 2} (z ^ 2 / 2) +
    -(π * 2 ^ (-(s / 2)) * (√2 : ℂ)⁻¹ * (Gamma (s / 2))⁻¹) *
      (z * regularizedHGFun {(s + 1) / 2} {3 / 2} (z ^ 2 / 2))

/-- **Weber's parabolic cylinder function** `U(a, z)` [DLMF 12.2]. -/
noncomputable def parabolicU (a z : ℂ) : ℂ := exp (-z ^ 2 / 4) * weberH (a + 1 / 2) z

/-- **Whittaker's parabolic cylinder function** `D_α(z) = U(-1/2 - α, z)` [DLMF 12.2.5]. -/
noncomputable def whittakerD (α z : ℂ) : ℂ := parabolicU (-1 / 2 - α) z

theorem weberH_eq_parabolicU (a z : ℂ) :
    weberH (a + 1 / 2) z = exp (z ^ 2 / 4) * parabolicU a z := by
  rw [parabolicU, ← mul_assoc, ← exp_add]; ring_nf; simp

theorem sqrt_pi_mul_self : (√π : ℂ) * √π = π := by
  rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]

theorem sqrt_pi_ne_zero : (√π : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'

theorem Gamma_half : Gamma (1 / 2) = (√π : ℂ) := by
  rw [Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; norm_num

theorem Gamma_three_halves : Gamma (3 / 2) = (√π : ℂ) / 2 := by
  rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num), Gamma_half]; ring

private theorem isWeber_even (s : ℂ) :
    IsWeber s (fun z ↦ regularizedHGFun {s / 2} {1 / 2} (z ^ 2 / 2))
      fun z ↦ z * (s / 2 * regularizedHGFun {s / 2 + 1} {1 / 2 + 1} (z ^ 2 / 2)) := by
  have hx : ∀ z : ℂ, HasDerivAt (fun z : ℂ ↦ z ^ 2 / 2) z z := fun z ↦
    ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by push_cast; ring)
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · refine ((hasDerivAt_kummer (s / 2) (1 / 2) (z ^ 2 / 2)).comp z (hx z)).congr_deriv ?_
    ring
  · refine ((hasDerivAt_id z).mul
      ((hasDerivAt_kummer_deriv (s / 2) (1 / 2) (z ^ 2 / 2)).comp z (hx z))).congr_deriv ?_
    have h := kummer_contiguous (s / 2) (1 / 2) (z ^ 2 / 2)
    simp only [id, Function.comp]
    linear_combination -s * h

private theorem isWeber_odd (s : ℂ) :
    IsWeber s (fun z ↦ z * regularizedHGFun {(s + 1) / 2} {3 / 2} (z ^ 2 / 2))
      fun z ↦ regularizedHGFun {(s + 1) / 2} {3 / 2} (z ^ 2 / 2) +
        z ^ 2 * ((s + 1) / 2 * regularizedHGFun {(s + 1) / 2 + 1} {3 / 2 + 1} (z ^ 2 / 2)) := by
  have hx : ∀ z : ℂ, HasDerivAt (fun z : ℂ ↦ z ^ 2 / 2) z z := fun z ↦
    ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by push_cast; ring)
  have h1 := fun z ↦ (hasDerivAt_kummer ((s + 1) / 2) (3 / 2) (z ^ 2 / 2)).comp z (hx z)
  have h2 := fun z ↦ (hasDerivAt_kummer_deriv ((s + 1) / 2) (3 / 2) (z ^ 2 / 2)).comp z (hx z)
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · refine ((hasDerivAt_id z).mul (h1 z)).congr_deriv ?_
    simp only [id, Function.comp]; ring
  · refine ((h1 z).add ((hasDerivAt_pow 2 z).mul (h2 z))).congr_deriv ?_
    have h := kummer_contiguous ((s + 1) / 2) (3 / 2) (z ^ 2 / 2)
    simp only [Function.comp]
    push_cast
    linear_combination -(s + 1) * z * h

theorem weberH_zero (s : ℂ) : weberH s 0 = (√π : ℂ) * 2 ^ (-(s / 2)) * (Gamma ((s + 1) / 2))⁻¹ := by
  have h := sqrt_pi_mul_self
  have h0 := sqrt_pi_ne_zero
  simp only [weberH, zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, kummer_zero, Gamma_half, ← h]
  field_simp

private theorem exists_isWeber (s : ℂ) : ∃ y', IsWeber s (weberH s) y' ∧
    y' 0 = -((√2 : ℂ) * √π * 2 ^ (-(s / 2)) * (Gamma (s / 2))⁻¹) := by
  refine ⟨_, ((isWeber_even s).const_mul _).add ((isWeber_odd s).const_mul _), ?_⟩
  have h := sqrt_pi_mul_self
  have h0 := sqrt_pi_ne_zero
  have h2 : (√2 : ℂ) * √2 = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3 : (√2 : ℂ) ≠ 0 := by intro h; simp [h] at h2
  simp only [zero_mul, mul_zero, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, kummer_zero, Gamma_three_halves, ← h]
  field_simp
  linear_combination (Gamma (s / 2))⁻¹ * h2

theorem two_cpow_half_add (s : ℂ) : (2 : ℂ) ^ (-((s + 1) / 2)) * √2 = 2 ^ (-(s / 2)) := by
  have h : (√2 : ℂ) = 2 ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]; norm_num
  rw [h, ← cpow_add _ _ two_ne_zero]; congr 1; ring

private theorem inv_Gamma_half (s : ℂ) :
    (Gamma (s / 2))⁻¹ = s / 2 * (Gamma ((s + 1 + 1) / 2))⁻¹ := by
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]; congr 3; ring

private theorem deriv_eq (s : ℂ) {y' : ℂ → ℂ} (h : IsWeber s (weberH s) y')
    (h0 : y' 0 = -((√2 : ℂ) * √π * 2 ^ (-(s / 2)) * (Gamma (s / 2))⁻¹)) :
    y' = fun z ↦ -s * weberH (s + 1) z := by
  obtain ⟨u', hu, hu0⟩ := exists_isWeber (s + 1)
  have h2 : (√2 : ℂ) * √2 = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have e := two_cpow_half_add s
  refine h.derivative.unique (hu.const_mul (-s)) ?_ ?_
  · rw [h0, weberH_zero, inv_Gamma_half, ← e]
    linear_combination (-(s / 2) * √π * 2 ^ (-((s + 1) / 2)) * (Gamma ((s + 1 + 1) / 2))⁻¹) * h2
  · simp only [zero_mul, zero_add]
    rw [hu0, weberH_zero, ← e]; ring

theorem isWeber_weberH (s : ℂ) : IsWeber s (weberH s) fun z ↦ -s * weberH (s + 1) z := by
  obtain ⟨y', h, h0⟩ := exists_isWeber s
  rwa [deriv_eq s h h0] at h

theorem conj_two_cpow (a : ℂ) :
    (starRingEnd ℂ) ((2 : ℂ) ^ a) = 2 ^ (starRingEnd ℂ) a := by
  have h2 : arg 2 ≠ π := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, arg_ofReal_of_nonneg (by norm_num)]
    exact Real.pi_ne_zero.symm
  rw [cpow_conj _ _ h2, map_ofNat]

theorem weberH_conj (s z : ℂ) : (starRingEnd ℂ) (weberH s ((starRingEnd ℂ) z)) =
    weberH ((starRingEnd ℂ) s) z := by
  have h := isWeber_weberH s
  have h0 : ∀ s : ℂ, (starRingEnd ℂ) (weberH s 0) = weberH ((starRingEnd ℂ) s) 0 := by
    intro s
    simp only [weberH_zero, map_mul, map_inv₀, conj_ofReal, ← Gamma_conj, conj_two_cpow,
      map_neg, map_div₀, map_add, map_one, map_ofNat]
  have hc : IsWeber ((starRingEnd ℂ) s) (fun z ↦ (starRingEnd ℂ) (weberH s ((starRingEnd ℂ) z)))
      fun z ↦ (starRingEnd ℂ) (-s * weberH (s + 1) ((starRingEnd ℂ) z)) := by
    constructor
    · intro z
      have := (h.1 ((starRingEnd ℂ) z)).conj_conj
      rwa [conj_conj] at this
    · intro z
      have := (h.2 ((starRingEnd ℂ) z)).conj_conj
      rw [conj_conj] at this
      exact this.congr_deriv (by simp)
  refine congrFun (hc.unique (isWeber_weberH _) (by simp [h0]) ?_) z
  simp only [map_zero, map_mul, map_neg, h0, map_add, map_one]

/-- The derivative [DLMF 12.8.9]. -/
theorem hasDerivAt_weberH (s z : ℂ) : HasDerivAt (weberH s) (-s * weberH (s + 1) z) z :=
  (isWeber_weberH s).1 z

theorem differentiable_weberH (s : ℂ) : Differentiable ℂ (weberH s) := fun z ↦
  (hasDerivAt_weberH s z).differentiableAt

@[simp] theorem weberH_zero_left (z : ℂ) : weberH 0 z = 1 := by
  have h : IsWeber 0 (fun _ ↦ (1 : ℂ)) fun _ ↦ 0 :=
    ⟨fun z ↦ hasDerivAt_const z _, fun z ↦ (hasDerivAt_const z _).congr_deriv (by simp)⟩
  refine congrFun ((isWeber_weberH 0).unique h ?_ (by simp)) z
  rw [weberH_zero, zero_div, neg_zero, cpow_zero, zero_add, Gamma_half]
  field_simp [sqrt_pi_ne_zero]

private theorem recurrence_aux {s : ℂ} (hs : s ≠ 0) (z : ℂ) :
    weberH s z = z * weberH (s + 1) z + (s + 1) * weberH (s + 2) z := by
  have h1 := (isWeber_weberH s).2 z
  have h2 := (hasDerivAt_weberH (s + 1) z).const_mul (-s)
  have h3 := h1.unique h2
  rw [show s + 1 + 1 = s + 2 by ring] at h3
  refine mul_left_cancel₀ hs ?_
  linear_combination h3

/-- The three-term recurrence [DLMF 12.8.1]. -/
theorem weberH_recurrence (s z : ℂ) :
    weberH s z = z * weberH (s + 1) z + (s + 1) * weberH (s + 2) z := by
  rcases eq_or_ne s 0 with rfl | hs
  · have hd : ∀ z, HasDerivAt (fun z ↦ z * weberH (0 + 1) z + (0 + 1) * weberH (0 + 2) z) 0 z := by
      intro z
      refine (((hasDerivAt_id z).mul (hasDerivAt_weberH (0 + 1) z)).add
        ((hasDerivAt_weberH (0 + 2) z).const_mul (0 + 1))).congr_deriv ?_
      have h := recurrence_aux one_ne_zero z
      norm_num at h ⊢
      linear_combination h
    have h1 := is_const_of_deriv_eq_zero (fun z ↦ (hd z).differentiableAt)
      (fun z ↦ (hd z).deriv) z 0
    rw [weberH_zero_left, h1, zero_mul, zero_add, weberH_zero,
      show ((0 + 2 + 1) / 2 : ℂ) = 3 / 2 by norm_num, Gamma_three_halves,
      show (-((0 + 2) / 2) : ℂ) = -1 by norm_num, cpow_neg_one]
    field_simp [sqrt_pi_ne_zero]
    norm_num
  · exact recurrence_aux hs z

/-! ### The connection formula -/

private theorem inv_Gamma_duplication (s : ℂ) : (Gamma (s / 2))⁻¹ * (Gamma ((s + 1) / 2))⁻¹ * √π =
    (Gamma s)⁻¹ * (2 ^ (-(s / 2)))⁻¹ * (2 ^ (-(s / 2)))⁻¹ / 2 := by
  have h := congrArg Inv.inv (Gamma_mul_Gamma_add_half (s / 2))
  rw [show s / 2 + 1 / 2 = (s + 1) / 2 by ring, show 2 * (s / 2) = s by ring, mul_inv, mul_inv,
    mul_inv, ← cpow_neg] at h
  have h1 : (2 : ℂ) ^ (-(1 - s)) = (2 ^ (-(s / 2)))⁻¹ * (2 ^ (-(s / 2)))⁻¹ / 2 := by
    rw [← cpow_neg, ← cpow_add _ _ two_ne_zero, show -(1 - s) = - -(s / 2) + - -(s / 2) - 1 by ring,
      cpow_sub _ _ two_ne_zero, cpow_one]
  rw [h, h1]
  field_simp [sqrt_pi_ne_zero]

private theorem inv_Gamma_reflection (s : ℂ) :
    π * (Gamma (s / 2))⁻¹ * (Gamma ((1 - s + 1) / 2))⁻¹ = sin (π * (s / 2)) := by
  have h := congrArg Inv.inv (Gamma_mul_Gamma_one_sub (s / 2))
  rw [mul_inv, inv_div, show 1 - s / 2 = (1 - s + 1) / 2 by ring] at h
  rw [mul_assoc, h, mul_div_cancel₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero)]

private theorem connection_zero (s : ℂ) : weberH s 0 * (1 - exp (π * s * I)) =
    √2 * √π * (Gamma s)⁻¹ * exp (π * (s - 1) / 2 * I) * weberH (1 - s) 0 := by
  have hs : sin (π * (s / 2)) = (exp (-(π * s / 2 * I)) - exp (π * s / 2 * I)) * I / 2 := by
    rw [sin]; congr 5 <;> ring_nf
  have e1 : exp (π * s * I) = exp (π * s / 2 * I) * exp (π * s / 2 * I) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-(π * s / 2 * I)) * exp (π * s / 2 * I) = 1 := by rw [← exp_add]; simp
  have e3 : exp (π * (s - 1) / 2 * I) = -I * exp (π * s / 2 * I) := by
    rw [show π * (s - 1) / 2 * I = -(π / 2 * I) + π * s / 2 * I by ring, exp_add, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
  have hr := inv_Gamma_reflection s
  have hd := inv_Gamma_duplication s
  have hp := sqrt_pi_mul_self
  have e4 : (2 : ℂ) ^ (-((1 - s) / 2)) * √2 = (2 ^ (-(s / 2)))⁻¹ := by
    have := two_cpow_half_add (-s)
    rw [show (-s + 1) / 2 = (1 - s) / 2 by ring] at this
    rw [this, ← cpow_neg]; congr 1; ring
  have h2 : (2 : ℂ) ^ (-(s / 2)) ≠ 0 := by simp [cpow_eq_zero_iff]
  rw [hs] at hr
  rw [weberH_zero, weberH_zero, e1, e3]
  set E := exp (π * s / 2 * I)
  set E' := exp (-(π * s / 2 * I))
  set A := (Gamma (s / 2))⁻¹
  set B := (Gamma ((s + 1) / 2))⁻¹
  set D := (Gamma s)⁻¹
  set F := (Gamma ((1 - s + 1) / 2))⁻¹
  set T := (2 : ℂ) ^ (-(s / 2))
  have h3 : √π * A * B = D * (T⁻¹ * T⁻¹) / 2 := by linear_combination hd
  have h4 : 1 - E * E = -2 * I * E * (π * A * F) := by
    rw [hr]; linear_combination (1 - E * E) * I_sq + e2 * I ^ 2
  have h5 : √2 * √π * D * (-I * E) * (√π * 2 ^ (-((1 - s) / 2)) * F) =
      π * D * (-I * E) * T⁻¹ * F := by
    linear_combination √π * √π * D * (-I * E) * F * e4 + D * (-I * E) * T⁻¹ * F * hp
  rw [h5, h4]
  have h6 : T * T⁻¹ = 1 := mul_inv_cancel₀ h2
  linear_combination (-2 * I * E * π * F * T) * h3 - I * E * π * F * D * T⁻¹ * h6

private theorem isWeber_neg (s : ℂ) :
    IsWeber s (fun z ↦ weberH s (-z)) fun z ↦ s * weberH (s + 1) (-z) := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · refine ((hasDerivAt_weberH s (-z)).comp z (hasDerivAt_neg z)).congr_deriv ?_
    ring
  · refine (((hasDerivAt_weberH (s + 1) (-z)).comp z (hasDerivAt_neg z)).const_mul s).congr_deriv ?_
    rw [show s + 1 + 1 = s + 2 by ring]
    linear_combination -s * weberH_recurrence s (-z)

private theorem isWeber_rotate (s : ℂ) :
    IsWeber s (fun z ↦ exp (z ^ 2 / 2) * weberH (1 - s) (I * z)) fun z ↦
      exp (z ^ 2 / 2) * (z * weberH (1 - s) (I * z) +
        I * (-(1 - s) * weberH (1 - s + 1) (I * z))) := by
  have hI : ∀ z : ℂ, HasDerivAt (fun z : ℂ ↦ I * z) I z := fun z ↦ by
    simpa using (hasDerivAt_id z).const_mul I
  have he : ∀ z : ℂ, HasDerivAt (fun z : ℂ ↦ exp (z ^ 2 / 2)) (exp (z ^ 2 / 2) * z) z := fun z ↦
    (((hasDerivAt_pow 2 z).div_const 2).cexp).congr_deriv (by push_cast; ring)
  have h1 := fun z ↦ ((isWeber_weberH (1 - s)).1 (I * z)).comp z (hI z)
  have h2 := fun z ↦ ((isWeber_weberH (1 - s)).2 (I * z)).comp z (hI z)
  refine ⟨fun z ↦ ((he z).mul (h1 z)).congr_deriv ?_, fun z ↦
    ((he z).mul (((hasDerivAt_id z).mul (h1 z)).add ((h2 z).const_mul I))).congr_deriv ?_⟩
  · simp only [Function.comp]; ring
  · simp only [Function.comp, id, Pi.add_apply, Pi.mul_apply]
    linear_combination (exp (z ^ 2 / 2) * ((1 - s) * weberH (1 - s) (I * z) +
      I * z * (-(1 - s) * weberH (1 - s + 1) (I * z)))) * I_sq

/-- **The connection formula** [DLMF 12.2.19]. -/
theorem weberH_connection (s z : ℂ) : weberH s z = exp (π * s * I) * weberH s (-z) +
    √2 * √π * (Gamma s)⁻¹ * exp (π * (s - 1) / 2 * I) *
      (exp (z ^ 2 / 2) * weberH (1 - s) (I * z)) := by
  refine congrFun ((isWeber_weberH s).unique (((isWeber_neg s).const_mul _).add
    ((isWeber_rotate s).const_mul _)) ?_ ?_) z
  · have h := connection_zero s
    simp only [neg_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, exp_zero, one_mul]
    linear_combination h
  · have h := connection_zero (s + 1)
    have h1 := weberH_recurrence (-s) 0
    have e1 : exp (π * (s + 1) * I) = -exp (π * s * I) := by
      rw [mul_add, add_mul, exp_add, mul_one, exp_pi_mul_I]; ring
    have e2 : exp (π * (s + 1 - 1) / 2 * I) = I * exp (π * (s - 1) / 2 * I) := by
      rw [show π * (s + 1 - 1) / 2 * I = π / 2 * I + π * (s - 1) / 2 * I by ring, exp_add,
        exp_pi_div_two_mul_I]
    have e3 := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s
    rw [e1, e2, show 1 - (s + 1) = -s by ring, h1, show -s + 2 = 1 - s + 1 by ring] at h
    simp only [neg_zero, mul_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, exp_zero, one_mul]
    rw [e3]
    linear_combination -s * h

/-! ### Integral representation -/

theorem half_cpow (a : ℂ) : (1 / 2 : ℂ) ^ (-a) = 2 ^ a := by
  have h : arg 2 ≠ π := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg (by norm_num)]
    exact Real.pi_pos.ne
  rw [one_div, inv_cpow _ _ h, cpow_neg, inv_inv]

private theorem re_exp_pos {φ : ℝ} (h : |φ| < π / 2) : 0 < (exp (φ * I)).re := by
  rw [exp_ofReal_mul_I_re]; exact Real.cos_pos_of_mem_Ioo (abs_lt.1 h)

/-- The integral representation [DLMF 12.5.1], along the ray `arg t = φ`, for `|φ| < π / 4`. -/
theorem Gamma_mul_weberH {s : ℂ} (hs : 0 < s.re) {φ : ℝ} (hφ : |φ| < π / 4) (z : ℂ) :
    Gamma s * weberH s z =
      exp (φ * s * I) * gaussLaplace (exp ((2 * φ : ℝ) * I)) s (exp (φ * I) * z) := by
  have hπ := Real.pi_pos
  have hc : 0 < (exp ((2 * φ : ℝ) * I)).re := re_exp_pos (by rw [abs_mul, abs_two]; linarith)
  have hconv : ∀ w, GaussLaplaceConv (exp ((2 * φ : ℝ) * I)) w := fun w ↦ Or.inl hc
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have hl : ∀ z : ℂ, HasDerivAt (fun z : ℂ ↦ exp (φ * I) * z) (exp (φ * I)) z := fun z ↦ by
    simpa using (hasDerivAt_id z).const_mul (exp (φ * I))
  have e2 : exp ((2 * φ : ℝ) * I) = exp (φ * I) * exp (φ * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have hW : IsWeber s
      (fun z ↦ exp (φ * s * I) * gaussLaplace (exp ((2 * φ : ℝ) * I)) s (exp (φ * I) * z))
      fun z ↦ exp (φ * s * I) * (-(exp (φ * I) *
        gaussLaplace (exp ((2 * φ : ℝ) * I)) (s + 1) (exp (φ * I) * z))) := by
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    · refine (((hasDerivAt_gaussLaplace (hconv _) hs).comp z (hl z)).const_mul _).congr_deriv ?_
      ring
    · refine ((((hasDerivAt_gaussLaplace (hconv _) hs1).comp z (hl z)).const_mul
        (exp (φ * I))).fun_neg.const_mul _).congr_deriv ?_
      have h := gaussLaplace_by_parts (hconv (exp (φ * I) * z)) hs
      rw [show s + 1 + 1 = s + 2 by ring]
      nth_rw 1 [e2] at h
      linear_combination exp (φ * s * I) * h
  have hval : ∀ a : ℂ, 0 < a.re → exp (φ * a * I) * gaussLaplace (exp ((2 * φ : ℝ) * I)) a 0 =
      1 / 2 * 2 ^ (a / 2) * Gamma (a / 2) := by
    intro a ha
    have h1 : (exp ((2 * φ : ℝ) * I) / 2) ^ (-(a / 2)) = exp (-(φ * a * I)) * 2 ^ (a / 2) := by
      rw [div_eq_mul_one_div, exp_mul_cpow (by norm_num), half_cpow]
      · congr 2; push_cast; ring
      · have h0 : arg (1 / 2 : ℂ) = 0 := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
          exact arg_ofReal_of_nonneg (by norm_num)
        rw [h0, zero_add]
        constructor <;> linarith [(abs_lt.1 hφ).1, (abs_lt.1 hφ).2]
    have h2 : exp (φ * a * I) * exp (-(φ * a * I)) = 1 := by rw [← exp_add]; simp
    rw [gaussLaplace_zero_right hc ha, h1]
    linear_combination (1 / 2 * 2 ^ (a / 2) * Gamma (a / 2)) * h2
  have hT : (2 : ℂ) ^ (-(s / 2)) * 2 ^ (s / 2) = 1 := by
    rw [← cpow_add _ _ two_ne_zero]; simp
  have hG0 : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hG1 : Gamma (s / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hs)
  have hG2 : Gamma ((s + 1) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hd := Gamma_mul_Gamma_add_half (s / 2)
  have hT0 : (2 : ℂ) ^ (-(s / 2)) ≠ 0 := left_ne_zero_of_mul_eq_one hT
  have e5 : (2 : ℂ) ^ (1 - s) = 2 * (2 ^ (-(s / 2)) * 2 ^ (-(s / 2))) := by
    rw [← cpow_add _ _ two_ne_zero, sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one]
    congr 2; ring
  rw [show s / 2 + 1 / 2 = (s + 1) / 2 by ring, show 2 * (s / 2) = s by ring, e5] at hd
  refine congrFun (((isWeber_weberH s).const_mul (Gamma s)).unique hW ?_ ?_) z
  · rw [mul_zero, hval s hs, weberH_zero]
    field_simp
    linear_combination -(2 ^ (s / 2)) * hd - 2 * Gamma s * √π * 2 ^ (-(s / 2)) * hT
  · have e6 : exp (φ * (s + 1) * I) = exp (φ * s * I) * exp (φ * I) := by
      rw [← exp_add]; congr 1; ring
    have h := hval (s + 1) hs1
    have e7 : (2 : ℂ) ^ ((s + 1) / 2) = 2 ^ (s / 2) * √2 := by
      have := two_cpow_half_add (-(s + 1))
      rw [show -((-(s + 1) + 1) / 2) = s / 2 by ring,
        show -(-(s + 1) / 2) = (s + 1) / 2 by ring] at this
      exact this.symm
    rw [e6, e7] at h
    rw [mul_zero, weberH_zero, show (s + 1 + 1) / 2 = s / 2 + 1 by ring]
    have hs0' : s ≠ 0 := by rintro rfl; simp at hs
    rw [Gamma_add_one _ (div_ne_zero hs0' two_ne_zero)]
    have e8 := two_cpow_half_add s
    have h22 : (√2 : ℂ) * √2 = 2 := by
      rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have e9 : (2 : ℂ) ^ (-((s + 1) / 2)) * 2 = 2 ^ (-(s / 2)) * √2 := by
      rw [← e8, mul_assoc, h22]
    trans -(1 / 2 * (2 ^ (s / 2) * √2) * Gamma ((s + 1) / 2))
    · field_simp
      linear_combination (2 ^ (s / 2) * √2) * hd - 2 * Gamma s * √π * e9 +
        2 * √2 * Gamma s * √π * 2 ^ (-(s / 2)) * hT
    · rw [← h]; ring

/-! ### The expansion at infinity -/

theorem norm_cpow_le_exp {z : ℂ} (hz : z ≠ 0) (h : |arg z| ≤ π) (s : ℂ) :
    ‖z ^ s‖ ≤ ‖z‖ ^ s.re * Real.exp (π * |s.im|) := by
  rw [norm_cpow_of_ne_zero hz, div_eq_mul_inv, ← Real.exp_neg]
  gcongr
  calc -(arg z * s.im) ≤ |arg z * s.im| := neg_le_abs _
    _ = |arg z| * |s.im| := abs_mul _ _
    _ ≤ _ := by gcongr

private theorem asymptotics_of_re_pos {s : ℂ} (hs : 0 < s.re) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
    z ≠ 0 → |arg z| ≤ 13 * π / 24 →
      ‖z ^ s * weberH s z - (1 - s * (s + 1) / 2 * (z ^ 2)⁻¹)‖ ≤ C / ‖z‖ ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussLaplace_asymptotics hs
  have hπ := Real.pi_pos
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  refine ⟨‖(Gamma s)⁻¹‖ * Real.exp (π * |s.im|) * Real.exp (π * |s.im|) * C, by positivity,
    fun z h0 hz ↦ ?_⟩
  obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : ℝ, |φ| ≤ 5 * π / 24 ∧ |arg z + φ| ≤ π / 3 := by
    rw [abs_le] at hz
    rcases le_total 0 (arg z) with h | h
    · exact ⟨-(5 * π / 24), by rw [abs_neg, abs_of_pos (by linarith)],
        abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact ⟨5 * π / 24, by rw [abs_of_pos (by linarith)], abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hφ1 := abs_le.1 hφ
  have hφ2 := abs_le.1 hφ'
  have hmem : arg z + φ ∈ Ioc (-π) π := ⟨by linarith, by linarith⟩
  have hw0 : exp (φ * I) * z ≠ 0 := mul_ne_zero (exp_ne_zero _) h0
  have hrep := Gamma_mul_weberH hs (φ := φ) (by linarith) z
  have hc : 0 ≤ (exp ((2 * φ : ℝ) * I)).re := by
    rw [exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hb := hC (exp ((2 * φ : ℝ) * I)) (exp (φ * I) * z) hc (norm_exp_ofReal_mul_I _).le hw0
    (norm_le_two_mul_re (by rwa [arg_exp_mul h0 hmem]))
  rw [exp_mul_cpow h0 hmem, exp_mul_cpow h0 hmem, norm_mul, norm_exp_ofReal_mul_I, one_mul] at hb
  set Q := gaussLaplace (exp ((2 * φ : ℝ) * I)) s (exp (φ * I) * z)
  have e1 : exp (φ * s * I) * exp (φ * -s * I) = 1 := by rw [← exp_add]; ring_nf; simp
  have e2 : exp (φ * s * I) * (exp ((2 * φ : ℝ) * I) * exp (φ * -(s + 2) * I)) = 1 := by
    rw [← exp_add, ← exp_add]; push_cast; ring_nf; simp
  have e3 : z ^ s * z ^ (-s) = 1 := by rw [← cpow_add _ _ h0]; simp
  have e4 : z ^ s * z ^ (-(s + 2)) = (z ^ 2)⁻¹ := by
    rw [← cpow_add _ _ h0, show s + -(s + 2) = -((2 : ℕ) : ℂ) by push_cast; ring, cpow_neg,
      cpow_natCast]
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  have e5 : Gamma (s + 2) = (s + 1) * (s * Gamma s) := by
    rw [show s + 2 = s + 1 + 1 by ring, Gamma_add_one _ hs1, Gamma_add_one _ hs0]
  have key : z ^ s * weberH s z - (1 - s * (s + 1) / 2 * (z ^ 2)⁻¹) =
      (Gamma s)⁻¹ * z ^ s * exp (φ * s * I) *
        (Q - (exp (φ * -s * I) * z ^ (-s) * Gamma s - exp ((2 * φ : ℝ) * I) / 2 *
          (exp (φ * -(s + 2) * I) * z ^ (-(s + 2)) * Gamma (s + 2)))) := by
    rw [e5]
    have hG' : (Gamma s)⁻¹ * Gamma s = 1 := inv_mul_cancel₀ hG
    linear_combination (Gamma s)⁻¹ * z ^ s * hrep - z ^ s * weberH s z * hG' +
      (Gamma s)⁻¹ * Gamma s * z ^ s * z ^ (-s) * e1 + (Gamma s)⁻¹ * Gamma s * e3 + hG' -
      (Gamma s)⁻¹ * Gamma s * s * (s + 1) / 2 * (z ^ s * z ^ (-(s + 2)) * e2 + e4) -
      s * (s + 1) / 2 * (z ^ 2)⁻¹ * hG'
  have hexp : ‖exp (φ * s * I)‖ ≤ Real.exp (π * |s.im|) := by
    rw [norm_exp]
    refine Real.exp_le_exp.2 ?_
    have : (φ * s * I).re = -(φ * s.im) := by simp
    rw [this]
    calc -(φ * s.im) ≤ |φ * s.im| := neg_le_abs _
      _ = |φ| * |s.im| := abs_mul _ _
      _ ≤ _ := by gcongr; linarith
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  rw [key, norm_mul, norm_mul, norm_mul]
  calc _ ≤ ‖(Gamma s)⁻¹‖ * (‖z‖ ^ s.re * Real.exp (π * |s.im|)) * Real.exp (π * |s.im|) *
        (C * ‖z‖ ^ (-(s.re + 4))) := by
        gcongr
        exact norm_cpow_le_exp h0 (abs_arg_le_pi z) s
    _ = ‖(Gamma s)⁻¹‖ * Real.exp (π * |s.im|) * Real.exp (π * |s.im|) * C *
        (‖z‖ ^ s.re * ‖z‖ ^ (-(s.re + 4))) := by ring
    _ = _ := by
        rw [← Real.rpow_add hn, show s.re + -(s.re + 4) = -((4 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hn.le, Real.rpow_natCast, div_eq_mul_inv]

/-- **The expansion at infinity** [DLMF 12.9.1], uniformly in the sector
`|arg z| ≤ 13 π / 24`, which is larger than a half-plane, for every complex order. -/
theorem exists_weberH_asymptotics (s : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
    1 ≤ ‖z‖ → |arg z| ≤ 13 * π / 24 →
      ‖z ^ s * weberH s z - (1 - s * (s + 1) / 2 * (z ^ 2)⁻¹)‖ ≤ C / ‖z‖ ^ 4 := by
  have key : ∀ (n : ℕ) (s : ℂ), -(n : ℝ) < s.re → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
      1 ≤ ‖z‖ → |arg z| ≤ 13 * π / 24 →
        ‖z ^ s * weberH s z - (1 - s * (s + 1) / 2 * (z ^ 2)⁻¹)‖ ≤ C / ‖z‖ ^ 4 := by
    intro n
    induction n with
    | zero =>
      intro s hs
      obtain ⟨C, h0, h⟩ := asymptotics_of_re_pos (s := s) (by simpa using hs)
      exact ⟨C, h0, fun z hz ↦ h z (norm_pos_iff.1 (by linarith))⟩
    | succ n ih =>
      intro s hs
      push_cast at hs
      obtain ⟨C, hC0, hC⟩ := ih (s + 1) (by simp; linarith)
      obtain ⟨D, hD0, hD⟩ := ih (s + 2) (by simp; linarith)
      refine ⟨C + ‖s + 1‖ * (‖(s + 2) * (s + 2 + 1) / 2‖ + D), by positivity, fun z hz ha ↦ ?_⟩
      have h0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have hn : 0 < ‖z‖ := by linarith
      have e1 : z ^ (s + 1) = z ^ s * z := by rw [cpow_add _ _ h0, cpow_one]
      have e2 : z ^ (s + 2) = z ^ s * z ^ 2 := by
        rw [cpow_add _ _ h0]; congr 1; exact_mod_cast cpow_natCast z 2
      have e : z ^ s * weberH s z - (1 - s * (s + 1) / 2 * (z ^ 2)⁻¹) =
          (z ^ (s + 1) * weberH (s + 1) z - (1 - (s + 1) * (s + 1 + 1) / 2 * (z ^ 2)⁻¹)) +
          (s + 1) * (-((s + 2) * (s + 2 + 1) / 2) * (z ^ 2)⁻¹ * (z ^ 2)⁻¹ + (z ^ 2)⁻¹ *
            (z ^ (s + 2) * weberH (s + 2) z - (1 - (s + 2) * (s + 2 + 1) / 2 * (z ^ 2)⁻¹))) := by
        rw [weberH_recurrence s z, e1, e2]
        field_simp
        ring
      have h2 : ‖(z ^ 2)⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)
      have h3 : ‖(z ^ 2)⁻¹‖ * ‖(z ^ 2)⁻¹‖ = 1 / ‖z‖ ^ 4 := by
        rw [norm_inv, norm_pow]; field_simp
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      calc _ ≤ C / ‖z‖ ^ 4 + ‖s + 1‖ * (‖(s + 2) * (s + 2 + 1) / 2‖ * (1 / ‖z‖ ^ 4) +
            1 * (D / ‖z‖ ^ 4)) := by
            refine add_le_add (hC z hz ha) (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, norm_mul, norm_neg, mul_assoc, h3]
            · rw [norm_mul]
              exact mul_le_mul h2 (hD z hz ha) (norm_nonneg _) zero_le_one
        _ = _ := by ring
  obtain ⟨n, hn⟩ := exists_nat_gt (-s.re)
  exact key n s (by linarith)

end Complex
