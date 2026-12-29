module

public import LocalParametrices.SpecialFunctions.KummerRelations
public import LocalParametrices.SpecialFunctions.TricomiIntegral
public import LocalParametrices.SpecialFunctions.BesselConnection
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tricomi's confluent hypergeometric function

Tricomi's function `U(a, b, z)` is many-valued in `z`. We therefore work with the entire function
`tricomiLog a b L = U(a, b, exp L)` of the logarithm `L` of `z`, for `b ∉ ℤ`; it is defined by
[DLMF 13.2.42].

* `tricomiLog_contiguous`, `hasDerivAt_tricomiLog`, `hasDerivAt_tricomiLog_add_one`.
* `tricomiLog_symm`: the symmetry `b ↦ 2 - b` [DLMF 13.2.40].
* `tricomiLog_connection`: the connection formula [DLMF 13.2.44].
* `tricomiIntegral_eq`: the integral representation [DLMF 13.4.4], also along rotated paths.

The extension to `b ∈ ℤ` and the expansion at infinity are in `TricomiGeneral.lean`.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace Complex

/-- Tricomi's function `U(a, b, z)` as an entire function of `L = log z`, for non-integer `b`
[DLMF 13.2.42]. -/
noncomputable def tricomiLog (a b L : ℂ) : ℂ :=
  π / sin (π * b) * ((Gamma (a - b + 1))⁻¹ * regularizedHGFun {a} {b} (exp L) -
    (Gamma a)⁻¹ * (exp ((1 - b) * L) * regularizedHGFun {a - b + 1} {2 - b} (exp L)))

variable {a b L : ℂ}

/-! ### Relations -/

theorem sin_pi_add_one (b : ℂ) : sin (π * (b + 1)) = -sin (π * b) := by
  rw [mul_add, mul_one, sin_add_pi]

theorem ne_neg_nat_of_sin_ne_zero (hb : sin (π * b) ≠ 0) (k : ℕ) : b ≠ -k := by
  rintro rfl
  apply hb
  rw [mul_neg, sin_neg, mul_comm, sin_nat_mul_pi, neg_zero]

theorem sin_pi_two_sub_ne_zero (hb : sin (π * b) ≠ 0) : sin (π * (2 - b)) ≠ 0 := by
  rw [show π * (2 - b) = 2 * π - π * b by ring, sin_two_pi_sub]; exact neg_ne_zero.2 hb

theorem inv_Gamma_mul_inv_Gamma_one_sub (s : ℂ) :
    (Gamma s)⁻¹ * (Gamma (1 - s))⁻¹ = sin (π * s) / π := by
  rw [← mul_inv, Gamma_mul_Gamma_one_sub, inv_div]

theorem inv_Gamma_eq (s : ℂ) : (Gamma s)⁻¹ = s * (Gamma (s + 1))⁻¹ :=
  one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s

/-- A contiguous relation [DLMF 13.3.10]. -/
theorem tricomiLog_contiguous (a b L : ℂ) : tricomiLog a b L =
    exp L * tricomiLog (a + 1) (b + 1) L - (b - a - 1) * tricomiLog (a + 1) b L := by
  have h1 := kummer_add_one_sub a b (exp L)
  have h2 := kummer_eq_add (a - b + 1) (1 - b) (exp L)
  have h3 := inv_Gamma_eq a
  have h4 := inv_Gamma_eq (a - b + 1)
  have h5 : exp ((1 - b) * L) = exp L * exp (-b * L) := by rw [← exp_add]; congr 1; ring
  rw [show (1 : ℂ) - b + 1 = 2 - b by ring] at h2
  simp only [tricomiLog]
  rw [sin_pi_add_one, show a + 1 - (b + 1) + 1 = a - b + 1 by ring,
    show a + 1 - b + 1 = a - b + 1 + 1 by ring, show (2 : ℂ) - (b + 1) = 1 - b by ring,
    show (1 : ℂ) - (b + 1) = -b by ring, h2, h3, h4, h5, div_neg]
  generalize π / sin (π * b) = S
  linear_combination S * (a - b + 1) * (Gamma (a - b + 1 + 1))⁻¹ * -h1

/-- The symmetry `U(a, b, z) = z^(1 - b) U(a - b + 1, 2 - b, z)` [DLMF 13.2.40]. -/
theorem tricomiLog_symm (a b L : ℂ) : tricomiLog a b L =
    exp ((1 - b) * L) * tricomiLog (a - b + 1) (2 - b) L := by
  have h : exp ((1 - b) * L) * exp ((1 - (2 - b)) * L) = 1 := by
    rw [← exp_add, show (1 - b) * L + (1 - (2 - b)) * L = 0 by ring, exp_zero]
  simp only [tricomiLog]
  rw [show π * (2 - b) = 2 * π - π * b by ring, sin_two_pi_sub,
    show a - b + 1 - (2 - b) + 1 = a by ring, show 2 - (2 - b) = b by ring, div_neg]
  linear_combination -(π / sin (π * b) * (Gamma (a - b + 1))⁻¹ *
    regularizedHGFun {a} {b} (exp L)) * h

theorem hasDerivAt_kummer_exp (a b L : ℂ) :
    HasDerivAt (fun L ↦ regularizedHGFun {a} {b} (exp L))
      (a * (regularizedHGFun {a + 1} {b} (exp L) - regularizedHGFun {a} {b} (exp L))) L := by
  refine ((hasDerivAt_kummer a b (exp L)).comp L (hasDerivAt_exp L)).congr_deriv ?_
  rw [kummer_add_one_sub]; ring

private theorem hasDerivAt_exp_mul (c L : ℂ) :
    HasDerivAt (fun L ↦ exp (c * L)) (c * exp (c * L)) L := by
  have h : HasDerivAt (fun L : ℂ ↦ c * L) c L := by simpa using (hasDerivAt_id L).const_mul c
  exact h.cexp.congr_deriv (mul_comm _ _)

/-- `z U'(a) = a (a - b + 1) U(a + 1) - a U(a)` [DLMF 13.3.25]. -/
theorem hasDerivAt_tricomiLog (a b L : ℂ) : HasDerivAt (tricomiLog a b)
    (a * (a - b + 1) * tricomiLog (a + 1) b L - a * tricomiLog a b L) L := by
  refine ((((hasDerivAt_kummer_exp a b L).const_mul (Gamma (a - b + 1))⁻¹).sub
    (((hasDerivAt_exp_mul (1 - b) L).mul
      (hasDerivAt_kummer_exp (a - b + 1) (2 - b) L)).const_mul (Gamma a)⁻¹)).const_mul
        (π / sin (π * b))).congr_deriv ?_
  simp only [tricomiLog]
  rw [show a + 1 - b + 1 = a - b + 1 + 1 by ring, inv_Gamma_eq a, inv_Gamma_eq (a - b + 1)]
  ring

/-- `z U'(a + 1) = (a + 1 - b + z) U(a + 1) - U(a)` [DLMF 13.3.24]. -/
theorem hasDerivAt_tricomiLog_add_one (a b L : ℂ) : HasDerivAt (tricomiLog (a + 1) b)
    ((a + 1 - b + exp L) * tricomiLog (a + 1) b L - tricomiLog a b L) L := by
  refine (hasDerivAt_tricomiLog (a + 1) b L).congr_deriv ?_
  have h1 := kummer_three_term a b (exp L)
  have h2 := kummer_three_term (a - b + 1) (2 - b) (exp L)
  simp only [tricomiLog]
  rw [show a + 1 + 1 - b + 1 = a - b + 1 + 1 + 1 by ring,
    show a + 1 - b + 1 = a - b + 1 + 1 by ring, inv_Gamma_eq a, inv_Gamma_eq (a + 1),
    inv_Gamma_eq (a - b + 1), inv_Gamma_eq (a - b + 1 + 1)]
  generalize π / sin (π * b) = S
  linear_combination S * (a - b + 1 + 1) * (Gamma (a - b + 1 + 1 + 1))⁻¹ * h1 -
    S * (a + 1) * (Gamma (a + 1 + 1))⁻¹ * exp ((1 - b) * L) * h2

theorem differentiable_tricomiLog (a b : ℂ) : Differentiable ℂ (tricomiLog a b) :=
  fun L ↦ (hasDerivAt_tricomiLog a b L).differentiableAt

/-- **The connection formula** [DLMF 13.2.44]. -/
theorem tricomiLog_connection (hb : sin (π * b) ≠ 0) (a L : ℂ) :
    exp (π * a * I) * tricomiLog a b (L + π * I) -
      exp (-(π * a * I)) * tricomiLog a b (L - π * I) =
    2 * π * I * (Gamma a)⁻¹ * (Gamma (a - b + 1))⁻¹ * (exp (-exp L) * tricomiLog (b - a) b L) := by
  have e1 : exp (L + π * I) = -exp L := by rw [exp_add, exp_pi_mul_I]; ring
  have e2 : exp (L - π * I) = -exp L := by rw [exp_sub, exp_pi_mul_I]; ring
  have k1 := kummer_transformation (ne_neg_nat_of_sin_ne_zero hb) a (exp L)
  have k2 := kummer_transformation (ne_neg_nat_of_sin_ne_zero (sin_pi_two_sub_ne_zero hb))
    (a - b + 1) (exp L)
  rw [show (2 : ℂ) - b - (a - b + 1) = 1 - a by ring] at k2
  have k3 : exp (-exp L) * exp (exp L) = 1 := by rw [← exp_add]; simp
  have g1 := inv_Gamma_mul_inv_Gamma_one_sub a
  have g2 := inv_Gamma_mul_inv_Gamma_one_sub (a - b + 1)
  rw [show 1 - (a - b + 1) = b - a by ring] at g2
  have s1 : sin (π * a) = (exp (-(π * a * I)) - exp (π * a * I)) * I / 2 := by
    rw [sin]; ring_nf
  have s2 : sin (π * (a - b + 1)) = -(exp (-(π * a * I)) * exp (π * b * I) -
      exp (π * a * I) * exp (-(π * b * I))) * I / 2 := by
    rw [sin_pi_add_one, sin, ← exp_add, ← exp_add]; ring_nf
  have p1 : exp ((1 - b) * (L + π * I)) = -(exp ((1 - b) * L) * exp (-(π * b * I))) := by
    rw [show (1 - b) * (L + π * I) = (1 - b) * L + -(π * b * I) + π * I by ring, exp_add, exp_add,
      exp_pi_mul_I]; ring
  have p2 : exp ((1 - b) * (L - π * I)) = -(exp ((1 - b) * L) * exp (π * b * I)) := by
    rw [show (1 - b) * (L - π * I) = (1 - b) * L + π * b * I - π * I by ring, exp_sub, exp_add,
      exp_pi_mul_I]; ring
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [eq_div_iff hpi, s1] at g1
  rw [eq_div_iff hpi, s2] at g2
  simp only [tricomiLog]
  rw [e1, e2, p1, p2, show b - a - b + 1 = 1 - a by ring, k1, k2]
  generalize regularizedHGFun {a} {b} (-exp L) = m₁
  generalize regularizedHGFun {a - b + 1} {2 - b} (-exp L) = m₂
  generalize π / sin (π * b) = S
  generalize exp ((1 - b) * L) = E
  generalize exp (-exp L) = F at k3 ⊢
  generalize exp (exp L) = F' at k3 ⊢
  generalize exp (π * a * I) = A at g1 g2 ⊢
  generalize exp (-(π * a * I)) = A' at g1 g2 ⊢
  generalize exp (π * b * I) = B at g2 ⊢
  generalize exp (-(π * b * I)) = B' at g2 ⊢
  generalize (Gamma a)⁻¹ = c₁ at g1 ⊢
  generalize (Gamma (1 - a))⁻¹ = c₂ at g1 ⊢
  generalize (Gamma (a - b + 1))⁻¹ = c₃ at g2 ⊢
  generalize (Gamma (b - a))⁻¹ = c₄ at g2 ⊢
  linear_combination -(2 * π * I * c₁ * c₃ * S * (c₂ * m₁ - c₄ * E * m₂)) * k3 -
    2 * I * S * c₃ * m₁ * g1 + 2 * I * S * c₁ * E * m₂ * g2 -
    S * (c₃ * m₁ * (A' - A) + c₁ * E * m₂ * (A' * B - A * B')) * I_sq

/-! ### The integral representation -/

/-- `y` solves Kummer's equation in the right half-plane, with derivative `y'`. -/
private def IsKummer (a b : ℂ) (y y' : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.re → HasDerivAt y (y' z) z ∧ HasDerivAt y' (((z - b) * y' z + a * y z) / z) z

private theorem ne_zero_of_re_pos' {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by rintro rfl; simp at hz

/-- The Wronskian of two solutions. -/
private theorem IsKummer.wronskian {y y' u u' : ℂ → ℂ} (h : IsKummer a b y y')
    (hu : IsKummer a b u u') {ℓ : ℂ} (hl : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ b * exp (-r) *
      (y r * u' r - y' r * u r)) (𝓝[>] 0) (𝓝 ℓ)) {z : ℂ} (hz : 0 < z.re) :
    z ^ b * exp (-z) * (y z * u' z - y' z * u z) = ℓ := by
  set W : ℂ → ℂ := fun z ↦ z ^ b * exp (-z) * (y z * u' z - y' z * u z)
  have hW : ∀ w ∈ {w : ℂ | 0 < w.re}, HasDerivWithinAt W 0 {w : ℂ | 0 < w.re} w := by
    intro w hw
    have hw : 0 < w.re := hw
    have h0 := ne_zero_of_re_pos' hw
    obtain ⟨h1, h2⟩ := h w hw
    obtain ⟨h3, h4⟩ := hu w hw
    have h5 := ((hasStrictDerivAt_cpow_const (c := b) (Or.inl hw : w ∈ slitPlane)).hasDerivAt.mul
      (hasDerivAt_id w).fun_neg.cexp).mul ((h1.mul h4).sub (h2.mul h3))
    refine (h5.congr_deriv ?_).hasDerivWithinAt
    rw [cpow_sub _ _ h0, cpow_one]
    simp only [Pi.mul_apply, Pi.sub_apply, id]
    field_simp
    ring
  have hc : ∀ r : ℝ, 0 < r → W r = W z := by
    intro r hr
    have h1 := (convex_halfSpace_re_gt 0).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hW
      (by simp) (x := z) (y := r) hz (by simpa using hr)
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
  filter_upwards [self_mem_nhdsWithin] with r hr using (hc r hr).symm

private theorem tendsto_ofReal_cpow_zero {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ w) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuousAt_ofReal_cpow_const 0 w (Or.inl hw)).tendsto
  have h0 : w ≠ 0 := by rintro rfl; simp at hw
  rw [ofReal_zero, zero_cpow h0] at h
  exact h.mono_left nhdsWithin_le_nhds

private theorem isKummer_M (a b : ℂ) : IsKummer a b (regularizedHGFun {a} {b})
    fun z ↦ a * regularizedHGFun {a + 1} {b + 1} z := fun z hz ↦ by
  have h0 := ne_zero_of_re_pos' hz
  refine ⟨hasDerivAt_kummer a b z, (hasDerivAt_kummer_deriv a b z).congr_deriv ?_⟩
  rw [eq_div_iff h0]
  linear_combination -a * kummer_contiguous a b z

private theorem isKummer_N (a b : ℂ) : IsKummer a b
    (fun z ↦ z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z)
    fun z ↦ (1 - b) * z ^ (-b) * regularizedHGFun {a - b + 1} {2 - b} z +
      z ^ (1 - b) * ((a - b + 1) * regularizedHGFun {a - b + 1 + 1} {2 - b + 1} z) := fun z hz ↦ by
  have h0 := ne_zero_of_re_pos' hz
  have hp : ∀ c : ℂ, HasDerivAt (fun z : ℂ ↦ z ^ c) (c * z ^ (c - 1)) z := fun c ↦
    (hasStrictDerivAt_cpow_const (Or.inl hz : z ∈ slitPlane)).hasDerivAt
  have hm := hasDerivAt_kummer (a - b + 1) (2 - b) z
  have hm1 := hasDerivAt_kummer_deriv (a - b + 1) (2 - b) z
  have p1 : z ^ (1 - b) = z ^ (-b) * z := by
    rw [show 1 - b = -b + 1 by ring, cpow_add _ _ h0, cpow_one]
  have p2 : z ^ (-b - 1) * z = z ^ (-b) := by
    rw [cpow_sub _ _ h0, cpow_one, div_mul_cancel₀ _ h0]
  refine ⟨((hp (1 - b)).mul hm).congr_deriv ?_,
    ((((hp (-b)).const_mul (1 - b)).mul hm).add ((hp (1 - b)).mul hm1)).congr_deriv ?_⟩
  · rw [show (1 : ℂ) - b - 1 = -b by ring]
  · dsimp only
    rw [show (1 : ℂ) - b - 1 = -b by ring, p1, eq_div_iff h0]
    generalize z ^ (-b) = P at p2 ⊢
    linear_combination -P * z * (a - b + 1) * kummer_contiguous (a - b + 1) (2 - b) z -
      b * (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z * p2

private theorem isKummer_integral (ha : 0 < a.re) (b : ℂ) :
    IsKummer a b (fun z ↦ tricomiIntegral z a (b - a - 1) 1)
      fun z ↦ -tricomiIntegral z (a + 1) (b - a - 1) 1 := fun z hz ↦ by
  have h0 := ne_zero_of_re_pos' hz
  have h1 := one_mem_besselSector
  have ha1 : 0 < (a + 1).re := by simp; linarith
  refine ⟨hasDerivAt_tricomiIntegral hz ha _ h1,
    (hasDerivAt_tricomiIntegral hz ha1 _ h1).fun_neg.congr_deriv ?_⟩
  have e1 := tricomiIntegral_by_parts hz ha (b - a - 1) h1
  have e2 := tricomiIntegral_add_one hz ha (b - a - 1) h1
  have e3 := tricomiIntegral_add_one hz ha1 (b - a - 1) h1
  rw [e2, e3] at e1
  rw [eq_div_iff h0]
  simp only [inv_one] at e1
  linear_combination e1

/-- The integral representation in the strip `0 < re b < 1`. -/
private theorem integral_strip (ha : 0 < a.re) (h0 : 0 < b.re) (h1 : b.re < 1)
    (hb : sin (π * b) ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    tricomiIntegral z a (b - a - 1) 1 = Gamma a * tricomiLog a b (log z) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos h0
  have hGb1 : Gamma (1 - b) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hrefl := inv_Gamma_mul_inv_Gamma_one_sub b
  set A := Gamma a * (π / sin (π * b) * (Gamma (a - b + 1))⁻¹)
  set B := π / sin (π * b)
  have hM := isKummer_M a b
  have hN := isKummer_N a b
  have hJ := isKummer_integral ha b
  have hBs : B * (sin (π * b) / π) = 1 := by simp only [B]; field_simp
  have hBb : B * (Gamma b)⁻¹ = Gamma (1 - b) := by
    linear_combination B * Gamma (1 - b) * hrefl + Gamma (1 - b) * hBs -
      B * (Gamma b)⁻¹ * mul_inv_cancel₀ hGb1
  have hBb1 : B * (Gamma (1 - b))⁻¹ = Gamma b := by
    linear_combination B * Gamma b * hrefl + Gamma b * hBs -
      B * (Gamma (1 - b))⁻¹ * mul_inv_cancel₀ hGb
  set M := regularizedHGFun {a} {b}
  set M' : ℂ → ℂ := fun z ↦ a * regularizedHGFun {a + 1} {b + 1} z
  set m := regularizedHGFun {a - b + 1} {2 - b}
  set m' : ℂ → ℂ := fun z ↦ (a - b + 1) * regularizedHGFun {a - b + 1 + 1} {2 - b + 1} z
  set J : ℂ → ℂ := fun z ↦ tricomiIntegral z a (b - a - 1) 1
  set J' : ℂ → ℂ := fun z ↦ -tricomiIntegral z (a + 1) (b - a - 1) 1
  set N : ℂ → ℂ := fun z ↦ z ^ (1 - b) * m z
  set N' : ℂ → ℂ := fun z ↦ (1 - b) * z ^ (-b) * m z + z ^ (1 - b) * m' z
  set D : ℂ → ℂ := fun z ↦ J z - (A * M z - B * N z)
  set D' : ℂ → ℂ := fun z ↦ J' z - (A * M' z - B * N' z)
  have hD : IsKummer a b D D' := fun z hz ↦ by
    obtain ⟨j1, j2⟩ := hJ z hz
    obtain ⟨k1, k2⟩ := hM z hz
    obtain ⟨n1, n2⟩ := hN z hz
    exact ⟨j1.sub ((k1.const_mul A).sub (n1.const_mul B)),
      (j2.sub ((k2.const_mul A).sub (n2.const_mul B))).congr_deriv (by simp only [D, D']; ring)⟩
  -- limits at the origin
  have hcont : ∀ f : ℂ → ℂ, ContinuousAt f 0 → Tendsto (fun r : ℝ ↦ f r) (𝓝[>] 0) (𝓝 (f 0)) := by
    intro f hf
    have h2 : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hf.tendsto.comp h2
  have lM := hcont M (hasDerivAt_kummer a b 0).continuousAt
  have lM' := hcont M' (hasDerivAt_kummer_deriv a b 0).continuousAt
  have lm := hcont m (hasDerivAt_kummer _ _ 0).continuousAt
  have lm' := hcont m' (hasDerivAt_kummer_deriv _ _ 0).continuousAt
  have le := hcont (fun z ↦ exp (-z)) (by fun_prop)
  have hM0 : M 0 = (Gamma b)⁻¹ := kummer_zero _ _
  have hm0 : m 0 = (Gamma (2 - b))⁻¹ := kummer_zero _ _
  have lb := tendsto_ofReal_cpow_zero h0
  have lb1 := tendsto_ofReal_cpow_zero (w := 1 - b) (by simp; linarith)
  have lr : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] 0) (𝓝 0) := hcont id continuousAt_id
  have lN : Tendsto (fun r : ℝ ↦ N r) (𝓝[>] 0) (𝓝 0) := by simpa using lb1.mul lm
  have lN' : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ b * N' r) (𝓝[>] 0) (𝓝 (Gamma (1 - b))⁻¹) := by
    have h2 := (lm.const_mul (1 - b)).add (lr.mul lm')
    have h3 : (1 - b) * m 0 + 0 * m' 0 = (Gamma (1 - b))⁻¹ := by
      rw [hm0, inv_Gamma_eq (1 - b), show 1 - b + 1 = 2 - b by ring]; ring
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hr)
    have p1 : (r : ℂ) ^ (1 - b) = (r : ℂ) ^ (-b) * r := by
      rw [show 1 - b = -b + 1 by ring, cpow_add _ _ hr0, cpow_one]
    have p2 : (r : ℂ) ^ b * (r : ℂ) ^ (-b) = 1 := by rw [← cpow_add _ _ hr0]; simp
    simp only [N']
    rw [p1]
    linear_combination -((1 - b) * m r + r * m' r) * p2
  have lJ : Tendsto (fun r : ℝ ↦ J r) (𝓝[>] 0) (𝓝 (A * (Gamma b)⁻¹)) := by
    have h2 := tendsto_tricomiIntegral_zero (a := a) (s := b - a - 1) ha (by simp; linarith)
    convert! h2 using 2
    rw [show -(a + (b - a - 1)) = 1 - b by ring, show -(b - a - 1) = a - b + 1 by ring]
    simp only [A]
    linear_combination Gamma a * (Gamma (a - b + 1))⁻¹ * hBb
  have lJ' : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ b * J' r) (𝓝[>] 0) (𝓝 (-(B * (Gamma (1 - b))⁻¹))) := by
    have h2 := (tendsto_cpow_mul_tricomiIntegral_zero (a := a + 1) (s := b - a - 1)
      (by simp; linarith) (by simp; linarith)).neg
    rw [show a + 1 + (b - a - 1) = b by ring] at h2
    convert! h2 using 2
    · simp only [J']; ring
    · rw [hBb1]
  have lD : Tendsto (fun r : ℝ ↦ D r) (𝓝[>] 0) (𝓝 0) := by
    have h2 := lJ.sub ((lM.const_mul A).sub (lN.const_mul B))
    rw [hM0, mul_zero, sub_zero, sub_self] at h2
    exact h2
  have lD' : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ b * D' r) (𝓝[>] 0) (𝓝 0) := by
    have h2 := lJ'.sub (((lb.mul lM').const_mul A).sub (lN'.const_mul B))
    rw [show -(B * (Gamma (1 - b))⁻¹) - (A * (0 * M' 0) - B * (Gamma (1 - b))⁻¹) = 0 by ring] at h2
    refine h2.congr fun r ↦ ?_
    simp only [D']; ring
  -- the three Wronskians
  have w1 := hD.wronskian hM (ℓ := 0) (by
    have h2 := le.mul ((lD.mul (lb.mul lM')).sub (lD'.mul lM))
    rw [show exp (-0) * (0 * (0 * M' 0) - 0 * M 0) = 0 by ring] at h2
    exact h2.congr fun r ↦ by ring) hz
  have w2 := hD.wronskian hN (ℓ := 0) (by
    have h2 := le.mul ((lD.mul lN').sub (lD'.mul lN))
    rw [show exp (-0) * (0 * (Gamma (1 - b))⁻¹ - 0 * 0) = 0 by ring] at h2
    exact h2.congr fun r ↦ by ring) hz
  have w3 := hM.wronskian hN (ℓ := (Gamma b)⁻¹ * (Gamma (1 - b))⁻¹) (by
    have h2 := le.mul ((lM.mul lN').sub ((lb.mul lM').mul lN))
    rw [hM0, show exp (-0) * ((Gamma b)⁻¹ * (Gamma (1 - b))⁻¹ - 0 * M' 0 * 0) =
      (Gamma b)⁻¹ * (Gamma (1 - b))⁻¹ by simp] at h2
    exact h2.congr fun r ↦ by ring) hz
  have hz0 := ne_zero_of_re_pos' hz
  have hP : z ^ b * exp (-z) ≠ 0 := mul_ne_zero (cpow_ne_zero_iff_of_exponent_ne_zero
    (by rintro rfl; simp at h0) |>.2 hz0) (exp_ne_zero _)
  have w1' := (mul_eq_zero.1 w1).resolve_left hP
  have w2' := (mul_eq_zero.1 w2).resolve_left hP
  have w4 : D z * ((Gamma b)⁻¹ * (Gamma (1 - b))⁻¹) = 0 := by
    rw [← w3]
    linear_combination z ^ b * exp (-z) * (M z * w2' - N z * w1')
  have w5 := (mul_eq_zero.1 w4).resolve_right (mul_ne_zero (inv_ne_zero hGb) (inv_ne_zero hGb1))
  have e1 : exp ((1 - b) * log z) = z ^ (1 - b) := by rw [cpow_def_of_ne_zero hz0, mul_comm]
  simp only [D, J, N] at w5
  rw [tricomiLog, exp_log hz0, e1]
  simp only [A, B] at w5
  linear_combination w5 + π / sin (π * b) * (z ^ (1 - b) * m z) * (mul_inv_cancel₀ hGa)

theorem sin_pi_ne_zero_iff : sin (π * b) ≠ 0 ↔ b ∈ (range ((↑) : ℤ → ℂ))ᶜ := by
  rw [mem_compl_iff, not_iff_not, sin_eq_zero_iff]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, mul_left_cancel₀ hpi (by rw [hn, mul_comm])⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, mul_comm _ _⟩

/-- `U(a, b, z)` is holomorphic in `b`, away from the integers. -/
theorem differentiableAt_tricomiLog_param (hb : sin (π * b) ≠ 0) (a L : ℂ) :
    DifferentiableAt ℂ (fun b ↦ tricomiLog a b L) b := by
  have h1 : Differentiable ℂ fun b : ℂ ↦ (Gamma (a - b + 1))⁻¹ :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  have h2 := differentiable_kummer_param (α := fun _ ↦ a) (β := id) (by fun_prop) (by fun_prop)
    (exp L)
  have h3 := differentiable_kummer_param (α := fun b ↦ a - b + 1) (β := fun b ↦ 2 - b)
    (by fun_prop) (by fun_prop) (exp L)
  have h4 : DifferentiableAt ℂ (fun b : ℂ ↦ π / sin (π * b)) b := by
    fun_prop (disch := exact hb)
  have h5 : Differentiable ℂ fun b : ℂ ↦ exp ((1 - b) * L) := by fun_prop
  exact h4.mul (((h1.mul h2).sub ((h5.mul h3).const_mul _)) b)

/-- The integral representation in the right half-plane [DLMF 13.4.4]. -/
theorem tricomiIntegral_one_eq (ha : 0 < a.re) (hb : sin (π * b) ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    tricomiIntegral z a (b - a - 1) 1 = Gamma a * tricomiLog a b (log z) := by
  set S : Set ℂ := (range ((↑) : ℤ → ℂ))ᶜ
  have hS : IsOpen S := by
    have : S = {b : ℂ | sin (π * b) ≠ 0} := by ext b; exact sin_pi_ne_zero_iff.symm
    rw [this]
    exact isOpen_ne_fun (by fun_prop) continuous_const
  have hS' : IsPreconnected S := ((countable_range _).isPathConnected_compl_of_one_lt_rank
    (by rw [rank_real_complex]; exact Cardinal.one_lt_two)).isConnected.isPreconnected
  have h1 : DifferentiableOn ℂ (fun b ↦ tricomiIntegral z a (b - a - 1) 1) S := fun b _ ↦
    (((differentiable_tricomiIntegral_exponent hz ha one_mem_besselSector).comp
      (g := fun s ↦ tricomiIntegral z a s 1) (f := fun b ↦ b - a - 1) (by fun_prop))
        b).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun b ↦ Gamma a * tricomiLog a b (log z)) S := fun b hb ↦
    ((differentiableAt_tricomiLog_param (sin_pi_ne_zero_iff.2 hb) a _).const_mul
      _).differentiableWithinAt
  have hstrip : ∀ b : ℂ, 0 < b.re → b.re < 1 → b ∈ S := by
    rintro _ h0 h1 ⟨n, rfl⟩
    rw [intCast_re] at h0 h1
    have h0' : 0 < n := by exact_mod_cast h0
    have h1' : n < 1 := by exact_mod_cast h1
    omega
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (h1.analyticOnNhd hS)
    (h2.analyticOnNhd hS) hS'
    (z₀ := 1 / 2) (hstrip _ (by norm_num) (by norm_num)) ?_ (sin_pi_ne_zero_iff.1 hb)
  have hnhds : {b : ℂ | 0 < b.re ∧ b.re < 1} ∈ 𝓝 (1 / 2 : ℂ) :=
    ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).mem_nhds
        (show 0 < (1 / 2 : ℂ).re ∧ (1 / 2 : ℂ).re < 1 by norm_num)
  filter_upwards [hnhds] with b hb
  exact integral_strip ha hb.1 hb.2 (sin_pi_ne_zero_iff.2 (hstrip b hb.1 hb.2)) hz

/-- **The integral representation** along a rotated path: `c` is the direction of the path. -/
theorem tricomiIntegral_eq {c x : ℂ} (hc : 0 < c.re) (ha : 0 < a.re) (hb : sin (π * b) ≠ 0)
    (hx : x ∈ besselSector) : tricomiIntegral c a (b - a - 1) x =
      x ^ a * (Gamma a * tricomiLog a b (log x + log c)) := by
  have hs : ∀ w ∈ besselSector, w ∈ slitPlane := fun _ ↦ mem_slitPlane_of_mem_besselSector
  have h1 : DifferentiableOn ℂ (tricomiIntegral c a (b - a - 1)) besselSector := fun x hx ↦
    (differentiableAt_tricomiIntegral_right hc ha _ hx).differentiableWithinAt
  have h2 : DifferentiableOn ℂ
      (fun x ↦ x ^ a * (Gamma a * tricomiLog a b (log x + log c))) besselSector := fun x hx ↦ by
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul ?_
      (DifferentiableAt.const_mul ?_ _))
    · exact (hasStrictDerivAt_cpow_const (hs x hx)).hasDerivAt.differentiableAt
    · exact (differentiable_tricomiLog a b _).comp x
        ((differentiableAt_id.clog (hs x hx)).add_const _)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (h1.analyticOnNhd isOpen_besselSector)
    (h2.analyticOnNhd isOpen_besselSector) isPreconnected_besselSector one_mem_besselSector ?_ hx
  have hu : Tendsto (fun n : ℕ ↦ ((1 + 1 / (n + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ ?_⟩
    · have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      have h4 := (continuous_ofReal.tendsto _).comp h3
      simpa [Function.comp_def] using h4
    · have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      rw [mem_compl_singleton_iff, ne_eq, ← ofReal_one, ofReal_inj]
      linarith
  refine hu.frequently (.of_forall fun n ↦ ?_)
  set r : ℝ := 1 + 1 / (n + 1 : ℝ)
  have hr : 0 < r := by positivity
  have hc0 := ne_zero_of_re_pos' hc
  rw [tricomiIntegral_ofReal _ _ _ hr, tricomiIntegral_one_eq ha hb (by
    rw [mul_comm, re_ofReal_mul]; positivity), mul_comm c, log_ofReal_mul hr hc0, ofReal_log hr.le]

end Complex
