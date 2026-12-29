module

public import LocalParametrices.Model.HypergeometricJump

/-!
# The monodromy matrix of the hypergeometric problem (chapter 21)

* `HGParam`: the nonresonant exponents `θ₀`, `θ₁`, `θ_∞`, with the coefficients `p₁₂`, `p₂₁` of the
  chapter, given by Gamma functions.
* `HGParam.M₁`: the trigonometric jump matrix of the chapter.
* `HGData.Connection.monodromy_eq`: for these coefficients the jump of the solution on `(0, 1)` is
  exactly `M₁`.
-/

@[expose] public section

open Complex Filter Topology Set Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-- A connection coefficient, read off on the real axis to the right of `ζ = 1`. -/
theorem entry_one {a b c t κ α : ℂ} (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k)
    (hc : ∀ k : ℕ, c ≠ -k) (hs : ∀ k : ℕ, 2 * t ≠ -k) (h : a + b = c + 2 * t) {u v : ℂ → ℂ}
    (du : AnalyticAt ℂ u 1) (dv : AnalyticAt ℂ v 1) (hκ : κ ≠ 0)
    (hF : ∀ x : ℝ, 1 / 2 < x → x < 1 → κ * ((1 - x : ℂ) ^ t * ₂F₁ a b c (x : ℂ)) =
      (x : ℂ) ^ α * (u (x : ℂ)⁻¹ * exp (t * log ((x : ℂ)⁻¹ - 1)) +
        v (x : ℂ)⁻¹ * exp (-t * log ((x : ℂ)⁻¹ - 1)))) :
    v 1 = κ * (Gamma c * Gamma (2 * t) / (Gamma a * Gamma b)) := by
  have h1s : (1 : ℂ) ∈ slitPlane := one_mem_slitPlane
  have hinv : AnalyticAt ℂ (fun x : ℂ ↦ x⁻¹) 1 := analyticAt_inv one_ne_zero
  have hu : AnalyticAt ℂ (fun x : ℂ ↦ u x⁻¹) 1 := by
    exact AnalyticAt.comp_of_eq (g := u) du hinv inv_one
  have hv : AnalyticAt ℂ (fun x : ℂ ↦ v x⁻¹) 1 := by
    exact AnalyticAt.comp_of_eq (g := v) dv hinv inv_one
  have hp : ∀ β : ℂ, AnalyticAt ℂ (fun x : ℂ ↦ x ^ β) 1 := fun β ↦
    DifferentiableOn.analyticAt (s := slitPlane) (fun z hz ↦
      (differentiableAt_id.cpow_const hz).differentiableWithinAt) (isOpen_slitPlane.mem_nhds h1s)
  have key := GaussHypergeometric.connection_coeff (a := a) (b := b) (c := c) (s := 2 * t)
    (h₁ := fun x ↦ κ⁻¹ * (x ^ (α + t) * v x⁻¹)) (h₂ := fun x ↦ κ⁻¹ * (x ^ (α - t) * u x⁻¹))
    ha hb hc hs h (analyticAt_const.mul ((hp _).mul hv)) (analyticAt_const.mul ((hp _).mul hu)) ?_
  · simp only [one_cpow, one_mul, inv_one] at key
    rw [← key]; field_simp
  · filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have h0' : (1 - x : ℂ) ≠ 0 := by exact_mod_cast hx1.ne'
    have e1 : log ((x : ℂ)⁻¹ - 1) = log (1 - x : ℂ) - log (x : ℂ) := by
      have : (x : ℂ)⁻¹ - 1 = (((1 - x) / x : ℝ) : ℂ) := by push_cast; field_simp
      rw [this, show (1 - x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_log (by positivity),
        ← ofReal_log hx1.le, ← ofReal_log hx0.le, Real.log_div hx1.ne' hx0.ne']
      push_cast; rfl
    have h2 := hF x hx.1 hx.2
    have e2 : ₂F₁ a b c (x : ℂ) = κ⁻¹ * (exp (-(log (1 - x : ℂ) * t)) *
        (κ * ((1 - x : ℂ) ^ t * ₂F₁ a b c (x : ℂ)))) := by
      rw [cpow_def_of_ne_zero h0', exp_neg]
      have := exp_ne_zero (log (1 - x : ℂ) * t)
      field_simp
    rw [e2, h2, e1, cpow_def_of_ne_zero h0, cpow_def_of_ne_zero h0, cpow_def_of_ne_zero h0,
      cpow_def_of_ne_zero h0']
    have e3 : exp (-(log (1 - x : ℂ) * t)) * (exp (log (x : ℂ) * α) *
        exp (t * (log (1 - x : ℂ) - log (x : ℂ)))) = exp (log (x : ℂ) * (α - t)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have e4 : exp (-(log (1 - x : ℂ) * t)) * (exp (log (x : ℂ) * α) *
        exp (-t * (log (1 - x : ℂ) - log (x : ℂ)))) =
        exp (log (1 - x : ℂ) * -(2 * t)) * exp (log (x : ℂ) * (α + t)) := by
      rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    linear_combination κ⁻¹ * u (x : ℂ)⁻¹ * e3 + κ⁻¹ * v (x : ℂ)⁻¹ * e4

/-- The nonresonant exponents of the hypergeometric model problem. -/
structure HGParam where
  /-- The exponent at the origin. -/
  θ₀ : ℂ
  /-- The exponent at one. -/
  θ₁ : ℂ
  /-- The exponent at infinity. -/
  θ : ℂ
  two_θ₀ : ∀ k : ℤ, 2 * θ₀ ≠ k
  two_θ₁ : ∀ k : ℤ, 2 * θ₁ ≠ k
  two_θ : ∀ k : ℤ, 2 * θ ≠ k
  sum_ppp : ∀ k : ℤ, θ₀ + θ₁ + θ ≠ k
  sum_ppm : ∀ k : ℤ, θ₀ + θ₁ - θ ≠ k
  sum_pmp : ∀ k : ℤ, θ₀ - θ₁ + θ ≠ k
  sum_pmm : ∀ k : ℤ, θ₀ - θ₁ - θ ≠ k

/-- Gamma does not vanish or blow up away from the integers. -/
theorem Gamma_ne_zero_of_int {z : ℂ} (h : ∀ k : ℤ, z ≠ k) : Gamma z ≠ 0 :=
  Gamma_ne_zero fun k ↦ by simpa using h (-k)

namespace HGParam

variable (Q : HGParam)

/-- The coefficient `p₁₂` of the chapter, as a function of the exponents. -/
noncomputable def pCoeff (θ₀ θ₁ θ : ℂ) : ℂ :=
  Gamma (2 * θ) / Gamma (2 - 2 * θ) * (Gamma (1 - θ - θ₁ - θ₀) * Gamma (1 - θ - θ₁ + θ₀) /
    (Gamma (θ - θ₁ - θ₀) * Gamma (θ - θ₁ + θ₀)))

theorem ne_int : (∀ k : ℤ, Q.θ + Q.θ₁ + Q.θ₀ ≠ k) ∧ (∀ k : ℤ, Q.θ + Q.θ₁ - Q.θ₀ ≠ k) ∧
    (∀ k : ℤ, Q.θ - Q.θ₁ - Q.θ₀ ≠ k) ∧ ∀ k : ℤ, Q.θ - Q.θ₁ + Q.θ₀ ≠ k := by
  refine ⟨fun k h ↦ Q.sum_ppp k ?_, fun k h ↦ Q.sum_pmm (-k) ?_, fun k h ↦ Q.sum_ppm (-k) ?_,
    fun k h ↦ Q.sum_pmp k ?_⟩
  · linear_combination h
  · push_cast; linear_combination -h
  · push_cast; linear_combination -h
  · linear_combination h

theorem neg_ne_int {z : ℂ} (h : ∀ k : ℤ, z ≠ k) (k : ℤ) : -z ≠ k := fun e ↦
  h (-k) (by push_cast; linear_combination -e)

theorem add_ne_int {z : ℂ} (h : ∀ k : ℤ, z ≠ k) (m k : ℤ) : m + z ≠ k := fun e ↦
  h (k - m) (by push_cast; linear_combination e)

/-- The product identity of the coefficients. -/
theorem pCoeff_mul : 4 * Q.θ ^ 2 * (4 * Q.θ ^ 2 - 1) *
    (pCoeff Q.θ₀ Q.θ₁ Q.θ * pCoeff Q.θ₀ Q.θ₁ (-Q.θ)) =
      (Q.θ₀ ^ 2 - Q.θ₁ ^ 2 - Q.θ ^ 2) ^ 2 - 4 * Q.θ ^ 2 * Q.θ₁ ^ 2 := by
  obtain ⟨n1, n2, n3, n4⟩ := Q.ne_int
  have t1 : Q.θ ≠ 0 := fun h ↦ Q.two_θ 0 (by simp [h])
  have t2 : 1 - 2 * Q.θ ≠ 0 := fun h ↦ Q.two_θ 1 (by push_cast; linear_combination -h)
  have t3 : 1 + 2 * Q.θ ≠ 0 := fun h ↦ Q.two_θ (-1) (by push_cast; linear_combination h)
  have z : ∀ {z : ℂ}, (∀ k : ℤ, z ≠ k) → z ≠ 0 := fun h ↦ by simpa using h 0
  have g1 := Gamma_ne_zero_of_int n3
  have g2 := Gamma_ne_zero_of_int n4
  have g3 := Gamma_ne_zero_of_int (neg_ne_int n1)
  have g4 := Gamma_ne_zero_of_int (neg_ne_int n2)
  have g5 := Gamma_ne_zero_of_int Q.two_θ
  have g6 := Gamma_ne_zero_of_int (neg_ne_int Q.two_θ)
  have e1 : Gamma (1 - Q.θ - Q.θ₁ - Q.θ₀) =
      -(Q.θ + Q.θ₁ + Q.θ₀) * Gamma (-(Q.θ + Q.θ₁ + Q.θ₀)) := by
    rw [← Gamma_add_one _ (z (neg_ne_int n1))]; congr 1; ring
  have e2 : Gamma (1 - Q.θ - Q.θ₁ + Q.θ₀) =
      -(Q.θ + Q.θ₁ - Q.θ₀) * Gamma (-(Q.θ + Q.θ₁ - Q.θ₀)) := by
    rw [← Gamma_add_one _ (z (neg_ne_int n2))]; congr 1; ring
  have e3 : Gamma (1 - -Q.θ - Q.θ₁ - Q.θ₀) =
      (Q.θ - Q.θ₁ - Q.θ₀) * Gamma (Q.θ - Q.θ₁ - Q.θ₀) := by
    rw [← Gamma_add_one _ (z n3)]; congr 1; ring
  have e4 : Gamma (1 - -Q.θ - Q.θ₁ + Q.θ₀) =
      (Q.θ - Q.θ₁ + Q.θ₀) * Gamma (Q.θ - Q.θ₁ + Q.θ₀) := by
    rw [← Gamma_add_one _ (z n4)]; congr 1; ring
  have e5 : Gamma (2 - 2 * Q.θ) = (1 - 2 * Q.θ) * (-(2 * Q.θ) * Gamma (-(2 * Q.θ))) := by
    rw [← Gamma_add_one _ (z (neg_ne_int Q.two_θ)), show 2 - 2 * Q.θ = (1 - 2 * Q.θ) + 1 by ring,
      Gamma_add_one _ t2]
    congr 2; ring
  have e6 : Gamma (2 - 2 * -Q.θ) = (1 + 2 * Q.θ) * (2 * Q.θ * Gamma (2 * Q.θ)) := by
    rw [← Gamma_add_one _ (z Q.two_θ), show 2 - 2 * -Q.θ = (1 + 2 * Q.θ) + 1 by ring,
      Gamma_add_one _ t3]
    congr 2; ring
  have e7 : -Q.θ - Q.θ₁ - Q.θ₀ = -(Q.θ + Q.θ₁ + Q.θ₀) := by ring
  have e8 : -Q.θ - Q.θ₁ + Q.θ₀ = -(Q.θ + Q.θ₁ - Q.θ₀) := by ring
  have e9 : 2 * -Q.θ = -(2 * Q.θ) := by ring
  rw [pCoeff, pCoeff, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  have e10 : 4 * Q.θ ^ 2 - 1 = -((1 - 2 * Q.θ) * (1 + 2 * Q.θ)) := by ring
  rw [e10]
  generalize Gamma (Q.θ - Q.θ₁ - Q.θ₀) = X₁ at *
  generalize Gamma (Q.θ - Q.θ₁ + Q.θ₀) = X₂ at *
  generalize Gamma (-(Q.θ + Q.θ₁ + Q.θ₀)) = X₃ at *
  generalize Gamma (-(Q.θ + Q.θ₁ - Q.θ₀)) = X₄ at *
  generalize Gamma (2 * Q.θ) = X₅ at *
  generalize Gamma (-(2 * Q.θ)) = X₆ at *
  generalize 1 - 2 * Q.θ = r at *
  generalize 1 + 2 * Q.θ = s at *
  field_simp
  ring

/-- The data of the equation, with the coefficients `p₁₂`, `p₂₁` of the chapter. -/
noncomputable def toData : HGData where
  θ₀ := Q.θ₀
  θ₁ := Q.θ₁
  θ := Q.θ
  p := pCoeff Q.θ₀ Q.θ₁ Q.θ
  q := pCoeff Q.θ₀ Q.θ₁ (-Q.θ)
  two_θ := Q.two_θ
  prod_eq := Q.pCoeff_mul

theorem pCoeff_ne_zero : pCoeff Q.θ₀ Q.θ₁ Q.θ ≠ 0 := by
  obtain ⟨n1, n2, n3, n4⟩ := Q.ne_int
  have g1 := Gamma_ne_zero_of_int n3
  have g2 := Gamma_ne_zero_of_int n4
  have g3 := Gamma_ne_zero_of_int (add_ne_int (neg_ne_int n1) 1)
  have g4 := Gamma_ne_zero_of_int (add_ne_int (neg_ne_int n2) 1)
  have g5 := Gamma_ne_zero_of_int Q.two_θ
  have g6 := Gamma_ne_zero_of_int (add_ne_int (neg_ne_int Q.two_θ) 2)
  have e1 : ((1 : ℤ) : ℂ) + -(Q.θ + Q.θ₁ + Q.θ₀) = 1 - Q.θ - Q.θ₁ - Q.θ₀ := by push_cast; ring
  have e2 : ((1 : ℤ) : ℂ) + -(Q.θ + Q.θ₁ - Q.θ₀) = 1 - Q.θ - Q.θ₁ + Q.θ₀ := by push_cast; ring
  have e3 : ((2 : ℤ) : ℂ) + -(2 * Q.θ) = 2 - 2 * Q.θ := by push_cast; ring
  rw [e1] at g3
  rw [e2] at g4
  rw [e3] at g6
  rw [pCoeff]
  exact mul_ne_zero (div_ne_zero g5 g6) (div_ne_zero (mul_ne_zero g3 g4) (mul_ne_zero g1 g2))

/-- `Γ(z) Γ(1 - z) sin (π z) = π`. -/
theorem Gamma_reflection {z : ℂ} (h : ∀ k : ℤ, z ≠ k) :
    Gamma z * Gamma (1 - z) * sin (π * z) = π := by
  have h1 := Gamma_mul_Gamma_one_sub z
  have h2 : sin (π * z) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h1
    refine mul_ne_zero (Gamma_ne_zero_of_int h) (Gamma_ne_zero_of_int (add_ne_int
      (neg_ne_int h) 1)) ?_
    rw [← h1]; congr 2; push_cast; ring
  rw [h1]; field_simp

/-- The jump matrix `M₁` of the chapter. -/
noncomputable def M₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  (I * sin (2 * π * Q.θ))⁻¹ •
    !![cos (2 * π * Q.θ₀) - exp (-(2 * π * I * Q.θ)) * cos (2 * π * Q.θ₁),
      cos (2 * π * Q.θ₀) - cos (2 * π * (Q.θ - Q.θ₁));
      cos (2 * π * (Q.θ + Q.θ₁)) - cos (2 * π * Q.θ₀),
      exp (2 * π * I * Q.θ) * cos (2 * π * Q.θ₁) - cos (2 * π * Q.θ₀)]

theorem sin_ne_zero : sin (2 * π * Q.θ) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  refine Q.two_θ k ?_
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine mul_left_cancel₀ this ?_
  linear_combination hk

end HGParam

variable {Q : HGParam} {G₁ G₀ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {C C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ}

namespace HGData.Connection

variable (h : Q.toData.Connection G₁ G₀ C C₁ C₂)

include h

set_option linter.flexible false in
/-- The first row of the local form at `1`, on the real axis. -/
theorem row_zero (j : Fin 2) {x : ℝ} (hx : 1 / 2 < x) (hx1 : x < 1) :
    Q.toData.hgMat (x : ℂ) 0 j * exp ((if j = 0 then Q.θ else -Q.θ) * log (x : ℂ)) =
      G₁ (x : ℂ)⁻¹ 0 0 * C 0 j * exp (Q.θ₁ * log ((x : ℂ)⁻¹ - 1)) +
        G₁ (x : ℂ)⁻¹ 0 1 * C 1 j * exp (-Q.θ₁ * log ((x : ℂ)⁻¹ - 1)) := by
  have hx0 : 0 < x := by linarith
  have h1 : 1 < x⁻¹ := (one_lt_inv₀ hx0).2 hx1
  have h2 : x⁻¹ < 2 := by rw [inv_lt_comm₀ hx0 two_pos]; linarith
  have hb : (x : ℂ)⁻¹ ∈ ball (1 : ℂ) 1 := by
    rw [mem_ball, dist_eq_norm, ← ofReal_inv, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hd : (x : ℂ)⁻¹ ∈ hgDomain := by
    rw [mem_hgDomain, ← ofReal_inv, ofReal_re]; exact Or.inl h1
  have hs : (x : ℂ)⁻¹ ∈ slitPlane := by
    rw [mem_slitPlane_iff, ← ofReal_inv, ofReal_re]; exact Or.inl (by linarith)
  have hn : 1 < ‖(x : ℂ)⁻¹‖ := by
    rw [← ofReal_inv, norm_real, Real.norm_of_nonneg (by positivity)]; exact h1
  have hl : log (x : ℂ)⁻¹ = -log (x : ℂ) := by
    rw [← ofReal_inv, ← ofReal_log (by positivity), ← ofReal_log hx0.le, Real.log_inv, ofReal_neg]
  have key := (Q.toData.hgSol_eq hs hn).symm.trans (h.form_one _ hb hd)
  rw [HGData.hgExplicit, inv_inv, hl, neg_neg] at key
  have k0 := congrFun (congrFun key 0) j
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, expDiag] at k0 ⊢
    refine k0.trans ?_
    rw [show Q.toData.θ₁ = Q.θ₁ from rfl]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, expDiag] at k0 ⊢
    refine k0.trans ?_
    rw [show Q.toData.θ₁ = Q.θ₁ from rfl]; ring

/-- **The second row of the connection matrix at `1`**, up to a common factor. -/
theorem entries : G₁ 1 0 1 * C 1 0 = Gamma (2 * Q.θ) * Gamma (2 * Q.θ₁) /
      (Gamma (Q.θ + Q.θ₁ + Q.θ₀) * Gamma (Q.θ + Q.θ₁ - Q.θ₀)) ∧
    G₁ 1 0 1 * C 1 1 = HGParam.pCoeff Q.θ₀ Q.θ₁ Q.θ * (Gamma (2 - 2 * Q.θ) * Gamma (2 * Q.θ₁) /
      (Gamma (1 - (Q.θ - Q.θ₁ - Q.θ₀)) * Gamma (1 - (Q.θ - Q.θ₁ + Q.θ₀)))) := by
  obtain ⟨n1, n2, n3, n4⟩ := Q.ne_int
  have nat : ∀ {z : ℂ}, (∀ k : ℤ, z ≠ k) → ∀ k : ℕ, z ≠ -k := fun h k ↦ by simpa using h (-k)
  have hG : ∀ i j, AnalyticAt ℂ (fun ζ ↦ G₁ ζ i j) 1 := fun i j ↦
    DifferentiableOn.analyticAt (s := ball (1 : ℂ) 1) (fun ζ hζ ↦
      ((h.left_one ζ hζ).1.hasDerivAt.matrix_apply i j).differentiableAt.differentiableWithinAt)
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  constructor
  · have := entry_one (κ := 1) (α := -Q.θ) (u := fun ζ ↦ G₁ ζ 0 0 * C 0 0)
      (v := fun ζ ↦ G₁ ζ 0 1 * C 1 0) (t := Q.θ₁) (nat n1) (nat n2) (nat Q.two_θ) (nat Q.two_θ₁)
      (by ring) ((hG 0 0).mul analyticAt_const) ((hG 0 1).mul analyticAt_const) one_ne_zero
      fun x hx hx1 ↦ by
        have h0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < x).ne'
        rw [← h.row_zero 0 hx hx1, cpow_def_of_ne_zero h0, one_mul, ite_eq_left rfl,
          show log (x : ℂ) * -Q.θ = -(Q.θ * log (x : ℂ)) by ring, exp_neg]
        have := exp_ne_zero (Q.θ * log (x : ℂ))
        rw [mul_comm (Q.toData.hgMat (x : ℂ) 0 0), ← mul_assoc, inv_mul_cancel₀ this, one_mul]
        rfl
    rw [one_mul] at this
    exact this
  · have m1 := HGParam.add_ne_int (HGParam.neg_ne_int n3) 1
    have m2 := HGParam.add_ne_int (HGParam.neg_ne_int n4) 1
    have m3 := HGParam.add_ne_int (HGParam.neg_ne_int Q.two_θ) 2
    have e1 : ((1 : ℤ) : ℂ) + -(Q.θ - Q.θ₁ - Q.θ₀) = 1 - (Q.θ - Q.θ₁ - Q.θ₀) := by push_cast; ring
    have e2 : ((1 : ℤ) : ℂ) + -(Q.θ - Q.θ₁ + Q.θ₀) = 1 - (Q.θ - Q.θ₁ + Q.θ₀) := by push_cast; ring
    have e3 : ((2 : ℤ) : ℂ) + -(2 * Q.θ) = 2 - 2 * Q.θ := by push_cast; ring
    rw [e1] at m1
    rw [e2] at m2
    rw [e3] at m3
    refine entry_one (α := Q.θ - 1) (u := fun ζ ↦ G₁ ζ 0 0 * C 0 1)
      (v := fun ζ ↦ G₁ ζ 0 1 * C 1 1) (t := Q.θ₁) (nat m1) (nat m2) (nat m3) (nat Q.two_θ₁)
      (by ring) ((hG 0 0).mul analyticAt_const) ((hG 0 1).mul analyticAt_const) Q.pCoeff_ne_zero
      fun x hx hx1 ↦ ?_
    have h0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < x).ne'
    have h1 := h.row_zero 1 hx hx1
    rw [ite_eq_right one_ne_zero] at h1
    have h2 : Q.toData.hgMat (x : ℂ) 0 1 = HGParam.pCoeff Q.θ₀ Q.θ₁ Q.θ * ((1 - x : ℂ) ^ Q.θ₁ *
        ((x : ℂ) * ₂F₁ (-Q.θ + Q.θ₁ + Q.θ₀ + 1) (-Q.θ + Q.θ₁ - Q.θ₀ + 1) (2 * -Q.θ + 2) (x : ℂ))) :=
      rfl
    have a1 : -Q.θ + Q.θ₁ + Q.θ₀ + 1 = 1 - (Q.θ - Q.θ₁ - Q.θ₀) := by ring
    have a2 : -Q.θ + Q.θ₁ - Q.θ₀ + 1 = 1 - (Q.θ - Q.θ₁ + Q.θ₀) := by ring
    have a3 : 2 * -Q.θ + 2 = 2 - 2 * Q.θ := by ring
    rw [a1, a2, a3] at h2
    rw [← h1, h2, cpow_sub _ _ h0, cpow_one, cpow_def_of_ne_zero h0,
      show log (x : ℂ) * Q.θ = -(-Q.θ * log (x : ℂ)) by ring, exp_neg]
    have h3 := exp_ne_zero (-Q.θ * log (x : ℂ))
    generalize exp (-Q.θ * log (x : ℂ)) = E at *
    generalize ₂F₁ (1 - (Q.θ - Q.θ₁ - Q.θ₀)) (1 - (Q.θ - Q.θ₁ + Q.θ₀)) (2 - 2 * Q.θ) (x : ℂ) = F
    field_simp

/-- The ratio of the entries of the second row. -/
theorem ratio : C 1 1 * (cos (2 * π * Q.θ₀) - cos (2 * π * (Q.θ + Q.θ₁))) =
    C 1 0 * (cos (2 * π * Q.θ₀) - cos (2 * π * (Q.θ - Q.θ₁))) ∧ C 1 0 ≠ 0 ∧ C 1 1 ≠ 0 := by
  obtain ⟨n1, n2, n3, n4⟩ := Q.ne_int
  obtain ⟨k1, k2⟩ := h.entries
  have g1 := Gamma_ne_zero_of_int n1
  have g2 := Gamma_ne_zero_of_int n2
  have g3 := Gamma_ne_zero_of_int n3
  have g4 := Gamma_ne_zero_of_int n4
  have g5 := Gamma_ne_zero_of_int Q.two_θ
  have g6 := Gamma_ne_zero_of_int Q.two_θ₁
  have r1 := HGParam.Gamma_reflection n1
  have r2 := HGParam.Gamma_reflection n2
  have r3 := HGParam.Gamma_reflection n3
  have r4 := HGParam.Gamma_reflection n4
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have g7 : Gamma (2 - 2 * Q.θ) ≠ 0 := by
    have := Gamma_ne_zero_of_int (HGParam.add_ne_int (HGParam.neg_ne_int Q.two_θ) 2)
    have e3 : ((2 : ℤ) : ℂ) + -(2 * Q.θ) = 2 - 2 * Q.θ := by push_cast; ring
    rwa [e3] at this
  have e1 : cos (2 * π * Q.θ₀) - cos (2 * π * (Q.θ + Q.θ₁)) =
      2 * sin (π * (Q.θ + Q.θ₁ + Q.θ₀)) * sin (π * (Q.θ + Q.θ₁ - Q.θ₀)) := by
    rw [cos_sub_cos,
      show (2 * π * Q.θ₀ + 2 * π * (Q.θ + Q.θ₁)) / 2 = π * (Q.θ + Q.θ₁ + Q.θ₀) by ring,
      show (2 * π * Q.θ₀ - 2 * π * (Q.θ + Q.θ₁)) / 2 = -(π * (Q.θ + Q.θ₁ - Q.θ₀)) by ring, sin_neg]
    ring
  have e2 : cos (2 * π * Q.θ₀) - cos (2 * π * (Q.θ - Q.θ₁)) =
      2 * sin (π * (Q.θ - Q.θ₁ + Q.θ₀)) * sin (π * (Q.θ - Q.θ₁ - Q.θ₀)) := by
    rw [cos_sub_cos,
      show (2 * π * Q.θ₀ + 2 * π * (Q.θ - Q.θ₁)) / 2 = π * (Q.θ - Q.θ₁ + Q.θ₀) by ring,
      show (2 * π * Q.θ₀ - 2 * π * (Q.θ - Q.θ₁)) / 2 = -(π * (Q.θ - Q.θ₁ - Q.θ₀)) by ring, sin_neg]
    ring
  have e3 : HGParam.pCoeff Q.θ₀ Q.θ₁ Q.θ = Gamma (2 * Q.θ) / Gamma (2 - 2 * Q.θ) *
      (Gamma (1 - (Q.θ + Q.θ₁ + Q.θ₀)) * Gamma (1 - (Q.θ + Q.θ₁ - Q.θ₀)) /
        (Gamma (Q.θ - Q.θ₁ - Q.θ₀) * Gamma (Q.θ - Q.θ₁ + Q.θ₀))) := by
    rw [HGParam.pCoeff]
    congr 4 <;> ring_nf
  rw [e3] at k2
  rw [e1, e2]
  generalize Gamma (Q.θ + Q.θ₁ + Q.θ₀) = A at *
  generalize Gamma (Q.θ + Q.θ₁ - Q.θ₀) = B at *
  generalize Gamma (Q.θ - Q.θ₁ - Q.θ₀) = U at *
  generalize Gamma (Q.θ - Q.θ₁ + Q.θ₀) = V at *
  generalize Gamma (1 - (Q.θ + Q.θ₁ + Q.θ₀)) = A' at *
  generalize Gamma (1 - (Q.θ + Q.θ₁ - Q.θ₀)) = B' at *
  generalize Gamma (1 - (Q.θ - Q.θ₁ - Q.θ₀)) = U' at *
  generalize Gamma (1 - (Q.θ - Q.θ₁ + Q.θ₀)) = V' at *
  generalize Gamma (2 - 2 * Q.θ) = Y at *
  generalize sin (π * (Q.θ + Q.θ₁ + Q.θ₀)) = a at *
  generalize sin (π * (Q.θ + Q.θ₁ - Q.θ₀)) = b at *
  generalize sin (π * (Q.θ - Q.θ₁ - Q.θ₀)) = u at *
  generalize sin (π * (Q.θ - Q.θ₁ + Q.θ₀)) = v at *
  have ne : ∀ {x y z : ℂ}, x * y * z = π → y ≠ 0 ∧ z ≠ 0 := fun e ↦ by
    constructor <;> rintro rfl <;> simp at e <;> exact hpi e.symm
  obtain ⟨p1, p2⟩ := ne r1
  obtain ⟨p3, p4⟩ := ne r2
  obtain ⟨p5, p6⟩ := ne r3
  obtain ⟨p7, p8⟩ := ne r4
  have hX : G₁ 1 0 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at k1
    exact (div_ne_zero (mul_ne_zero g5 g6) (mul_ne_zero g1 g2)) k1.symm
  refine ⟨?_, ?_, ?_⟩
  · refine mul_left_cancel₀ hX ?_
    have s1 : A' = π / (A * a) := by rw [← r1]; field_simp
    have s2 : B' = π / (B * b) := by rw [← r2]; field_simp
    have s3 : U' = π / (U * u) := by rw [← r3]; field_simp
    have s4 : V' = π / (V * v) := by rw [← r4]; field_simp
    have key : G₁ 1 0 1 * C 1 1 * (2 * a * b) = G₁ 1 0 1 * C 1 0 * (2 * v * u) := by
      rw [k2, k1, s1, s2, s3, s4]
      field_simp
    linear_combination key
  · intro h0
    rw [h0, mul_zero] at k1
    exact (div_ne_zero (mul_ne_zero g5 g6) (mul_ne_zero g1 g2)) k1.symm
  · intro h0
    rw [h0, mul_zero] at k2
    refine mul_ne_zero (mul_ne_zero (div_ne_zero g5 g7) (div_ne_zero (mul_ne_zero p1 p3)
      (mul_ne_zero g3 g4))) (div_ne_zero (mul_ne_zero g7 g6) (mul_ne_zero p5 p7)) k2.symm

/-- **The jump on `(0, 1)` is the matrix of the chapter.** The orientation of the ray from `1` to
`-∞` is opposite to that of the segment `0 → 1`, so that the inverse of `M₁` appears. -/
theorem monodromy_eq : C⁻¹ * expDiag Q.θ₁ (-(2 * π * I)) * C = Q.M₁.adjugate := by
  have hC := h.det_C.isUnit
  have hC₁ := h.det_C₁.isUnit
  set N := C⁻¹ * expDiag Q.θ₁ (-(2 * π * I)) * C with hN
  obtain ⟨hr, c0, c1⟩ := h.ratio
  have hs := Q.sin_ne_zero
  -- the row of `C`
  have hCN : C * N = expDiag Q.θ₁ (-(2 * π * I)) * C := by
    rw [hN, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hC, Matrix.one_mul]
  have w0 := congrFun (congrFun hCN 1) 0
  have w1 := congrFun (congrFun hCN 1) 1
  -- the traces
  have t1 : N.trace = 2 * cos (2 * π * Q.θ₁) := by
    rw [hN, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hC, Matrix.one_mul, expDiag,
      Matrix.trace_fin_two_of, two_cos, add_comm]
    congr 2 <;> ring
  have rel : N * expDiag Q.θ (-(2 * π * I)) = C₁⁻¹ * expDiag Q.θ₀ (2 * π * I) * C₁ := by
    have r1 : C₁ * N = expDiag Q.θ₀ (2 * π * I) * C₁ * expDiag Q.θ (2 * π * I) :=
      h.relation_segment.symm.trans h.relation_negative
    refine mul_cancel_det h.det_C₁ ?_
    rw [← Matrix.mul_assoc, r1, Matrix.mul_assoc _ (expDiag Q.θ (2 * π * I)), ← expDiag_add,
      add_neg_cancel, expDiag_zero, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hC₁, Matrix.one_mul]
  have t2 : (N * expDiag Q.θ (-(2 * π * I))).trace = 2 * cos (2 * π * Q.θ₀) := by
    rw [rel, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hC₁, Matrix.one_mul, expDiag,
      Matrix.trace_fin_two_of, two_cos]
    congr 2 <;> ring
  simp only [Matrix.mul_apply, Fin.sum_univ_two, expDiag, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.trace_fin_two, mul_zero, zero_mul, zero_add,
    add_zero] at w0 w1 t1 t2
  have x1 : exp (Q.θ * -(2 * π * I)) = cos (2 * π * Q.θ) - sin (2 * π * Q.θ) * I := by
    rw [show Q.θ * -(2 * π * I) = -(2 * π * Q.θ) * I by ring, exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]; ring
  have x2 : exp (-Q.θ * -(2 * π * I)) = cos (2 * π * Q.θ) + sin (2 * π * Q.θ) * I := by
    rw [show -Q.θ * -(2 * π * I) = (2 * π * Q.θ) * I by ring, exp_mul_I]
  have x3 : exp (-Q.θ₁ * -(2 * π * I)) = cos (2 * π * Q.θ₁) + sin (2 * π * Q.θ₁) * I := by
    rw [show -Q.θ₁ * -(2 * π * I) = (2 * π * Q.θ₁) * I by ring, exp_mul_I]
  have x4 : exp (-(2 * π * I * Q.θ)) = cos (2 * π * Q.θ) - sin (2 * π * Q.θ) * I := by
    rw [← x1]; congr 1; ring
  have x5 : exp (2 * π * I * Q.θ) = cos (2 * π * Q.θ) + sin (2 * π * Q.θ) * I := by
    rw [← x2]; congr 1; ring
  rw [x1, x2] at t2
  rw [x3] at w0 w1
  rw [HGParam.M₁, Matrix.adjugate_smul, x4, x5]
  have y1 : cos (2 * π * (Q.θ + Q.θ₁)) = cos (2 * π * Q.θ) * cos (2 * π * Q.θ₁) -
      sin (2 * π * Q.θ) * sin (2 * π * Q.θ₁) := by rw [mul_add, cos_add]
  have y2 : cos (2 * π * (Q.θ - Q.θ₁)) = cos (2 * π * Q.θ) * cos (2 * π * Q.θ₁) +
      sin (2 * π * Q.θ) * sin (2 * π * Q.θ₁) := by rw [mul_sub, cos_sub]
  rw [y1, y2] at hr ⊢
  generalize cos (2 * π * Q.θ) = c at *
  generalize sin (2 * π * Q.θ) = s at *
  generalize cos (2 * π * Q.θ₁) = d at *
  generalize sin (2 * π * Q.θ₁) = e at *
  generalize cos (2 * π * Q.θ₀) = f at *
  have hIs : I * s ≠ 0 := mul_ne_zero I_ne_zero hs
  have ha : I * s * N 0 0 = (c + s * I) * d - f := by
    linear_combination (c + s * I) / 2 * t1 - t2 / 2
  have hd : I * s * N 1 1 = f - (c - s * I) * d := by
    linear_combination t2 / 2 - (c - s * I) / 2 * t1
  have hb : I * s * N 0 1 = -(f - (c * d + s * e)) := by
    refine mul_left_cancel₀ c0 ?_
    linear_combination I * s * w1 - C 1 1 * hd - hr + C 1 1 * s * e * I_sq
  have hc : I * s * N 1 0 = f - (c * d - s * e) := by
    refine mul_left_cancel₀ c1 ?_
    linear_combination I * s * w0 - C 1 0 * ha - hr + C 1 0 * s * e * I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.adjugate_fin_two_of, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin,
      Nat.add_one_sub_one, pow_one, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rw [eq_inv_mul_iff_mul_eq₀ hIs]
  · exact ha
  · exact hb
  · rw [hc]; ring
  · exact hd

/-- The jump matrix has determinant one. -/
theorem det_M₁ : Q.M₁.det = 1 := by
  have h1 := congrArg Matrix.det h.monodromy_eq
  rw [Matrix.det_mul, Matrix.det_mul, det_expDiag, mul_one, ← Matrix.det_mul,
    Matrix.nonsing_inv_mul _ h.det_C.isUnit, Matrix.det_one, Matrix.det_adjugate] at h1
  simpa using h1.symm

end HGData.Connection

end RiemannHilbert
