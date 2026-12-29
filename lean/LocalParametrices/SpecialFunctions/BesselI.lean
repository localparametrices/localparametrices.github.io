module

public import LocalParametrices.SpecialFunctions.BesselK
public import LocalParametrices.SpecialFunctions.Hypergeometric

/-!
# Modified Bessel functions: differential system, Wronskian, connection formula

The pairs `(I_ν, I_{ν+1})` and `(K_ν, -K_{ν+1})` solve the same first order system, `BesselSystem`.
All identities are obtained from the constancy of `w (f₁ g₂ - g₁ f₂)` for two solutions.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Complex

/-! ### Definitions -/

/-- The modified Bessel function of the first kind [DLMF 10.25.2]. -/
noncomputable def besselI (a x : ℂ) : ℂ := (x / 2) ^ a * regularizedHGFun 0 {a + 1} ((x / 2) ^ 2)

/-- The modified Bessel function of the second kind, for real order [DLMF 10.32.8]. -/
noncomputable def besselK (ν : ℝ) (w : ℂ) : ℂ :=
  (Real.sqrt π / Real.Gamma (|ν| + 1 / 2) : ℝ) * (2 * w) ^ (-|ν| : ℂ) * exp (-w) *
    besselLaplace (|ν| - 1 / 2) (|ν| - 1 / 2) w

theorem besselK_abs (ν : ℝ) : besselK |ν| = besselK ν := by
  funext w; simp [besselK]

theorem besselK_neg (ν : ℝ) : besselK (-ν) = besselK ν := by
  rw [← besselK_abs, abs_neg, besselK_abs]

/-! ### The first order system -/

/-- The first order system satisfied by `(I_ν, I_{ν+1})`. -/
def BesselSystem (ν : ℂ) (s : Set ℂ) (f g : ℂ → ℂ) : Prop :=
  ∀ w ∈ s, HasDerivAt f (ν / w * f w + g w) w ∧ HasDerivAt g (f w - (ν + 1) / w * g w) w

theorem BesselSystem.wronskian_const {ν : ℂ} {s : Set ℂ} {f₁ g₁ f₂ g₂ : ℂ → ℂ}
    (h₁ : BesselSystem ν s f₁ g₁) (h₂ : BesselSystem ν s f₂ g₂) (hs : IsOpen s)
    (hs' : IsPreconnected s) (h0 : ∀ w ∈ s, w ≠ 0) {z w : ℂ} (hz : z ∈ s) (hw : w ∈ s) :
    z * (f₁ z * g₂ z - g₁ z * f₂ z) = w * (f₁ w * g₂ w - g₁ w * f₂ w) := by
  have hd : ∀ w ∈ s, HasDerivAt (fun w ↦ w * (f₁ w * g₂ w - g₁ w * f₂ w)) 0 w := by
    intro w hw
    obtain ⟨a, b⟩ := h₁ w hw
    obtain ⟨c, d⟩ := h₂ w hw
    refine ((hasDerivAt_id w).mul ((a.mul d).sub (b.mul c))).congr_deriv ?_
    have := h0 w hw
    simp only [id, Pi.sub_apply, Pi.mul_apply]
    field_simp
    ring
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hd w hw).deriv) hz hw

theorem BesselSystem.mono {ν : ℂ} {s t : Set ℂ} {f g : ℂ → ℂ} (h : BesselSystem ν s f g)
    (hts : t ⊆ s) : BesselSystem ν t f g := fun w hw ↦ h w (hts hw)

/-- Three solutions of the system: expansion in a basis with Wronskian one. -/
theorem BesselSystem.eq_add {ν : ℂ} {s : Set ℂ} {f g i i' k k' : ℂ → ℂ}
    (_ : BesselSystem ν s f g) {w : ℂ}
    (hW : w * (k w * i' w - k' w * i w) = 1) :
    f w = -(w * (f w * k' w - g w * k w)) * i w + w * (f w * i' w - g w * i w) * k w := by
  linear_combination -f w * hW

/-! ### `I` solves the system -/

theorem half_ne_zero {x : ℂ} (h : x ≠ 0) : x / 2 ≠ 0 := div_ne_zero h two_ne_zero

theorem besselI_recurrence (a : ℂ) {x : ℂ} (h : x ≠ 0) :
    besselI a x = 2 * (a + 1) / x * besselI (a + 1) x + besselI (a + 2) x := by
  have h1 := regularizedHGFun_zero_singleton_eq_mul_add_mul (a + 1) ((x / 2) ^ 2)
  have h2 := half_ne_zero h
  have p1 : (x / 2) ^ (a + 1) = (x / 2) ^ a * (x / 2) := by rw [cpow_add _ _ h2, cpow_one]
  have p2 : (x / 2) ^ (a + 2) = (x / 2) ^ a * (x / 2) ^ 2 := by
    rw [cpow_add _ _ h2]; norm_cast
  simp only [besselI, p1, p2, h1, show a + 2 + 1 = a + 1 + 2 by ring]
  field_simp

theorem hasDerivAt_besselI (a : ℂ) {x : ℂ} (h : x ∈ slitPlane) :
    HasDerivAt (besselI a) (a / x * besselI a x + besselI (a + 1) x) x := by
  have h0 := slitPlane_ne_zero h
  have h2 := half_ne_zero h0
  have hs : x / 2 ∈ slitPlane := by simpa [mem_slitPlane_iff] using h
  have d1 : HasDerivAt (fun x : ℂ ↦ x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have d2 := d1.cpow_const (c := a) hs
  have d3 : HasDerivAt (fun x : ℂ ↦ regularizedHGFun 0 {a + 1} ((x / 2) ^ 2))
      (regularizedHGFun 0 {a + 1 + 1} ((x / 2) ^ 2) * (2 * (x / 2) * (1 / 2))) x := by
    have e1 : HasDerivAt (regularizedHGFun 0 {a + 1}) (regularizedHGFun 0 {a + 1 + 1} ((x / 2) ^ 2))
        ((x / 2) ^ 2) := by
      simpa using hasDerivAt_regularizedHGFun (a := 0) (b := {a + 1}) (z := (x / 2) ^ 2) (by simp)
    have d4 : HasDerivAt (fun x : ℂ ↦ (x / 2) ^ 2) (2 * (x / 2) * (1 / 2)) x := by
      refine (d1.fun_pow 2).congr_deriv ?_
      norm_num
    exact HasDerivAt.comp (h₂ := regularizedHGFun 0 {a + 1}) (h := fun x : ℂ ↦ (x / 2) ^ 2) x e1 d4
  refine (d2.mul d3).congr_deriv ?_
  have p1 : (x / 2) ^ (a + 1) = (x / 2) ^ a * (x / 2) := by rw [cpow_add _ _ h2, cpow_one]
  have p2 : (x / 2) ^ (a - 1) = (x / 2) ^ a / (x / 2) := by rw [cpow_sub _ _ h2, cpow_one]
  simp only [besselI, p1, p2]
  field_simp

theorem besselSystem_I (ν : ℂ) : BesselSystem ν slitPlane (besselI ν) (besselI (ν + 1)) := by
  intro w hw
  refine ⟨hasDerivAt_besselI ν hw, (hasDerivAt_besselI (ν + 1) hw).congr_deriv ?_⟩
  have h := besselI_recurrence ν (slitPlane_ne_zero hw)
  rw [h, show ν + 1 + 1 = ν + 2 by ring]; ring

theorem besselSystem_I_neg (ν : ℂ) :
    BesselSystem ν slitPlane (besselI (-ν)) (besselI (-ν - 1)) := by
  intro w hw
  have h := besselI_recurrence (-ν - 1) (slitPlane_ne_zero hw)
  rw [show -ν - 1 + 1 = -ν by ring, show -ν - 1 + 2 = -ν + 1 by ring] at h
  refine ⟨(hasDerivAt_besselI (-ν) hw).congr_deriv ?_,
    (hasDerivAt_besselI (-ν - 1) hw).congr_deriv ?_⟩
  · rw [h]; ring
  · rw [show -ν - 1 + 1 = -ν by ring]; ring

/-! ### `K` solves the system -/

theorem besselK_of_nonneg {ν : ℝ} (hν : 0 ≤ ν) (w : ℂ) : besselK ν w =
    (Real.sqrt π / Real.Gamma (ν + 1 / 2) : ℝ) * (2 * w) ^ (-ν : ℂ) * exp (-w) *
      besselLaplace (ν - 1 / 2) (ν - 1 / 2) w := by
  rw [besselK, abs_of_nonneg hν]

private theorem hasDerivAt_K_prefactor (ν : ℝ) {w : ℂ} (hw : w ∈ besselSector) :
    HasDerivAt (fun w ↦ (2 * w) ^ (-ν : ℂ) * exp (-w))
      (-(ν / w + 1) * ((2 * w) ^ (-ν : ℂ) * exp (-w))) w := by
  have h0 := ne_zero_of_mem_besselSector hw
  have hs : 2 * w ∈ slitPlane := by simpa using two_mul_add_mem_slitPlane hw le_rfl
  have h1 : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 w := by simpa using (hasDerivAt_id w).const_mul 2
  have h2 := (h1.cpow_const (c := (-ν : ℂ)) hs).mul (hasDerivAt_neg w).cexp
  refine h2.congr_deriv ?_
  rw [cpow_sub _ _ (mul_ne_zero two_ne_zero h0), cpow_one]
  field_simp
  ring

theorem besselSystem_K {ν : ℝ} (hν : 0 ≤ ν) :
    BesselSystem ν besselSector (besselK ν) (fun w ↦ -besselK (ν + 1) w) := by
  intro w hw
  have h0 := ne_zero_of_mem_besselSector hw
  have hμ : -1 < ν - 1 / 2 := by linarith
  have hμ1 : -1 < ν - 1 / 2 + 1 := by linarith
  have hG : Real.Gamma (ν + 1 + 1 / 2) = (ν + 1 / 2) * Real.Gamma (ν + 1 / 2) := by
    rw [show ν + 1 + 1 / 2 = (ν + 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hG0 : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hν2 : (ν + 1 / 2 : ℂ) ≠ 0 := by
    have h1 : ((ν + 1 / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    push_cast at h1; exact h1
  have hν3 : (2 * ν + 1 : ℂ) ≠ 0 := by
    intro h; exact hν2 (by linear_combination h / 2)
  have eK : besselK ν = fun w ↦ (Real.sqrt π / Real.Gamma (ν + 1 / 2) : ℝ) *
      ((2 * w) ^ (-ν : ℂ) * exp (-w)) * besselLaplace (ν - 1 / 2) (ν - 1 / 2) w := by
    funext w; rw [besselK_of_nonneg hν]; ring
  have eK1 : besselK (ν + 1) = fun w ↦ (Real.sqrt π / Real.Gamma (ν + 1 + 1 / 2) : ℝ) *
      ((2 * w) ^ (-(ν + 1 : ℝ) : ℂ) * exp (-w)) *
        besselLaplace (ν - 1 / 2 + 1) (ν - 1 / 2 + 1) w := by
    funext w
    rw [besselK_of_nonneg (by linarith), show ν + 1 - 1 / 2 = ν - 1 / 2 + 1 by ring]; ring
  -- the integral identities
  have a1 := besselLaplace_by_parts hμ (ν - 1 / 2) hw
  have a2 := besselLaplace_add_one_left hμ (ν - 1 / 2 - 1) hw
  have a3 := besselLaplace_by_parts hμ (ν - 1 / 2 + 1) hw
  have a4 := besselLaplace_add_one_left hμ (ν - 1 / 2) hw
  rw [sub_add_cancel] at a2
  rw [add_sub_cancel_right] at a3
  have d1 := hasDerivAt_besselLaplace hμ (ν - 1 / 2) hw
  have d2 := hasDerivAt_besselLaplace hμ1 (ν - 1 / 2 + 1) hw
  rw [add_sub_cancel_right] at d2
  have p1 : (2 * w) ^ (-(ν + 1 : ℝ) : ℂ) = (2 * w) ^ (-ν : ℂ) / (2 * w) := by
    push_cast
    rw [show (-(ν + 1) : ℂ) = -ν - 1 by ring, cpow_sub _ _ (mul_ne_zero two_ne_zero h0), cpow_one]
  constructor
  · have h := ((hasDerivAt_K_prefactor ν hw).const_mul
      ((Real.sqrt π / Real.Gamma (ν + 1 / 2) : ℝ) : ℂ)).mul d1
    rw [eK, eK1]
    refine h.congr_deriv ?_
    simp only [p1, hG]
    generalize (2 * w) ^ (-ν : ℂ) = T
    push_cast at a1 a2 a3 a4 ⊢
    generalize besselLaplace (ν - 1 / 2) (ν - 1 / 2 - 1) w = X at *
    generalize besselLaplace (ν - 1 / 2) (ν - 1 / 2 + 1) w = Y at *
    rw [a4] at a1 a3
    rw [a2] at a1
    rw [a3]
    have hG0' : (Real.Gamma (ν + 1 / 2) : ℂ) ≠ 0 := by exact_mod_cast hG0
    have hY : Y = 2 * w * besselLaplace (ν - 1 / 2) (ν - 1 / 2) w + (2 * ν *
        besselLaplace (ν - 1 / 2) (ν - 1 / 2) w - 2 * w * (ν - 1 / 2) * X) := by
      linear_combination a1
    rw [hY]
    generalize besselLaplace (ν - 1 / 2) (ν - 1 / 2) w = Z
    generalize (Real.Gamma (ν + 1 / 2) : ℂ) = G at hG0' ⊢
    obtain ⟨m, hm⟩ : ∃ m : ℂ, m = ν + 1 / 2 := ⟨_, rfl⟩
    rw [← hm] at hν2
    have hν4 : (ν : ℂ) = m - 1 / 2 := by rw [hm]; ring
    rw [hν4, show m - 1 / 2 + 1 / 2 = m by ring, show m - 1 / 2 - 1 / 2 + 1 = m by ring]
    field_simp
    ring
  · have h := (((hasDerivAt_K_prefactor (ν + 1) hw).const_mul
      ((Real.sqrt π / Real.Gamma (ν + 1 + 1 / 2) : ℝ) : ℂ)).mul d2).neg
    rw [eK, eK1]
    refine h.congr_deriv ?_
    simp only [p1, hG]
    generalize (2 * w) ^ (-ν : ℂ) = T
    push_cast at a1 a2 a3 a4 ⊢
    generalize besselLaplace (ν - 1 / 2) (ν - 1 / 2 + 1) w = Y at *
    rw [a4] at a3 ⊢
    rw [a3]
    have hG0' : (Real.Gamma (ν + 1 / 2) : ℂ) ≠ 0 := by exact_mod_cast hG0
    generalize besselLaplace (ν - 1 / 2) (ν - 1 / 2) w = Z
    generalize (Real.Gamma (ν + 1 / 2) : ℂ) = G at hG0' ⊢
    obtain ⟨m, hm⟩ : ∃ m : ℂ, m = ν + 1 / 2 := ⟨_, rfl⟩
    rw [← hm] at hν2
    have hν4 : (ν : ℂ) = m - 1 / 2 := by rw [hm]; ring
    rw [hν4, show m - 1 / 2 + 1 / 2 = m by ring, show m - 1 / 2 - 1 / 2 + 1 = m by ring]
    field_simp
    ring

end Complex
