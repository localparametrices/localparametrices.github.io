module

public import LocalParametrices.SpecialFunctions.QuarticAxis
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The Pearcey integrals

`pearceyP j ρ z = ∫ exp (-s ^ 4 / 4 - ρ s ^ 2 / 2 + i s z) ds` over the contour `Γ j`, which goes
from infinity in the direction `pearceyStart j` through `0` to infinity in the direction
`pearceyEnd j`. More generally `pearceyD m j` is the derivative of order `m` in `z`.

* `hasDerivAt_pearceyD`: differentiation in `z`.
* `hasDerivAt_pearceyD_param`: `∂ p / ∂ ρ = p'' / 2`.
* `pearceyD_three`: the Pearcey equation `p''' - ρ p' - z p = 0`.
* `pearceyD_neg`, `conj_pearceyD`: the symmetries.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace RiemannHilbert

/-! ### The integrals over the half-axes -/

/-- Differentiation under the integral sign. -/
theorem hasDerivAt_rayIntegral_param {F F' : ℂ → ℂ → ℂ} {u x₀ : ℂ} (hu1 : ‖u‖ = 1)
    (hF : ∀ x, Continuous (F x)) (hF' : ∀ x, Continuous (F' x))
    (hd : ∀ x s, HasDerivAt (fun x ↦ F x s) (F' x s) x)
    (hi : IntegrableOn (fun r : ℝ ↦ F x₀ (0 + r * u) * u) (Ioi 0)) {C : ℝ}
    (hb : ∀ x ∈ Metric.ball x₀ 1, ∀ r : ℝ, 0 ≤ r → ‖F' x (0 + r * u)‖ ≤ C * Real.exp (-r)) :
    HasDerivAt (fun x ↦ rayIntegral (F x) 0 u) (rayIntegral (F' x₀) 0 u) x₀ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x (r : ℝ) ↦ F x (0 + r * u) * u) (F' := fun x (r : ℝ) ↦ F' x (0 + r * u) * u)
    (bound := fun r ↦ C * Real.exp (-r)) (Metric.ball_mem_nhds x₀ one_pos) ?_ hi ?_ ?_
    (integrableOn_exp_neg_mul C) ?_).2
  · exact .of_forall fun x ↦
      (((hF x).comp (by fun_prop : Continuous fun r : ℝ ↦ 0 + (r : ℂ) * u)).mul_const
        u).aestronglyMeasurable
  · exact (((hF' x₀).comp (by fun_prop : Continuous fun r : ℝ ↦ 0 + (r : ℂ) * u)).mul_const
        u).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr x hx
    rw [norm_mul, hu1, mul_one]
    exact hb x hx r (le_of_lt hr)
  · exact .of_forall fun r x _ ↦ (hd x _).mul_const u

theorem norm_le_of_mem_ball {x x₀ : ℂ} (h : x ∈ Metric.ball x₀ 1) : ‖x‖ ≤ ‖x₀‖ + 1 := by
  have h1 : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using h
  have h2 := norm_add_le (x - x₀) x₀
  rw [sub_add_cancel] at h2
  linarith

theorem norm_mul_unit {u : ℂ} (hu1 : ‖u‖ = 1) {r : ℝ} (hr : 0 ≤ r) : ‖0 + (r : ℂ) * u‖ = r := by
  rw [zero_add, norm_mul, hu1, mul_one, norm_real, Real.norm_of_nonneg hr]

theorem hasDerivAt_quarticAxis (m : ℕ) (ρ b : ℂ) {u : ℂ} (hu : u ^ 4 = 1) (hu1 : ‖u‖ = 1) :
    HasDerivAt (fun b ↦ quarticAxis m ρ b u) (quarticAxis (m + 1) ρ b u) b := by
  obtain ⟨C, -, hC⟩ := exists_norm_quarticF_le_uniform (m + 1) ‖ρ‖ (‖b‖ + 1)
  refine hasDerivAt_rayIntegral_param (F := fun b ↦ quarticF m ρ b)
    (F' := fun b ↦ quarticF (m + 1) ρ b) hu1 (fun b ↦ continuous_quarticF m ρ b)
    (fun b ↦ continuous_quarticF _ ρ b) (fun x s ↦ ?_) (integrableOn_quarticAxis m ρ b hu hu1)
    (C := C) fun x hx r hr ↦ ?_
  · have h1 : HasDerivAt (fun x ↦ -s ^ 4 / 4 - ρ * s ^ 2 / 2 + x * s) s x := by
      simpa using ((hasDerivAt_id x).mul_const s).const_add (-s ^ 4 / 4 - ρ * s ^ 2 / 2)
    refine (h1.cexp.const_mul (s ^ m)).congr_deriv ?_
    rw [quarticF]; ring
  · have := hC ρ x le_rfl (norm_le_of_mem_ball hx) u hu hu1 _ (mul_mem_valleyCone hu1 hr)
    rwa [norm_mul_unit hu1 hr] at this

theorem hasDerivAt_quarticAxis_param (m : ℕ) (ρ b : ℂ) {u : ℂ} (hu : u ^ 4 = 1) (hu1 : ‖u‖ = 1) :
    HasDerivAt (fun ρ ↦ quarticAxis m ρ b u) (-(1 / 2) * quarticAxis (m + 2) ρ b u) ρ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_quarticF_le_uniform (m + 2) (‖ρ‖ + 1) ‖b‖
  have := hasDerivAt_rayIntegral_param (F := fun ρ ↦ quarticF m ρ b) (u := u) (x₀ := ρ)
    (F' := fun ρ s ↦ -(1 / 2) * quarticF (m + 2) ρ b s) hu1 (fun ρ ↦ continuous_quarticF m ρ b)
    (fun ρ ↦ (continuous_quarticF _ ρ b).const_mul _) (fun x s ↦ ?_)
    (integrableOn_quarticAxis m ρ b hu hu1) (C := C) fun x hx r hr ↦ ?_
  · refine this.congr_deriv ?_
    simp only [quarticAxis, rayIntegral, mul_assoc]
    rw [integral_const_mul]
  · have h1 : HasDerivAt (fun x ↦ -s ^ 4 / 4 - x * s ^ 2 / 2 + b * s) (-(s ^ 2 / 2)) x := by
      have := (((hasDerivAt_id x).mul_const (s ^ 2)).div_const 2).const_sub (-s ^ 4 / 4)
      simpa using this.add_const (b * s)
    refine (h1.cexp.const_mul (s ^ m)).congr_deriv ?_
    rw [quarticF]; ring
  · have := hC x b (norm_le_of_mem_ball hx) le_rfl u hu hu1 _ (mul_mem_valleyCone hu1 hr)
    rw [norm_mul_unit hu1 hr] at this
    rw [norm_mul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) this
    norm_num

/-- Integration by parts. -/
theorem quarticAxis_three (ρ b : ℂ) {u : ℂ} (hu : u ^ 4 = 1) (hu1 : ‖u‖ = 1) :
    quarticAxis 3 ρ b u + ρ * quarticAxis 1 ρ b u - b * quarticAxis 0 ρ b u = 1 := by
  have hd : ∀ s, HasDerivAt (fun s ↦ quarticF 0 ρ b s)
      (b * quarticF 0 ρ b s - quarticF 3 ρ b s - ρ * quarticF 1 ρ b s) s := fun s ↦ by
    have h1 : HasDerivAt (fun s : ℂ ↦ -s ^ 4 / 4 - ρ * s ^ 2 / 2 + b * s)
        (-s ^ 3 - ρ * s + b) s := by
      refine (((((hasDerivAt_pow 4 s).neg).div_const 4).sub
        (((hasDerivAt_pow 2 s).const_mul ρ).div_const 2)).add
        ((hasDerivAt_id s).const_mul b)).congr_deriv ?_
      norm_num; ring
    have h2 := h1.cexp
    simp only [quarticF, pow_zero, one_mul]
    refine h2.congr_deriv ?_
    ring
  have i0 := (integrableOn_quarticAxis 0 ρ b hu hu1).const_mul b
  have i1 := (integrableOn_quarticAxis 1 ρ b hu hu1).const_mul ρ
  have i3 := integrableOn_quarticAxis 3 ρ b hu hu1
  obtain ⟨C, -, hC⟩ := exists_norm_quarticF_le 0 ρ b
  have ht : Tendsto (fun r : ℝ ↦ quarticF 0 ρ b (0 + r * u)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r ↦ C * Real.exp (-r)) ?_
      (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    filter_upwards [eventually_ge_atTop 0] with r hr
    have := hC u hu hu1 _ (mul_mem_valleyCone hu1 hr)
    rwa [norm_mul_unit hu1 hr] at this
  have e : ∀ r : ℝ, (b * quarticF 0 ρ b (0 + r * u) - quarticF 3 ρ b (0 + r * u) -
      ρ * quarticF 1 ρ b (0 + r * u)) * u = b * (quarticF 0 ρ b (0 + r * u) * u) -
      quarticF 3 ρ b (0 + r * u) * u - ρ * (quarticF 1 ρ b (0 + r * u) * u) := fun r ↦ by ring
  have i2 : IntegrableOn (fun r : ℝ ↦ b * (quarticF 0 ρ b (0 + r * u) * u) -
      quarticF 3 ρ b (0 + r * u) * u) (Ioi 0) := i0.sub i3
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun r _ ↦ hasDerivAt_ray hd 0 u r)
    (by simp only [e]; exact i2.sub i1) ht
  simp only [e] at h1
  rw [integral_sub i2 i1, integral_sub i0 i3, integral_const_mul, integral_const_mul] at h1
  have h0 : quarticF 0 ρ b (0 + ((0 : ℝ) : ℂ) * u) = 1 := by simp [quarticF]
  rw [h0] at h1
  unfold quarticAxis rayIntegral
  linear_combination -h1

theorem quarticAxis_neg (m : ℕ) (ρ b u : ℂ) :
    quarticAxis m ρ (-b) (-u) = (-1) ^ (m + 1) * quarticAxis m ρ b u := by
  rw [quarticAxis, quarticAxis, rayIntegral, rayIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  have e : -(0 + (r : ℂ) * -u) ^ 4 / 4 - ρ * (0 + r * -u) ^ 2 / 2 + -b * (0 + r * -u) =
      -(0 + (r : ℂ) * u) ^ 4 / 4 - ρ * (0 + r * u) ^ 2 / 2 + b * (0 + r * u) := by ring
  simp only [quarticF, e]
  rw [show 0 + (r : ℂ) * -u = -1 * (0 + r * u) by ring, mul_pow]
  ring

theorem conj_quarticAxis (m : ℕ) (ρ b u : ℂ) :
    conj (quarticAxis m ρ b u) = quarticAxis m (conj ρ) (conj b) (conj u) := by
  rw [quarticAxis, quarticAxis, rayIntegral, rayIntegral, ← integral_conj]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  simp only [quarticF, map_mul, map_pow, map_add, map_sub, map_neg, map_div₀, ← exp_conj,
    conj_ofReal, map_zero, map_ofNat]

/-! ### The Pearcey integrals -/

/-- The contour `Γ j` comes from infinity in this direction. -/
noncomputable def pearceyStart : Fin 6 → ℂ := ![-1, I, I, -I, -I, -I]

/-- The contour `Γ j` goes to infinity in this direction. -/
noncomputable def pearceyEnd : Fin 6 → ℂ := ![1, 1, -1, -1, 1, I]

/-- The derivative of order `m` of the Pearcey integral over `Γ j`. -/
noncomputable def pearceyD (m : ℕ) (j : Fin 6) (ρ z : ℂ) : ℂ :=
  I ^ m * (quarticAxis m ρ (I * z) (pearceyEnd j) - quarticAxis m ρ (I * z) (pearceyStart j))

/-- The Pearcey integral `∫ exp (-s ^ 4 / 4 - ρ s ^ 2 / 2 + i s z) ds` over `Γ j`. -/
noncomputable def pearceyP (j : Fin 6) (ρ z : ℂ) : ℂ := pearceyD 0 j ρ z

theorem pearceyStart_pow (j : Fin 6) : pearceyStart j ^ 4 = 1 := by
  fin_cases j <;> simp [pearceyStart, Even.neg_pow (show Even 4 by decide)]

theorem pearceyEnd_pow (j : Fin 6) : pearceyEnd j ^ 4 = 1 := by
  fin_cases j <;> simp [pearceyEnd, Even.neg_pow (show Even 4 by decide)]

theorem norm_pearceyStart (j : Fin 6) : ‖pearceyStart j‖ = 1 := by
  fin_cases j <;> simp [pearceyStart]

theorem norm_pearceyEnd (j : Fin 6) : ‖pearceyEnd j‖ = 1 := by
  fin_cases j <;> simp [pearceyEnd]

/-- The definition as a difference of two integrals over half-lines. -/
theorem pearceyP_eq (j : Fin 6) (ρ z : ℂ) : pearceyP j ρ z =
    (∫ r in Ioi (0 : ℝ), exp (-(r * pearceyEnd j) ^ 4 / 4 - ρ * (r * pearceyEnd j) ^ 2 / 2 +
      I * (r * pearceyEnd j) * z) * pearceyEnd j) -
    ∫ r in Ioi (0 : ℝ), exp (-(r * pearceyStart j) ^ 4 / 4 - ρ * (r * pearceyStart j) ^ 2 / 2 +
      I * (r * pearceyStart j) * z) * pearceyStart j := by
  simp only [pearceyP, pearceyD, quarticAxis, rayIntegral, quarticF, pow_zero, one_mul, zero_add]
  simp only [mul_right_comm I]

theorem hasDerivAt_pearceyD (m : ℕ) (j : Fin 6) (ρ z : ℂ) :
    HasDerivAt (pearceyD m j ρ) (pearceyD (m + 1) j ρ z) z := by
  have h0 : HasDerivAt (fun z ↦ I * z) I z := by simpa using (hasDerivAt_id z).const_mul I
  have h1 := (hasDerivAt_quarticAxis m ρ (I * z) (pearceyEnd_pow j) (norm_pearceyEnd j)).comp z h0
  have h2 := (hasDerivAt_quarticAxis m ρ (I * z) (pearceyStart_pow j)
    (norm_pearceyStart j)).comp z h0
  refine ((h1.sub h2).const_mul (I ^ m)).congr_deriv ?_
  rw [pearceyD]; ring

/-- `∂ p / ∂ ρ = p'' / 2`. -/
theorem hasDerivAt_pearceyD_param (m : ℕ) (j : Fin 6) (ρ z : ℂ) :
    HasDerivAt (fun ρ ↦ pearceyD m j ρ z) (1 / 2 * pearceyD (m + 2) j ρ z) ρ := by
  have h1 := hasDerivAt_quarticAxis_param m ρ (I * z) (pearceyEnd_pow j) (norm_pearceyEnd j)
  have h2 := hasDerivAt_quarticAxis_param m ρ (I * z) (pearceyStart_pow j) (norm_pearceyStart j)
  refine ((h1.sub h2).const_mul (I ^ m)).congr_deriv ?_
  rw [pearceyD]
  linear_combination -(1 / 2 * I ^ m * (quarticAxis (m + 2) ρ (I * z) (pearceyEnd j) -
    quarticAxis (m + 2) ρ (I * z) (pearceyStart j))) * I_sq

/-- **The Pearcey equation** `p''' - ρ p' - z p = 0`. -/
theorem pearceyD_three (j : Fin 6) (ρ z : ℂ) :
    pearceyD 3 j ρ z = ρ * pearceyD 1 j ρ z + z * pearceyD 0 j ρ z := by
  have h1 := quarticAxis_three ρ (I * z) (pearceyEnd_pow j) (norm_pearceyEnd j)
  have h2 := quarticAxis_three ρ (I * z) (pearceyStart_pow j) (norm_pearceyStart j)
  simp only [pearceyD]
  linear_combination I ^ 3 * (h1 - h2) + (z * (I ^ 2 - 1) * (quarticAxis 0 ρ (I * z)
    (pearceyEnd j) - quarticAxis 0 ρ (I * z) (pearceyStart j)) - ρ * I *
    (quarticAxis 1 ρ (I * z) (pearceyEnd j) - quarticAxis 1 ρ (I * z) (pearceyStart j))) * I_sq

theorem differentiable_pearceyD (m : ℕ) (j : Fin 6) (ρ : ℂ) : Differentiable ℂ (pearceyD m j ρ) :=
  fun z ↦ (hasDerivAt_pearceyD m j ρ z).differentiableAt

/-- The linear relations between the six integrals. -/
theorem pearceyD_relations (m : ℕ) (ρ z : ℂ) :
    pearceyD m 0 ρ z = pearceyD m 1 ρ z - pearceyD m 2 ρ z ∧
    pearceyD m 0 ρ z = pearceyD m 4 ρ z - pearceyD m 3 ρ z ∧
    pearceyD m 5 ρ z = pearceyD m 4 ρ z - pearceyD m 1 ρ z ∧
    pearceyD m 5 ρ z = pearceyD m 3 ρ z - pearceyD m 2 ρ z := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pearceyD, pearceyEnd, pearceyStart] <;> ring

end RiemannHilbert
