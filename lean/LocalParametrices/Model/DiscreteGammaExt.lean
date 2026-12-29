module

public import LocalParametrices.Model.DiscreteGammaIdentities
public import LocalParametrices.Model.Airy
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Chapter 5 extensions: lattice residues, digamma expansion, finite-lattice product,
cyclic relation, and BKMM particle-hole jump reductions

* `dgD0_neg_lattice`, `dgDpm_neg_lattice`, `dgD0_inv_residue_upper`, `dgD0_inv_residue_lower`,
  `dgD0_pos_lattice`, `dgDpm_residue_upper`, `dgDpm_residue_lower`: Proposition 5.4(i).
* `dgM_expansion`: asymptotic expansion of the digamma companion `M_ψ` (Proposition 5.4(ii)).
* `dgPiEff_div_exp`, `dgDEff_eq_upper`, `dgDEff_eq_lower`, `dgDtildeEff_expansion_uniform`,
  `dgDtildeEff_expansion`: finite-lattice product and `(5.3.14)` (Proposition 5.4(iii)).
* `dgJump_cyclic`, `dgJump_cyclic_half_zero`: cyclic relation on the three rays (Remark 5.2(ii)).
* `dg_lens_factor`, `dg_bkmm_airy_jumps`, `dg_bkmm_pii_jumps`: BKMM particle-hole algebraic
  reductions to the Airy and Painlevé II jump structures.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {α φ : ℝ} {ζ : ℂ}

/-! ### Proposition 5.4(i): Lattice zeros, poles, and residues -/

private theorem sqrt_two_pi_ne : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by
  have := Real.pi_pos
  exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'

private theorem sqrt_two_pi_sq : ((√(2 * π) : ℝ) : ℂ) * (√(2 * π) : ℝ) = 2 * π := by
  have := Real.pi_pos
  rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring

/-- `d₀(ζ; α)` vanishes at every negative lattice point `-k - α` (`k ∈ ℕ`). -/
theorem dgD0_neg_lattice (α : ℂ) (k : ℕ) : dgD0 α (-(k : ℂ) - α) = 0 := by
  have h : α + (-(k : ℂ) - α) = -(k : ℂ) := by ring
  rw [dgD0, h, Gamma_neg_nat_eq_zero, div_zero, zero_mul, zero_mul]

/-- Value of `d_±(ζ; α)` at the negative lattice point `-k - α` (`k ∈ ℕ`). -/
theorem dgDpm_neg_lattice (α : ℂ) (k : ℕ) :
    dgDpm α (-(k : ℂ) - α) =
      (Nat.factorial k : ℂ) / √(2 * π) * ((k : ℂ) + α) ^ (-(k : ℂ) - 1 / 2) *
        exp ((k : ℂ) + α) := by
  rw [dgDpm]
  have h1 : 1 - α - (-(k : ℂ) - α) = (k : ℂ) + 1 := by ring
  have h2 : -(-(k : ℂ) - α) = (k : ℂ) + α := by ring
  have h3 : -(k : ℂ) - α + α - 1 / 2 = -(k : ℂ) - 1 / 2 := by ring
  rw [h1, h2, h3, Gamma_nat_eq_factorial]

/-- Value of `d₀(ζ; α)` at the positive lattice point `m + 1 - α` (`m ∈ ℕ`). -/
theorem dgD0_pos_lattice (α : ℂ) (m : ℕ) :
    dgD0 α ((m : ℂ) + 1 - α) =
      √(2 * π) / (Nat.factorial m : ℂ) * ((m : ℂ) + 1 - α) ^ ((m : ℂ) + 1 / 2) *
        exp (-((m : ℂ) + 1 - α)) := by
  rw [dgD0]
  have h1 : α + ((m : ℂ) + 1 - α) = (m : ℂ) + 1 := by ring
  have h2 : (m : ℂ) + 1 - α + α - 1 / 2 = (m : ℂ) + 1 / 2 := by ring
  rw [h1, h2, Gamma_nat_eq_factorial]

private theorem tendsto_div_one_sub_exp_upper (α : ℝ) (n : ℤ) :
    Tendsto (fun ζ : ℂ ↦ (ζ - ((n : ℂ) - α)) / (1 - exp (2 * π * I * (α + ζ))))
      (𝓝[≠] ((n : ℂ) - α)) (𝓝 (I / (2 * π))) := by
  set z₀ : ℂ := (n : ℂ) - α
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he0 : exp (2 * π * I * (α + z₀)) = 1 := by
    have : 2 * π * I * (α + z₀) = (n : ℂ) * (2 * π * I) := by simp only [z₀]; ring
    rw [this, exp_int_mul_two_pi_mul_I]
  have hd : HasDerivAt (fun ζ : ℂ ↦ 1 - exp (2 * π * I * (α + ζ))) (-(2 * π * I)) z₀ := by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ 2 * π * I * (α + ζ)) (2 * π * I) z₀ := by
      simpa using ((hasDerivAt_id z₀).const_add (α : ℂ)).const_mul (2 * π * I)
    simpa [he0] using (h1.cexp).const_sub 1
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd
  have hval : (-(2 * π * I))⁻¹ = I / (2 * π) := by
    field_simp [hπ]
    simp [I_sq]
  rw [← hval]
  refine (hslope.inv₀ (by simp [hπ, I_ne_zero])).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  simp only [slope_def_field, inv_div, z₀, sub_sub_sub_cancel_left]
  have h1 : 2 * π * I * (α + ((n : ℂ) - α)) = (n : ℂ) * (2 * π * I) := by ring
  rw [h1, exp_int_mul_two_pi_mul_I]

private theorem tendsto_div_one_sub_exp_lower (α : ℝ) (n : ℤ) :
    Tendsto (fun ζ : ℂ ↦ (ζ - ((n : ℂ) - α)) / (1 - exp (-(2 * π * I * (α + ζ)))))
      (𝓝[≠] ((n : ℂ) - α)) (𝓝 (-I / (2 * π))) := by
  set z₀ : ℂ := (n : ℂ) - α
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he0 : exp (-(2 * π * I * (α + z₀))) = 1 := by
    have : -(2 * π * I * (α + z₀)) = ((-n : ℤ) : ℂ) * (2 * π * I) := by
      simp only [z₀, Int.cast_neg]; ring
    rw [this, exp_int_mul_two_pi_mul_I]
  have hd : HasDerivAt (fun ζ : ℂ ↦ 1 - exp (-(2 * π * I * (α + ζ)))) (2 * π * I) z₀ := by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ -(2 * π * I * (α + ζ))) (-(2 * π * I)) z₀ := by
      simpa using (((hasDerivAt_id z₀).const_add (α : ℂ)).const_mul (2 * π * I)).fun_neg
    simpa [he0] using (h1.cexp).const_sub 1
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd
  have hval : (2 * π * I)⁻¹ = -I / (2 * π) := by
    field_simp [hπ]
    simp [I_sq]
  rw [← hval]
  refine (hslope.inv₀ (by simp [hπ, I_ne_zero])).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  simp only [slope_def_field, inv_div, z₀, sub_sub_sub_cancel_left]
  have h1 : -(2 * π * I * (α + ((n : ℂ) - α))) = ((-n : ℤ) : ℂ) * (2 * π * I) := by
    rw [Int.cast_neg]; ring
  rw [h1, exp_int_mul_two_pi_mul_I]

private theorem nhdsWithin_im_pos_le_ne (x : ℝ) :
    𝓝[{z : ℂ | 0 < z.im}] (x : ℂ) ≤ 𝓝[≠] (x : ℂ) :=
  nhdsWithin_mono _ fun z hz hzx ↦ by rw [hzx] at hz; simp at hz

private theorem nhdsWithin_im_neg_le_ne (x : ℝ) :
    𝓝[{z : ℂ | z.im < 0}] (x : ℂ) ≤ 𝓝[≠] (x : ℂ) :=
  nhdsWithin_mono _ fun z hz hzx ↦ by rw [hzx] at hz; simp at hz

/-- Residue of `d₀(ζ; α)⁻¹` at `-k - α` approached from the upper half-plane (Prop. 5.4(i)). -/
theorem dgD0_inv_residue_upper (h0 : 0 < α) (h1 : α < 1) (k : ℕ) :
    Tendsto (fun ζ : ℂ ↦ (ζ - (-(k : ℂ) - α)) * (dgD0 α ζ)⁻¹)
      (𝓝[{z : ℂ | 0 < z.im}] (-(k : ℂ) - α))
      (𝓝 (I / ((Nat.factorial k : ℂ) * √(2 * π)) * ((k : ℂ) + α) ^ ((k : ℂ) + 1 / 2) *
        exp (-((k : ℂ) + α)))) := by
  set z₀ : ℂ := -(k : ℂ) - α
  have hz₀_real : z₀ = ((-(k : ℝ) - α : ℝ) : ℂ) := by simp [z₀]
  have hpos : (0 : ℝ) < (k : ℝ) + α := by linarith [k.cast_nonneg (α := ℝ)]
  have hslit : -z₀ ∈ slitPlane := by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have : (-z₀).re = (k : ℝ) + α := by simp [z₀]; ring
    linarith
  have hcont : ContinuousAt (fun ζ ↦ (dgDpm α ζ)⁻¹) z₀ :=
    ((differentiableAt_dgDpm h1 hslit).continuousAt).inv₀ (dgDpm_ne_zero h1 hslit)
  have hle : 𝓝[{z : ℂ | 0 < z.im}] z₀ ≤ 𝓝[≠] z₀ := by
    rw [hz₀_real]; exact nhdsWithin_im_pos_le_ne _
  have hr := (tendsto_div_one_sub_exp_upper α (-k)).mono_left (by simpa [z₀] using hle)
  have hprod := (hcont.tendsto.mono_left nhdsWithin_le_nhds).mul hr
  have hval : (dgDpm α z₀)⁻¹ * (I / (2 * π)) =
      I / ((Nat.factorial k : ℂ) * √(2 * π)) * ((k : ℂ) + α) ^ ((k : ℂ) + 1 / 2) *
        exp (-((k : ℂ) + α)) := by
    rw [dgDpm_neg_lattice, mul_inv, mul_inv, inv_div, ← cpow_neg, ← exp_neg,
      show -(-(k : ℂ) - 1 / 2) = (k : ℂ) + 1 / 2 by ring]
    have hfk : (Nat.factorial k : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsq : ((√(2 * π) : ℝ) : ℂ) ^ 2 = 2 * π := by rw [sq]; exact sqrt_two_pi_sq
    have hsne := sqrt_two_pi_ne
    generalize ((k : ℂ) + α) ^ ((k : ℂ) + 1 / 2) = P
    generalize exp (-((k : ℂ) + α)) = E
    field_simp [hfk, hπ, hsne]
    rw [hsq]; ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  rw [dgD0_eq_upper α hζ, mul_inv]
  simp only [z₀, Int.cast_neg, Int.cast_natCast]
  ring

/-- Residue of `d₀(ζ; α)⁻¹` at `-k - α` approached from the lower half-plane (Prop. 5.4(i)). -/
theorem dgD0_inv_residue_lower (h0 : 0 < α) (h1 : α < 1) (k : ℕ) :
    Tendsto (fun ζ : ℂ ↦ (ζ - (-(k : ℂ) - α)) * (dgD0 α ζ)⁻¹)
      (𝓝[{z : ℂ | z.im < 0}] (-(k : ℂ) - α))
      (𝓝 (-I / ((Nat.factorial k : ℂ) * √(2 * π)) * ((k : ℂ) + α) ^ ((k : ℂ) + 1 / 2) *
        exp (-((k : ℂ) + α)))) := by
  set z₀ : ℂ := -(k : ℂ) - α
  have hz₀_real : z₀ = ((-(k : ℝ) - α : ℝ) : ℂ) := by simp [z₀]
  have hpos : (0 : ℝ) < (k : ℝ) + α := by linarith [k.cast_nonneg (α := ℝ)]
  have hslit : -z₀ ∈ slitPlane := by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have : (-z₀).re = (k : ℝ) + α := by simp [z₀]; ring
    linarith
  have hcont : ContinuousAt (fun ζ ↦ (dgDpm α ζ)⁻¹) z₀ :=
    ((differentiableAt_dgDpm h1 hslit).continuousAt).inv₀ (dgDpm_ne_zero h1 hslit)
  have hle : 𝓝[{z : ℂ | z.im < 0}] z₀ ≤ 𝓝[≠] z₀ := by
    rw [hz₀_real]; exact nhdsWithin_im_neg_le_ne _
  have hr := (tendsto_div_one_sub_exp_lower α (-k)).mono_left (by simpa [z₀] using hle)
  have hprod := (hcont.tendsto.mono_left nhdsWithin_le_nhds).mul hr
  have hval : (dgDpm α z₀)⁻¹ * (-I / (2 * π)) =
      -I / ((Nat.factorial k : ℂ) * √(2 * π)) * ((k : ℂ) + α) ^ ((k : ℂ) + 1 / 2) *
        exp (-((k : ℂ) + α)) := by
    rw [dgDpm_neg_lattice, mul_inv, mul_inv, inv_div, ← cpow_neg, ← exp_neg,
      show -(-(k : ℂ) - 1 / 2) = (k : ℂ) + 1 / 2 by ring]
    have hfk : (Nat.factorial k : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsq : ((√(2 * π) : ℝ) : ℂ) ^ 2 = 2 * π := by rw [sq]; exact sqrt_two_pi_sq
    have hsne := sqrt_two_pi_ne
    generalize ((k : ℂ) + α) ^ ((k : ℂ) + 1 / 2) = P
    generalize exp (-((k : ℂ) + α)) = E
    field_simp [hfk, hπ, hsne]
    rw [hsq]; ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  rw [dgD0_eq_lower α hζ, mul_inv]
  simp only [z₀, Int.cast_neg, Int.cast_natCast]
  ring

/-- Residue of `d_±(ζ; α)` at `m + 1 - α` approached from the upper half-plane (Prop. 5.4(i)). -/
theorem dgDpm_residue_upper (h1 : α < 1) (m : ℕ) :
    Tendsto (fun ζ : ℂ ↦ (ζ - ((m : ℂ) + 1 - α)) * dgDpm α ζ)
      (𝓝[{z : ℂ | 0 < z.im}] ((m : ℂ) + 1 - α))
      (𝓝 (I / ((Nat.factorial m : ℂ) * √(2 * π)) * ((m : ℂ) + 1 - α) ^ ((m : ℂ) + 1 / 2) *
        exp (-((m : ℂ) + 1 - α)))) := by
  set z₀ : ℂ := (m : ℂ) + 1 - α
  have hz₀_real : z₀ = (((m : ℝ) + 1 - α : ℝ) : ℂ) := by simp [z₀]
  have hpos : (0 : ℝ) < (m : ℝ) + 1 - α := by linarith [m.cast_nonneg (α := ℝ)]
  have hslit : z₀ ∈ slitPlane := by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have : z₀.re = (m : ℝ) + 1 - α := by simp [z₀]
    linarith
  have hcont : ContinuousAt (dgD0 α) z₀ := (differentiableAt_dgD0 α hslit).continuousAt
  have hle : 𝓝[{z : ℂ | 0 < z.im}] z₀ ≤ 𝓝[≠] z₀ := by
    rw [hz₀_real]; exact nhdsWithin_im_pos_le_ne _
  have hr := (tendsto_div_one_sub_exp_upper α (m + 1)).mono_left (by simpa [z₀] using hle)
  have hprod := (hcont.tendsto.mono_left nhdsWithin_le_nhds).mul hr
  have hval : dgD0 α z₀ * (I / (2 * π)) =
      I / ((Nat.factorial m : ℂ) * √(2 * π)) * ((m : ℂ) + 1 - α) ^ ((m : ℂ) + 1 / 2) *
        exp (-((m : ℂ) + 1 - α)) := by
    rw [dgD0_pos_lattice]
    have hfm : (Nat.factorial m : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsq : ((√(2 * π) : ℝ) : ℂ) ^ 2 = 2 * π := by rw [sq]; exact sqrt_two_pi_sq
    have hsne := sqrt_two_pi_ne
    generalize ((m : ℂ) + 1 - α) ^ ((m : ℂ) + 1 / 2) = P
    generalize exp (-((m : ℂ) + 1 - α)) = E
    field_simp [hfm, hπ, hsne]
    rw [hsq]; ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  have hne := one_sub_exp_upper_ne_zero α hζ
  have heq := dgD0_eq_upper α hζ
  have hpm : dgDpm α ζ = dgD0 α ζ * (1 - exp (2 * π * I * (α + ζ)))⁻¹ := by
    rw [heq, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [hpm]
  simp only [z₀, Int.cast_add, Int.cast_natCast, Int.cast_one]
  ring

/-- Residue of `d_±(ζ; α)` at `m + 1 - α` approached from the lower half-plane (Prop. 5.4(i)). -/
theorem dgDpm_residue_lower (h1 : α < 1) (m : ℕ) :
    Tendsto (fun ζ : ℂ ↦ (ζ - ((m : ℂ) + 1 - α)) * dgDpm α ζ)
      (𝓝[{z : ℂ | z.im < 0}] ((m : ℂ) + 1 - α))
      (𝓝 (-I / ((Nat.factorial m : ℂ) * √(2 * π)) * ((m : ℂ) + 1 - α) ^ ((m : ℂ) + 1 / 2) *
        exp (-((m : ℂ) + 1 - α)))) := by
  set z₀ : ℂ := (m : ℂ) + 1 - α
  have hz₀_real : z₀ = (((m : ℝ) + 1 - α : ℝ) : ℂ) := by simp [z₀]
  have hpos : (0 : ℝ) < (m : ℝ) + 1 - α := by linarith [m.cast_nonneg (α := ℝ)]
  have hslit : z₀ ∈ slitPlane := by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have : z₀.re = (m : ℝ) + 1 - α := by simp [z₀]
    linarith
  have hcont : ContinuousAt (dgD0 α) z₀ := (differentiableAt_dgD0 α hslit).continuousAt
  have hle : 𝓝[{z : ℂ | z.im < 0}] z₀ ≤ 𝓝[≠] z₀ := by
    rw [hz₀_real]; exact nhdsWithin_im_neg_le_ne _
  have hr := (tendsto_div_one_sub_exp_lower α (m + 1)).mono_left (by simpa [z₀] using hle)
  have hprod := (hcont.tendsto.mono_left nhdsWithin_le_nhds).mul hr
  have hval : dgD0 α z₀ * (-I / (2 * π)) =
      -I / ((Nat.factorial m : ℂ) * √(2 * π)) * ((m : ℂ) + 1 - α) ^ ((m : ℂ) + 1 / 2) *
        exp (-((m : ℂ) + 1 - α)) := by
    rw [dgD0_pos_lattice]
    have hfm : (Nat.factorial m : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsq : ((√(2 * π) : ℝ) : ℂ) ^ 2 = 2 * π := by rw [sq]; exact sqrt_two_pi_sq
    have hsne := sqrt_two_pi_ne
    generalize ((m : ℂ) + 1 - α) ^ ((m : ℂ) + 1 / 2) = P
    generalize exp (-((m : ℂ) + 1 - α)) = E
    field_simp [hfm, hπ, hsne]
    rw [hsq]; ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  have hne := one_sub_exp_lower_ne_zero α hζ
  have heq := dgD0_eq_lower α hζ
  have hpm : dgDpm α ζ = dgD0 α ζ * (1 - exp (-(2 * π * I * (α + ζ))))⁻¹ := by
    rw [heq, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [hpm]
  simp only [z₀, Int.cast_add, Int.cast_natCast, Int.cast_one]
  ring

/-! ### Proposition 5.4(ii): Asymptotic expansion of `M_ψ` -/

/-- A small ball around a point in `|arg z| ≤ θ` remains in `|arg w| ≤ θ'`. -/
private theorem sector_ball_subset {θ θ' : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < θ') (hθ' : θ' < π) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ z w : ℂ, z ≠ 0 → |arg z| ≤ θ →
      w ∈ closedBall z (δ * ‖z‖) → (1 / 2) * ‖z‖ ≤ ‖w‖ ∧ |arg w| ≤ θ' := by
  set ε : ℝ := min (π / 2) (θ' - θ)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  have hε_le : ε ≤ π / 2 := min_le_left _ _
  have hcos_lt : Real.cos ε < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hε_pos
  set δ : ℝ := min (1 / 2) ((1 - Real.cos ε) / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_cos : Real.cos ε ≤ (1 - δ) / (1 + δ) := by
    have h1 : δ ≤ (1 - Real.cos ε) / 4 := min_le_right _ _
    rw [le_div_iff₀ (by linarith)]
    nlinarith [Real.cos_le_one ε]
  refine ⟨δ, hδ_pos, hδ_half, fun z w hz harg hw ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hw
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  set u : ℂ := (w - z) / z
  have hu : ‖u‖ ≤ δ := by
    rw [norm_div, div_le_iff₀ hzn]
    exact hw
  have hw_eq : w = z * (1 + u) := by simp only [u]; field_simp [hz]; ring
  have hre : 1 - δ ≤ (1 + u).re := by
    have : |u.re| ≤ δ := (abs_re_le_norm u).trans hu
    simp only [add_re, one_re]
    linarith [(abs_le.1 this).1]
  have h1u_ne : 1 + u ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp only [add_re, one_re, zero_re] at this hre
    linarith
  have h1u_norm_le : ‖1 + u‖ ≤ 1 + δ :=
    (norm_add_le 1 u).trans (by rw [norm_one]; linarith)
  have h1u_norm_ge : 1 / 2 ≤ ‖1 + u‖ := by
    have := le_trans (by linarith : 1 / 2 ≤ 1 - δ) hre
    exact this.trans (re_le_norm _)
  have hwnorm : 1 / 2 * ‖z‖ ≤ ‖w‖ := by
    rw [hw_eq, norm_mul]
    nlinarith
  have hcos_u : Real.cos ε ≤ Real.cos (arg (1 + u)) := by
    rw [cos_arg h1u_ne]
    exact hδ_cos.trans (div_le_div₀ (by linarith) hre (norm_pos_iff.2 h1u_ne) h1u_norm_le)
  have harg_u : |arg (1 + u)| ≤ ε := by
    rw [← Real.cos_abs (arg (1 + u))] at hcos_u
    by_contra! hgt
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hε_pos.le (abs_arg_le_pi _) hgt
    linarith
  have hsum_le : |arg z + arg (1 + u)| ≤ θ' := by
    calc |arg z + arg (1 + u)| ≤ |arg z| + |arg (1 + u)| := abs_add_le _ _
      _ ≤ θ + ε := add_le_add harg harg_u
      _ ≤ θ' := by linarith [min_le_right (π / 2) (θ' - θ)]
  have hsum_mem : arg z + arg (1 + u) ∈ Ioc (-π) π :=
    ⟨by linarith [(abs_le.1 hsum_le).1], by linarith [(abs_le.1 hsum_le).2]⟩
  refine ⟨hwnorm, ?_⟩
  rw [hw_eq, arg_mul hz h1u_ne hsum_mem]
  exact hsum_le

/-- Sectorial asymptotic expansion of `digamma (h + w) - log w` up to `O(w⁻³)` via Cauchy's
derivative estimate applied to Stirling's formula. -/
private theorem digamma_sub_log_sector {h θ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hθ0 : 0 ≤ θ)
    (hθ : θ < π) : ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℝ, 1 ≤ R ∧ ∀ w : ℂ, R ≤ ‖w‖ → |arg w| ≤ θ →
      ‖digamma (h + w) - log w - ((h - 1 / 2) * w⁻¹ - (bernoulliFun 2 h / 2 : ℂ) * w⁻¹ ^ 2)‖ ≤
        C / ‖w‖ ^ 3 := by
  let θ' : ℝ := (θ + π) / 2
  have hθ_lt : θ < θ' := by simp only [θ']; linarith
  have hθ'_lt : θ' < π := by simp only [θ']; linarith
  obtain ⟨δ, hδ_pos, hδ_half, hball⟩ := sector_ball_subset hθ0 hθ_lt hθ'_lt
  obtain ⟨C₀, hC₀, hst⟩ := exists_Gamma_stirling 1 (h := h) ⟨hh0.le, hh1.le⟩ hθ'_lt
  -- Define `g(z) = dgD0 h z * exp (stirlingSum h 1 z) - 1`, which is `O(z⁻²)` on `|arg z| ≤ θ'`.
  let g : ℂ → ℂ := fun z ↦ dgD0 h z * exp (stirlingSum h 1 z) - 1
  have hg_bound : ∀ z : ℂ, max 1 √C₀ ≤ ‖z‖ → |arg z| ≤ θ' →
      ‖g z‖ ≤ (2 * C₀) / ‖z‖ ^ 2 := by
    intro z hz harg
    have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨S, hS, hG⟩ := hst z hz1 harg
    have hS1 : ‖-S‖ ≤ 1 := by
      rw [norm_neg]
      refine hS.trans ?_
      rw [div_le_one (by positivity)]
      have hsq : √C₀ ≤ ‖z‖ := (le_max_right _ _).trans hz
      calc C₀ = √C₀ ^ 2 := (Real.sq_sqrt hC₀).symm
        _ ≤ ‖z‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg C₀]) hsq
    have hgz : g z = exp (-S) - 1 := by
      simp only [g, dgD0, add_comm (h : ℂ), hG, cpow_def_of_ne_zero hz0, div_mul_eq_div_div,
        div_self sqrt_two_pi_ne, one_div, ← exp_neg, ← exp_add, stirlingMain]
      congr 2; ring
    rw [hgz]
    refine (norm_exp_sub_one_le hS1).trans ?_
    rw [norm_neg]
    calc 2 * ‖S‖ ≤ 2 * (C₀ / ‖z‖ ^ 2) := by gcongr
      _ = 2 * C₀ / ‖z‖ ^ 2 := by ring
  set R : ℝ := max 2 (2 * max (max 1 √C₀) (√(4 * C₀)))
  have hR1 : 1 ≤ R := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨32 * C₀ / δ, by positivity, R, hR1, fun w hw hargw ↦ ?_⟩
  have hwn : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 hwn
  have hwslit : w ∈ slitPlane :=
    mem_slitPlane_iff_arg.2 ⟨fun he ↦ by rw [he, abs_of_pos Real.pi_pos] at hargw; linarith, hw0⟩
  have hsub_slit : ∀ z ∈ closedBall w (δ * ‖w‖), z ∈ slitPlane ∧ max 1 √C₀ ≤ ‖z‖ ∧
      |arg z| ≤ θ' := by
    intro z hz
    obtain ⟨hzn, hza⟩ := hball w z hw0 hargw hz
    have hz_ge : max 1 √C₀ ≤ ‖z‖ := by
      have : 2 * max 1 √C₀ ≤ ‖w‖ :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two).trans
          ((le_max_right _ _).trans hw)
      linarith
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith [le_max_left (1 : ℝ) √C₀])
    exact ⟨mem_slitPlane_iff_arg.2 ⟨fun he ↦ by
      rw [he, abs_of_pos Real.pi_pos] at hza; linarith, hz0⟩, hz_ge, hza⟩
  have hg_diff : DiffContOnCl ℂ g (ball w (δ * ‖w‖)) := by
    have hdiff_slit : DifferentiableOn ℂ g slitPlane := fun z hzs ↦ by
      have hz0 := slitPlane_ne_zero hzs
      have h1 := differentiableAt_dgD0 h hzs
      have h2 : DifferentiableAt ℂ (fun x : ℂ ↦ exp (stirlingSum h 1 x)) z := by
        have : (fun x : ℂ ↦ exp (stirlingSum h 1 x)) =
            fun x ↦ exp ((stirlingCoeff h 0 : ℂ) * x⁻¹) := by
          ext x; simp [stirlingSum]
        rw [this]
        exact ((differentiableAt_id.inv hz0).const_mul _).cexp
      exact ((h1.mul h2).sub (differentiableAt_const 1)).differentiableWithinAt
    exact hdiff_slit.diffContOnCl_ball fun z hz ↦ (hsub_slit z hz).1
  have hcb := norm_deriv_le_of_forall_mem_sphere_norm_le (f := g) (c := w) (R := δ * ‖w‖)
    (C := (8 * C₀) / ‖w‖ ^ 2) (by positivity) hg_diff fun z hz ↦ by
      obtain ⟨_, hz_ge, hza⟩ := hsub_slit z (sphere_subset_closedBall hz)
      have hzn := (hball w z hw0 hargw (sphere_subset_closedBall hz)).1
      have hzpos : 0 < ‖z‖ := by linarith
      refine (hg_bound z hz_ge hza).trans ?_
      have hsq : (1 / 2 * ‖w‖) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  -- Compute `deriv g w` explicitly from `hasDerivAt_dgD0`
  have hs1 : ∀ x : ℂ, stirlingSum h 1 x = (bernoulliFun 2 h / 2 : ℂ) * x⁻¹ := fun x ↦ by
    simp [stirlingSum, stirlingCoeff]
  have hdg : HasDerivAt g ((((h - 1 / 2) * w⁻¹ - (bernoulliFun 2 h / 2 : ℂ) * w⁻¹ ^ 2) -
      (digamma (h + w) - log w)) * (g w + 1)) w := by
    have h1 := hasDerivAt_dgD0 hh0 hwslit
    have h2 : HasDerivAt (fun x : ℂ ↦ exp (stirlingSum h 1 x))
        (exp (stirlingSum h 1 w) * (-((bernoulliFun 2 h / 2 : ℂ) * w⁻¹ ^ 2))) w := by
      have he : HasDerivAt (fun x : ℂ ↦ exp ((bernoulliFun 2 h / 2 : ℂ) * x⁻¹))
          (exp ((bernoulliFun 2 h / 2 : ℂ) * w⁻¹) *
            ((bernoulliFun 2 h / 2 : ℂ) * (-(w ^ 2)⁻¹))) w :=
        ((hasDerivAt_inv hw0).const_mul _).cexp
      refine (he.congr_of_eventuallyEq (.of_forall fun x ↦ by rw [hs1])).congr_deriv ?_
      rw [hs1, inv_pow]; ring
    refine ((h1.mul h2).sub_const 1).congr_deriv ?_
    simp only [g, sub_add_cancel]
    ring
  have hgw_le : ‖g w‖ ≤ 1 / 2 := by
    have hw_ge : max 1 √C₀ ≤ ‖w‖ := by
      have h1 : 2 * max 1 √C₀ ≤ ‖w‖ :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two).trans
          ((le_max_right _ _).trans hw)
      linarith [le_max_left (1 : ℝ) √C₀]
    refine (hg_bound w hw_ge (hargw.trans hθ_lt.le)).trans ?_
    have h4 : √(4 * C₀) ≤ ‖w‖ := by
      have h1 : 2 * √(4 * C₀) ≤ ‖w‖ :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two).trans
          ((le_max_right _ _).trans hw)
      linarith [Real.sqrt_nonneg (4 * C₀)]
    rw [div_le_iff₀ (by positivity)]
    have hsq : 4 * C₀ ≤ ‖w‖ ^ 2 := by
      calc 4 * C₀ = √(4 * C₀) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ ‖w‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (4 * C₀)]) h4
    linarith
  have hgw1 : 1 / 2 ≤ ‖g w + 1‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-g w)
    rw [sub_neg_eq_add, add_comm, norm_one, norm_neg] at h1
    linarith
  have hnorm_eq : ‖digamma (h + w) - log w -
      ((h - 1 / 2) * w⁻¹ - (bernoulliFun 2 h / 2 : ℂ) * w⁻¹ ^ 2)‖ * ‖g w + 1‖ = ‖deriv g w‖ := by
    rw [hdg.deriv, norm_mul, norm_sub_rev]
  have hfinal : ‖digamma (h + w) - log w -
      ((h - 1 / 2) * w⁻¹ - (bernoulliFun 2 h / 2 : ℂ) * w⁻¹ ^ 2)‖ ≤ 2 * ‖deriv g w‖ := by
    nlinarith [norm_nonneg (digamma (h + w) - log w -
      ((h - 1 / 2) * w⁻¹ - (bernoulliFun 2 h / 2 : ℂ) * w⁻¹ ^ 2))]
  refine hfinal.trans ?_
  calc 2 * ‖deriv g w‖ ≤ 2 * (8 * C₀ / ‖w‖ ^ 2 / (δ * ‖w‖)) := by gcongr
    _ = 16 * C₀ / δ / ‖w‖ ^ 3 := by field_simp; ring
    _ ≤ 32 * C₀ / δ / ‖w‖ ^ 3 := by gcongr; linarith

/-- **Asymptotic expansion of `M_ψ`** (Proposition 5.4(ii)):
`M_ψ(ζ; α) = I + ((α - 1/2)/(2πi ζ) - B₂(α)/(4πi ζ²) + O(ζ⁻³)) E₁₂` uniformly in all directions. -/
theorem dgM_expansion (h0 : 0 < α) (h1 : α < 1) (hφ : π / 2 < φ) (hφ' : φ < π) :
    (fun ζ ↦ dgM α φ ζ - (1 + (((α - 1 / 2) / (2 * π * I)) * ζ⁻¹ -
      (bernoulliFun 2 α / (4 * π * I)) * ζ⁻¹ ^ 2) • !![0, 1; 0, 0]))
      =O[cobounded ℂ] fun ζ ↦ ‖ζ‖ ^ (-3 : ℝ) := by
  have hπ := Real.pi_pos
  have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  obtain ⟨C₁, hC₁, R₁, hR₁, hA⟩ := digamma_sub_log_sector h0 h1 (by linarith) hφ'
  obtain ⟨C₂, hC₂, R₂, hR₂, hB⟩ :=
    digamma_sub_log_sector (h := 1 - α) (θ := π - φ) (by linarith) (by linarith)
      (by linarith) (by linarith)
  have hB2 : bernoulliFun 2 (1 - α) = bernoulliFun 2 α := by
    rw [bernoulliFun_one_sub]; norm_num
  have hentry : (fun ζ ↦ dgLogEntry α φ ζ / (2 * π * I) -
      (((α - 1 / 2) / (2 * π * I)) * ζ⁻¹ - (bernoulliFun 2 α / (4 * π * I)) * ζ⁻¹ ^ 2))
      =O[cobounded ℂ] fun ζ ↦ ‖ζ‖ ^ (-3 : ℝ) := by
    refine IsBigO.of_bound (max C₁ C₂ / (2 * π)) ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (max R₁ R₂)] with ζ hζ
    have hζ1 : R₁ ≤ ‖ζ‖ := (le_max_left _ _).trans hζ
    have hζ2 : R₂ ≤ ‖ζ‖ := (le_max_right _ _).trans hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hnorm2pi : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      rw [norm_mul, norm_mul, norm_I, mul_one, norm_ofNat, norm_real, Real.norm_of_nonneg hπ.le]
    have hpow : ‖‖ζ‖ ^ (-3 : ℝ)‖ = (‖ζ‖ ^ 3)⁻¹ := by
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg _)]
      norm_cast
    rw [hpow, dgLogEntry]
    split_ifs with hlt
    · have hsub : (digamma (α + ζ) - log ζ) / (2 * π * I) -
          (((α - 1 / 2) / (2 * π * I)) * ζ⁻¹ - (bernoulliFun 2 α / (4 * π * I)) * ζ⁻¹ ^ 2) =
          (digamma (α + ζ) - log ζ -
            ((α - 1 / 2) * ζ⁻¹ - (bernoulliFun 2 α / 2 : ℂ) * ζ⁻¹ ^ 2)) / (2 * π * I) := by
        field_simp [hπc, I_ne_zero]; ring
      rw [hsub, norm_div, hnorm2pi]
      have hb := hA ζ hζ1 hlt.le
      calc _ ≤ (C₁ / ‖ζ‖ ^ 3) / (2 * π) := by gcongr
        _ ≤ (max C₁ C₂ / ‖ζ‖ ^ 3) / (2 * π) := by gcongr; exact le_max_left _ _
        _ = max C₁ C₂ / (2 * π) * (‖ζ‖ ^ 3)⁻¹ := by ring
    · have harg : |arg (-ζ)| ≤ π - φ := by
        rw [not_lt, le_abs] at hlt
        have h2 := neg_pi_lt_arg ζ
        have h3 := arg_le_pi ζ
        rcases hlt with hlt | hlt
        · rcases h3.lt_or_eq with h3 | h3
          · rw [arg_neg_eq_arg_sub_pi_of_im_pos (im_pos_of_arg hζ0 (by linarith) h3), abs_le]
            constructor <;> linarith
          · have h4 := arg_eq_pi_iff.1 h3
            have h5 : arg (-ζ) = 0 := arg_eq_zero_iff.2 ⟨by simp [h4.1.le], by simp [h4.2]⟩
            rw [h5, abs_zero]; linarith
        · rw [arg_neg_eq_arg_add_pi_of_im_neg (im_neg_of_arg hζ0 (by linarith) h2), abs_le]
          constructor <;> linarith
      have hb := hB (-ζ) (by rwa [norm_neg]) harg
      rw [norm_neg, hB2] at hb
      have hsub : (digamma (1 - α - ζ) - log (-ζ)) / (2 * π * I) -
          (((α - 1 / 2) / (2 * π * I)) * ζ⁻¹ - (bernoulliFun 2 α / (4 * π * I)) * ζ⁻¹ ^ 2) =
          (digamma (((1 - α : ℝ) : ℂ) + -ζ) - log (-ζ) -
            ((((1 - α : ℝ) : ℂ) - 1 / 2) * (-ζ)⁻¹ -
              (bernoulliFun 2 α / 2 : ℂ) * (-ζ)⁻¹ ^ 2)) / (2 * π * I) := by
        push_cast
        rw [show (1 : ℂ) - α + -ζ = 1 - α - ζ by ring, inv_neg, neg_sq]
        field_simp [hπc, I_ne_zero]; ring
      rw [hsub, norm_div, hnorm2pi]
      calc _ ≤ (C₂ / ‖ζ‖ ^ 3) / (2 * π) := by gcongr
        _ ≤ (max C₁ C₂ / ‖ζ‖ ^ 3) / (2 * π) := by gcongr; exact le_max_right _ _
        _ = max C₁ C₂ / (2 * π) * (‖ζ‖ ^ 3)⁻¹ := by ring
  refine isBigO_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact (isBigO_zero _ _).congr_left fun ζ ↦ by simp [dgM, dgUpper]
  · exact hentry.congr_left fun ζ ↦ by simp [dgM, dgUpper]
  · exact (isBigO_zero _ _).congr_left fun ζ ↦ by simp [dgM, dgUpper]
  · exact (isBigO_zero _ _).congr_left fun ζ ↦ by simp [dgM, dgUpper]

/-! ### Proposition 5.4(iii): Finite-lattice product and `(5.3.14)` -/

/-- The finite-lattice polynomial `Π_N(z) = ∏_{k=0}^{M-1} (z - (a_eff + (k + 1/2)/N))`. -/
noncomputable def dgPiEff (a_eff : ℝ) (M : ℕ) (N : ℝ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.range M, (z - ((a_eff : ℂ) + ((k : ℂ) + 1 / 2) / N))

/-- The effective continuum logarithmic potential `g_cap^eff(z)`. -/
noncomputable def dgGcapEff (a_eff b_eff : ℝ) (z : ℂ) : ℂ :=
  (z - a_eff) * log (z - a_eff) - (z - b_eff) * log (z - b_eff) - (b_eff - a_eff)

/-- The ratio `D_{N,eff}(z) = d₀(N(z - b_eff); 1/2) / d₀(N(z - a_eff); 1/2)`. -/
noncomputable def dgDEff (a_eff b_eff N : ℝ) (z : ℂ) : ℂ :=
  dgD0 (1 / 2) (N * (z - b_eff)) / dgD0 (1 / 2) (N * (z - a_eff))

/-- The pole-free ratio `D̃_{N,eff}(z) = d_±(N(z - b_eff); 1/2) / d₀(N(z - a_eff); 1/2)`. -/
noncomputable def dgDtildeEff (a_eff b_eff N : ℝ) (z : ℂ) : ℂ :=
  dgDpm (1 / 2) (N * (z - b_eff)) / dgD0 (1 / 2) (N * (z - a_eff))

private theorem Gamma_add_nat_eq_prod (w : ℂ) (M : ℕ) (hw : ∀ k : ℕ, w ≠ -k) :
    Gamma (w + M) = (∏ k ∈ Finset.range M, (w + k)) * Gamma w := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hne : w + M ≠ 0 := by
      intro h0
      exact hw M (by linear_combination h0)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring

/-- **Exact finite-lattice product ratio** (Prop. 5.4(iii), `(5.3.12)`):
`Π_N(z) / exp(N g_cap^eff(z)) = d₀(N(z - b_eff); 1/2) / d₀(N(z - a_eff); 1/2)`. -/
theorem dgPiEff_div_exp {a_eff b_eff N : ℝ} {M : ℕ} {z : ℂ} (hN : 0 < N)
    (hb : b_eff = a_eff + M / N) (hz : z - b_eff ∈ slitPlane) :
    dgPiEff a_eff M N z / exp (N * dgGcapEff a_eff b_eff z) = dgDEff a_eff b_eff N z := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hba : (b_eff : ℂ) - a_eff = M / N := by rw [hb]; push_cast; ring
  have hza_slit : z - a_eff ∈ slitPlane := by
    have : z - a_eff = (z - b_eff) + ((M / N : ℝ) : ℂ) := by rw [hb]; push_cast; ring
    rw [this]
    exact add_ofReal_mem_slitPlane hz (by positivity)
  have hzb_ne : z - b_eff ≠ 0 := slitPlane_ne_zero hz
  have hza_ne : z - a_eff ≠ 0 := slitPlane_ne_zero hza_slit
  set ζa : ℂ := N * (z - a_eff)
  set ζb : ℂ := N * (z - b_eff)
  have hζa_slit : ζa ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hza_slit ⊢
    rcases hza_slit with h | h
    · left; simpa [ζa] using mul_pos hN h
    · right; simpa [ζa, hN.ne'] using h
  have hζb_slit : ζb ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hz ⊢
    rcases hz with h | h
    · left; simpa [ζb] using mul_pos hN h
    · right; simpa [ζb, hN.ne'] using h
  have hζab : ζa = ζb + M := by
    simp only [ζa, ζb, hb]; push_cast; field_simp [hNc]; ring
  have hζa_ne : ζa ≠ 0 := slitPlane_ne_zero hζa_slit
  have hζb_ne : ζb ≠ 0 := slitPlane_ne_zero hζb_slit
  have hGb_ne : Gamma (1 / 2 + ζb) ≠ 0 :=
    Gamma_ne_zero (by simpa using gamma_arg_ne (α := 1 / 2) (by norm_num) hζb_slit)
  have hGa_ne : Gamma (1 / 2 + ζa) ≠ 0 :=
    Gamma_ne_zero (by simpa using gamma_arg_ne (α := 1 / 2) (by norm_num) hζa_slit)
  have hprod_eq : dgPiEff a_eff M N z =
      ((N : ℂ) ^ M)⁻¹ * (Gamma (1 / 2 + ζa) / Gamma (1 / 2 + ζb)) := by
    have hG := Gamma_add_nat_eq_prod (1 / 2 + ζb) M
      (by simpa using gamma_arg_ne (α := 1 / 2) (by norm_num) hζb_slit)
    have h1 : 1 / 2 + ζa = 1 / 2 + ζb + M := by rw [hζab]; ring
    rw [h1, hG, mul_div_cancel_right₀ _ hGb_ne]
    rw [dgPiEff]
    have hrev : ∏ k ∈ Finset.range M, (1 / 2 + ζb + (k : ℂ)) =
        ∏ k ∈ Finset.range M, (ζa - (k : ℂ) - 1 / 2) := by
      rw [← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' : k < M := Finset.mem_range.1 hk
      have hcast : ((M - 1 - k : ℕ) : ℂ) = (M : ℂ) - 1 - k := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast, hζab]; ring
    rw [hrev]
    have hNpow : ((N : ℂ) ^ M)⁻¹ = ∏ _k ∈ Finset.range M, (N : ℂ)⁻¹ := by simp
    rw [hNpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [ζa]
    field_simp [hNc]; ring
  have hlog_a : log ζa = log (N : ℂ) + log (z - a_eff) := by
    simpa [ζa, ofReal_log hN.le] using log_ofReal_mul hN hza_ne
  have hlog_b : log ζb = log (N : ℂ) + log (z - b_eff) := by
    simpa [ζb, ofReal_log hN.le] using log_ofReal_mul hN hzb_ne
  have hpowN : ((N : ℂ) ^ M)⁻¹ = exp (-(M * log (N : ℂ))) := by
    calc ((N : ℂ) ^ M)⁻¹ = (exp (log (N : ℂ)) ^ M)⁻¹ := by rw [exp_log hNc]
      _ = exp (-(M * log (N : ℂ))) := by rw [← exp_natCast_mul, ← exp_neg]
  have hexp_eq : exp (-(M * log (N : ℂ))) / exp (N * dgGcapEff a_eff b_eff z) =
      (ζb ^ ζb * exp (-ζb)) / (ζa ^ ζa * exp (-ζa)) := by
    rw [cpow_def_of_ne_zero hζb_ne, cpow_def_of_ne_zero hζa_ne, ← exp_sub, ← exp_add, ← exp_add,
      ← exp_sub]
    congr 1
    rw [hlog_a, hlog_b, dgGcapEff, hba]
    simp only [ζa, ζb]
    field_simp [hNc]
    rw [hb]; push_cast; field_simp [hNc]; ring
  rw [hprod_eq, mul_div_right_comm, hpowN, hexp_eq]
  change _ = dgD0 (1 / 2) ζb / dgD0 (1 / 2) ζa
  rw [dgD0, dgD0]
  have h1 : ζb + 1 / 2 - 1 / 2 = ζb := by ring
  have h2 : ζa + 1 / 2 - 1 / 2 = ζa := by ring
  rw [h1, h2]
  have hsne := sqrt_two_pi_ne
  have he1 : exp (-ζa) ≠ 0 := exp_ne_zero _
  have he2 : ζa ^ ζa ≠ 0 := by rw [cpow_def_of_ne_zero hζa_ne]; exact exp_ne_zero _
  field_simp [hsne, hGa_ne, hGb_ne, he1, he2]

/-- Exact factorization `(5.3.15)` in the upper half-plane (Prop. 5.4(iii)). -/
theorem dgDEff_eq_upper {a_eff b_eff N : ℝ} {M : ℕ} {z : ℂ} (hN : 0 < N)
    (hb : b_eff = a_eff + M / N) (him : 0 < z.im) :
    dgDEff a_eff b_eff N z =
      dgDtildeEff a_eff b_eff N z * (1 - exp (2 * π * I * (N * (z - a_eff) - 1 / 2))) := by
  have him' : 0 < ((N : ℂ) * (z - b_eff)).im := by simpa using mul_pos hN him
  have he := dgD0_eq_upper (1 / 2) him'
  have hexp : exp (2 * π * I * ((1 / 2 : ℝ) + N * (z - b_eff))) =
      exp (2 * π * I * (N * (z - a_eff) - 1 / 2)) := by
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hdiff : 2 * π * I * ((1 / 2 : ℝ) + N * (z - b_eff)) =
        2 * π * I * (N * (z - a_eff) - 1 / 2) + (((1 - (M : ℤ) : ℤ) : ℂ) * (2 * π * I)) := by
      rw [hb]; push_cast; field_simp [hNc]; ring
    rw [hdiff, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [dgDEff, dgDtildeEff, div_mul_eq_mul_div]
  push_cast at he hexp ⊢
  rw [he, hexp]

/-- Exact factorization `(5.3.15)` in the lower half-plane (Prop. 5.4(iii)). -/
theorem dgDEff_eq_lower {a_eff b_eff N : ℝ} {M : ℕ} {z : ℂ} (hN : 0 < N)
    (hb : b_eff = a_eff + M / N) (him : z.im < 0) :
    dgDEff a_eff b_eff N z =
      dgDtildeEff a_eff b_eff N z * (1 - exp (-(2 * π * I * (N * (z - a_eff) - 1 / 2)))) := by
  have him' : ((N : ℂ) * (z - b_eff)).im < 0 := by simpa using mul_neg_of_pos_of_neg hN him
  have he := dgD0_eq_lower (1 / 2) him'
  have hexp : exp (-(2 * π * I * ((1 / 2 : ℝ) + N * (z - b_eff)))) =
      exp (-(2 * π * I * (N * (z - a_eff) - 1 / 2))) := by
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hdiff : -(2 * π * I * ((1 / 2 : ℝ) + N * (z - b_eff))) =
        -(2 * π * I * (N * (z - a_eff) - 1 / 2)) + ((((M : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I)) := by
      rw [hb]; push_cast; field_simp [hNc]; ring
    rw [hdiff, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [dgDEff, dgDtildeEff, div_mul_eq_mul_div]
  push_cast at he hexp ⊢
  rw [he, hexp]

private theorem bernoulliFun_two_half : bernoulliFun 2 (1 / 2 : ℝ) = -1 / 12 := by
  simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Nat.choose]
  norm_num

/-- **Uniform finite-lattice asymptotic expansion `(5.3.14)`** (Prop. 5.4(iii)):
uniformly on `{a_eff + η ≤ Re z ≤ b_eff - η}`,
`D̃_{N,eff}(z) = 1 + (1/(24 N))((z - b_eff)⁻¹ - (z - a_eff)⁻¹) + O(N⁻²)`. -/
theorem dgDtildeEff_expansion_uniform {a_eff b_eff η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℝ in atTop, ∀ z : ℂ, a_eff + η ≤ z.re → z.re ≤ b_eff - η →
      ‖dgDtildeEff a_eff b_eff N z -
        (1 + (1 / (24 * (N : ℂ))) * ((z - b_eff)⁻¹ - (z - a_eff)⁻¹))‖ ≤ C / N ^ 2 := by
  have hπ := Real.pi_pos
  obtain ⟨C₀, hC₀, hst⟩ := exists_Gamma_stirling 1 (h := 1 / 2) (θ := π / 2)
    (by constructor <;> norm_num) (by linarith)
  have hB2 : stirlingCoeff (1 / 2) 0 = -(1 / 24 : ℝ) := by
    rw [stirlingCoeff, bernoulliFun_two_half]; norm_num
  set K : ℝ := Real.exp 1 * (1 / (12 * η) + 2 * C₀ / η ^ 2) ^ 2 + 2 * C₀ / η ^ 2
  refine ⟨K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (max (1 / η) 1)
    (1 / (12 * η) + 2 * C₀ / η ^ 2))] with N hN z hza hzb
  have hN1 : 1 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN0 : 0 < N := by linarith
  have hNη : 1 ≤ N * η := by
    have := (le_max_left (1 / η) 1).trans ((le_max_left _ _).trans hN)
    rwa [div_le_iff₀ hη] at this
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  set wa : ℂ := N * (z - a_eff)
  set wb : ℂ := -(N * (z - b_eff))
  have hwa_re : N * η ≤ wa.re := by simp [wa]; nlinarith
  have hwb_re : N * η ≤ wb.re := by simp [wb]; nlinarith
  have hwa_norm : N * η ≤ ‖wa‖ := hwa_re.trans (re_le_norm wa)
  have hwb_norm : N * η ≤ ‖wb‖ := hwb_re.trans (re_le_norm wb)
  have hwa_arg : |arg wa| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 (by linarith)
  have hwb_arg : |arg wb| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 (by linarith)
  obtain ⟨Sa, hSa, hGa⟩ := hst wa (hNη.trans hwa_norm) hwa_arg
  obtain ⟨Sb, hSb, hGb⟩ := hst wb (hNη.trans hwb_norm) hwb_arg
  have hwa0 : wa ≠ 0 := norm_pos_iff.1 (by linarith)
  have hwb0 : wb ≠ 0 := norm_pos_iff.1 (by linarith)
  have hD0a : dgD0 (1 / 2) wa = exp (-stirlingSum (1 / 2) 1 wa - Sa) := by
    push_cast at hGa
    rw [dgD0, add_comm (1 / 2 : ℂ), hGa, cpow_def_of_ne_zero hwa0, div_mul_eq_div_div,
      div_self sqrt_two_pi_ne, one_div, ← exp_neg, ← exp_add, ← exp_add, stirlingMain]
    push_cast; congr 1; ring
  have hD0b : dgD0 (1 / 2) wb = exp (-stirlingSum (1 / 2) 1 wb - Sb) := by
    push_cast at hGb
    rw [dgD0, add_comm (1 / 2 : ℂ), hGb, cpow_def_of_ne_zero hwb0, div_mul_eq_div_div,
      div_self sqrt_two_pi_ne, one_div, ← exp_neg, ← exp_add, ← exp_add, stirlingMain]
    push_cast; congr 1; ring
  have hDtilde : dgDtildeEff a_eff b_eff N z =
      exp ((1 / (24 * (N : ℂ))) * ((z - b_eff)⁻¹ - (z - a_eff)⁻¹) + (Sa + Sb)) := by
    have hpm : dgDpm (1 / 2) (N * (z - b_eff)) = (dgD0 (1 / 2) wb)⁻¹ := by
      have := dgDpm_eq_inv (1 / 2 : ℂ) (N * (z - b_eff))
      rwa [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at this
    rw [dgDtildeEff, hpm, div_eq_mul_inv, hD0a, hD0b, ← exp_neg, ← exp_neg, ← exp_add]
    congr 1
    simp only [stirlingSum, Finset.range_one, Finset.sum_singleton, hB2, wa, wb]
    push_cast
    rw [inv_neg, mul_inv, mul_inv]
    field_simp [hNc]
    ring
  set E : ℂ := (1 / (24 * (N : ℂ))) * ((z - b_eff)⁻¹ - (z - a_eff)⁻¹)
  set R : ℂ := Sa + Sb
  have hza_norm : η ≤ ‖z - a_eff‖ := by
    have : η ≤ (z - a_eff).re := by simp; linarith
    exact this.trans (re_le_norm _)
  have hzb_norm : η ≤ ‖z - b_eff‖ := by
    have : η ≤ (-(z - b_eff)).re := by simp; linarith
    exact (this.trans (re_le_norm _)).trans (by rw [norm_neg])
  have hE : ‖E‖ ≤ 1 / (12 * η) / N := by
    have h1 : ‖(z - b_eff)⁻¹ - (z - a_eff)⁻¹‖ ≤ 2 / η := by
      calc _ ≤ ‖(z - b_eff)⁻¹‖ + ‖(z - a_eff)⁻¹‖ := norm_sub_le _ _
        _ = ‖z - b_eff‖⁻¹ + ‖z - a_eff‖⁻¹ := by rw [norm_inv, norm_inv]
        _ ≤ η⁻¹ + η⁻¹ := add_le_add (inv_anti₀ hη hzb_norm) (inv_anti₀ hη hza_norm)
        _ = 2 / η := by ring
    have h2 : ‖(1 / (24 * (N : ℂ)))‖ = 1 / (24 * N) := by
      rw [norm_div, norm_one, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg hN0.le]
    rw [norm_mul, h2]
    calc _ ≤ 1 / (24 * N) * (2 / η) := by gcongr
      _ = 1 / (12 * η) / N := by field_simp [hη.ne', hN0.ne']; ring
  have hR : ‖R‖ ≤ (2 * C₀ / η ^ 2) / N ^ 2 := by
    have h1 : ‖Sa‖ ≤ C₀ / (N * η) ^ 2 := hSa.trans (by gcongr)
    have h2 : ‖Sb‖ ≤ C₀ / (N * η) ^ 2 := hSb.trans (by gcongr)
    calc ‖Sa + Sb‖ ≤ ‖Sa‖ + ‖Sb‖ := norm_add_le _ _
      _ ≤ C₀ / (N * η) ^ 2 + C₀ / (N * η) ^ 2 := add_le_add h1 h2
      _ = (2 * C₀ / η ^ 2) / N ^ 2 := by field_simp [hη.ne', hN0.ne']; ring
  have hER : ‖E + R‖ ≤ (1 / (12 * η) + 2 * C₀ / η ^ 2) / N := by
    have hR1 : (2 * C₀ / η ^ 2) / N ^ 2 ≤ (2 * C₀ / η ^ 2) / N := by
      gcongr; exact le_self_pow₀ hN1 (by norm_num)
    calc ‖E + R‖ ≤ ‖E‖ + ‖R‖ := norm_add_le _ _
      _ ≤ 1 / (12 * η) / N + (2 * C₀ / η ^ 2) / N := add_le_add hE (hR.trans hR1)
      _ = _ := by ring
  have hER1 : ‖E + R‖ ≤ 1 := by
    refine hER.trans ?_
    rw [div_le_one hN0]
    exact (le_max_right _ _).trans hN
  have htail := norm_exp_sub_sum_le_norm_mul_exp (E + R) 2
  have hsum2 : ∑ m ∈ Finset.range 2, (E + R) ^ m / (Nat.factorial m : ℂ) = 1 + (E + R) := by
    simp [Finset.sum_range_succ]
  rw [hsum2] at htail
  have hstep : ‖exp (E + R) - (1 + E)‖ ≤ ‖exp (E + R) - (1 + (E + R))‖ + ‖R‖ := by
    have : exp (E + R) - (1 + E) = (exp (E + R) - (1 + (E + R))) + R := by ring
    rw [this]; exact norm_add_le _ _
  rw [hDtilde]
  refine hstep.trans ?_
  have hexp_le : Real.exp ‖E + R‖ ≤ Real.exp 1 := Real.exp_le_exp.2 hER1
  have hsq : ‖E + R‖ ^ 2 ≤ (1 / (12 * η) + 2 * C₀ / η ^ 2) ^ 2 / N ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hER 2
  calc _ ≤ ‖E + R‖ ^ 2 * Real.exp ‖E + R‖ + ‖R‖ := by gcongr
    _ ≤ ‖E + R‖ ^ 2 * Real.exp 1 + ‖R‖ := by gcongr
    _ ≤ ((1 / (12 * η) + 2 * C₀ / η ^ 2) ^ 2 / N ^ 2) * Real.exp 1 +
          (2 * C₀ / η ^ 2) / N ^ 2 := by gcongr
    _ = K / N ^ 2 := by simp only [K]; ring

/-- Pointwise `O(N⁻²)` form of `(5.3.14)` for any `z` in the strip `a_eff < Re z < b_eff`. -/
theorem dgDtildeEff_expansion {a_eff b_eff : ℝ} {z : ℂ} (ha : a_eff < z.re) (hb : z.re < b_eff) :
    (fun N : ℝ ↦ dgDtildeEff a_eff b_eff N z -
      (1 + (1 / (24 * (N : ℂ))) * ((z - b_eff)⁻¹ - (z - a_eff)⁻¹)))
      =O[atTop] fun N : ℝ ↦ N ^ (-2 : ℝ) := by
  set η : ℝ := min (z.re - a_eff) (b_eff - z.re)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨C, hC, hU⟩ := dgDtildeEff_expansion_uniform (a_eff := a_eff) (b_eff := b_eff) hη
  refine IsBigO.of_bound C ?_
  filter_upwards [hU, eventually_ge_atTop (1 : ℝ)] with N hN hN1
  have h1 := hN z (by linarith [min_le_left (z.re - a_eff) (b_eff - z.re)])
    (by linarith [min_le_right (z.re - a_eff) (b_eff - z.re)])
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by linarith)]
  simpa [div_eq_mul_inv] using h1

/-! ### Cyclic relation for `dgJumpData` (Remark 5.2(ii)) -/

/-- **Cyclic jump product around the origin** (Remark 5.2(ii)): crossing `Σ₁, Σ₂, Σ₃`
counterclockwise gives `J₁ J₂ J₃ = exp(-2πi(α + ζ - 1/2) σ₃)`. -/
theorem dgJump_cyclic (α φ : ℝ) {ζ : ℂ} (h : 1 - exp (2 * π * I * (α + ζ)) ≠ 0) :
    (dgJumpData α φ).jump 1 ζ * (dgJumpData α φ).jump 2 ζ * (dgJumpData α φ).jump 0 ζ =
      dgDiag (exp (-(2 * π * I * (α + ζ - 1 / 2)))) := by
  have hscalar : (1 - exp (2 * π * I * (α + ζ)))⁻¹ * (1 - exp (-(2 * π * I * (α + ζ)))) =
      exp (-(2 * π * I * (α + ζ - 1 / 2))) := by
    have he1 : exp (-(2 * π * I * (α + ζ - 1 / 2))) = -exp (-(2 * π * I * (α + ζ))) := by
      have : -(2 * π * I * (α + ζ - 1 / 2)) = -(2 * π * I * (α + ζ)) + π * I := by ring
      rw [this, exp_add, exp_pi_mul_I, mul_neg_one]
    have he2 : exp (-(2 * π * I * (α + ζ))) * exp (2 * π * I * (α + ζ)) = 1 := by
      rw [← exp_add]; simp
    rw [he1, inv_mul_eq_iff_eq_mul₀ h]
    linear_combination -he2
  simp only [dgJumpData, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.mul_one, ← dgDiag_mul, hscalar]

/-- At the midpoint `α = 1/2` and `ζ = 0`, the cyclic jump product is the identity matrix. -/
theorem dgJump_cyclic_half_zero (φ : ℝ) :
    (dgJumpData (1 / 2) φ).jump 1 0 * (dgJumpData (1 / 2) φ).jump 2 0 *
      (dgJumpData (1 / 2) φ).jump 0 0 = 1 := by
  have hne : 1 - exp (2 * π * I * ((1 / 2 : ℝ) + (0 : ℂ))) ≠ 0 := by
    rw [add_zero, show (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = π * I by push_cast; ring, exp_pi_mul_I]
    norm_num
  rw [dgJump_cyclic (1 / 2) φ hne]
  ext i j; fin_cases i <;> fin_cases j <;> simp [dgDiag]

/-! ### BKMM particle–hole algebraic jump reductions -/

/-- The constant particle–hole swap matrix `K = [[0, -1], [1, 0]]`. -/
def dgK : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

theorem det_dgK : dgK.det = 1 := by simp [dgK]

theorem dgK_mul_inv : dgK * !![0, 1; -1, 0] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dgK]

theorem dgK_inv : dgK⁻¹ = !![0, 1; -1, 0] :=
  Matrix.inv_eq_right_inv dgK_mul_inv

/-- **Lens factorization `(5.4.5)`** of the saturated-to-band jump matrix `J_{U_T}`. -/
theorem dg_lens_factor {d N φ_pos φ_neg : ℂ} (hd : d ≠ 0) (hφ : φ_pos + φ_neg = 0) :
    !![exp (2 * N * φ_neg), 0; -(d ^ 2)⁻¹, exp (2 * N * φ_pos)] =
      !![1, -(d ^ 2 * exp (2 * N * φ_neg)); 0, 1] *
      !![0, d ^ 2; -(d ^ 2)⁻¹, 0] *
      !![1, -(d ^ 2 * exp (2 * N * φ_pos)); 0, 1] := by
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have he : exp (2 * N * φ_neg) * exp (2 * N * φ_pos) = 1 := by
    rw [← exp_add, show 2 * N * φ_neg + 2 * N * φ_pos = 2 * N * (φ_pos + φ_neg) by ring,
      hφ, mul_zero, exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hd2]
  · field_simp [hd2]
  · have hdinv : d ^ 2 * (d ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hd2
    calc (0 : ℂ) = -(d ^ 2 * (d ^ 2 * (d ^ 2)⁻¹) *
          (exp (2 * N * φ_neg) * exp (2 * N * φ_pos))) + d ^ 2 := by rw [hdinv, he]; ring
      _ = _ := by ring

private theorem dgDiag_mul_dgK_inv {d : ℂ} (hd : d ≠ 0) :
    (dgDiag d * dgK)⁻¹ = dgK⁻¹ * dgDiag d⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc dgK dgK⁻¹, dgK_inv, dgK_mul_inv, Matrix.one_mul,
    ← dgDiag_mul, mul_inv_cancel₀ hd]
  ext i j; fin_cases i <;> fin_cases j <;> simp [dgDiag]

/-- **BKMM particle–hole reduction to Airy jumps `(5.4.6)`**: conjugating the saturated-edge
jumps by `d^{σ₃} K` maps them identically to the conjugated Airy model jumps `airyJump 0, 1, 2`. -/
theorem dg_bkmm_airy_jumps {d N φ φ_pos φ_neg : ℂ} (hd : d ≠ 0) (hφ : φ_pos + φ_neg = 0) :
    (dgDiag d * dgK)⁻¹ * !![1, 0; -(d ^ 2)⁻¹ * exp (-(2 * N * φ)), 1] * (dgDiag d * dgK) =
      dgDiag (exp (-(N * φ))) * airyJump 0 * dgDiag (exp (N * φ)) ∧
    (dgDiag d * dgK)⁻¹ * !![1, -(d ^ 2 * exp (2 * N * φ)); 0, 1] * (dgDiag d * dgK) =
      (dgDiag (exp (-(N * φ))) * airyJump 1 * dgDiag (exp (N * φ)))⁻¹ ∧
    (dgDiag d * dgK)⁻¹ * !![0, d ^ 2; -(d ^ 2)⁻¹, 0] * (dgDiag d * dgK) =
      (dgDiag (exp (-(N * φ_neg))) * airyJump 2 * dgDiag (exp (N * φ_pos)))⁻¹ := by
  have he0 : exp (-(N * φ)) * exp (N * φ) = 1 := by rw [← exp_add]; simp
  have he0' : exp (N * φ) * exp (-(N * φ)) = 1 := by rw [← exp_add]; simp
  have he1 : exp (-(N * φ)) * exp (-(N * φ)) = exp (-(2 * N * φ)) := by
    rw [← exp_add]; congr 1; ring
  have he2 : exp (N * φ) * exp (N * φ) = exp (2 * N * φ) := by
    rw [← exp_add]; congr 1; ring
  have he3 : exp (N * φ_neg) * exp (N * φ_pos) = 1 := by
    rw [← exp_add, show N * φ_neg + N * φ_pos = N * (φ_pos + φ_neg) by ring,
      hφ, mul_zero, exp_zero]
  have he4 : exp (-(N * φ_neg)) * exp (-(N * φ_pos)) = 1 := by
    rw [← exp_add, show -(N * φ_neg) + -(N * φ_pos) = -(N * (φ_pos + φ_neg)) by ring,
      hφ, mul_zero, neg_zero, exp_zero]
  rw [dgDiag_mul_dgK_inv hd, dgK_inv]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dgDiag, dgK, airyJump, Matrix.mul_apply, Fin.sum_univ_two, ← exp_neg, he0, he0', hd]
    rw [← he1]; field_simp [hd]
  · refine (Matrix.inv_eq_right_inv ?_).symm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dgDiag, dgK, airyJump, Matrix.mul_apply, Fin.sum_univ_two, ← exp_neg, he0, he0', hd]
    rw [he2]; field_simp [hd]; ring
  · refine (Matrix.inv_eq_right_inv ?_).symm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dgDiag, dgK, airyJump, Matrix.mul_apply, Fin.sum_univ_two, ← exp_neg, he3, he4] <;>
      field_simp [hd]

/-- **BKMM particle–hole reduction to Painlevé II jumps**: conjugating the quadratic
saturated-contact jumps by `d^{σ₃} K` yields the 4-ray Hastings–McLeod Painlevé II jumps on
`ℝ` and the lens lips `Σ_±`, and conjugating the Painlevé II gap jump by `K` yields the
saturated-interval jump. -/
theorem dg_bkmm_pii_jumps {d N φ : ℂ} (hd : d ≠ 0) :
    (dgDiag d * dgK)⁻¹ * !![0, d ^ 2; -(d ^ 2)⁻¹, 0] * (dgDiag d * dgK) = !![0, 1; -1, 0] ∧
    (dgDiag d * dgK)⁻¹ * !![1, -(d ^ 2 * exp (2 * N * φ)); 0, 1] * (dgDiag d * dgK) =
      !![1, 0; exp (2 * N * φ), 1] ∧
    dgK * !![exp (2 * N * φ), 1; 0, exp (-(2 * N * φ))] * dgK⁻¹ =
      !![exp (-(2 * N * φ)), 0; -1, exp (2 * N * φ)] := by
  rw [dgDiag_mul_dgK_inv hd, dgK_inv]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [dgDiag, dgK, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hd]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [dgDiag, dgK, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hd]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [dgK, Matrix.mul_apply, Fin.sum_univ_two]

end RiemannHilbert
