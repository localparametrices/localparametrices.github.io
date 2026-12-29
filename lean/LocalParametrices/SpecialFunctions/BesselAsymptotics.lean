module

public import LocalParametrices.SpecialFunctions.BesselConnection

/-!
# Modified Bessel functions of order `ν ≥ 0`: asymptotics of `I_ν`

`I_ν / K_ν` has derivative `1 / (w K_ν²)`. The two-term asymptotics of `K_ν` and integration along
rays give the two-term asymptotics of `I_ν` in `‖w‖ ≤ 2 re w`.
-/

@[expose] public section

open Complex Filter Topology Set Bornology
open scoped Real

namespace Complex

/-- `K_ν` divided by its leading behaviour. -/
noncomputable def besselKHat (ν : ℝ) (w : ℂ) : ℂ :=
  (2 * w) ^ (1 / 2 : ℂ) * exp w * besselK ν w / (Real.sqrt π : ℝ)

/-- `I_ν` divided by its leading behaviour. -/
noncomputable def besselIHat (ν : ℝ) (w : ℂ) : ℂ :=
  (2 * w) ^ (1 / 2 : ℂ) * (Real.sqrt π : ℝ) * exp (-w) * besselI ν w

theorem sqrt_two_mul_mul_self {w : ℂ} (h : w ≠ 0) :
    (2 * w) ^ (1 / 2 : ℂ) * (2 * w) ^ (1 / 2 : ℂ) = 2 * w := by
  rw [← cpow_add _ _ (mul_ne_zero two_ne_zero h)]; norm_num

theorem sqrt_pi_mul_self : (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) = π := by
  rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]

theorem sqrt_pi_ne_zero : (Real.sqrt π : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'

theorem exp_mul_exp_neg (w : ℂ) : exp w * exp (-w) = 1 := by rw [← exp_add]; simp

theorem besselKHat_sq {ν : ℝ} {w : ℂ} (h : w ≠ 0) :
    besselKHat ν w ^ 2 * π = 2 * w * exp (2 * w) * besselK ν w ^ 2 := by
  have h1 := sqrt_two_mul_mul_self h
  have h2 := sqrt_pi_mul_self
  have h3 : exp (2 * w) = exp w * exp w := by rw [← exp_add]; ring_nf
  have h4 := sqrt_pi_ne_zero
  rw [besselKHat, h3, div_pow, sq (Real.sqrt π : ℂ), h2, div_mul_cancel₀ _
    (ofReal_ne_zero.2 Real.pi_ne_zero)]
  linear_combination (exp w * exp w * besselK ν w ^ 2) * h1

theorem besselIHat_eq {ν : ℝ} {w : ℂ} (h : w ≠ 0) (hK : besselK ν w ≠ 0) :
    besselIHat ν w = π * exp (-(2 * w)) * (besselI ν w / besselK ν w) * besselKHat ν w := by
  have h3 : exp (-(2 * w)) = exp (-w) * exp (-w) := by rw [← exp_add]; ring_nf
  have h4 := sqrt_pi_ne_zero
  have h5 := exp_mul_exp_neg w
  rw [besselIHat, besselKHat, h3, ← sqrt_pi_mul_self]
  field_simp
  linear_combination -(besselI ν w) * h5

private theorem norm_inv_sq_sub_le {x : ℂ} (h : ‖x‖ ≤ 1 / 2) :
    ‖((1 + x) ^ 2)⁻¹ - (1 - 2 * x)‖ ≤ 16 * ‖x‖ ^ 2 := by
  have h1 : 1 / 2 ≤ ‖1 + x‖ := by
    have := norm_sub_le (1 + x) x
    rw [add_sub_cancel_right, norm_one] at this
    linarith
  have h0 : 1 + x ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : ((1 + x) ^ 2)⁻¹ - (1 - 2 * x) = x ^ 2 * (3 + 2 * x) / (1 + x) ^ 2 := by
    field_simp; ring
  have h2 : ‖3 + 2 * x‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]; norm_num; linarith
  rw [e, norm_div, norm_mul, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
  have h3 : 1 / 4 ≤ ‖1 + x‖ ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖x‖, mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖x‖)]

/-- The comparison function for `I_ν / K_ν`. -/
private noncomputable def cmp (ν : ℝ) (w : ℂ) : ℂ :=
  (π : ℂ)⁻¹ * exp (2 * w) * (1 - 2 * besselCoeff ν / w)

private theorem hasDerivAt_cmp (ν : ℝ) {w : ℂ} (h : w ≠ 0) : HasDerivAt (cmp ν)
    (2 / π * exp (2 * w) * (1 - 2 * besselCoeff ν / w + besselCoeff ν / w ^ 2)) w := by
  have h1 : HasDerivAt (fun w : ℂ ↦ exp (2 * w)) (exp (2 * w) * 2) w := by
    simpa using ((hasDerivAt_id w).const_mul 2).cexp
  have h2 : HasDerivAt (fun w : ℂ ↦ 1 - 2 * besselCoeff ν * w⁻¹)
      (-(2 * besselCoeff ν * -(w ^ 2)⁻¹)) w :=
    ((hasDerivAt_inv h).const_mul (2 * besselCoeff ν)).const_sub 1
  have h3 := (h1.const_mul (π : ℂ)⁻¹).mul h2
  refine (h3.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)).congr_deriv ?_
  · simp [cmp, div_eq_mul_inv]
  · field_simp

private theorem hasDerivAt_ratio {ν : ℝ} (hν : 0 ≤ ν) {w : ℂ} (hw : w ∈ besselSector)
    (hK : besselK ν w ≠ 0) : HasDerivAt (fun w ↦ besselI ν w / besselK ν w)
      (2 / π * exp (2 * w) * (besselKHat ν w ^ 2)⁻¹) w := by
  have h0 := ne_zero_of_mem_besselSector hw
  obtain ⟨h1, -⟩ := besselSystem_I (ν : ℂ) w (mem_slitPlane_of_mem_besselSector hw)
  obtain ⟨h2, -⟩ := besselSystem_K hν w hw
  have hW := besselI_mul_besselK_wronskian hν hw
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine (h1.div h2 hK).congr_deriv ?_
  have e : besselKHat ν w ^ 2 = 2 * w * exp (2 * w) * besselK ν w ^ 2 / π := by
    rw [← besselKHat_sq h0]; field_simp
  have he := exp_ne_zero (2 * w)
  rw [e]
  field_simp
  field_simp at hW
  linear_combination hW

private theorem closed_sector_mem {w : ℂ} (h : ‖w‖ ≤ 2 * w.re) (h0 : 0 < ‖w‖) :
    w ∈ besselSector := mem_besselSector_of_re_pos (by linarith)

theorem exists_besselI_asymptotics {ν : ℝ} (hν : 0 ≤ ν) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ w : ℂ,
    R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re →
      ‖besselIHat ν w - (1 - besselCoeff ν / w)‖ ≤ C / ‖w‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_besselK_asymptotics hν
  set a := besselCoeff ν
  set A := ‖a‖ + C with hA
  have hA0 : 0 ≤ A := by positivity
  set R := max 4 (2 * A)
  have hR4 : 4 ≤ R := le_max_left _ _
  have hRA : 2 * A ≤ R := le_max_right _ _
  -- the error of `K`
  have hx : ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re → ∃ e : ℂ, besselKHat ν w = 1 + (a / w + e) ∧
      ‖e‖ ≤ C / ‖w‖ ^ 2 ∧ ‖a / w + e‖ ≤ A / ‖w‖ ∧ A / ‖w‖ ≤ 1 / 2 := by
    intro w h1 h2
    have hpos : 0 < ‖w‖ := by linarith
    refine ⟨besselKHat ν w - (1 + a / w), by ring, hC w (closed_sector_mem h2 hpos) (by linarith),
      ?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      have h3 := hC w (closed_sector_mem h2 hpos) (by linarith)
      have h4 : C / ‖w‖ ^ 2 ≤ C / ‖w‖ :=
        div_le_div_of_nonneg_left hC0 hpos (by nlinarith)
      rw [hA, add_div, norm_div]
      exact add_le_add le_rfl (h3.trans h4)
    · rw [div_le_iff₀ hpos]; linarith
  have hKhat : ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re → besselKHat ν w ≠ 0 := by
    intro w h1 h2 h0
    obtain ⟨e, h3, -, h4, h5⟩ := hx w h1 h2
    rw [h0] at h3
    have : ‖a / w + e‖ = 1 := by
      rw [show a / w + e = -1 by linear_combination -h3]; simp
    linarith
  have hK : ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re → besselK ν w ≠ 0 := by
    intro w h1 h2 h0
    exact hKhat w h1 h2 (by simp [besselKHat, h0])
  -- the derivative of the difference
  set D := 16 * A ^ 2 + 2 * C + ‖a‖
  have hD0 : 0 ≤ D := by positivity
  have hpi1 : 2 / π ≤ 1 := by
    rw [div_le_one Real.pi_pos]; exact Real.two_le_pi
  set f : ℂ → ℂ := fun w ↦ besselI ν w / besselK ν w - cmp ν w
  have hf : ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re → ∃ f' : ℂ, HasDerivAt f f' w ∧
      ‖f'‖ ≤ D * Real.exp (2 * w.re) / ‖w‖ ^ 2 := by
    intro w h1 h2
    have hpos : 0 < ‖w‖ := by linarith
    have h0 := norm_pos_iff.1 hpos
    refine ⟨_, (hasDerivAt_ratio hν (closed_sector_mem h2 hpos) (hK w h1 h2)).sub
      (hasDerivAt_cmp ν h0), ?_⟩
    obtain ⟨e, h3, h4, h5, h6⟩ := hx w h1 h2
    have h7 := norm_inv_sq_sub_le (h5.trans h6)
    have e1 : 2 / π * exp (2 * w) * (besselKHat ν w ^ 2)⁻¹ -
        2 / π * exp (2 * w) * (1 - 2 * besselCoeff ν / w + besselCoeff ν / w ^ 2) =
        ((2 / π : ℝ) : ℂ) * exp (2 * w) * (((1 + (a / w + e)) ^ 2)⁻¹ - (1 - 2 * (a / w + e)) -
          2 * e - a / w ^ 2) := by
      rw [h3]; push_cast; ring
    have h8 : ‖((1 + (a / w + e)) ^ 2)⁻¹ - (1 - 2 * (a / w + e)) - 2 * e - a / w ^ 2‖ ≤
        D / ‖w‖ ^ 2 := by
      have h9 : ‖a / w + e‖ ^ 2 ≤ (A / ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      calc _ ≤ 16 * (A / ‖w‖) ^ 2 + 2 * (C / ‖w‖ ^ 2) + ‖a‖ / ‖w‖ ^ 2 := by
            refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
              (add_le_add (h7.trans (by linarith)) ?_)) (by rw [norm_div, norm_pow]))
            rw [norm_mul]; norm_num; exact h4
        _ = _ := by simp only [D]; field_simp
    have h10 : ‖exp (2 * w)‖ = Real.exp (2 * w.re) := by rw [norm_exp]; simp
    rw [e1, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), h10]
    calc _ ≤ 1 * Real.exp (2 * w.re) * (D / ‖w‖ ^ 2) := by gcongr
      _ = _ := by ring
  -- the starting circle
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ w : ℂ, ‖w‖ = R → ‖w‖ ≤ 2 * w.re → ‖f w‖ ≤ M₀ := by
    have hc : IsCompact {w : ℂ | ‖w‖ = R ∧ ‖w‖ ≤ 2 * w.re} := by
      refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
        ((isClosed_eq continuous_norm continuous_const).inter
          (isClosed_le continuous_norm (continuous_const.mul continuous_re))) fun w hw ↦ ?_
      rw [mem_closedBall_zero_iff]; exact hw.1.le
    obtain ⟨M₀, h⟩ := hc.exists_bound_of_continuousOn (f := f) fun w hw ↦ by
      obtain ⟨f', h, -⟩ := hf w hw.1.ge hw.2
      exact h.continuousAt.continuousWithinAt
    exact ⟨M₀, fun w h1 h2 ↦ h w ⟨h1, h2⟩⟩
  set M := max (2 * D) (M₀ * R ^ 2)
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hMD : 2 * D ≤ M := le_max_left _ _
  have key : ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ ≤ 2 * w.re →
      ‖f w‖ ≤ M * (Real.exp (2 * w.re) / ‖w‖ ^ 2) := by
    intro w h1 h2
    have hpos : 0 < ‖w‖ := by linarith
    set u : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w with hu
    set c := u.re with hcdef
    have hun : ‖u‖ = 1 := by
      rw [hu, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
    have huc : c = ‖w‖⁻¹ * w.re := by rw [hcdef, hu, re_ofReal_mul]
    have hc2 : 1 / 2 ≤ c := by
      rw [huc, ← div_eq_inv_mul, le_div_iff₀ hpos]; linarith
    have hwu : ((‖w‖ : ℝ) : ℂ) * u = w := by
      rw [hu, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hpos.ne']; simp
    have htn : ∀ t : ℝ, 0 < t → ‖(t : ℂ) * u‖ = t := by
      intro t ht; rw [norm_mul, hun, norm_real, Real.norm_of_nonneg ht.le, mul_one]
    have htr : ∀ t : ℝ, ((t : ℂ) * u).re = t * c := fun t ↦ re_ofReal_mul _ _
    have hsec : ∀ t : ℝ, R ≤ t → R ≤ ‖(t : ℂ) * u‖ ∧ ‖(t : ℂ) * u‖ ≤ 2 * ((t : ℂ) * u).re := by
      intro t ht
      have : 0 < t := by linarith
      rw [htn t this, htr]; exact ⟨ht, by nlinarith⟩
    choose! f' hf1 hf2 using hf
    have hd : ∀ t : ℝ, R ≤ t →
        HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) * u)) (f' ((t : ℂ) * u) * u) t := by
      intro t ht
      have h3 : HasDerivAt (fun t : ℂ ↦ t * u) u (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).mul_const u
      exact ((hf1 _ (hsec t ht).1 (hsec t ht).2).comp (t : ℂ) h3).comp_ofReal
    have hB : ∀ t : ℝ, R ≤ t → HasDerivAt (fun t : ℝ ↦ M * (Real.exp (2 * (t * c)) / t ^ 2))
        (M * ((Real.exp (2 * (t * c)) * (2 * c) * t ^ 2 - Real.exp (2 * (t * c)) * (2 * t)) /
          (t ^ 2) ^ 2)) t := by
      intro t ht
      have h0 : t ≠ 0 := by linarith
      have h3 : HasDerivAt (fun t : ℝ ↦ 2 * (t * c)) (2 * c) t := by
        simpa using ((hasDerivAt_id t).mul_const c).const_mul 2
      have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact (h3.exp.div h4 (by positivity)).const_mul M
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := R) (b := ‖w‖)
      (fun t ht ↦ (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t ht.1).hasDerivWithinAt) ?_
      (fun t ht ↦ (hB t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hB t ht.1).hasDerivWithinAt) ?_ (right_mem_Icc.2 h1)
    · rw [hwu] at h
      rwa [← htr, hwu] at h
    · have hRpos : 0 < R := by linarith
      have h3 := hM₀ _ (htn R hRpos) (hsec R le_rfl).2
      refine h3.trans ?_
      have h4 : 1 ≤ Real.exp (2 * (R * c)) := Real.one_le_exp (by positivity)
      have h5 : M₀ * R ^ 2 ≤ M := le_max_right _ _
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    · intro t ht
      have ht4 : 4 ≤ t := by linarith [ht.1]
      have htp : 0 < t := by linarith
      have h3 := hf2 _ (hsec t ht.1).1 (hsec t ht.1).2
      rw [htn t htp, htr] at h3
      rw [norm_mul, hun, mul_one]
      refine h3.trans ?_
      have hE := Real.exp_pos (2 * (t * c))
      generalize Real.exp (2 * (t * c)) = E at hE ⊢
      have e2 : M * ((E * (2 * c) * t ^ 2 - E * (2 * t)) / (t ^ 2) ^ 2) =
          (M * (2 * c - 2 / t)) * E / t ^ 2 := by field_simp
      rw [e2]
      have h6 : 2 / t ≤ 1 / 2 := by rw [div_le_iff₀ htp]; linarith
      have h7 : D ≤ M * (2 * c - 2 / t) := by nlinarith
      gcongr
  -- conclusion
  refine ⟨2 * ‖a‖ ^ 2 + (1 + 2 * ‖a‖) * C + π * M * (3 / 2), R, by positivity, by linarith,
    fun w h1 h2 ↦ ?_⟩
  have hpos : 0 < ‖w‖ := by linarith
  have h0 := norm_pos_iff.1 hpos
  obtain ⟨e, h3, h4, h5, h6⟩ := hx w h1 h2
  have h7 := key w h1 h2
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hee : exp (2 * w) * exp (-(2 * w)) = 1 := exp_mul_exp_neg _
  set η : ℂ := π * exp (-(2 * w)) * f w
  have hη : ‖η‖ ≤ π * M / ‖w‖ ^ 2 := by
    have h8 : ‖exp (-(2 * w))‖ * Real.exp (2 * w.re) = 1 := by
      rw [norm_exp, ← Real.exp_add]; simp
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc _ ≤ π * ‖exp (-(2 * w))‖ * (M * (Real.exp (2 * w.re) / ‖w‖ ^ 2)) := by gcongr
      _ = π * M / ‖w‖ ^ 2 * (‖exp (-(2 * w))‖ * Real.exp (2 * w.re)) := by ring
      _ = _ := by rw [h8, mul_one]
  have e1 : π * exp (-(2 * w)) * (besselI ν w / besselK ν w) = 1 - 2 * a / w + η := by
    simp only [η, f, cmp]
    field_simp
    linear_combination (w - 2 * a) * hee
  have hk : ‖besselKHat ν w‖ ≤ 3 / 2 := by
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; linarith
  have e2 : besselIHat ν w - (1 - a / w) =
      -(2 * a ^ 2 / w ^ 2) + (1 - 2 * a / w) * e + η * besselKHat ν w := by
    rw [besselIHat_eq h0 (hK w h1 h2), e1, add_mul]
    nth_rewrite 1 [h3]
    field_simp
    ring
  have h9 : ‖1 - 2 * a / w‖ ≤ 1 + 2 * ‖a‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_div, norm_mul]
    norm_num
    exact div_le_self (by positivity) (by linarith)
  have hpiM : 0 ≤ π * M / ‖w‖ ^ 2 := by positivity
  rw [e2]
  calc _ ≤ 2 * ‖a‖ ^ 2 / ‖w‖ ^ 2 + (1 + 2 * ‖a‖) * (C / ‖w‖ ^ 2) + π * M / ‖w‖ ^ 2 * (3 / 2) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [norm_neg, norm_div, norm_mul, norm_pow, norm_pow]; norm_num
        · rw [norm_mul]; gcongr
        · rw [norm_mul]; gcongr
    _ = _ := by ring

end Complex
