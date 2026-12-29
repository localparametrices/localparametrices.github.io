module

public import LocalParametrices.Model.HypergeometricFrobenius

/-!
# The solution of the hypergeometric model problem (chapter 21)

* `hgSol`: the solution of `Ψ' = (A₀ / ζ + A₁ / (ζ - 1)) Ψ` on the plane without `(-∞, 1]` which is
  given by the matrix of `₂F₁ (1 / ζ)` for `1 < |ζ|`.
* `exists_form_one`, `exists_form_zero`, `exists_form_neg`: its local forms at `1`, at `0` and
  across the negative axis.
-/

@[expose] public section

open Complex Filter Topology Set Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-- The plane without the cut `(-∞, 1]`. -/
def hgDomain : Set ℂ := {ζ | ζ - 1 ∈ slitPlane}

theorem isOpen_hgDomain : IsOpen hgDomain :=
  isOpen_slitPlane.preimage (continuous_id.sub continuous_const)

theorem mem_hgDomain {ζ : ℂ} : ζ ∈ hgDomain ↔ 1 < ζ.re ∨ ζ.im ≠ 0 := by
  simp [hgDomain, mem_slitPlane_iff]

theorem starConvex_hgDomain {c : ℝ} (hc : 1 < c) : StarConvex ℝ (c : ℂ) hgDomain := by
  intro z hz a b ha hb hab
  rw [mem_hgDomain] at hz ⊢
  simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
    mul_zero, add_zero, zero_add]
  rcases hz with h | h
  · left
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_pos ha (sub_pos.2 hc), mul_nonneg hb (sub_pos.2 h).le]
  · rcases hb.eq_or_lt with rfl | hb
    · left; nlinarith
    · right; positivity

theorem hgDomain_ne {ζ : ℂ} (h : ζ ∈ hgDomain) : ζ ≠ 0 ∧ ζ ≠ 1 := by
  rw [mem_hgDomain] at h
  constructor <;> rintro rfl <;> norm_num at h

theorem hgDomain_of_im {ζ : ℂ} (h : ζ.im ≠ 0) : ζ ∈ hgDomain := mem_hgDomain.2 (Or.inr h)

/-- The part of the slit plane outside of the unit circle. -/
def hgOuter : Set ℂ := {ζ | ζ ∈ slitPlane ∧ 1 < ‖ζ‖}

theorem isOpen_hgOuter : IsOpen hgOuter :=
  isOpen_slitPlane.inter (isOpen_lt continuous_const continuous_norm)

theorem hgOuter_subset : hgOuter ⊆ hgDomain := by
  rintro ζ ⟨h1, h2⟩
  rw [mem_hgDomain]
  by_contra! h
  rcases mem_slitPlane_iff.1 h1 with h3 | h3
  · rw [← abs_re_eq_norm.2 h.2, abs_of_pos h3] at h2
    exact absurd h2 (not_lt.2 h.1)
  · exact h3 h.2

theorem isPreconnected_hgOuter : IsPreconnected hgOuter := by
  have e : hgOuter = exp '' {z | 0 < z.re ∧ -π < z.im ∧ z.im < π} := by
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      have h0 := slitPlane_ne_zero h1
      refine ⟨log ζ, ⟨?_, ?_, ?_⟩, exp_log h0⟩
      · rw [log_re]; exact Real.log_pos h2
      · rw [log_im]; exact neg_pi_lt_arg ζ
      · rw [log_im]
        exact (arg_le_pi ζ).lt_of_ne (mem_slitPlane_iff_arg.1 h1).1
    · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨mem_slitPlane_iff_arg.2 ⟨?_, exp_ne_zero z⟩, ?_⟩
      · rw [← log_im, log_exp h2 h3.le]; exact h3.ne
      · rw [norm_exp]; exact Real.one_lt_exp_iff.2 h1
  rw [e]
  refine IsPreconnected.image ?_ _ continuous_exp.continuousOn
  exact (((convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt (-π)).inter
    (convex_halfSpace_im_lt π)))).isPreconnected

namespace HGData

variable (P : HGData)

/-- The coefficient of the equation. -/
noncomputable def coef (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ζ⁻¹ • P.A₀ + (ζ - 1)⁻¹ • P.A₁

theorem trace_A₀ : P.A₀.trace = 0 := by simp [A₀, Matrix.trace_fin_two]

theorem trace_A₁ : P.A₁.trace = 0 := by simp [A₁, Matrix.trace_fin_two]

theorem trace_coef (ζ : ℂ) : (P.coef ζ).trace = 0 := by
  simp [coef, Matrix.trace_add, Matrix.trace_smul, trace_A₀, trace_A₁]

theorem differentiableAt_coef {ζ : ℂ} (h0 : ζ ≠ 0) (h1 : ζ ≠ 1) :
    DifferentiableAt ℂ P.coef ζ :=
  ((differentiableAt_id (x := ζ)).fun_inv h0 |>.smul_const _).fun_add
    ((((differentiableAt_id (x := ζ)).sub_const (1 : ℂ)).fun_inv (sub_ne_zero.2 h1)).smul_const _)

/-- The explicit formula of the chapter, valid for `1 < |ζ|`. -/
noncomputable def hgExplicit (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  P.hgMat ζ⁻¹ * expDiag P.θ (-log ζ)

theorem det_hgExplicit {ζ : ℂ} (h : 1 < ‖ζ‖) : (P.hgExplicit ζ).det = 1 := by
  rw [hgExplicit, Matrix.det_mul, det_expDiag, mul_one, P.det_hgMat]
  rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h

theorem hasDerivAt_hgExplicit {ζ : ℂ} (h : ζ ∈ hgOuter) :
    HasDerivAt P.hgExplicit (P.coef ζ * P.hgExplicit ζ) ζ := by
  have h0 := slitPlane_ne_zero h.1
  have h1 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hgDomain_ne (hgOuter_subset h)).2
  have hw : ‖ζ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h.2
  have hK := (P.hasDerivAt_hgMat hw (inv_ne_zero h0)).scomp ζ (hasDerivAt_inv h0)
  have hL := (hasDerivAt_log h.1).neg
  have hK' : HasDerivAt (fun ζ ↦ P.hgMat ζ⁻¹)
      ((-ζ⁻¹) • (diagPM P.θ * P.hgMat ζ⁻¹ - P.hgMat ζ⁻¹ * diagPM P.θ) +
        ((ζ * (ζ - 1))⁻¹ • P.A₁) * P.hgMat ζ⁻¹) ζ := by
    refine hK.congr_deriv ?_
    have e1 : -(ζ ^ 2)⁻¹ * (ζ⁻¹)⁻¹ = -ζ⁻¹ := by field_simp
    have e2 : -(ζ ^ 2)⁻¹ * (ζ⁻¹ - 1)⁻¹ = (ζ * (ζ - 1))⁻¹ := by
      have : ζ⁻¹ - 1 = -((ζ - 1) / ζ) := by field_simp; ring
      rw [this, inv_neg]; field_simp
    rw [smul_add, smul_smul, smul_smul, e1, e2, ← diagPM, Matrix.smul_mul]
  have h3 := hasDerivAt_localForm (C := 1) hK' hL
  simp only [Matrix.mul_one] at h3
  refine h3.congr_deriv ?_
  have e3 : -ζ⁻¹ • diagPM P.θ + (ζ * (ζ - 1))⁻¹ • P.A₁ = P.coef ζ := by
    have e4 : (ζ * (ζ - 1))⁻¹ = (ζ - 1)⁻¹ - ζ⁻¹ := by field_simp; ring
    have e5 : diagPM P.θ = -(P.A₀ + P.A₁) := by rw [A₀_add_A₁]; ext i j; fin_cases i <;>
      fin_cases j <;> simp [diagPM]
    rw [e4, e5, coef, sub_smul, neg_smul, smul_neg, neg_neg, smul_add]
    abel
  rw [e3]
  rfl

/-- **Existence of the solution of the equation on the whole plane without the cut.** -/
theorem exists_hgSol : ∃ Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ ζ ∈ hgDomain, HasDerivAt Ψ (P.coef ζ * Ψ ζ) ζ) ∧ ∀ ζ ∈ hgOuter, Ψ ζ = P.hgExplicit ζ := by
  have hst : StarConvex ℝ (2 : ℂ) hgDomain := by
    exact_mod_cast starConvex_hgDomain (c := 2) one_lt_two
  have h2 : (2 : ℂ) ∈ hgDomain := mem_hgDomain.2 (Or.inl (by norm_num))
  obtain ⟨Y, hY1, hY⟩ := exists_hasDerivAt_mul isOpen_hgDomain hst (A := P.coef) fun ζ hζ ↦
    (P.differentiableAt_coef (hgDomain_ne hζ).1 (hgDomain_ne hζ).2).differentiableWithinAt
  obtain ⟨d, hd⟩ := exists_det_eq isOpen_hgDomain (hst.isPathConnected h2).isConnected.2 hY
    fun ζ _ ↦ P.trace_coef ζ
  have hd1 : d = 1 := by rw [← hd 2 h2, hY1, Matrix.det_one]
  obtain ⟨C, hC⟩ := exists_eq_mul_const isOpen_hgOuter isPreconnected_hgOuter
    (fun ζ hζ ↦ hY ζ (hgOuter_subset hζ))
    (fun ζ hζ ↦ by rw [hd ζ (hgOuter_subset hζ), hd1]; exact one_ne_zero)
    fun ζ hζ ↦ P.hasDerivAt_hgExplicit hζ
  refine ⟨fun ζ ↦ Y ζ * C, fun ζ hζ ↦ ?_, fun ζ hζ ↦ (hC ζ hζ).symm⟩
  exact ((hY ζ hζ).mul_const C).congr_deriv (Matrix.mul_assoc _ _ _)

/-- **The solution**: the analytic continuation of the explicit formula. -/
noncomputable def hgSol : ℂ → Matrix (Fin 2) (Fin 2) ℂ := Classical.choose P.exists_hgSol

theorem hasDerivAt_hgSol {ζ : ℂ} (h : ζ ∈ hgDomain) :
    HasDerivAt P.hgSol (P.coef ζ * P.hgSol ζ) ζ := (Classical.choose_spec P.exists_hgSol).1 ζ h

/-- The explicit formula in terms of `₂F₁ (1 / ζ)`. -/
theorem hgSol_eq {ζ : ℂ} (h : ζ ∈ slitPlane) (h1 : 1 < ‖ζ‖) : P.hgSol ζ = P.hgExplicit ζ :=
  (Classical.choose_spec P.exists_hgSol).2 ζ ⟨h, h1⟩

theorem det_hgSol {ζ : ℂ} (h : ζ ∈ hgDomain) : (P.hgSol ζ).det = 1 := by
  have hst : StarConvex ℝ (2 : ℂ) hgDomain := by
    exact_mod_cast starConvex_hgDomain (c := 2) one_lt_two
  have h2 : (2 : ℂ) ∈ hgOuter := ⟨mem_slitPlane_iff.2 (Or.inl (by norm_num)), by norm_num⟩
  obtain ⟨d, hd⟩ := exists_det_eq isOpen_hgDomain
    (hst.isPathConnected (hgOuter_subset h2)).isConnected.2
    (fun ζ hζ ↦ P.hasDerivAt_hgSol hζ) fun ζ _ ↦ P.trace_coef ζ
  rw [hd ζ h, ← hd 2 (hgOuter_subset h2), P.hgSol_eq h2.1 h2.2, P.det_hgExplicit h2.2]

/-- Comparison of the solution with a local form. -/
theorem exists_form {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (hUd : U ⊆ hgDomain)
    (hne : U.Nonempty) {Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : ∀ ζ ∈ U, HasDerivAt Y (P.coef ζ * Y ζ) ζ) (hd : ∀ ζ ∈ U, (Y ζ).det ≠ 0) :
    ∃ C : Matrix (Fin 2) (Fin 2) ℂ, C.det ≠ 0 ∧ ∀ ζ ∈ U, P.hgSol ζ = Y ζ * C := by
  obtain ⟨C, hC⟩ := exists_eq_mul_const hU hc hY hd fun ζ hζ ↦ P.hasDerivAt_hgSol (hUd hζ)
  refine ⟨C, fun h ↦ ?_, hC⟩
  obtain ⟨ζ, hζ⟩ := hne
  have := P.det_hgSol (hUd hζ)
  rw [hC ζ hζ, Matrix.det_mul, h, mul_zero] at this
  exact zero_ne_one this

/-- **The local form at `ζ = 1`.** -/
theorem exists_form_one (h₁ : ∀ k : ℤ, 2 * P.θ₁ ≠ k) :
    ∃ (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ ζ ∈ ball (1 : ℂ) 1, DifferentiableAt ℂ G ζ ∧ (G ζ).det ≠ 0) ∧ C.det ≠ 0 ∧
      ∀ ζ ∈ ball (1 : ℂ) 1, ζ ∈ hgDomain →
        P.hgSol ζ = G ζ * expDiag P.θ₁ (log (ζ - 1)) * C := by
  obtain ⟨H, hH, hHd, hH'⟩ := exists_frobenius P.trace_A₁ P.trace_A₀ P.det_A₁ h₁
  have hb : ∀ ζ ∈ ball (1 : ℂ) 1, 1 - ζ ∈ ball (0 : ℂ) 1 := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff, norm_sub_rev, ← dist_eq_norm]; exact hζ
  have hne : ((3 / 2 : ℝ) : ℂ) ∈ ball (1 : ℂ) 1 ∩ hgDomain := by
    refine ⟨?_, mem_hgDomain.2 (Or.inl (by rw [ofReal_re]; norm_num))⟩
    rw [mem_ball, dist_eq_norm, ← ofReal_one, ← ofReal_sub, norm_real]; norm_num
  have hst : StarConvex ℝ ((3 / 2 : ℝ) : ℂ) (ball (1 : ℂ) 1 ∩ hgDomain) :=
    ((convex_ball (1 : ℂ) 1).starConvex hne.1).inter (starConvex_hgDomain (by norm_num))
  have hY : ∀ ζ ∈ ball (1 : ℂ) 1 ∩ hgDomain,
      HasDerivAt (fun ζ ↦ H (1 - ζ) * expDiag P.θ₁ (log (ζ - 1)) * 1)
        (P.coef ζ * (H (1 - ζ) * expDiag P.θ₁ (log (ζ - 1)) * 1)) ζ := by
    intro ζ hζ
    have h0' : 1 - ζ ≠ 0 := sub_ne_zero.2 (hgDomain_ne hζ.2).2.symm
    have hK : HasDerivAt (fun ζ ↦ H (1 - ζ)) ((ζ - 1)⁻¹ • (P.A₁ * H (1 - ζ) -
        H (1 - ζ) * diagPM P.θ₁) + (ζ⁻¹ • P.A₀) * H (1 - ζ)) ζ := by
      refine ((hH' _ (hb ζ hζ.1) h0').scomp ζ ((hasDerivAt_id ζ).const_sub 1)).congr_deriv ?_
      have e1 : (1 - ζ - 1)⁻¹ = -ζ⁻¹ := by rw [← inv_neg]; congr 1; ring
      have e2 : (1 - ζ)⁻¹ = -(ζ - 1)⁻¹ := by rw [← inv_neg]; congr 1; ring
      rw [e1, e2]
      simp only [neg_smul, one_smul, Matrix.neg_mul, neg_add, neg_neg]
    have hL : HasDerivAt (fun ζ ↦ log (ζ - 1)) (ζ - 1)⁻¹ ζ := by
      simpa using ((hasDerivAt_id ζ).sub_const 1).clog hζ.2
    refine (hasDerivAt_localForm (C := 1) hK hL).congr_deriv ?_
    rw [coef, add_comm]
  have hdet : ∀ ζ ∈ ball (1 : ℂ) 1 ∩ hgDomain,
      (H (1 - ζ) * expDiag P.θ₁ (log (ζ - 1)) * 1).det ≠ 0 := by
    intro ζ hζ
    rw [Matrix.det_mul, Matrix.det_mul, det_expDiag, Matrix.det_one, mul_one, mul_one]
    exact hHd _ (hb ζ hζ.1)
  obtain ⟨C, hC, h⟩ := P.exists_form (isOpen_ball.inter isOpen_hgDomain)
    (hst.isPathConnected hne).isConnected.2 inter_subset_right ⟨_, hne⟩ hY hdet
  exact ⟨fun ζ ↦ H (1 - ζ), C, fun ζ hζ ↦ ⟨(hH _ (hb ζ hζ)).comp ζ
    (differentiableAt_id.const_sub 1), hHd _ (hb ζ hζ)⟩, hC,
    fun ζ h1 h2 ↦ by rw [h ζ ⟨h1, h2⟩, Matrix.mul_one]⟩

/-- **The local form at `ζ = 0`**, with one connection matrix in each half-plane. -/
theorem exists_form_zero (h₀ : ∀ k : ℤ, 2 * P.θ₀ ≠ k) :
    ∃ (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ ζ ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ G ζ ∧ (G ζ).det ≠ 0) ∧ C₁.det ≠ 0 ∧ C₂.det ≠ 0 ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, 0 < ζ.im → P.hgSol ζ = G ζ * expDiag P.θ₀ (log ζ) * C₁) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, ζ.im < 0 → P.hgSol ζ = G ζ * expDiag P.θ₀ (log ζ) * C₂ := by
  obtain ⟨H, hH, hHd, hH'⟩ := exists_frobenius P.trace_A₀ P.trace_A₁ P.det_A₀ h₀
  have hY : ∀ ζ ∈ ball (0 : ℂ) 1, ζ.im ≠ 0 →
      HasDerivAt (fun ζ ↦ H ζ * expDiag P.θ₀ (log ζ) * 1)
        (P.coef ζ * (H ζ * expDiag P.θ₀ (log ζ) * 1)) ζ := fun ζ hζ hi ↦
    hasDerivAt_localForm (hH' ζ hζ (by rintro rfl; simp at hi))
      (hasDerivAt_log (mem_slitPlane_iff.2 (Or.inr hi)))
  have hdet : ∀ ζ ∈ ball (0 : ℂ) 1, (H ζ * expDiag P.θ₀ (log ζ) * 1).det ≠ 0 := fun ζ hζ ↦ by
    rw [Matrix.det_mul, Matrix.det_mul, det_expDiag, Matrix.det_one, mul_one, mul_one]
    exact hHd ζ hζ
  have hI : ‖I / 2‖ < 1 := by simp; norm_num
  obtain ⟨C₁, hC₁, h1⟩ := P.exists_form (U := ball (0 : ℂ) 1 ∩ {ζ | 0 < ζ.im})
    (isOpen_ball.inter (isOpen_lt continuous_const continuous_im))
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    (fun ζ hζ ↦ hgDomain_of_im hζ.2.ne') ⟨I / 2, mem_ball_zero_iff.2 hI, by simp⟩
    (fun ζ hζ ↦ hY ζ hζ.1 hζ.2.ne') fun ζ hζ ↦ hdet ζ hζ.1
  obtain ⟨C₂, hC₂, h2⟩ := P.exists_form (U := ball (0 : ℂ) 1 ∩ {ζ | ζ.im < 0})
    (isOpen_ball.inter (isOpen_lt continuous_im continuous_const))
    ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)).isPreconnected
    (fun ζ hζ ↦ hgDomain_of_im hζ.2.ne) ⟨-(I / 2), by simpa using hI, by simp⟩
    (fun ζ hζ ↦ hY ζ hζ.1 hζ.2.ne) fun ζ hζ ↦ hdet ζ hζ.1
  simp only [Matrix.mul_one] at h1 h2
  exact ⟨H, C₁, C₂, fun ζ hζ ↦ ⟨hH ζ hζ, hHd ζ hζ⟩, hC₁, hC₂, fun ζ hζ hi ↦ h1 ζ ⟨hζ, hi⟩,
    fun ζ hζ hi ↦ h2 ζ ⟨hζ, hi⟩⟩

/-- **The solution across the negative axis**: the restrictions to the two half-planes are
continued by one solution of the equation on the plane without `[0, ∞)`. -/
theorem exists_form_neg : ∃ (Φ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ),
    (∀ ζ, -ζ ∈ slitPlane → DifferentiableAt ℂ Φ ζ ∧ (Φ ζ).det ≠ 0) ∧ C₁.det ≠ 0 ∧ C₂.det ≠ 0 ∧
      (∀ ζ : ℂ, 0 < ζ.im → P.hgSol ζ = Φ ζ * C₁) ∧ ∀ ζ : ℂ, ζ.im < 0 → P.hgSol ζ = Φ ζ * C₂ := by
  set U : Set ℂ := {ζ | -ζ ∈ slitPlane} with hUdef
  have hU : IsOpen U := isOpen_slitPlane.preimage continuous_neg
  have hst : StarConvex ℝ (-1 : ℂ) U := by
    intro z hz a b ha hb hab
    have hz' : -z ∈ slitPlane := hz
    change -(a • (-1 : ℂ) + b • z) ∈ slitPlane
    rw [mem_slitPlane_iff] at hz' ⊢
    simp only [neg_re, neg_im, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
      one_re, one_im, zero_mul, sub_zero, mul_zero, add_zero, zero_add, neg_zero] at hz' ⊢
    rcases hz' with h | h
    · left
      rcases ha.eq_or_lt with rfl | ha
      · have : b = 1 := by linarith
        subst this; linarith
      · nlinarith [mul_nonneg hb h.le]
    · rcases hb.eq_or_lt with rfl | hb
      · left; nlinarith
      · right
        rw [neg_ne_zero] at h ⊢
        positivity
  have hm : (-1 : ℂ) ∈ U := by simp [hUdef]
  have hne : ∀ ζ ∈ U, ζ ≠ 0 ∧ ζ ≠ 1 := fun ζ hζ ↦ by
    have hz' : -ζ ∈ slitPlane := hζ
    rw [mem_slitPlane_iff] at hz'
    constructor <;> rintro rfl <;> norm_num at hz'
  obtain ⟨Y, hY1, hY⟩ := exists_hasDerivAt_mul hU hst (A := P.coef) fun ζ hζ ↦
    (P.differentiableAt_coef (hne ζ hζ).1 (hne ζ hζ).2).differentiableWithinAt
  obtain ⟨d, hd⟩ := exists_det_eq hU (hst.isPathConnected hm).isConnected.2 hY
    fun ζ _ ↦ P.trace_coef ζ
  have hd1 : ∀ ζ ∈ U, (Y ζ).det ≠ 0 := fun ζ hζ ↦ by
    rw [hd ζ hζ, ← hd _ hm, hY1, Matrix.det_one]; exact one_ne_zero
  have hUi : ∀ ζ : ℂ, ζ.im ≠ 0 → ζ ∈ U := fun ζ hζ ↦
    mem_slitPlane_iff.2 (Or.inr (by simpa using hζ))
  obtain ⟨C₁, hC₁, h1⟩ := P.exists_form (U := {ζ : ℂ | 0 < ζ.im})
    (isOpen_lt continuous_const continuous_im) (convex_halfSpace_im_gt 0).isPreconnected
    (fun ζ hζ ↦ hgDomain_of_im (ne_of_gt hζ)) ⟨I, by simp⟩
    (fun ζ hζ ↦ hY ζ (hUi ζ (ne_of_gt hζ))) fun ζ hζ ↦ hd1 ζ (hUi ζ (ne_of_gt hζ))
  obtain ⟨C₂, hC₂, h2⟩ := P.exists_form (U := {ζ : ℂ | ζ.im < 0})
    (isOpen_lt continuous_im continuous_const) (convex_halfSpace_im_lt 0).isPreconnected
    (fun ζ hζ ↦ hgDomain_of_im (ne_of_lt hζ)) ⟨-I, by simp⟩
    (fun ζ hζ ↦ hY ζ (hUi ζ (ne_of_lt hζ))) fun ζ hζ ↦ hd1 ζ (hUi ζ (ne_of_lt hζ))
  exact ⟨Y, C₁, C₂, fun ζ hζ ↦ ⟨(hY ζ hζ).differentiableAt, hd1 ζ hζ⟩, hC₁, hC₂, h1, h2⟩

end HGData

end RiemannHilbert
