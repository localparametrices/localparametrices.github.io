module

public import LocalParametrices.Model.HypergeometricSolution
public import LocalParametrices.SpecialFunctions.GaussConnection

/-!
# Jumps and connection matrices of the hypergeometric solution (chapter 21)

* `exists_connection`: the boundary values of `hgSol` on `(0, 1)` and `(-∞, 0)`, and the relations
  between the connection matrices at `0` and `1`.
* `connection_ratio`: the second row of the connection matrix at `1` in terms of Gamma functions.
-/

@[expose] public section

open Complex Filter Topology Set Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

theorem log_eq_of_im_pos {z : ℂ} (h : 0 < z.im) : log z = log (-z) + π * I := by
  rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h]
  push_cast; ring

theorem log_eq_of_im_neg {z : ℂ} (h : z.im < 0) : log z = log (-z) - π * I := by
  rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h]
  push_cast; ring

instance neBot_upper (x : ℝ) : (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [closure_setOfPred_lt_im]; simp

instance neBot_lower (x : ℝ) : (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [closure_setOfPred_im_lt]; simp

/-- A boundary value from a formula which is continuous up to the boundary. -/
theorem tendsto_of_formula {Ψ F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {S V : Set ℂ} {x : ℂ} (hV : V ∈ 𝓝 x)
    (hF : ContinuousAt F x) (h : ∀ z ∈ V, z ∈ S → Ψ z = F z) : Tendsto Ψ (𝓝[S] x) (𝓝 (F x)) := by
  refine (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hV] with z hz hz'
  exact (h z hz' hz).symm

theorem continuous_expDiag (x : ℂ) : Continuous (expDiag x) := by
  have : Differentiable ℂ (expDiag x) := fun z ↦ by
    simpa using (hasDerivAt_expDiag (x := x) (hasDerivAt_id z)).differentiableAt
  exact this.continuous

theorem mul_cancel_det {A B C : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0) (h : A * B = A * C) :
    B = C := by
  have := congrArg (A⁻¹ * ·) h
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA.isUnit, Matrix.one_mul] using this

namespace HGData

variable (P : HGData)

/-- The connection data of the solution: the local forms at `1` and at `0`, with the relations
between the connection matrices `C`, `C₁`, `C₂`, and the boundary values on the cut. The matrix
`C⁻¹ e^{2πi θ₁ σ₃} C` is the jump on `(0, 1)`. -/
structure Connection (G₁ G₀ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (C C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Prop where
  det_C : C.det ≠ 0
  det_C₁ : C₁.det ≠ 0
  det_C₂ : C₂.det ≠ 0
  left_one : ∀ ζ ∈ ball (1 : ℂ) 1, DifferentiableAt ℂ G₁ ζ ∧ (G₁ ζ).det ≠ 0
  form_one : ∀ ζ ∈ ball (1 : ℂ) 1, ζ ∈ hgDomain →
    P.hgSol ζ = G₁ ζ * expDiag P.θ₁ (log (ζ - 1)) * C
  left_zero : ∀ ζ ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ G₀ ζ ∧ (G₀ ζ).det ≠ 0
  form_zero_pos : ∀ ζ ∈ ball (0 : ℂ) 1, 0 < ζ.im →
    P.hgSol ζ = G₀ ζ * expDiag P.θ₀ (log ζ) * C₁
  form_zero_neg : ∀ ζ ∈ ball (0 : ℂ) 1, ζ.im < 0 →
    P.hgSol ζ = G₀ ζ * expDiag P.θ₀ (log ζ) * C₂
  segment : ∀ x : ℝ, 0 < x → x < 1 → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
    Tendsto P.hgSol (𝓝[{z | 0 < z.im}] x) (𝓝 A) ∧
      Tendsto P.hgSol (𝓝[{z | z.im < 0}] x) (𝓝 (A * (C⁻¹ * expDiag P.θ₁ (-(2 * π * I)) * C)))
  negative : ∀ x : ℝ, x < 0 → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
    Tendsto P.hgSol (𝓝[{z | 0 < z.im}] x) (𝓝 A) ∧
      Tendsto P.hgSol (𝓝[{z | z.im < 0}] x) (𝓝 (A * expDiag P.θ (2 * π * I)))
  relation_segment : C₂ = C₁ * (C⁻¹ * expDiag P.θ₁ (-(2 * π * I)) * C)
  relation_negative : C₂ = expDiag P.θ₀ (2 * π * I) * C₁ * expDiag P.θ (2 * π * I)

/-- **The connection data exist.** -/
theorem exists_connection (h₀ : ∀ k : ℤ, 2 * P.θ₀ ≠ k) (h₁ : ∀ k : ℤ, 2 * P.θ₁ ≠ k) :
    ∃ G₁ G₀ C C₁ C₂, P.Connection G₁ G₀ C C₁ C₂ := by
  obtain ⟨G₁, C, hG₁, hC, f1⟩ := P.exists_form_one h₁
  obtain ⟨G₀, C₁, C₂, hG₀, hC₁, hC₂, f2, f3⟩ := P.exists_form_zero h₀
  obtain ⟨Φ, D₁, D₂, hΦ, hD₁, hD₂, f4, f5⟩ := P.exists_form_neg
  -- boundary values on the segment
  have seg : ∀ x : ℝ, 0 < x → x < 1 →
      Tendsto P.hgSol (𝓝[{z | 0 < z.im}] x)
        (𝓝 (G₁ x * expDiag P.θ₁ (log (-(x - 1 : ℂ)) + π * I) * C)) ∧
      Tendsto P.hgSol (𝓝[{z | z.im < 0}] x)
        (𝓝 (G₁ x * expDiag P.θ₁ (log (-(x - 1 : ℂ)) - π * I) * C)) := by
    intro x hx0 hx1
    have hb : (x : ℂ) ∈ ball (1 : ℂ) 1 := by
      rw [mem_ball, dist_eq_norm, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hs : -((x : ℂ) - 1) ∈ slitPlane := by
      refine mem_slitPlane_iff.2 (Or.inl ?_)
      simp; linarith
    have hl : ContinuousAt (fun z : ℂ ↦ log (-(z - 1))) x :=
      ContinuousAt.clog (by fun_prop) hs
    have hG := (hG₁ x hb).1.continuousAt
    constructor
    · refine tendsto_of_formula (F := fun z ↦ G₁ z * expDiag P.θ₁ (log (-(z - 1)) + π * I) * C)
        (isOpen_ball.mem_nhds hb) ((hG.mul ((continuous_expDiag _).continuousAt.comp
          (hl.add continuousAt_const))).mul continuousAt_const) fun z hz hi ↦ ?_
      have hi' : 0 < (z - 1).im := by simpa using hi
      rw [f1 z hz (hgDomain_of_im (ne_of_gt hi)), log_eq_of_im_pos hi']
    · refine tendsto_of_formula (F := fun z ↦ G₁ z * expDiag P.θ₁ (log (-(z - 1)) - π * I) * C)
        (isOpen_ball.mem_nhds hb) ((hG.mul ((continuous_expDiag _).continuousAt.comp
          (hl.sub continuousAt_const))).mul continuousAt_const) fun z hz hi ↦ ?_
      have hi' : (z - 1).im < 0 := by simpa using hi
      rw [f1 z hz (hgDomain_of_im (ne_of_lt hi)), log_eq_of_im_neg hi']
  have eseg : ∀ x : ℝ, G₁ x * expDiag P.θ₁ (log (-(x - 1 : ℂ)) - π * I) * C =
      G₁ x * expDiag P.θ₁ (log (-(x - 1 : ℂ)) + π * I) * C *
        (C⁻¹ * expDiag P.θ₁ (-(2 * π * I)) * C) := by
    intro x
    have e : log (-(x - 1 : ℂ)) - π * I = log (-(x - 1 : ℂ)) + π * I + -(2 * π * I) := by ring
    rw [e, expDiag_add]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C C⁻¹, Matrix.mul_nonsing_inv _ hC.isUnit, Matrix.one_mul]
  -- boundary values on the negative axis
  have neg : ∀ x : ℝ, x < 0 → Tendsto P.hgSol (𝓝[{z | 0 < z.im}] x) (𝓝 (Φ x * D₁)) ∧
      Tendsto P.hgSol (𝓝[{z | z.im < 0}] x) (𝓝 (Φ x * D₂)) := by
    intro x hx
    have hs : -(x : ℂ) ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simpa using hx))
    have hc := (hΦ x hs).1.continuousAt
    exact ⟨tendsto_of_formula (F := fun z ↦ Φ z * D₁) univ_mem (hc.mul continuousAt_const)
      fun z _ hi ↦ f4 z hi, tendsto_of_formula (F := fun z ↦ Φ z * D₂) univ_mem
      (hc.mul continuousAt_const) fun z _ hi ↦ f5 z hi⟩
  -- the jump on the negative axis, from the formula near infinity
  have r1 : D₂ = D₁ * expDiag P.θ (2 * π * I) := by
    have hs : -((-2 : ℝ) : ℂ) ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp))
    have hV : {z : ℂ | 1 < ‖z‖} ∈ 𝓝 ((-2 : ℝ) : ℂ) :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (by simp)
    have h2 : ((-2 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hm : ContinuousAt (fun z : ℂ ↦ P.hgMat z⁻¹) ((-2 : ℝ) : ℂ) :=
      ContinuousAt.comp (g := P.hgMat) (P.differentiableAt_hgMat (by simp; norm_num)).continuousAt
        (continuousAt_inv₀ h2)
    have hl : ContinuousAt (fun z : ℂ ↦ log (-z)) ((-2 : ℝ) : ℂ) :=
      ContinuousAt.clog (by fun_prop) hs
    have u1 := tendsto_of_formula (S := {z | 0 < z.im}) (Ψ := P.hgSol)
      (F := fun z ↦ P.hgMat z⁻¹ * expDiag P.θ (-(log (-z) + π * I))) hV
      (hm.mul ((continuous_expDiag _).continuousAt.comp (hl.add continuousAt_const).neg))
      fun z hz hi ↦ by
        rw [P.hgSol_eq (mem_slitPlane_iff.2 (Or.inr (ne_of_gt hi))) hz, hgExplicit,
          log_eq_of_im_pos hi]
    have u2 := tendsto_of_formula (S := {z | z.im < 0}) (Ψ := P.hgSol)
      (F := fun z ↦ P.hgMat z⁻¹ * expDiag P.θ (-(log (-z) - π * I))) hV
      (hm.mul ((continuous_expDiag _).continuousAt.comp (hl.sub continuousAt_const).neg))
      fun z hz hi ↦ by
        rw [P.hgSol_eq (mem_slitPlane_iff.2 (Or.inr (ne_of_lt hi))) hz, hgExplicit,
          log_eq_of_im_neg hi]
    have v1 := tendsto_nhds_unique (neg (-2) (by norm_num)).1 u1
    have v2 := tendsto_nhds_unique (neg (-2) (by norm_num)).2 u2
    beta_reduce at v1 v2
    refine mul_cancel_det (hΦ _ hs).2 ?_
    have e : -(log (-((-2 : ℝ) : ℂ)) - π * I) =
      -(log (-((-2 : ℝ) : ℂ)) + π * I) + 2 * π * I := by ring
    rw [v2, e, expDiag_add, ← Matrix.mul_assoc, ← v1, Matrix.mul_assoc]
  refine ⟨G₁, G₀, C, C₁, C₂, hC, hC₁, hC₂, hG₁, f1, hG₀, f2, f3, fun x h h' ↦ ?_,
    fun x h ↦ ?_, ?_, ?_⟩
  · refine ⟨_, (seg x h h').1, ?_⟩
    rw [← eseg]; exact (seg x h h').2
  · refine ⟨_, (neg x h).1, ?_⟩
    rw [Matrix.mul_assoc, ← r1]; exact (neg x h).2
  · -- comparison at `1 / 2`
    have hb : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real]; norm_num
    have hs : ((1 / 2 : ℝ) : ℂ) ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp))
    have hc := (hG₀ _ hb).1.continuousAt.mul
      ((continuous_expDiag P.θ₀).continuousAt.comp (continuousAt_clog hs))
    have u1 := tendsto_of_formula (S := {z | 0 < z.im}) (Ψ := P.hgSol)
      (F := fun z ↦ G₀ z * expDiag P.θ₀ (log z) * C₁) (isOpen_ball.mem_nhds hb)
      (hc.mul continuousAt_const) fun z hz hi ↦ f2 z hz hi
    have u2 := tendsto_of_formula (S := {z | z.im < 0}) (Ψ := P.hgSol)
      (F := fun z ↦ G₀ z * expDiag P.θ₀ (log z) * C₂) (isOpen_ball.mem_nhds hb)
      (hc.mul continuousAt_const) fun z hz hi ↦ f3 z hz hi
    have sg := seg (1 / 2) (by norm_num) (by norm_num)
    have v1 := tendsto_nhds_unique u1 sg.1
    have v2 := tendsto_nhds_unique u2 sg.2
    beta_reduce at v1 v2
    refine mul_cancel_det (A := G₀ ((1 / 2 : ℝ) : ℂ) * expDiag P.θ₀ (log ((1 / 2 : ℝ) : ℂ))) ?_ ?_
    · rw [Matrix.det_mul, det_expDiag, mul_one]; exact (hG₀ _ hb).2
    · rw [v2, eseg, ← v1, Matrix.mul_assoc]
  · -- comparison at `- 1 / 2`
    have hb : ((-1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]; norm_num
    have hs : -((-1 / 2 : ℝ) : ℂ) ∈ slitPlane :=
      mem_slitPlane_iff.2 (Or.inl (by rw [neg_re, ofReal_re]; norm_num))
    have hl : ContinuousAt (fun z : ℂ ↦ log (-z)) ((-1 / 2 : ℝ) : ℂ) :=
      ContinuousAt.clog (by fun_prop) hs
    have hg := (hG₀ _ hb).1.continuousAt
    have u1 := tendsto_of_formula (S := {z | 0 < z.im}) (Ψ := P.hgSol)
      (F := fun z ↦ G₀ z * expDiag P.θ₀ (log (-z) + π * I) * C₁) (isOpen_ball.mem_nhds hb)
      ((hg.mul ((continuous_expDiag _).continuousAt.comp (hl.add continuousAt_const))).mul
        continuousAt_const) fun z hz hi ↦ by rw [f2 z hz hi, log_eq_of_im_pos hi]
    have u2 := tendsto_of_formula (S := {z | z.im < 0}) (Ψ := P.hgSol)
      (F := fun z ↦ G₀ z * expDiag P.θ₀ (log (-z) - π * I) * C₂) (isOpen_ball.mem_nhds hb)
      ((hg.mul ((continuous_expDiag _).continuousAt.comp (hl.sub continuousAt_const))).mul
        continuousAt_const) fun z hz hi ↦ by rw [f3 z hz hi, log_eq_of_im_neg hi]
    have ng := neg (-1 / 2) (by norm_num)
    have v1 := tendsto_nhds_unique u1 ng.1
    have v2 := tendsto_nhds_unique u2 ng.2
    beta_reduce at v1 v2
    set l := log (-((-1 / 2 : ℝ) : ℂ))
    refine mul_cancel_det (A := G₀ ((-1 / 2 : ℝ) : ℂ) * expDiag P.θ₀ (l - π * I)) ?_ ?_
    · rw [Matrix.det_mul, det_expDiag, mul_one]; exact (hG₀ _ hb).2
    · have e : l + π * I = l - π * I + 2 * π * I := by ring
      rw [e, expDiag_add] at v1
      rw [v2, r1, ← Matrix.mul_assoc, ← v1]
      simp only [Matrix.mul_assoc]

end HGData

end RiemannHilbert
