module

public import LocalParametrices.Model.PainleveIVThreeLax
public import LocalParametrices.RiemannHilbert.Gauge

/-!
# Extensions for the three by three Painlevé IV model problem

* `p43_quad_coeff_re`, `p43_phase_diff_re_on_ray`, `p43_norm_exp_phase_diff_on_ray`,
  `p43_conj_jump_entry_bound`, `p43_damped_quad_ray`, `p43_damped_quad`: exact quadratic decay rate
  `-(81/8) * ‖ζ‖²` of the conjugated jump entries along the six rays `Σ_k` (Remarks 21.2(i)),
  upgrading `p43_damped`.
* `p43_isSolution_pi_rotation`, `p43_pi_rotation`, `p43_cyclic_pi_rotation`: the `π`-rotation
  symmetry `Ψ(-ζ; -y; s₁, s₂, s₃, s₄) = Ψ(ζ; y; s₄, s₃, s₂, s₁)` and
  Boussinesq scaling identities (Remark 21.5).
* `p43_compat_of_system`: converse of Proposition 21.3, showing that the ODE system
  for `(φ₁, φ₂)` implies the zero-curvature compatibility equation
  `∂_y U - ∂_ζ V + [U, V] = 0`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {s₁ s₂ s₃ s₄ y ζ : ℂ} {Ψ Ψ' : ℂ → Matrix (Fin 3) (Fin 3) ℂ}

/-! ### Exact quadratic decay along the six rays (Remarks 21.2(i)) -/

/-- Exact real part of `(Λᵢ² - Λⱼ²) d_k²` on each active jump entry: it equals `-3/2`
on all six rays. -/
theorem p43_dir_sq_diff_re {k : Fin 6} {i j : Fin 3}
    (h : (p43Jump s₁ s₂ s₃ s₄ k - 1) i j ≠ 0 ∨
      ((p43Jump s₁ s₂ s₃ s₄ k)⁻¹ - 1) i j ≠ 0) :
    ((p43Lam i ^ 2 - p43Lam j ^ 2) * (Ray.ofAngle (piiAngle k)).dir ^ 2).re = -(3 / 2) := by
  have c := p43w_cube
  have r1 : p43w.re = -1 / 2 := by
    rw [p43w_eq, show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, add_re, ofReal_re,
      re_ofReal_mul, I_re, mul_zero, add_zero]
  have r2 : (p43w ^ 2).re = -1 / 2 := by rw [← conj_p43w, conj_re, r1]
  have key : ∀ x : ℂ, x = p43w - 1 ∨ x = p43w ^ 2 - 1 → x.re = -(3 / 2) := by
    rintro x (rfl | rfl)
    · rw [sub_re, r1, one_re]; norm_num
    · rw [sub_re, r2, one_re]; norm_num
  refine key _ ?_
  rw [p43_dir_sq]
  rcases p43Jump_support h with ⟨rfl | rfl, rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl, rfl | rfl⟩ |
    ⟨rfl | rfl, rfl, rfl | rfl⟩ <;> simp only [p43Lam] <;> simp
  · left; linear_combination (p43w - p43w ^ 3 - 1) * c
  · right; linear_combination (-p43w ^ 3 - 1) * c
  · left; linear_combination (p43w - p43w ^ 3 - 1) * c
  · right; linear_combination (-p43w ^ 3 - 1) * c
  · left; linear_combination p43w * c
  · left; linear_combination p43w * c
  · right; linear_combination (p43w ^ 2 - 1) * c
  · left; linear_combination -c
  · right; linear_combination (p43w ^ 2 - 1) * c
  · left; linear_combination -c

/-- Exact leading quadratic decay rate `-(81/8)` on each active jump entry. -/
theorem p43_quad_coeff_re {k : Fin 6} {i j : Fin 3}
    (h : (p43Jump s₁ s₂ s₃ s₄ k - 1) i j ≠ 0 ∨
      ((p43Jump s₁ s₂ s₃ s₄ k)⁻¹ - 1) i j ≠ 0) :
    ((27 / 4 : ℂ) * (p43Lam i ^ 2 - p43Lam j ^ 2) * (Ray.ofAngle (piiAngle k)).dir ^ 2).re =
      -(81 / 8) := by
  have hcast : (27 / 4 : ℂ) = ((27 / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, mul_assoc, re_ofReal_mul, p43_dir_sq_diff_re h]
  norm_num

/-- Exact real part of `θᵢ(ζ; y) - θⱼ(ζ; y)` for `ζ` on the ray `Σ_k`. -/
theorem p43_phase_diff_re_on_ray (y : ℂ) {k : Fin 6} {i j : Fin 3}
    (h : (p43Jump s₁ s₂ s₃ s₄ k - 1) i j ≠ 0 ∨
      ((p43Jump s₁ s₂ s₃ s₄ k)⁻¹ - 1) i j ≠ 0)
    (hζ : ζ ∈ (Ray.ofAngle (piiAngle k)).carrier) :
    (p43Phase i y ζ - p43Phase j y ζ).re =
      -(81 / 8) * ‖ζ‖ ^ 2 +
        (3 * y * (p43Lam i - p43Lam j) * (Ray.ofAngle (piiAngle k)).dir).re * ‖ζ‖ := by
  obtain ⟨r, hr, rfl⟩ := hζ
  rw [Ray.base_ofAngle, zero_add]
  have hnorm : ‖(r : ℂ) * (Ray.ofAngle (piiAngle k)).dir‖ = r := by
    rw [norm_mul, (Ray.ofAngle (piiAngle k)).norm_dir, mul_one, norm_real,
      Real.norm_of_nonneg hr.le]
  rw [hnorm]
  have hsplit : p43Phase i y ((r : ℂ) * (Ray.ofAngle (piiAngle k)).dir) -
      p43Phase j y ((r : ℂ) * (Ray.ofAngle (piiAngle k)).dir) =
      ((r ^ 2 : ℝ) : ℂ) * ((27 / 4 : ℂ) * (p43Lam i ^ 2 - p43Lam j ^ 2) *
        (Ray.ofAngle (piiAngle k)).dir ^ 2) +
      (r : ℂ) * (3 * y * (p43Lam i - p43Lam j) * (Ray.ofAngle (piiAngle k)).dir) := by
    simp only [p43Phase]
    push_cast
    ring
  rw [hsplit, add_re, re_ofReal_mul, re_ofReal_mul, p43_quad_coeff_re h]
  ring

/-- Distance between distinct cube roots of unity: `‖Λᵢ - Λⱼ‖ = √3` for `i ≠ j`. -/
theorem p43_norm_lam_sub {i j : Fin 3} (hij : i ≠ j) : ‖p43Lam i - p43Lam j‖ = √3 := by
  have hw2 : p43w ^ 2 = -1 / 2 - (√3 / 2 : ℝ) * I := by
    linear_combination p43w_sum - p43w_eq
  have hnorm : ∀ a b : ℝ, ‖(a : ℂ) + (b : ℂ) * I‖ = √(a ^ 2 + b ^ 2) := fun a b ↦ by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [pow_two]
  have hsub1 : p43w - p43w ^ 2 = (0 : ℝ) + (√3 : ℝ) * I := by
    rw [hw2, p43w_eq]; push_cast; ring
  have hsub2 : p43w - 1 = ((-3 / 2 : ℝ) : ℂ) + ((√3 / 2 : ℝ) : ℂ) * I := by
    rw [p43w_eq]; push_cast; ring
  have hsub3 : p43w ^ 2 - 1 = ((-3 / 2 : ℝ) : ℂ) + ((-√3 / 2 : ℝ) : ℂ) * I := by
    rw [hw2]; push_cast; ring
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : ‖p43w - p43w ^ 2‖ = √3 := by
    rw [hsub1, hnorm]; simp [hsq3]
  have h2 : ‖p43w - 1‖ = √3 := by
    rw [hsub2, hnorm]
    congr 1; nlinarith [hsq3]
  have h3 : ‖p43w ^ 2 - 1‖ = √3 := by
    rw [hsub3, hnorm]
    congr 1; nlinarith [hsq3]
  fin_cases i <;> fin_cases j <;> simp only [p43Lam] at * <;> simp at hij ⊢
  · exact h1
  · exact h2
  · rw [norm_sub_rev]; exact h1
  · exact h3
  · rw [norm_sub_rev]; exact h2
  · rw [norm_sub_rev]; exact h3

/-- Exact sharp exponential bound on the ray `Σ_k`:
`‖exp(θᵢ(ζ; y) - θⱼ(ζ; y))‖ ≤ exp(-(81/8) ‖ζ‖² + 3√3 ‖y‖ ‖ζ‖)`. -/
theorem p43_norm_exp_phase_diff_on_ray (y : ℂ) {k : Fin 6} {i j : Fin 3}
    (h : (p43Jump s₁ s₂ s₃ s₄ k - 1) i j ≠ 0 ∨
      ((p43Jump s₁ s₂ s₃ s₄ k)⁻¹ - 1) i j ≠ 0)
    (hζ : ζ ∈ (Ray.ofAngle (piiAngle k)).carrier) :
    ‖exp (p43Phase i y ζ - p43Phase j y ζ)‖ ≤
      Real.exp (-(81 / 8) * ‖ζ‖ ^ 2 + 3 * √3 * ‖y‖ * ‖ζ‖) := by
  have hij : i ≠ j := by
    rcases p43Jump_support h with ⟨_, rfl, rfl | rfl⟩ | ⟨_, rfl, rfl | rfl⟩ |
      ⟨_, rfl, rfl | rfl⟩ <;> decide
  rw [Complex.norm_exp, p43_phase_diff_re_on_ray y h hζ]
  apply Real.exp_le_exp.2
  have hlin : (3 * y * (p43Lam i - p43Lam j) * (Ray.ofAngle (piiAngle k)).dir).re ≤
      3 * √3 * ‖y‖ := by
    calc (3 * y * (p43Lam i - p43Lam j) * (Ray.ofAngle (piiAngle k)).dir).re
        ≤ ‖3 * y * (p43Lam i - p43Lam j) * (Ray.ofAngle (piiAngle k)).dir‖ :=
          Complex.re_le_norm _
      _ = 3 * ‖y‖ * √3 * 1 := by
          simp only [norm_mul, Complex.norm_ofNat, p43_norm_lam_sub hij,
            (Ray.ofAngle (piiAngle k)).norm_dir]
      _ = 3 * √3 * ‖y‖ := by ring
  nlinarith [norm_nonneg ζ]

/-- Entrywise bound on the conjugated jump `e^θ J_k e^{-θ} - I` along each ray `Σ_k`
(Remarks 21.2(i)). -/
theorem p43_conj_jump_entry_bound (y : ℂ) (k : Fin 6) (i j : Fin 3)
    (hζ : ζ ∈ (Ray.ofAngle (piiAngle k)).carrier) :
    ‖(p43Gauge y ζ * p43Jump s₁ s₂ s₃ s₄ k * (p43Gauge y ζ)⁻¹ - 1) i j‖ ≤
      ‖(p43Jump s₁ s₂ s₃ s₄ k - 1) i j‖ *
        Real.exp (-(81 / 8) * ‖ζ‖ ^ 2 + 3 * √3 * ‖y‖ * ‖ζ‖) := by
  have hinv : (p43Gauge y ζ)⁻¹ = Matrix.diagonal fun m ↦ exp (-p43Phase m y ζ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [p43Gauge, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [← exp_add]
    · simp [hab]
  have hentry : (p43Gauge y ζ * p43Jump s₁ s₂ s₃ s₄ k * (p43Gauge y ζ)⁻¹ - 1) i j =
      (p43Jump s₁ s₂ s₃ s₄ k - 1) i j * exp (p43Phase i y ζ - p43Phase j y ζ) := by
    rw [hinv, p43Gauge, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, sub_self, exp_zero, mul_one]
      have hce : exp (p43Phase i y ζ) * exp (-p43Phase i y ζ) = 1 := by
        rw [← exp_add, add_neg_cancel, exp_zero]
      linear_combination p43Jump s₁ s₂ s₃ s₄ k i i * hce
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_eq_add_neg, exp_add]
      ring
  rw [hentry, norm_mul]
  by_cases h0 : (p43Jump s₁ s₂ s₃ s₄ k - 1) i j = 0
  · simp [h0]
  · gcongr
    exact p43_norm_exp_phase_diff_on_ray y (Or.inl h0) hζ

/-- Quadratic decay along the ray `Σ_k`: for every `c < 81/8`, eventually
`Re(θᵢ(ζ; y) - θⱼ(ζ; y)) ≤ -c ‖ζ‖²` along `Σ_k`. -/
theorem p43_damped_quad_ray (y : ℂ) {c : ℝ} (hc : c < 81 / 8) {k : Fin 6} {i j : Fin 3}
    (h : (p43Jump s₁ s₂ s₃ s₄ k - 1) i j ≠ 0 ∨
      ((p43Jump s₁ s₂ s₃ s₄ k)⁻¹ - 1) i j ≠ 0) :
    ∀ᶠ ζ in cobounded ℂ ⊓ 𝓟 (Ray.ofAngle (piiAngle k)).carrier,
      (p43Phase i y ζ - p43Phase j y ζ).re ≤ -c * ‖ζ‖ ^ 2 := by
  set α := (3 * y * (p43Lam i - p43Lam j) * (Ray.ofAngle (piiAngle k)).dir).re
  have hδ : 0 < 81 / 8 - c := sub_pos.2 hc
  have hM : ∀ᶠ ζ in cobounded ℂ ⊓ 𝓟 (Ray.ofAngle (piiAngle k)).carrier,
      max 0 (α / (81 / 8 - c)) ≤ ‖ζ‖ :=
    (tendsto_norm_cobounded_atTop.eventually_ge_atTop _).filter_mono inf_le_left
  filter_upwards [hM, mem_inf_of_right (mem_principal_self _)] with ζ hζ_norm hζ_mem
  rw [p43_phase_diff_re_on_ray y h hζ_mem]
  have h1 : α / (81 / 8 - c) ≤ ‖ζ‖ := (le_max_right _ _).trans hζ_norm
  have h2 := (div_le_iff₀ hδ).1 h1
  nlinarith [norm_nonneg ζ]

/-- Norm version of `p43_damped_quad_ray`: for every `c < 81/8`, eventually
`‖exp(θᵢ(ζ; y) - θⱼ(ζ; y))‖ ≤ exp(-c ‖ζ‖²)` along `Σ_k`. -/
theorem p43_norm_exp_damped_quad_ray (y : ℂ) {c : ℝ} (hc : c < 81 / 8) {k : Fin 6} {i j : Fin 3}
    (h : (p43Jump s₁ s₂ s₃ s₄ k - 1) i j ≠ 0 ∨
      ((p43Jump s₁ s₂ s₃ s₄ k)⁻¹ - 1) i j ≠ 0) :
    ∀ᶠ ζ in cobounded ℂ ⊓ 𝓟 (Ray.ofAngle (piiAngle k)).carrier,
      ‖exp (p43Phase i y ζ - p43Phase j y ζ)‖ ≤ Real.exp (-c * ‖ζ‖ ^ 2) := by
  filter_upwards [p43_damped_quad_ray y hc h] with ζ hζ
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 hζ

/-- **Upgrade of `p43_damped` to the sharp quadratic rate on the thickened ray:**
for every `c < 81/8`, eventually `Re(θᵢ(w; y) - θⱼ(w; y)) ≤ -c ‖w‖²` in
`thickening 2 (Ray.ofAngle (piiAngle k)).carrier`. -/
theorem p43_damped_quad (y : ℂ) {c : ℝ} (hc : c < 81 / 8) {k : Fin 6} {i j : Fin 3}
    (h : (p43Jump s₁ s₂ s₃ s₄ k - 1) i j ≠ 0 ∨
      ((p43Jump s₁ s₂ s₃ s₄ k)⁻¹ - 1) i j ≠ 0) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) (Ray.ofAngle (piiAngle k)).carrier),
      (p43Phase i y w - p43Phase j y w).re ≤ -c * ‖w‖ ^ 2 := by
  set γ := Ray.ofAngle (piiAngle k)
  set A : ℂ := (27 / 4 : ℂ) * (p43Lam i ^ 2 - p43Lam j ^ 2)
  set B : ℂ := 3 * y * (p43Lam i - p43Lam j)
  have hAre : (A * γ.dir ^ 2).re = -(81 / 8) := p43_quad_coeff_re h
  have hδ : 0 < 81 / 8 - c := sub_pos.2 hc
  set K : ℝ := 4 * ‖A‖ + ‖B‖ + 81 / 2
  set C₀ : ℝ := 12 * ‖A‖
  have hR : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier),
      max 2 ((K + C₀) / (81 / 8 - c)) ≤ ‖w‖ :=
    (tendsto_norm_cobounded_atTop.eventually_ge_atTop _).filter_mono inf_le_left
  filter_upwards [hR, mem_inf_of_right (mem_principal_self _)] with w hw_norm hw_mem
  obtain ⟨x, ⟨r, hr, rfl⟩, hx⟩ := mem_thickening_iff.1 hw_mem
  rw [Ray.base_ofAngle, zero_add, dist_eq_norm] at hx
  set δ : ℂ := w - (r : ℂ) * γ.dir
  have hδ_le : ‖δ‖ ≤ 2 := by linarith
  have hw_eq : w = (r : ℂ) * γ.dir + δ := by simp [δ]
  have hr_diff : |r - ‖w‖| ≤ 2 := by
    have hnorm_x : ‖(r : ℂ) * γ.dir‖ = r := by
      rw [norm_mul, γ.norm_dir, mul_one, norm_real, Real.norm_of_nonneg hr.le]
    have h1 := abs_norm_sub_norm_le ((r : ℂ) * γ.dir) w
    rw [hnorm_x, norm_sub_rev] at h1
    exact h1.trans hδ_le
  have hr_le : r ≤ ‖w‖ + 2 := by linarith [(abs_le.1 hr_diff).2]
  have hnorm_le : ‖w‖ - 2 ≤ r := by linarith [(abs_le.1 hr_diff).1]
  have hw2 : 2 ≤ ‖w‖ := (le_max_left _ _).trans hw_norm
  have hsq_diff : -(81 / 8 : ℝ) * r ^ 2 ≤ -(81 / 8) * ‖w‖ ^ 2 + (81 / 2) * ‖w‖ := by
    have h1 : (‖w‖ - 2) ^ 2 ≤ r ^ 2 := by nlinarith [hnorm_le, hw2]
    nlinarith
  have hphase : p43Phase i y w - p43Phase j y w =
      ((r ^ 2 : ℝ) : ℂ) * (A * γ.dir ^ 2) +
        (2 * (r : ℂ) * A * γ.dir * δ + A * δ ^ 2 + B * w) := by
    rw [p43Phase, p43Phase, hw_eq]
    simp only [A, B]
    push_cast
    ring
  have herr : (2 * (r : ℂ) * A * γ.dir * δ + A * δ ^ 2 + B * w).re ≤
      4 * ‖A‖ * r + 4 * ‖A‖ + ‖B‖ * ‖w‖ := by
    calc (2 * (r : ℂ) * A * γ.dir * δ + A * δ ^ 2 + B * w).re
        ≤ ‖2 * (r : ℂ) * A * γ.dir * δ + A * δ ^ 2 + B * w‖ := Complex.re_le_norm _
      _ ≤ ‖2 * (r : ℂ) * A * γ.dir * δ‖ + ‖A * δ ^ 2‖ + ‖B * w‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ = 2 * r * ‖A‖ * ‖δ‖ + ‖A‖ * ‖δ‖ ^ 2 + ‖B‖ * ‖w‖ := by
          simp only [norm_mul, norm_pow, Complex.norm_ofNat, norm_real,
            Real.norm_of_nonneg hr.le, γ.norm_dir, mul_one]
      _ ≤ 2 * r * ‖A‖ * 2 + ‖A‖ * 2 ^ 2 + ‖B‖ * ‖w‖ := by
          have hA0 : 0 ≤ ‖A‖ := norm_nonneg A
          have hrA0 : 0 ≤ 2 * r * ‖A‖ := by positivity
          have hδ2 : ‖δ‖ ^ 2 ≤ 2 ^ 2 := by nlinarith [norm_nonneg δ, hδ_le]
          nlinarith
      _ = 4 * ‖A‖ * r + 4 * ‖A‖ + ‖B‖ * ‖w‖ := by ring
  have hre : (p43Phase i y w - p43Phase j y w).re ≤
      -(81 / 8) * ‖w‖ ^ 2 + K * ‖w‖ + C₀ := by
    rw [hphase, add_re, re_ofReal_mul, hAre]
    have hA0 : 0 ≤ ‖A‖ := norm_nonneg A
    have h4r : 4 * ‖A‖ * r ≤ 4 * ‖A‖ * ‖w‖ + 8 * ‖A‖ := by nlinarith [hr_le]
    dsimp only [K, C₀]
    linarith [hsq_diff, herr, h4r]
  have hw_big : (K + C₀) / (81 / 8 - c) ≤ ‖w‖ := (le_max_right _ _).trans hw_norm
  have hKC := (div_le_iff₀ hδ).1 hw_big
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  nlinarith [hw2, hC₀_nonneg]

/-! ### The `π`-rotation symmetry and Boussinesq scaling (Remark 21.5) -/

/-- The cyclic condition is invariant under `(s₁, s₂, s₃, s₄) ↦ (s₄, s₃, s₂, s₁)`. -/
theorem p43_cyclic_pi_rotation :
    IsP43Cyclic s₁ s₂ s₃ s₄ ↔ IsP43Cyclic s₄ s₃ s₂ s₁ := by
  have h1 : ∀ a b c d : ℂ, IsP43Cyclic a b c d → IsP43Cyclic d c b a := by
    rintro a b c d ⟨e1, e2⟩
    refine ⟨by linear_combination e1, ?_⟩
    linear_combination e2 + (d - a) * e1
  exact ⟨h1 s₁ s₂ s₃ s₄, h1 s₄ s₃ s₂ s₁⟩

/-- Negating the contour ray `Σ_k` maps `k` to `k + 3` in `Fin 6`. -/
theorem p43_dir_neg (k : Fin 6) :
    (Ray.ofAngle (piiAngle (k + 3))).dir = -(Ray.ofAngle (piiAngle k)).dir := by
  have h1 : ∀ {a b : ℝ}, b = a + π → exp (b * I) = -exp (a * I) := by
    rintro a b rfl; push_cast; rw [add_mul, exp_add, exp_pi_mul_I, mul_neg_one]
  have h2 : ∀ {a b : ℝ}, b = a - π → exp (b * I) = -exp (a * I) := by
    rintro a b rfl; push_cast; rw [sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one]
  simp only [Ray.dir_ofAngle]
  fin_cases k
  · exact h1 (by change π / 6 = -(5 * π / 6) + π; ring)
  · exact h1 (by change π / 2 = -(π / 2) + π; ring)
  · exact h1 (by change 5 * π / 6 = -(π / 6) + π; ring)
  · exact h2 (by change -(5 * π / 6) = π / 6 - π; ring)
  · exact h2 (by change -(π / 2) = π / 2 - π; ring)
  · exact h2 (by change -(π / 6) = 5 * π / 6 - π; ring)

theorem p43_neg_mem (hζ : ζ ∈ offRays piiAngle 0) : -ζ ∈ offRays piiAngle 0 := by
  rw [← p43Data_contour (s₁ := 0) (s₂ := 0) (s₃ := 0) (s₄ := 0)] at hζ ⊢
  intro h
  refine hζ ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  refine mem_iUnion.2 ⟨k + 3, ?_⟩
  have h1 := p43_dir_neg (k + 3)
  rw [show k + 3 + 3 = k by omega] at h1
  have e : (ζ - (Ray.ofAngle (piiAngle (k + 3))).base) *
      conj (Ray.ofAngle (piiAngle (k + 3))).dir =
      (-ζ - (Ray.ofAngle (piiAngle k)).base) * conj (Ray.ofAngle (piiAngle k)).dir := by
    rw [h1, map_neg, Ray.base_ofAngle, Ray.base_ofAngle]; ring
  change 0 ≤ ((ζ - (Ray.ofAngle (piiAngle (k + 3))).base) *
      conj (Ray.ofAngle (piiAngle (k + 3))).dir).re ∧
    ((ζ - (Ray.ofAngle (piiAngle (k + 3))).base) *
      conj (Ray.ofAngle (piiAngle (k + 3))).dir).im = 0
  rw [e]; exact hk

/-- The jumps under `π`-rotation swap `(s₁, s₂, s₃, s₄) ↔ (s₄, s₃, s₂, s₁)`. -/
theorem p43Jump_pi_rotation (k : Fin 6) :
    p43Jump s₄ s₃ s₂ s₁ k = p43Jump s₁ s₂ s₃ s₄ (k + 3) := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [p43Jump]

/-- The phase is invariant under simultaneous negation `(y, ζ) ↦ (-y, -ζ)`. -/
theorem p43Phase_neg_neg (i : Fin 3) (y ζ : ℂ) :
    p43Phase i (-y) (-ζ) = p43Phase i y ζ := by
  simp only [p43Phase]; ring

/-- The gauge `exp θ` is invariant under `(y, ζ) ↦ (-y, -ζ)`. -/
theorem p43Gauge_neg_neg (y ζ : ℂ) : p43Gauge (-y) (-ζ) = p43Gauge y ζ := by
  simp only [p43Gauge, p43Phase_neg_neg]

/-- **The `π`-rotation symmetry** (Remark 21.5): if `Ψ` solves the `3×3` Painlevé IV model RHP
at `(-y; s₁, s₂, s₃, s₄)`, then `ζ ↦ Ψ(-ζ)` solves it at `(y; s₄, s₃, s₂, s₁)`. -/
theorem p43_isSolution_pi_rotation (hΨ : (p43RHP s₁ s₂ s₃ s₄ (-y)).IsSolution Ψ) :
    (p43RHP s₄ s₃ s₂ s₁ y).IsSolution fun ζ ↦ Ψ (-ζ) := by
  have h1 : (fun ζ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) * Ψ (-ζ) * 1) = fun ζ ↦ Ψ (-ζ) := by
    ext ζ i j; simp
  rw [← h1]
  refine hΨ.comp_neg (R' := p43RHP s₄ s₃ s₂ s₁ y) (fun k ↦ k + 3)
    (fun k ↦ ⟨k + 3, by fin_cases k <;> rfl⟩) (fun _ ↦ neg_zero.symm) p43_dir_neg
    (fun z hz ↦ ?_) (Matrix.one_mul 1)
    (fun k _ ↦ by simpa [p43RHP, p43Data] using p43Jump_pi_rotation k)
    (fun _ ↦ by simp [p43RHP]) (fun z ↦ by simp [p43RHP, p43Gauge_neg_neg])
    (fun _ ↦ by simp [p43RHP]) rfl ?_
  · change z ∈ (p43Data s₄ s₃ s₂ s₁).contourᶜ at hz
    change -z ∈ (p43Data s₁ s₂ s₃ s₄).contourᶜ
    rw [p43Data_contour] at hz ⊢; exact p43_neg_mem hz
  · have ht : Tendsto (fun z : ℂ ↦ -z) (𝓝[offRays piiAngle 0] 0)
        (𝓝[offRays piiAngle 0] 0) := by
      refine Tendsto.inf ?_ (tendsto_principal_principal.2 fun z hz ↦ p43_neg_mem hz)
      simpa using continuous_neg.tendsto (0 : ℂ)
    have hb : Ψ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ) := hΨ.localBehavior
    exact (hb.comp_tendsto ht).congr_left fun z ↦ by simp

/-- **`π`-rotation identity** (Remark 21.5):
`Ψ(-ζ; -y; s₁, s₂, s₃, s₄) = Ψ'(ζ; y; s₄, s₃, s₂, s₁)`. -/
theorem p43_pi_rotation (hΨ : (p43RHP s₁ s₂ s₃ s₄ (-y)).IsSolution Ψ)
    (hΨ' : (p43RHP s₄ s₃ s₂ s₁ y).IsSolution Ψ') (hζ : ζ ∈ offRays piiAngle 0) :
    Ψ (-ζ) = Ψ' ζ :=
  p43_unique (p43_isSolution_pi_rotation hΨ) hΨ' hζ

/-- Verification of the Boussinesq local scaling identities in Remark 21.5:
for `ζ = -(2 √t / (3 √3)) k` and `y = -(√3 x / (2 √t))` (`t > 0`),
`3 y ζ = k x` and `(27 / 4) ζ² = t k²`. -/
theorem p43_boussinesq_scaling {t : ℝ} (ht : 0 < t) (x k : ℂ) :
    let ζ : ℂ := -(2 * (√t : ℝ) / (3 * (√3 : ℝ))) * k
    let y : ℂ := -((√3 : ℝ) * x / (2 * (√t : ℝ)))
    3 * y * ζ = k * x ∧ 27 / 4 * ζ ^ 2 = (t : ℂ) * k ^ 2 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := sqrt_three_sq
  have h3ne : ((√3 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h3; norm_num at h3
  have ht2 : ((√t : ℝ) : ℂ) ^ 2 = (t : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt ht.le]
  have htne : ((√t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
  dsimp only
  constructor
  · field_simp [h3ne, htne]
  · field_simp [h3ne, htne]
    rw [ht2, h3]
    ring

/-! ### Converse of Proposition 21.3: ODE system implies zero-curvature compatibility -/

/-- The threefold-symmetric residue matrix `Ψ₁(φ₁, φ₂, φ₃)` of (21.2.1). -/
noncomputable def p43SymM1 (φ₁ φ₂ φ₃ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![p43w ^ 2 * φ₃, p43w ^ 2 * φ₁, p43w ^ 2 * φ₂;
    p43w * φ₂, p43w * φ₃, p43w * φ₁;
    φ₁, φ₂, φ₃]

/-- **Converse of Proposition 21.3**: if `(φ₁, φ₂)` satisfies the ODE system (21.2.3),
then the Lax matrices `U(ζ, y) = (27/2) ζ Λ² + 3 y Λ + (27/2) [Ψ₁, Λ²]` and
`V(ζ, y) = 3 ζ Λ + 3 [Ψ₁, Λ]` satisfy the zero-curvature compatibility equation
`∂_y U(ζ, y) - ∂_ζ V(ζ, y) + [U(ζ, y), V(ζ, y)] = 0` for all `ζ : ℂ`. -/
theorem p43_compat_of_system {φ₁ φ₂ φ₃ : ℂ → ℂ} {y : ℂ}
    (h1 : HasDerivAt φ₁ (9 * φ₂ y ^ 2 + 2 * I / (√3 : ℝ) * y * φ₁ y) y)
    (h2 : HasDerivAt φ₂ (9 * φ₁ y ^ 2 - 2 * I / (√3 : ℝ) * y * φ₂ y) y) (ζ : ℂ) :
    let U : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun y ζ ↦
      ζ • p43L + y • p43B₁ + (p43SymM1 (φ₁ y) (φ₂ y) (φ₃ y) * p43L -
        p43L * p43SymM1 (φ₁ y) (φ₂ y) (φ₃ y))
    let V : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun y ζ ↦
      ζ • p43B₁ + (p43SymM1 (φ₁ y) (φ₂ y) (φ₃ y) * p43B₁ -
        p43B₁ * p43SymM1 (φ₁ y) (φ₂ y) (φ₃ y))
    HasDerivAt (fun t ↦ U t ζ) (p43B₁ + (V y ζ * U y ζ - U y ζ * V y ζ)) y := by
  intro U V
  set U₀ : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun t ↦
    t • p43B₁ + (p43SymM1 (φ₁ t) (φ₂ t) (φ₃ t) * p43L -
      p43L * p43SymM1 (φ₁ t) (φ₂ t) (φ₃ t))
  set V₀ : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun t ↦
    p43SymM1 (φ₁ t) (φ₂ t) (φ₃ t) * p43B₁ - p43B₁ * p43SymM1 (φ₁ t) (φ₂ t) (φ₃ t)
  have hVU : V y ζ * U y ζ - U y ζ * V y ζ = V₀ y * U₀ y - U₀ y * V₀ y := by
    have hUeq : U y ζ = ζ • p43L + U₀ y := by simp only [U, U₀, add_assoc]
    have hVeq : V y ζ = ζ • p43B₁ + V₀ y := rfl
    have e1 := p43B₁_comm_L
    have e3 : p43B₁ * U₀ y - U₀ y * p43B₁ + (V₀ y * p43L - p43L * V₀ y) = 0 := by
      simp only [U₀, V₀]
      generalize p43B₁ = B at *
      generalize p43L = L at *
      generalize p43SymM1 (φ₁ y) (φ₂ y) (φ₃ y) = M
      calc _ = (M * (B * L) - M * (L * B)) + ((L * B) * M - (B * L) * M) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
            abel
        _ = 0 := by rw [e1]; abel
    rw [hUeq, hVeq]
    generalize p43B₁ = B at *
    generalize p43L = L at *
    generalize U₀ y = W at *
    generalize V₀ y = V' at *
    have e4 : (ζ • B + V') * (ζ • L + W) - (ζ • L + W) * (ζ • B + V') =
        ζ ^ 2 • (B * L - L * B) + ζ • (B * W - W * B + (V' * L - L * V')) +
          (V' * W - W * V') := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_sub, smul_smul, pow_two]
      abel
    rw [e4, e1, e3, sub_self, smul_zero, smul_zero, zero_add, zero_add]
  have hU_shift : (fun t ↦ U t ζ) = fun t ↦ ζ • p43L + U₀ t := by
    ext t i j; simp only [U, U₀, add_assoc]
  rw [hU_shift, hVU]
  refine HasDerivAt.const_add (ζ • p43L) ?_
  have h1' : HasDerivAt φ₁ (9 * φ₂ y ^ 2 + 2 / 3 * (p43w - p43w ^ 2) * y * φ₁ y) y := by
    rwa [IsP43Family.two_I_div] at h1
  have h2' : HasDerivAt φ₂ (9 * φ₁ y ^ 2 - 2 / 3 * (p43w - p43w ^ 2) * y * φ₂ y) y := by
    rwa [IsP43Family.two_I_div] at h2
  have hU₀_e : ∀ t i j, U₀ t i j =
      (if i = j then 3 * t * p43Lam i else 0) +
        27 / 2 * p43SymM1 (φ₁ t) (φ₂ t) (φ₃ t) i j * (p43Lam j ^ 2 - p43Lam i ^ 2) := by
    intro t i j
    simp only [U₀, p43L, p43B₁, p43Λ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.diagonal_pow, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.diagonal_apply, Pi.pow_apply, smul_eq_mul]
    split_ifs <;> ring
  have hV₀_e : ∀ t i j, V₀ t i j =
      3 * p43SymM1 (φ₁ t) (φ₂ t) (φ₃ t) i j * (p43Lam j - p43Lam i) := by
    intro t i j
    simp only [V₀, p43B₁, p43Λ, Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    ring
  refine hasDerivAt_matrix fun i j ↦ ?_
  have hw2 : p43w ^ 2 = -1 - p43w := by linear_combination p43w_sum
  have hw3 : p43w ^ 3 = 1 := p43w_cube
  have hw4 : p43w ^ 4 = p43w := by linear_combination p43w * hw3
  have hw5 : p43w ^ 5 = -1 - p43w := by linear_combination p43w ^ 2 * hw3 + hw2
  have hw6 : p43w ^ 6 = 1 := by linear_combination (p43w ^ 3 + 1) * hw3
  have hw7 : p43w ^ 7 = p43w := by linear_combination p43w * hw6
  have hw8 : p43w ^ 8 = -1 - p43w := by linear_combination p43w ^ 2 * hw6 + hw2
  fin_cases i <;> fin_cases j <;>
    simp [hU₀_e, hV₀_e, p43SymM1, p43B₁, p43Λ, p43Lam, Matrix.mul_apply, Fin.sum_univ_three]
  · exact (((hasDerivAt_id' y).const_mul 3).mul_const p43w).congr_deriv (by ring)
  · refine (((h1'.const_mul (27 / 2 * p43w ^ 2)).mul_const
        ((p43w ^ 2) ^ 2 - p43w ^ 2)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by ring)).congr_deriv ?_
    ring_nf; simp only [hw3, hw4, hw5, hw6, hw7, hw8]; ring
  · refine (((h2'.const_mul (27 / 2 * p43w ^ 2)).mul_const (1 - p43w ^ 2)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by ring)).congr_deriv ?_
    ring_nf; simp only [hw2, hw3, hw4, hw5, hw6, hw7, hw8]; ring
  · refine (((h2'.const_mul (27 / 2 * p43w)).mul_const
        (p43w ^ 2 - (p43w ^ 2) ^ 2)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by ring)).congr_deriv ?_
    ring_nf; simp only [hw2, hw3, hw4, hw5, hw6, hw7]; ring
  · exact (((hasDerivAt_id' y).const_mul 3).mul_const (p43w ^ 2)).congr_deriv (by ring)
  · refine (((h1'.const_mul (27 / 2 * p43w)).mul_const
        (1 - (p43w ^ 2) ^ 2)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by ring)).congr_deriv ?_
    ring_nf; simp only [hw2, hw3, hw4, hw5, hw6, hw7, hw8]; ring
  · refine (((h1'.const_mul (27 / 2)).mul_const (p43w ^ 2 - 1)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by ring)).congr_deriv ?_
    ring_nf; simp only [hw2, hw3, hw4, hw5, hw6]; ring
  · refine (((h2'.const_mul (27 / 2)).mul_const ((p43w ^ 2) ^ 2 - 1)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by ring)).congr_deriv ?_
    ring_nf; simp only [hw2, hw3, hw4, hw5, hw6, hw7]; ring
  · exact ((hasDerivAt_id' y).const_mul 3).congr_deriv (by ring)

end RiemannHilbert
