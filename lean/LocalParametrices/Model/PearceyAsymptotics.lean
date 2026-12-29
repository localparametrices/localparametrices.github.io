module

public import LocalParametrices.Model.Pearcey

/-!
# Chapter 15: the asymptotics of the Pearcey parametrix

* `pearcey_corner`, `pearcey_line`: the expansion of the integrals in terms of `arg ζ`.
* `pearceyEntry`: the expansion of each entry in each sector.
* `pearceyPsi_isBigO_atInfinity`: `Ψ = (1 + M₁ / ζ + O(ζ⁻²)) P₀ L̂± D±`.
* `pearceyPsi_isSolution`, `pearcey_unique`, `pearcey_det_eq_one`: existence, uniqueness and the
  determinant.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

/-! ### The saddle points -/

/-- The cube root `ζ ^ (1 / 3)`. -/
noncomputable def cbrt (ζ : ℂ) : ℂ := ζ ^ (1 / 3 : ℂ)

theorem cbrt_pow_three (ζ : ℂ) : cbrt ζ ^ 3 = ζ := by
  rw [cbrt, ← cpow_nat_mul]; norm_num

theorem norm_cbrt (ζ : ℂ) : ‖cbrt ζ‖ ^ 3 = ‖ζ‖ := by rw [← norm_pow, cbrt_pow_three]

theorem cbrt_eq {ζ : ℂ} (h : ζ ≠ 0) : cbrt ζ = ‖cbrt ζ‖ * exp ((arg ζ / 3 : ℝ) * I) := by
  have e : cbrt ζ = exp (Real.log ‖ζ‖ / 3 : ℝ) * exp ((arg ζ / 3 : ℝ) * I) := by
    rw [cbrt, cpow_def_of_ne_zero h, ← exp_add, Complex.log]
    congr 1; push_cast; ring
  have e2 : ‖cbrt ζ‖ = Real.exp (Real.log ‖ζ‖ / 3) := by
    rw [e, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_exp, ofReal_re]
  rw [e2, ofReal_exp]; exact e

theorem le_norm_cbrt {R : ℝ} {ζ : ℂ} (h : R ^ 3 ≤ ‖ζ‖) : R ≤ ‖cbrt ζ‖ := by
  rw [← norm_cbrt] at h
  exact le_of_pow_le_pow_left₀ three_ne_zero (norm_nonneg _) h

/-- The saddle point `-i w ζ ^ (1 / 3)`, where `w ^ 3 = 1`. -/
noncomputable def pearceySaddle (w ζ : ℂ) : ℂ := -I * w * cbrt ζ

theorem pearceySaddle_pow_three {w : ℂ} (hw : w ^ 3 = 1) (ζ : ℂ) :
    pearceySaddle w ζ ^ 3 = I * ζ := by
  have := cbrt_pow_three ζ
  rw [pearceySaddle]
  linear_combination (-I ^ 3 * cbrt ζ ^ 3) * hw - I ^ 3 * this - I * ζ * I_sq

theorem norm_pearceySaddle {w : ℂ} (hw : ‖w‖ = 1) (ζ : ℂ) : ‖pearceySaddle w ζ‖ = ‖cbrt ζ‖ := by
  rw [pearceySaddle, norm_mul, norm_mul, norm_neg, norm_I, hw, one_mul, one_mul]

theorem pearceySaddle_eq {w u ζ : ℂ} {β : ℝ} (h : -I * w = exp (β * I) * u) (hζ : ζ ≠ 0) :
    pearceySaddle w ζ = ‖cbrt ζ‖ * exp ((arg ζ / 3 + β : ℝ) * I) * u := by
  rw [pearceySaddle, h]
  conv_lhs => rw [cbrt_eq hζ]
  rw [ofReal_add, add_mul, exp_add]; ring

theorem re_polar (r α : ℝ) : ((r : ℂ) * exp ((α : ℝ) * I)).re = r * Real.cos α := by
  rw [re_ofReal_mul, exp_ofReal_mul_I_re]

theorem im_polar (r α : ℝ) : ((r : ℂ) * exp ((α : ℝ) * I)).im = r * Real.sin α := by
  rw [im_ofReal_mul, exp_ofReal_mul_I_im]

/-- The estimate `f = W + O(ζ ^ (-8 / 3)) W`, for `arg ζ` in an interval. -/
def PearceyEstimate (m : ℕ) (ρ w : ℂ) (S : Set ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ ζ : ℂ, R ≤ ‖ζ‖ → arg ζ ∈ S →
    ‖f ζ - quarticW m ρ (pearceySaddle w ζ)‖ ≤
      C * (‖quarticLead m ρ (pearceySaddle w ζ)‖ * ‖(pearceySaddle w ζ ^ 2)⁻¹‖ ^ 4)

theorem pearcey_corner {m : ℕ} (hm : m ≤ 2) (ρ : ℂ) {w u : ℂ} {β : ℝ} (hw : w ^ 3 = 1)
    (hu : u ^ 4 = 1) (hu1 : ‖u‖ = 1) (h : -I * w = exp (β * I) * u) {S : Set ℝ}
    (hS : ∀ θ ∈ S, π / 12 ≤ θ / 3 + β ∧ θ / 3 + β ≤ 5 * π / 12) :
    PearceyEstimate m ρ w S fun ζ ↦
      u ^ 2 * (quarticAxis m ρ (I * ζ) u - quarticAxis m ρ (I * ζ) (I * u)) := by
  obtain ⟨C, R, hC, hR, H⟩ := quarticAxis_corner hm ρ
  refine ⟨C, R ^ 3, hC, one_le_pow₀ hR, fun ζ hζ hθ ↦ ?_⟩
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hζ)
  have h1 := le_norm_cbrt hζ
  have hr : 0 < ‖cbrt ζ‖ := by linarith
  obtain ⟨a1, a2⟩ := hS _ hθ
  have e := pearceySaddle_eq h hζ0
  have e3 := pearceySaddle_pow_three hw ζ
  set α := arg ζ / 3 + β
  have hπ := Real.pi_pos
  have c1 : √3 / 2 ≤ Real.cos (α - π / 4) := by
    rw [← Real.cos_pi_div_six, ← Real.cos_abs (α - π / 4)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ?_)
    constructor <;> linarith
  have c2 : 3 / 2 ≤ (Real.cos α + Real.sin α) ^ 2 := by
    have q1 : Real.cos (α - π / 4) = √2 / 2 * (Real.cos α + Real.sin α) := by
      rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
    have q2 := pow_le_pow_left₀ (by positivity) c1 2
    rw [q1, mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at q2
    linarith
  have c3 := Real.sin_sq_add_cos_sq α
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have b1 : Real.sin α ≤ 4 * Real.cos α := by nlinarith
  have b2 : Real.cos α ≤ 4 * Real.sin α := by nlinarith
  have := H (‖cbrt ζ‖ * exp ((α : ℝ) * I)) u
    (by rwa [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm]) hu hu1
    (by rw [re_polar]; positivity) (by rw [re_polar, im_polar]; nlinarith)
    (by rw [re_polar, im_polar]; nlinarith)
  rwa [← e, e3] at this

theorem pearcey_line {m : ℕ} (hm : m ≤ 2) (ρ : ℂ) {w u : ℂ} {β : ℝ} (hw : w ^ 3 = 1)
    (hu : u ^ 4 = 1) (hu1 : ‖u‖ = 1) (h : -I * w = exp (β * I) * u) {S : Set ℝ}
    (hS : ∀ θ ∈ S, -(π / 12) ≤ θ / 3 + β ∧ θ / 3 + β ≤ π / 12) :
    PearceyEstimate m ρ w S fun ζ ↦
      u ^ 2 * (quarticAxis m ρ (I * ζ) u - quarticAxis m ρ (I * ζ) (-u)) := by
  obtain ⟨C, R, hC, hR, H⟩ := quarticAxis_line hm ρ
  refine ⟨C, R ^ 3, hC, one_le_pow₀ hR, fun ζ hζ hθ ↦ ?_⟩
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hζ)
  have h1 := le_norm_cbrt hζ
  have hr : 0 < ‖cbrt ζ‖ := by linarith
  obtain ⟨a1, a2⟩ := hS _ hθ
  have e := pearceySaddle_eq h hζ0
  have e3 := pearceySaddle_pow_three hw ζ
  set α := arg ζ / 3 + β
  have hπ := Real.pi_pos
  have c1 : √3 / 2 ≤ Real.cos (2 * α) := by
    rw [← Real.cos_pi_div_six, ← Real.cos_abs (2 * α)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ?_)
    constructor <;> linarith
  have hs1 : 17 / 10 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [Real.cos_two_mul] at c1
  have c3 := Real.sin_sq_add_cos_sq α
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have b1 : 36 * Real.sin α ^ 2 ≤ 10 * Real.cos α ^ 2 := by nlinarith
  have := H (‖cbrt ζ‖ * exp ((α : ℝ) * I)) u
    (by rwa [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm]) hu hu1
    (by rw [re_polar]; positivity) (by
      rw [re_polar, im_polar, mul_pow, mul_pow]
      have := mul_le_mul_of_nonneg_left b1 (sq_nonneg ‖cbrt ζ‖)
      linarith)
  rwa [← e, e3] at this

/-! ### The expansion in each sector -/

/-- The powers of `ω` belonging to the three columns, in the upper and in the lower half-plane. -/
noncomputable def pearceyW (k : Fin 6) : Fin 3 → ℂ :=
  if k < 3 then ![cubeRoot, cubeRoot ^ 2, 1] else ![cubeRoot ^ 2, cubeRoot, 1]

/-- The signs of the columns of `L̂±`. -/
def pearceyEps (k : Fin 6) : Fin 3 → ℂ := if k < 3 then ![1, 1, 1] else ![-1, 1, 1]

theorem exp_pi_div_six : exp ((π / 6 : ℝ) * I) = √3 / 2 + I / 2 := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast; ring

theorem exp_neg_pi_div_six : exp ((-(π / 6) : ℝ) * I) = √3 / 2 - I / 2 := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  push_cast; ring

theorem exp_pi_div_three : exp ((π / 3 : ℝ) * I) = 1 / 2 + √3 / 2 * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

theorem exp_neg_pi_div_three : exp ((-(π / 3) : ℝ) * I) = 1 / 2 - √3 / 2 * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast; ring

theorem cubeRoot_sq_eq : cubeRoot ^ 2 = -1 / 2 - √3 / 2 * I := by
  linear_combination cubeRoot_sq_add - cubeRoot_eq

theorem saddle_one_neg_I : -I * 1 = exp ((0 : ℝ) * I) * -I := by simp

theorem saddle_one_neg_one : -I * 1 = exp ((π / 2 : ℝ) * I) * -1 := by
  push_cast; rw [exp_pi_div_two_mul_I]; ring

theorem saddle_omega_one : -I * cubeRoot = exp ((π / 6 : ℝ) * I) * 1 := by
  rw [exp_pi_div_six, cubeRoot_eq]; linear_combination -(√3 / 2 : ℂ) * I_sq

theorem saddle_omega_I : -I * cubeRoot = exp ((-(π / 3) : ℝ) * I) * I := by
  rw [exp_neg_pi_div_three, cubeRoot_eq]; ring

theorem saddle_omega_neg_I : -I * cubeRoot = exp ((2 * π / 3 : ℝ) * I) * -I := by
  rw [cubeRoot_eq_exp]; ring

theorem saddle_omega_sq_neg_one : -I * cubeRoot ^ 2 = exp ((-(π / 6) : ℝ) * I) * -1 := by
  rw [exp_neg_pi_div_six, cubeRoot_sq_eq]; linear_combination (√3 / 2 : ℂ) * I_sq

theorem saddle_omega_sq_I : -I * cubeRoot ^ 2 = exp ((π / 3 : ℝ) * I) * I := by
  rw [exp_pi_div_three, cubeRoot_sq_eq]; ring

theorem cubeRoot_sq_pow_three : (cubeRoot ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, cubeRoot_pow_three, one_pow]

theorem PearceyEstimate.congr {m : ℕ} {ρ w : ℂ} {S : Set ℝ} {f g : ℂ → ℂ}
    (h : PearceyEstimate m ρ w S f) (hfg : ∀ ζ, g ζ = f ζ) : PearceyEstimate m ρ w S g := by
  rwa [funext hfg]

/-- **The expansion of each entry in each sector.** -/
theorem pearceyEntry {m : ℕ} (hm : m ≤ 2) (ρ : ℂ) (k : Fin 6) (j : Fin 3) :
    PearceyEstimate m ρ (pearceyW k j) (Ioo (sectorLo pearceyAngle k) (pearceyAngle k)) fun ζ ↦
      pearceyEps k j * (-I) ^ m * (pearceySign k j * pearceyD m (pearceyIdx k j) ρ ζ) := by
  have hπ := Real.pi_pos
  have hI : (-I) ^ m * I ^ m = 1 := by rw [← mul_pow]; simp
  have pI : I ^ 4 = 1 := I_pow_four
  have pI' : (-I) ^ 4 = 1 := by rw [Even.neg_pow (by decide), pI]
  have p1' : (-1 : ℂ) ^ 4 = 1 := by norm_num
  have n1' : ‖(-1 : ℂ)‖ = 1 := by simp
  have nI' : ‖-I‖ = 1 := by simp
  have fin : ∀ (ε σ X Y : ℂ), ε * (-I) ^ m * (σ * (I ^ m * (X - Y))) = ε * σ * (X - Y) :=
    fun ε σ X Y ↦ by linear_combination ε * σ * (X - Y) * hI
  have e1 : I * -I = 1 := by simp
  have e2 : I * I = -1 := by simp
  have e3 : I * -1 = -I := by simp
  fin_cases k <;> fin_cases j
  · refine (pearcey_corner hm ρ cubeRoot_pow_three pI' nI' saddle_omega_neg_I
      (S := Ioo (-π) (-(3 * π / 4))) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_line hm ρ cubeRoot_sq_pow_three pI norm_I saddle_omega_sq_I
      (S := Ioo (-π) (-(3 * π / 4))) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_corner hm ρ (one_pow 3) p1' n1' saddle_one_neg_one
      (S := Ioo (-π) (-(3 * π / 4))) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_line hm ρ cubeRoot_pow_three (one_pow 4) norm_one saddle_omega_one
      (S := Ioo (-(3 * π / 4)) (-(π / 4))) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_corner hm ρ cubeRoot_sq_pow_three pI norm_I saddle_omega_sq_I
      (S := Ioo (-(3 * π / 4)) (-(π / 4))) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_corner hm ρ (one_pow 3) p1' n1' saddle_one_neg_one
      (S := Ioo (-(3 * π / 4)) (-(π / 4))) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_corner hm ρ cubeRoot_pow_three (one_pow 4) norm_one saddle_omega_one
      (S := Ioo (-(π / 4)) (0)) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_corner hm ρ cubeRoot_sq_pow_three pI norm_I saddle_omega_sq_I
      (S := Ioo (-(π / 4)) (0)) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_line hm ρ (one_pow 3) pI' nI' saddle_one_neg_I
      (S := Ioo (-(π / 4)) (0)) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_corner hm ρ cubeRoot_sq_pow_three pI norm_I saddle_omega_sq_I
      (S := Ioo (0) (π / 4)) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_corner hm ρ cubeRoot_pow_three (one_pow 4) norm_one saddle_omega_one
      (S := Ioo (0) (π / 4)) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_line hm ρ (one_pow 3) pI' nI' saddle_one_neg_I
      (S := Ioo (0) (π / 4)) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_line hm ρ cubeRoot_sq_pow_three p1' n1' saddle_omega_sq_neg_one
      (S := Ioo (π / 4) (3 * π / 4)) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_corner hm ρ cubeRoot_pow_three (one_pow 4) norm_one saddle_omega_one
      (S := Ioo (π / 4) (3 * π / 4)) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_corner hm ρ (one_pow 3) pI' nI' saddle_one_neg_I
      (S := Ioo (π / 4) (3 * π / 4)) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_corner hm ρ cubeRoot_sq_pow_three p1' n1' saddle_omega_sq_neg_one
      (S := Ioo (3 * π / 4) (π)) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_line hm ρ cubeRoot_pow_three pI norm_I saddle_omega_I
      (S := Ioo (3 * π / 4) (π)) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]
  · refine (pearcey_corner hm ρ (one_pow 3) pI' nI' saddle_one_neg_I
      (S := Ioo (3 * π / 4) (π)) fun θ h ↦ ?_).congr fun ζ ↦ ?_
    · constructor <;> linarith [h.1, h.2]
    · rw [pearceyD, fin]
      simp [pearceyEps, pearceySign, pearceyIdx, pearceyEnd, pearceyStart]

/-! ### The algebra of the expansion -/

/-- The coefficient of `1 / ζ ^ 2`. -/
noncomputable def pearceyM2 (ρ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![ρ ^ 9 / 944784 - ρ ^ 7 / 11664 + ρ ^ 5 / 3888 + 125 * ρ ^ 3 / 3888 - 5 * ρ / 72, 0,
      ρ ^ 6 / 5832 - ρ ^ 4 / 162 - ρ ^ 2 / 72 + 7 / 36;
    0, ρ ^ 9 / 944784 - ρ ^ 7 / 34992 - 7 * ρ ^ 5 / 3888 + 35 * ρ ^ 3 / 3888 + 35 * ρ / 216, 0;
    -ρ ^ 12 / 51018336 + ρ ^ 10 / 944784 + ρ ^ 8 / 26244 - 19 * ρ ^ 6 / 26244 -
        115 * ρ ^ 4 / 7776 + 5 * ρ ^ 2 / 144, 0,
      -ρ ^ 9 / 472392 + ρ ^ 7 / 17496 + ρ ^ 5 / 648 - 5 * ρ ^ 3 / 216 - 5 * ρ / 54]

/-- A column of `P₀ L̂±`, up to a factor. -/
noncomputable def pearceyCol (w t : ℂ) : Fin 3 → ℂ := ![w ^ 2 / t, 1, w * t]

/-- The exponent at a saddle point. -/
noncomputable def pearceyExp (ρ w t : ℂ) : ℂ := exp (3 / 4 * w * t ^ 4 + ρ / 2 * w ^ 2 * t ^ 2)

/-- The scalar factor of the solution. -/
noncomputable def pearceyScale (ρ : ℂ) : ℂ := -(exp (-ρ ^ 2 / 6) / √(2 * π))

theorem quarticLead_saddle (m : ℕ) (ρ w ζ : ℂ) (hw : w ^ 3 = 1) :
    quarticLead m ρ (pearceySaddle w ζ) =
      pearceySaddle w ζ ^ m / pearceySaddle w ζ * pearceyExp ρ w (cbrt ζ) := by
  rw [quarticLead, pearceyExp]
  congr 2
  rw [pearceySaddle]
  linear_combination 3 / 4 * w * cbrt ζ ^ 4 * hw + (3 / 4 * w ^ 4 * cbrt ζ ^ 4 * (I ^ 2 - 1) -
    ρ / 2 * w ^ 2 * cbrt ζ ^ 2) * I_sq

theorem pearceyScale_mul (ρ : ℂ) :
    pearceyScale ρ * (√(2 * π / 3) * exp (ρ ^ 2 / 6)) = (I * √3)⁻¹ * -I := by
  have h1 : (√(2 * π / 3) : ℂ) = √(2 * π) / √3 := by
    rw [Real.sqrt_div (by positivity)]; push_cast; rfl
  have h2 : (√(2 * π) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have h3 := sqrt_three_ne_zero
  have h4 : exp (-ρ ^ 2 / 6) * exp (ρ ^ 2 / 6) = 1 := by
    rw [← exp_add, show -ρ ^ 2 / 6 + ρ ^ 2 / 6 = 0 by ring, exp_zero]
  rw [pearceyScale, h1]
  generalize exp (-ρ ^ 2 / 6) = a at *
  generalize exp (ρ ^ 2 / 6) = b at *
  have hI := I_ne_zero
  field_simp
  linear_combination -h4

theorem pearcey_leading (m : ℕ) (ρ : ℂ) {w ζ : ℂ} (hw : w ^ 3 = 1) (hζ : ζ ≠ 0) :
    pearceyScale ρ * (I ^ m * quarticW m ρ (pearceySaddle w ζ)) =
      (I * √3)⁻¹ * pearceyExp ρ w (cbrt ζ) * ((w * cbrt ζ) ^ m * (w ^ 2 / cbrt ζ) *
        quarticG m ρ (-(w / cbrt ζ ^ 2))) := by
  have ht : cbrt ζ ≠ 0 := by
    intro h; apply hζ; rw [← cbrt_pow_three ζ, h]; norm_num
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have e1 : (pearceySaddle w ζ ^ 2)⁻¹ = -(w / cbrt ζ ^ 2) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [pearceySaddle]; field_simp
    linear_combination hw - w ^ 3 * I_sq
  have e2 : I ^ m * pearceySaddle w ζ ^ m = (w * cbrt ζ) ^ m := by
    rw [← mul_pow, pearceySaddle]; congr 1; linear_combination -(w * cbrt ζ) * I_sq
  have e3 : -I / pearceySaddle w ζ = w ^ 2 / cbrt ζ := by
    have := I_ne_zero
    rw [pearceySaddle]; field_simp; linear_combination -hw
  have e4 := pearceyScale_mul ρ
  rw [quarticW, quarticLead_saddle m ρ w ζ hw, e1, ← e2, ← e3]
  linear_combination I ^ m * (pearceySaddle w ζ ^ m / pearceySaddle w ζ *
    pearceyExp ρ w (cbrt ζ)) * quarticG m ρ (-(w / cbrt ζ ^ 2)) * e4

/-- The three rows of the expansion. -/
theorem pearcey_rows (ρ : ℂ) {w t : ℂ} (hw : w ^ 3 = 1) (ht : t ≠ 0) (m : Fin 3) :
    (((pearceyC0 ρ)⁻¹).mulVec fun i : Fin 3 ↦
      (w * t) ^ (i : ℕ) * (w ^ 2 / t) * quarticG (i : ℕ) ρ (-(w / t ^ 2))) m =
    ((1 + (t ^ 3)⁻¹ • pearceyM1 ρ + ((t ^ 3)⁻¹ ^ 2) • pearceyM2 ρ).mulVec (pearceyCol w t)) m := by
  rw [pearceyC0_inv]
  have w4 : w ^ 4 = w := by linear_combination w * hw
  have w5 : w ^ 5 = w ^ 2 := by linear_combination w ^ 2 * hw
  have w6 : w ^ 6 = 1 := by linear_combination (w ^ 3 + 1) * hw
  have w7 : w ^ 7 = w := by linear_combination (w ^ 4 + w) * hw
  fin_cases m <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, pearceyM1, pearceyM2, pearceyCol,
      quarticG, quarticG1, quarticG2, quarticG3, pearceyC, Matrix.one_apply] <;>
    field_simp <;> ring_nf <;> simp only [hw, w4, w5, w6, w7] <;> ring

/-! ### The right factor -/

theorem cbrt_ne_zero {ζ : ℂ} (h : ζ ≠ 0) : cbrt ζ ≠ 0 := by
  intro h'; apply h; rw [← cbrt_pow_three ζ, h']; norm_num

theorem cbrt_inv (ζ : ℂ) : ζ ^ (-1 / 3 : ℂ) = (cbrt ζ)⁻¹ := by
  rw [cbrt, ← cpow_neg]; norm_num

theorem cbrt_pow_four (ζ : ℂ) : ζ ^ (4 / 3 : ℂ) = cbrt ζ ^ 4 := by
  rw [cbrt, ← cpow_nat_mul]; norm_num

theorem cbrt_sq (ζ : ℂ) : ζ ^ (2 / 3 : ℂ) = cbrt ζ ^ 2 := by
  rw [cbrt, ← cpow_nat_mul]; norm_num

theorem exp_pearceyPhase (ρ ζ : ℂ) : exp (pearceyPhase 1 ρ ζ) =
      pearceyExp ρ (cubeRoot ^ 2) (cbrt ζ) ∧
    exp (pearceyPhase 2 ρ ζ) = pearceyExp ρ cubeRoot (cbrt ζ) ∧
    exp (pearceyPhase 3 ρ ζ) = pearceyExp ρ 1 (cbrt ζ) := by
  have h := cubeRoot_pow_three
  refine ⟨?_, ?_, ?_⟩ <;> rw [pearceyPhase, pearceyExp, cbrt_pow_four, cbrt_sq] <;> congr 1
  · linear_combination -(ρ / 2 * cubeRoot * cbrt ζ ^ 2) * h
  · linear_combination (3 / 4 * cubeRoot * cbrt ζ ^ 4) * h
  · linear_combination (3 / 4 * (cubeRoot ^ 3 + 1) * cbrt ζ ^ 4 + ρ / 2 * cbrt ζ ^ 2) * h

theorem pearceyW_pow (k : Fin 6) (j : Fin 3) : pearceyW k j ^ 3 = 1 := by
  rw [pearceyW]
  split_ifs <;> fin_cases j <;> simp [cubeRoot_pow_three, cubeRoot_sq_pow_three]

theorem norm_pearceyW (k : Fin 6) (j : Fin 3) : ‖pearceyW k j‖ = 1 := by
  rw [pearceyW]
  split_ifs <;> fin_cases j <;> simp [norm_cubeRoot]

/-- The sign of the imaginary part in the sectors. -/
theorem pearcey_im_pos {k : Fin 6} {ζ : ℂ}
    (h : arg ζ ∈ Ioo (sectorLo pearceyAngle k) (pearceyAngle k)) : 0 < ζ.im ↔ ¬k < 3 := by
  have hπ := Real.pi_pos
  have up : 0 < arg ζ → arg ζ < π → 0 < ζ.im := fun h1 h2 ↦ by
    have h3 : 0 < Real.sin (arg ζ) := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [sin_arg] at h3
    by_contra h4
    exact absurd h3 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h4) (norm_nonneg _)))
  have down : arg ζ < 0 → ¬0 < ζ.im := fun h1 ↦ not_lt.2 (arg_neg_iff.1 h1).le
  obtain ⟨h1, h2⟩ := h
  fin_cases k
  · change arg ζ < -(3 * π / 4) at h2
    simpa using not_lt.1 (down (by linarith))
  · change arg ζ < -(π / 4) at h2
    simpa using not_lt.1 (down (by linarith))
  · change arg ζ < 0 at h2
    simpa using not_lt.1 (down (by linarith))
  · change 0 < arg ζ at h1; change arg ζ < π / 4 at h2
    simpa using up h1 (by linarith)
  · change π / 4 < arg ζ at h1; change arg ζ < 3 * π / 4 at h2
    simpa using up (by linarith) (by linarith)
  · change 3 * π / 4 < arg ζ at h1; change arg ζ < π at h2
    simpa using up (by linarith) h2

theorem pearceyRight_apply (ρ : ℂ) {k : Fin 6} {ζ : ℂ}
    (h : arg ζ ∈ Ioo (sectorLo pearceyAngle k) (pearceyAngle k)) (m j : Fin 3) :
    pearceyRight ρ ζ m j = (I * √3)⁻¹ * pearceyExp ρ (pearceyW k j) (cbrt ζ) *
      (pearceyEps k j * pearceyCol (pearceyW k j) (cbrt ζ) m) := by
  obtain ⟨h1, h2, h3⟩ := exp_pearceyPhase ρ ζ
  have hw := cubeRoot_pow_three
  have w4 : (cubeRoot ^ 2) ^ 2 = cubeRoot := by linear_combination cubeRoot * hw
  rw [pearceyRight, h1, h2, h3, pearceyP0, cbrt_inv, ← cbrt]
  by_cases hk : k < 3
  · rw [ite_eq_right (mt (pearcey_im_pos h).1 (not_not.2 hk)), pearceyW, pearceyEps,
      ite_eq_left hk, ite_eq_left hk, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases m <;> fin_cases j <;> simp [pearceyLm, pearceyCol, w4] <;> ring
  · rw [ite_eq_left ((pearcey_im_pos h).2 hk), pearceyW, pearceyEps,
      ite_eq_right hk, ite_eq_right hk, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases m <;> fin_cases j <;> simp [pearceyLp, pearceyCol, w4] <;> ring

/-! ### The asymptotics of the solution -/

theorem exists_norm_matrix_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Matrix (Fin 3) (Fin 3) ℂ) (b : ℝ),
    (∀ i j, ‖A i j‖ ≤ b) → ‖A‖ ≤ K * b := by
  refine ⟨∑ i : Fin 3, ∑ j : Fin 3, ‖Matrix.single i j (1 : ℂ)‖, by positivity, fun A b h ↦ ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [show Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) by simp, norm_smul,
    mul_comm]
  gcongr
  exact h i j

/-- The error of one entry of the Wronskian matrix. -/
theorem pearceyPhi_estimate (ρ : ℂ) (k : Fin 6) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ ζ : ℂ, R ≤ ‖ζ‖ →
    arg ζ ∈ Ioo (sectorLo pearceyAngle k) (pearceyAngle k) → ∀ m j : Fin 3,
      ‖pearceyScale ρ * pearceyPhi k ρ ζ m j - pearceyEps k j * ((I * √3)⁻¹ *
        pearceyExp ρ (pearceyW k j) (cbrt ζ) * ((pearceyW k j * cbrt ζ) ^ (m : ℕ) *
          (pearceyW k j ^ 2 / cbrt ζ) *
            quarticG (m : ℕ) ρ (-(pearceyW k j / cbrt ζ ^ 2))))‖ ≤
      C * (‖pearceyExp ρ (pearceyW k j) (cbrt ζ)‖ * (‖cbrt ζ‖ ^ 7)⁻¹) := by
  have h1 : ∀ m j : Fin 3, ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ ζ : ℂ, R ≤ ‖ζ‖ →
    arg ζ ∈ Ioo (sectorLo pearceyAngle k) (pearceyAngle k) →
      ‖pearceyScale ρ * pearceyPhi k ρ ζ m j - pearceyEps k j * ((I * √3)⁻¹ *
        pearceyExp ρ (pearceyW k j) (cbrt ζ) * ((pearceyW k j * cbrt ζ) ^ (m : ℕ) *
          (pearceyW k j ^ 2 / cbrt ζ) *
            quarticG (m : ℕ) ρ (-(pearceyW k j / cbrt ζ ^ 2))))‖ ≤
      C * (‖pearceyExp ρ (pearceyW k j) (cbrt ζ)‖ * (‖cbrt ζ‖ ^ 7)⁻¹) := by
    intro m j
    obtain ⟨C, R, hC, hR, H⟩ := pearceyEntry (m := m) (by omega) ρ k j
    refine ⟨‖pearceyScale ρ‖ * C, R, by positivity, hR, fun ζ hζ hθ ↦ ?_⟩
    have h2 := H ζ hζ hθ
    have hζ1 : 1 ≤ ‖ζ‖ := hR.trans hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    have ht : 1 ≤ ‖cbrt ζ‖ := le_norm_cbrt (by simpa using hζ1)
    have hw := pearceyW_pow k j
    have heps : pearceyEps k j * pearceyEps k j = 1 := by
      rw [pearceyEps]; split_ifs <;> fin_cases j <;> simp
    have hepsn : ‖pearceyEps k j‖ = 1 := by
      rw [pearceyEps]; split_ifs <;> fin_cases j <;> simp
    have hI : (-I) ^ (m : ℕ) * I ^ (m : ℕ) = 1 := by rw [← mul_pow]; simp
    rw [← pearcey_leading m ρ hw hζ0]
    have e : pearceyScale ρ * pearceyPhi k ρ ζ m j - pearceyEps k j * (pearceyScale ρ *
        (I ^ (m : ℕ) * quarticW m ρ (pearceySaddle (pearceyW k j) ζ))) =
        pearceyScale ρ * (pearceyEps k j * I ^ (m : ℕ) * (pearceyEps k j * (-I) ^ (m : ℕ) *
          (pearceySign k j * pearceyD m (pearceyIdx k j) ρ ζ) -
            quarticW m ρ (pearceySaddle (pearceyW k j) ζ))) := by
      rw [pearceyPhi, Matrix.of_apply]
      linear_combination -(pearceyScale ρ * (pearceySign k j * pearceyD m (pearceyIdx k j) ρ ζ)) *
        ((-I) ^ (m : ℕ) * I ^ (m : ℕ) * heps + hI)
    rw [e, norm_mul, norm_mul, norm_mul, hepsn, norm_pow, norm_I, one_pow, one_mul, one_mul,
      mul_assoc ‖pearceyScale ρ‖]
    refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left ?_ hC))
      (norm_nonneg (pearceyScale ρ))
    rw [quarticLead_saddle _ _ _ _ hw, norm_mul, norm_div, norm_pow, norm_inv, norm_pow,
      norm_pearceySaddle (norm_pearceyW k j)]
    have h7 : ‖cbrt ζ‖ ^ (m : ℕ) / ‖cbrt ζ‖ * (‖cbrt ζ‖ ^ 2)⁻¹ ^ 4 ≤ (‖cbrt ζ‖ ^ 7)⁻¹ := by
      have h8 : ‖cbrt ζ‖ ^ (m : ℕ) ≤ ‖cbrt ζ‖ ^ 2 := pow_le_pow_right₀ ht (by omega)
      have h9 : (0 : ℝ) < ‖cbrt ζ‖ := by linarith
      calc _ ≤ ‖cbrt ζ‖ ^ 2 / ‖cbrt ζ‖ * (‖cbrt ζ‖ ^ 2)⁻¹ ^ 4 := by gcongr
        _ = _ := by field_simp
    calc _ = ‖pearceyExp ρ (pearceyW k j) (cbrt ζ)‖ *
          (‖cbrt ζ‖ ^ (m : ℕ) / ‖cbrt ζ‖ * (‖cbrt ζ‖ ^ 2)⁻¹ ^ 4) := by ring
      _ ≤ _ := by gcongr
  choose C R hC hR H using h1
  refine ⟨∑ m, ∑ j, C m j, ∑ m, ∑ j, R m j, ?_, ?_, fun ζ hζ hθ m j ↦ ?_⟩
  · exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦ hC m j
  · have h2 : ∀ m, 0 ≤ ∑ j, R m j := fun m ↦
      Finset.sum_nonneg fun j _ ↦ zero_le_one.trans (hR m j)
    calc (1 : ℝ) ≤ R 0 0 := hR 0 0
      _ ≤ ∑ j, R 0 j := Finset.single_le_sum (f := R 0)
        (fun j _ ↦ zero_le_one.trans (hR 0 j)) (Finset.mem_univ 0)
      _ ≤ _ := Finset.single_le_sum (f := fun m ↦ ∑ j, R m j) (fun m _ ↦ h2 m) (Finset.mem_univ 0)
  · have h2 : R m j ≤ ∑ m, ∑ j, R m j :=
      (Finset.single_le_sum (f := R m) (fun j _ ↦ zero_le_one.trans (hR m j))
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun m ↦ ∑ j, R m j)
          (fun m _ ↦ Finset.sum_nonneg fun j _ ↦ zero_le_one.trans (hR m j)) (Finset.mem_univ m))
    have h3 : C m j ≤ ∑ m, ∑ j, C m j :=
      (Finset.single_le_sum (f := C m) (fun j _ ↦ hC m j)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun m ↦ ∑ j, C m j)
          (fun m _ ↦ Finset.sum_nonneg fun j _ ↦ hC m j) (Finset.mem_univ m))
    refine (H m j ζ (h2.trans hζ) hθ).trans ?_
    gcongr

/-- The constant matrix `L̂±` in each sector. -/
noncomputable def pearceyL (k : Fin 6) : Matrix (Fin 3) (Fin 3) ℂ :=
  if k < 3 then pearceyLm else pearceyLp

theorem det_pearceyL (k : Fin 6) : (pearceyL k).det = 1 := by
  rw [pearceyL]; split_ifs
  exacts [det_pearceyLm, det_pearceyLp]

theorem pearceyRight_eq (ρ : ℂ) {k : Fin 6} {ζ : ℂ}
    (h : arg ζ ∈ Ioo (sectorLo pearceyAngle k) (pearceyAngle k)) :
    pearceyRight ρ ζ = pearceyP0 ζ * pearceyL k *
      Matrix.diagonal fun j ↦ pearceyExp ρ (pearceyW k j) (cbrt ζ) := by
  obtain ⟨h1, h2, h3⟩ := exp_pearceyPhase ρ ζ
  rw [pearceyRight, h1, h2, h3, pearceyL]
  by_cases hk : k < 3
  · rw [ite_eq_right (mt (pearcey_im_pos h).1 (not_not.2 hk)), ite_eq_left hk]
    congr 2; funext j
    rw [pearceyW, ite_eq_left hk]; fin_cases j <;> rfl
  · rw [ite_eq_left ((pearcey_im_pos h).2 hk), ite_eq_right hk]
    congr 2; funext j
    rw [pearceyW, ite_eq_right hk]; fin_cases j <;> rfl

theorem pearceyP0_inv {ζ : ℂ} (h : ζ ≠ 0) :
    (pearceyP0 ζ)⁻¹ = Matrix.diagonal ![cbrt ζ, 1, (cbrt ζ)⁻¹] := by
  have ht := cbrt_ne_zero h
  refine Matrix.inv_eq_right_inv ?_
  rw [pearceyP0, cbrt_inv, ← cbrt, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j
  fin_cases j <;> simp [ht]

/-- **The expansion up to the order `ζ ^ (-2)`**, in each sector. -/
theorem pearceyPiece_estimate (ρ : ℂ) (k : Fin 6) : ∃ C R : ℝ, 1 ≤ R ∧ ∀ ζ : ℂ, R ≤ ‖ζ‖ →
    arg ζ ∈ Ioo (sectorLo pearceyAngle k) (pearceyAngle k) →
      ‖pearceyPiece k ρ ζ * (pearceyRight ρ ζ)⁻¹ -
        (1 + ζ⁻¹ • pearceyM1 ρ + ζ⁻¹ ^ 2 • pearceyM2 ρ)‖ ≤ C * (‖ζ‖ ^ 2)⁻¹ := by
  obtain ⟨C, R, hC, hR, H⟩ := pearceyPhi_estimate ρ k
  obtain ⟨K, hK, HK⟩ := exists_norm_matrix_le
  set A := ∑ m, ∑ i, ‖(pearceyC0 ρ)⁻¹ m i‖ with hA
  refine ⟨K * (A * C) * ‖(pearceyL k)⁻¹‖ * K, R, hR, fun ζ hζ hθ ↦ ?_⟩
  have hζ1 : 1 ≤ ‖ζ‖ := hR.trans hζ
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  have ht : 1 ≤ ‖cbrt ζ‖ := le_norm_cbrt (by simpa using hζ1)
  have ht0 := cbrt_ne_zero hζ0
  set N := 1 + ζ⁻¹ • pearceyM1 ρ + ζ⁻¹ ^ 2 • pearceyM2 ρ with hN
  set E : Fin 3 → ℂ := fun j ↦ pearceyExp ρ (pearceyW k j) (cbrt ζ) with hE
  have hE0 : ∀ j, E j ≠ 0 := fun j ↦ exp_ne_zero _
  set X := pearceyPiece k ρ ζ - N * pearceyRight ρ ζ with hX
  have x1 : ∀ m j, X m j = ∑ i, (pearceyC0 ρ)⁻¹ m i * (pearceyScale ρ * pearceyPhi k ρ ζ i j -
      pearceyEps k j * ((I * √3)⁻¹ * E j * ((pearceyW k j * cbrt ζ) ^ (i : ℕ) *
        (pearceyW k j ^ 2 / cbrt ζ) *
          quarticG (i : ℕ) ρ (-(pearceyW k j / cbrt ζ ^ 2))))) := by
    intro m j
    have y1 := pearcey_rows ρ (pearceyW_pow k j) ht0 m
    rw [cbrt_pow_three, ← hN, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct] at y1
    have y2 : (N * pearceyRight ρ ζ) m j = pearceyEps k j * ((I * √3)⁻¹ * E j) *
        ∑ i, N m i * pearceyCol (pearceyW k j) (cbrt ζ) i := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pearceyRight_apply ρ hθ]; ring
    rw [hX, Matrix.sub_apply, y2, ← y1, pearceyPiece, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, ← pearceyScale, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  set B : Matrix (Fin 3) (Fin 3) ℂ := .of fun m j ↦ X m j / E j with hB
  have x2 : ∀ m j, ‖B m j‖ ≤ A * C * (‖cbrt ζ‖ ^ 7)⁻¹ := by
    intro m j
    have z0 : 0 < ‖E j‖ := norm_pos_iff.2 (hE0 j)
    rw [hB, Matrix.of_apply, norm_div, div_le_iff₀ z0, x1]
    refine (norm_sum_le _ _).trans ?_
    have z1 : ∑ i, ‖(pearceyC0 ρ)⁻¹ m i‖ ≤ A :=
      Finset.single_le_sum (f := fun m ↦ ∑ i, ‖(pearceyC0 ρ)⁻¹ m i‖)
        (fun m _ ↦ Finset.sum_nonneg fun i _ ↦ norm_nonneg _) (Finset.mem_univ m)
    calc _ ≤ ∑ i, ‖(pearceyC0 ρ)⁻¹ m i‖ * (C * (‖E j‖ * (‖cbrt ζ‖ ^ 7)⁻¹)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (H ζ hζ hθ i j) (norm_nonneg _)
      _ = (∑ i, ‖(pearceyC0 ρ)⁻¹ m i‖) * (C * (‖E j‖ * (‖cbrt ζ‖ ^ 7)⁻¹)) := by
          rw [Finset.sum_mul]
      _ ≤ A * (C * (‖E j‖ * (‖cbrt ζ‖ ^ 7)⁻¹)) := by gcongr
      _ = _ := by ring
  have x3 : X = B * Matrix.diagonal E := by
    ext m j
    rw [Matrix.mul_diagonal, hB, Matrix.of_apply, div_mul_cancel₀ _ (hE0 j)]
  have dE : IsUnit (Matrix.diagonal E).det := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 fun j _ ↦ hE0 j).isUnit
  have dR : IsUnit (pearceyRight ρ ζ).det := by rw [det_pearceyRight ρ hζ0]; exact isUnit_one
  have x4 : pearceyPiece k ρ ζ * (pearceyRight ρ ζ)⁻¹ - N =
      B * (pearceyL k)⁻¹ * (pearceyP0 ζ)⁻¹ := by
    have y1 : pearceyPiece k ρ ζ = X + N * pearceyRight ρ ζ := by rw [hX, sub_add_cancel]
    rw [y1, add_mul, Matrix.mul_nonsing_inv_cancel_right _ _ dR, add_sub_cancel_right, x3,
      pearceyRight_eq ρ hθ, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_right _ _ dE, Matrix.mul_assoc]
  have x5 : ‖(pearceyP0 ζ)⁻¹‖ ≤ K * ‖cbrt ζ‖ := by
    refine HK _ _ fun i j ↦ ?_
    rw [pearceyP0_inv hζ0, Matrix.diagonal_apply]
    split_ifs with hij
    · fin_cases i
      · simp
      · simpa using ht
      · simpa using (inv_le_one_of_one_le₀ ht).trans ht
    · simp
  rw [x4]
  have pt : 0 < ‖cbrt ζ‖ := by linarith
  calc _ ≤ ‖B‖ * ‖(pearceyL k)⁻¹‖ * ‖(pearceyP0 ζ)⁻¹‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ K * (A * C * (‖cbrt ζ‖ ^ 7)⁻¹) * ‖(pearceyL k)⁻¹‖ * (K * ‖cbrt ζ‖) := by
        gcongr; exact HK _ _ x2
    _ = _ := by rw [(norm_cbrt ζ).symm]; field_simp

/-- **The asymptotics.** `Ψ = (1 + M₁ / ζ + O(ζ⁻²)) P₀ L̂± D±` at infinity, uniformly off the
contour. -/
theorem pearceyPsi_isBigO_atInfinity (ρ : ℂ) :
    (fun ζ ↦ pearceyPsi ρ ζ * (pearceyRight ρ ζ)⁻¹ - (1 + ζ⁻¹ • pearceyM1 ρ))
      =O[(pearceyRHP ρ).atInfinity] fun ζ ↦ ‖ζ‖ ^ (-2 : ℝ) := by
  choose C R hR H using pearceyPiece_estimate ρ
  refine .of_bound (∑ k, |C k| + ‖pearceyM2 ρ‖) ?_
  have h1 : ∀ᶠ ζ : ℂ in (pearceyRHP ρ).atInfinity, ∀ k, R k ≤ ‖ζ‖ :=
    eventually_all.2 fun k ↦
      (tendsto_norm_cobounded_atTop.eventually_ge_atTop (R k)).filter_mono inf_le_left
  have h2 : ∀ᶠ ζ : ℂ in (pearceyRHP ρ).atInfinity, ζ ∈ (pearceyRHP ρ).contourᶜ :=
    eventually_inf_principal.2 (.of_forall fun _ h ↦ h)
  filter_upwards [h1, h2] with ζ hζ hc
  obtain ⟨h0, k, hk⟩ := pearceyAngle_isSectorAngles.exists_sector (D := (pearceyRHP ρ).toJumpData)
    (fun _ ↦ rfl) hc
  have h3 := H k ζ (hζ k) hk
  rw [pearceyPsi_isSectorial ρ k ζ h0 hk]
  have hp : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  have e : ‖ζ‖ ^ (-2 : ℝ) = (‖ζ‖ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hp.le]; norm_num
  rw [e, norm_inv, norm_pow, norm_norm]
  have e2 : pearceyPiece k ρ ζ * (pearceyRight ρ ζ)⁻¹ - (1 + ζ⁻¹ • pearceyM1 ρ) =
      (pearceyPiece k ρ ζ * (pearceyRight ρ ζ)⁻¹ -
        (1 + ζ⁻¹ • pearceyM1 ρ + ζ⁻¹ ^ 2 • pearceyM2 ρ)) + ζ⁻¹ ^ 2 • pearceyM2 ρ := by abel
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_pow, norm_inv, add_mul]
  have h4 : C k ≤ ∑ k, |C k| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k ↦ |C k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
  refine add_le_add (h3.trans ?_) (by rw [inv_pow, mul_comm])
  gcongr

/-! ### Existence and uniqueness -/

/-- **The explicit formula solves the Pearcey problem.** -/
theorem pearceyPsi_isSolution (ρ : ℂ) : (pearceyRHP ρ).IsSolution (pearceyPsi ρ) where
  differentiableOn := pearceyPsi_differentiableOn ρ
  hasJump := pearceyPsi_hasJump ρ
  localBehavior := pearceyPsi_isBigO ρ
  isBigO := by
    have h := pearceyPsi_isBigO_atInfinity ρ
    simpa only [pearceyRHP, inv_one, one_mul] using h

theorem pearcey_unique {ρ : ℂ} {Ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : (pearceyRHP ρ).IsSolution Ψ) : ∀ ζ ∈ (pearceyRHP ρ).contourᶜ, Ψ ζ = pearceyPsi ρ ζ :=
  (pearceyRHP_admissible ρ).unique h (pearceyPsi_isSolution ρ)

theorem pearcey_det_eq_one (ρ : ℂ) : ∀ ζ ∈ (pearceyRHP ρ).contourᶜ, (pearceyPsi ρ ζ).det = 1 :=
  (pearceyRHP_admissible ρ).det_eq_one (pearceyPsi_isSolution ρ)

theorem pearceyScale_pow_three (ρ : ℂ) :
    pearceyScale ρ ^ 3 * (-(√(2 * π) : ℂ) ^ 3 * exp (ρ ^ 2 / 2)) = 1 := by
  have h2 : (√(2 * π) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have h4 : exp (-ρ ^ 2 / 6) ^ 3 * exp (ρ ^ 2 / 2) = 1 := by
    rw [← exp_natCast_mul, ← exp_add, ← exp_zero]; congr 1; push_cast; ring
  rw [pearceyScale]
  generalize exp (-ρ ^ 2 / 6) = a at *
  generalize exp (ρ ^ 2 / 2) = b at *
  field_simp
  linear_combination h4

/-- The Wronskian determinant `det Φ = -(2 π) ^ (3 / 2) exp (ρ ^ 2 / 2)`. -/
theorem det_pearceyPhi (ρ : ℂ) {k : Fin 6} {ζ : ℂ} (h0 : ζ ≠ 0)
    (h : arg ζ ∈ Ioo (sectorLo pearceyAngle k) (pearceyAngle k)) :
    (pearceyPhi k ρ ζ).det = -(√(2 * π) : ℂ) ^ 3 * exp (ρ ^ 2 / 2) := by
  have hc : ζ ∈ (pearceyRHP ρ).contourᶜ := by
    refine (pearceyAngle_isSectorAngles.mem_contour_compl (D := (pearceyRHP ρ).toJumpData)
      fun _ ↦ rfl).2 ⟨h0, fun j hj ↦ ?_⟩
    obtain ⟨h1, h2⟩ := h
    rw [hj] at h1 h2
    have h3 := pearceyAngle_isSectorAngles.strictMono.lt_iff_lt.1 h2
    obtain ⟨i, rfl⟩ : ∃ i : Fin 5, k = i.succ := ⟨k.pred (by rintro rfl; simp at h3), by simp⟩
    rw [sectorLo_succ] at h1
    have h4 := pearceyAngle_isSectorAngles.strictMono.lt_iff_lt.1 h1
    rw [Fin.lt_def] at h3 h4
    simp at h3 h4
    omega
  have h1 := pearcey_det_eq_one ρ ζ hc
  have h5 := pearceyScale_pow_three ρ
  have h6 : ((pearceyC0 ρ)⁻¹).det = 1 := by
    rw [pearceyC0_inv]; simp [Matrix.det_fin_three]
  rw [pearceyPsi_isSectorial ρ k ζ h0 h] at h1
  change (pearceyPiece k ρ ζ).det = 1 at h1
  rw [pearceyPiece, ← pearceyScale, Matrix.det_smul,
    Fintype.card_fin, Matrix.det_mul, h6, one_mul] at h1
  have h7 : pearceyScale ρ ^ 3 ≠ 0 := left_ne_zero_of_mul_eq_one h1
  exact mul_left_cancel₀ h7 (h1.trans h5.symm)

end RiemannHilbert
