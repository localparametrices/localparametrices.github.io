module

public import LocalParametrices.Model.PainleveXXXIV
public import LocalParametrices.RiemannHilbert.Shift

/-!
# Painlevé XXXIV without a root is the Airy parametrix

For `α = 0` and `b = 1` the model problem `p34RHP` of chapter 7 is solved, for every complex `s`,
by the Airy parametrix of chapter 1 at the shifted point `ζ + s`, times a constant matrix on the
left. The rays of the problem start at `ζ = 0`, so the sector of the Airy parametrix is chosen by
`arg ζ` and not by `arg (ζ + s)`.

* `exists_airyCol_bound`: the asymptotics of `Ai` and `Ai'` slightly beyond the sectors of
  chapter 1. This is needed since `ζ + s` may leave the sector of `ζ`.
* `airyMat_shift_isBigO`: the expansion at infinity of the shifted sector pieces.
* `airyPiece`: the four entire matrices which form `airyPsi` (`airyPsi_eq_piece`).
* `p34Airy`: the function `[[1, 0], [i s² / 4, 1]] * airyPiece k (ζ + s)`, `k` the sector of `ζ`.
* `p34Airy_isSolution`, `p34_eq_airy`: it is the only solution, with the constants of the chapter.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The Airy function slightly beyond the sector `|arg t| ≤ π / 3` -/

/-- `2 √π t ^ (1/2) exp (2/3 t³) Ai (t²)` in terms of `l = log t`. -/
noncomputable def airyColA (l : ℂ) : ℂ :=
  2 * (Real.sqrt π : ℂ) * exp (l / 2) * exp (2 / 3 * exp (3 * l)) * airyAi (exp (2 * l))

/-- `-2 √π t ^ (-1/2) exp (2/3 t³) Ai' (t²)` in terms of `l = log t`. -/
noncomputable def airyColB (l : ℂ) : ℂ :=
  -(2 * (Real.sqrt π : ℂ) * exp (-(l / 2)) * exp (2 / 3 * exp (3 * l)) *
    deriv airyAi (exp (2 * l)))

private theorem exp_shift {x y : ℂ} (n : ℤ) (h : x = y + n * (2 * π * I)) : exp x = exp y :=
  exp_eq_exp_iff_exists_int.2 ⟨n, h⟩

private theorem neg_exp' (x : ℂ) : -exp x = exp (π * I + x) := by
  rw [exp_add, exp_pi_mul_I, neg_one_mul]

private theorem cubeRoot_exp : cubeRoot = exp (2 * π / 3 * I) := by
  rw [cubeRoot_eq_exp]; push_cast; rfl

/-- The connection formula, for a rotation by `ε π / 3`. -/
theorem airyCol_connection {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (l : ℂ) :
    airyColA l = airyColA (l - ε * (2 * π / 3 * I)) + ε * I * airyColA (l - ε * (π / 3 * I)) *
      exp (4 / 3 * exp (3 * l)) ∧
    airyColB l = airyColB (l - ε * (2 * π / 3 * I)) - ε * I * airyColB (l - ε * (π / 3 * I)) *
      exp (4 / 3 * exp (3 * l)) := by
  have hc := airyAi_connection (exp (2 * l))
  have hd := deriv_airyAi_connection (exp (2 * l))
  have hi : exp (π / 2 * I) = I := exp_pi_div_two_mul_I
  have E : exp (-(2 / 3 * exp (3 * l))) * exp (4 / 3 * exp (3 * l)) =
      exp (2 / 3 * exp (3 * l)) := by rw [← exp_add]; congr 1; ring
  have c3 : exp (3 * (l - ε * (2 * π / 3 * I))) = exp (3 * l) := exp_shift (-ε) (by push_cast; ring)
  rcases hε with rfl | rfl
  · have a1 : exp (2 * (l - (1 : ℤ) * (2 * π / 3 * I))) = cubeRoot * exp (2 * l) := by
      rw [cubeRoot_exp, ← exp_add]; exact exp_shift (-1) (by push_cast; ring)
    have a2 : exp (2 * (l - (1 : ℤ) * (π / 3 * I))) = cubeRoot ^ 2 * exp (2 * l) := by
      rw [cubeRoot_exp, ← exp_natCast_mul, ← exp_add]; exact exp_shift (-1) (by push_cast; ring)
    have c6 : exp (3 * (l - (1 : ℤ) * (π / 3 * I))) = -exp (3 * l) := by
      rw [neg_exp']; exact exp_shift (-1) (by push_cast; ring)
    have b1 : exp ((l - (1 : ℤ) * (2 * π / 3 * I)) / 2) = -(cubeRoot * exp (l / 2)) := by
      rw [cubeRoot_exp, ← exp_add, neg_exp']
      exact exp_shift (-1) (by push_cast; ring)
    have b2 : I * exp ((l - (1 : ℤ) * (π / 3 * I)) / 2) = -(cubeRoot ^ 2 * exp (l / 2)) := by
      nth_rewrite 1 [← hi]
      rw [cubeRoot_exp, ← exp_natCast_mul, ← exp_add, ← exp_add, neg_exp']
      exact exp_shift (-1) (by push_cast; ring)
    have b3 : exp (-((l - (1 : ℤ) * (2 * π / 3 * I)) / 2)) = -(cubeRoot ^ 2 * exp (-(l / 2))) := by
      rw [cubeRoot_exp, ← exp_natCast_mul, ← exp_add, neg_exp']
      exact exp_shift (-1) (by push_cast; ring)
    have b4 : I * exp (-((l - (1 : ℤ) * (π / 3 * I)) / 2)) = cubeRoot * exp (-(l / 2)) := by
      nth_rewrite 1 [← hi]
      rw [cubeRoot_exp, ← exp_add, ← exp_add]
      exact exp_shift 0 (by push_cast; ring)
    simp only [airyColA, airyColB, c3, c6, a1, a2, b1, b3, mul_neg]
    simp only [Int.cast_one] at b2 b4 ⊢
    constructor
    · linear_combination (2 * (Real.sqrt π : ℂ) * exp (l / 2) * exp (2 / 3 * exp (3 * l))) * hc -
        2 * (Real.sqrt π : ℂ) * exp (-(2 / 3 * exp (3 * l))) * exp (4 / 3 * exp (3 * l)) *
          airyAi (cubeRoot ^ 2 * exp (2 * l)) * b2 +
        2 * (Real.sqrt π : ℂ) * cubeRoot ^ 2 * exp (l / 2) *
          airyAi (cubeRoot ^ 2 * exp (2 * l)) * E
    · linear_combination (-2 * (Real.sqrt π : ℂ) * exp (-(l / 2)) * exp (2 / 3 * exp (3 * l))) *
        hd - 2 * (Real.sqrt π : ℂ) * exp (-(2 / 3 * exp (3 * l))) * exp (4 / 3 * exp (3 * l)) *
          deriv airyAi (cubeRoot ^ 2 * exp (2 * l)) * b4 -
        2 * (Real.sqrt π : ℂ) * cubeRoot * exp (-(l / 2)) *
          deriv airyAi (cubeRoot ^ 2 * exp (2 * l)) * E
  · have a1 : exp (2 * (l - (-1 : ℤ) * (2 * π / 3 * I))) = cubeRoot ^ 2 * exp (2 * l) := by
      rw [cubeRoot_exp, ← exp_natCast_mul, ← exp_add]; exact exp_shift 0 (by push_cast; ring)
    have a2 : exp (2 * (l - (-1 : ℤ) * (π / 3 * I))) = cubeRoot * exp (2 * l) := by
      rw [cubeRoot_exp, ← exp_add]; exact exp_shift 0 (by push_cast; ring)
    have c6 : exp (3 * (l - (-1 : ℤ) * (π / 3 * I))) = -exp (3 * l) := by
      rw [neg_exp']; exact exp_shift 0 (by push_cast; ring)
    have b1 : exp ((l - (-1 : ℤ) * (2 * π / 3 * I)) / 2) = -(cubeRoot ^ 2 * exp (l / 2)) := by
      rw [cubeRoot_exp, ← exp_natCast_mul, ← exp_add, neg_exp']
      exact exp_shift (-1) (by push_cast; ring)
    have b2 : I * exp ((l - (-1 : ℤ) * (π / 3 * I)) / 2) = cubeRoot * exp (l / 2) := by
      nth_rewrite 1 [← hi]
      rw [cubeRoot_exp, ← exp_add, ← exp_add]
      exact exp_shift 0 (by push_cast; ring)
    have b3 : exp (-((l - (-1 : ℤ) * (2 * π / 3 * I)) / 2)) = -(cubeRoot * exp (-(l / 2))) := by
      rw [cubeRoot_exp, ← exp_add, neg_exp']
      exact exp_shift (-1) (by push_cast; ring)
    have b4 : I * exp (-((l - (-1 : ℤ) * (π / 3 * I)) / 2)) =
        -(cubeRoot ^ 2 * exp (-(l / 2))) := by
      nth_rewrite 1 [← hi]
      rw [cubeRoot_exp, ← exp_natCast_mul, ← exp_add, ← exp_add, neg_exp']
      exact exp_shift (-1) (by push_cast; ring)
    simp only [airyColA, airyColB, c3, c6, a1, a2, b1, b3, mul_neg]
    simp only [Int.cast_neg, Int.cast_one] at b2 b4 ⊢
    constructor
    · linear_combination (2 * (Real.sqrt π : ℂ) * exp (l / 2) * exp (2 / 3 * exp (3 * l))) * hc +
        2 * (Real.sqrt π : ℂ) * exp (-(2 / 3 * exp (3 * l))) * exp (4 / 3 * exp (3 * l)) *
          airyAi (cubeRoot * exp (2 * l)) * b2 +
        2 * (Real.sqrt π : ℂ) * cubeRoot * exp (l / 2) *
          airyAi (cubeRoot * exp (2 * l)) * E
    · linear_combination (-2 * (Real.sqrt π : ℂ) * exp (-(l / 2)) * exp (2 / 3 * exp (3 * l))) *
        hd + 2 * (Real.sqrt π : ℂ) * exp (-(2 / 3 * exp (3 * l))) * exp (4 / 3 * exp (3 * l)) *
          deriv airyAi (cubeRoot * exp (2 * l)) * b4 -
        2 * (Real.sqrt π : ℂ) * cubeRoot ^ 2 * exp (-(l / 2)) *
          deriv airyAi (cubeRoot * exp (2 * l)) * E

/-- The sector `|arg t| ≤ π / 3`. -/
private theorem airyCol_bound_inner : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℂ, |l.im| ≤ π / 3 →
    ‖airyColA l - 1‖ ≤ C * Real.exp (-(3 * l.re)) ∧
      ‖airyColB l - 1‖ ≤ C * Real.exp (-(3 * l.re)) := by
  obtain ⟨C, hC0, hC⟩ := exists_airyAi_expansion 0
  obtain ⟨D, hD0, hD⟩ := exists_deriv_airyAi_expansion 0
  refine ⟨max C D, le_max_of_le_left hC0, fun l hl ↦ ?_⟩
  have hπ := Real.pi_pos
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  have hn : ‖exp l‖ = Real.exp l.re := norm_exp l
  have hre : (exp l).re = Real.exp l.re * Real.cos l.im := exp_re l
  have hcos : 1 / 2 ≤ Real.cos l.im := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs l.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hl
  have hp := Real.exp_pos l.re
  have h1 : 0 < (exp l).re := by rw [hre]; positivity
  have h2 : ‖exp l‖ ≤ 2 * (exp l).re := by rw [hn, hre]; nlinarith
  have hlog : log (exp l) = l := log_exp (by linarith) (by linarith)
  have e1 : exp l ^ (1 / 2 : ℂ) = exp (l / 2) := by
    rw [cpow_def_of_ne_zero (exp_ne_zero _), hlog]; congr 1; ring
  have e2 : exp l ^ 2 = exp (2 * l) := by rw [← exp_natCast_mul]; norm_num
  have e3 : exp l ^ 3 = exp (3 * l) := by rw [← exp_natCast_mul]; norm_num
  have e4 : exp (-(l / 2)) = exp (l / 2) / exp l := by rw [← exp_sub]; congr 1; ring
  have e5 : ‖exp l‖ ^ (3 * (0 + 1)) = Real.exp (3 * l.re) := by
    rw [hn, ← Real.exp_natCast_mul]; norm_num
  have h3 := hC _ h1 h2
  have h4 := hD _ h1 h2
  rw [e5, e1, e2, e3, div_eq_mul_inv C, ← Real.exp_neg] at h3
  rw [e5, e1, e2, e3, div_eq_mul_inv D, ← Real.exp_neg] at h4
  simp only [invSum, zero_add, Finset.sum_range_one, airyC_zero, airyD_zero, pow_zero, inv_one,
    ofReal_one, mul_one] at h3 h4
  constructor
  · refine le_trans (le_of_eq ?_) (h3.trans ?_)
    · rw [airyColA]
    · gcongr; exact le_max_left _ _
  · refine le_trans (le_of_eq ?_) (h4.trans ?_)
    · rw [airyColB, e4]; congr 2; ring
    · gcongr; exact le_max_right _ _

/-- **The asymptotics of `Ai` and `Ai'`** for `|arg t| ≤ π / 3 + π / 24`. -/
theorem exists_airyCol_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℂ, 0 ≤ l.re → |l.im| ≤ π / 3 + π / 24 →
    ‖airyColA l - 1‖ ≤ C * Real.exp (-(3 * l.re)) ∧
      ‖airyColB l - 1‖ ≤ C * Real.exp (-(3 * l.re)) := by
  obtain ⟨C, hC0, hC⟩ := airyCol_bound_inner
  have hπ := Real.pi_pos
  refine ⟨C + (C + 1) * 2, by positivity, fun l h0 hl ↦ ?_⟩
  by_cases h1 : |l.im| ≤ π / 3
  · obtain ⟨h2, h3⟩ := hC l h1
    have : C * Real.exp (-(3 * l.re)) ≤ (C + (C + 1) * 2) * Real.exp (-(3 * l.re)) := by
      gcongr; linarith
    exact ⟨h2.trans this, h3.trans this⟩
  push Not at h1
  -- the exponentially small factor
  have hsmall : ‖exp (4 / 3 * exp (3 * l))‖ ≤ 2 * Real.exp (-(3 * l.re)) := by
    have e1 : (4 / 3 * exp (3 * l)).re = 4 / 3 * (Real.exp (3 * l.re) * Real.cos (3 * l.im)) := by
      rw [show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul, exp_re]
      simp
    have e2 : Real.cos (3 * l.im) ≤ -(1 / 2) := by
      have e3 : Real.cos (3 * l.im) = -Real.cos (3 * |l.im| - π) := by
        rw [Real.cos_sub_pi, neg_neg, ← Real.cos_abs (3 * l.im), abs_mul, abs_of_pos three_pos]
      rw [e3, ← Real.cos_pi_div_three]
      exact neg_le_neg (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
        (by linarith))
    have hx := Real.exp_pos (3 * l.re)
    have h4 : (4 / 3 * exp (3 * l)).re ≤ -(2 / 3 * Real.exp (3 * l.re)) := by
      rw [e1]; nlinarith
    rw [norm_exp]
    refine (Real.exp_le_exp.2 h4).trans ?_
    rw [Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) hx]
    linarith [Real.add_one_le_exp (2 / 3 * Real.exp (3 * l.re))]
  obtain ⟨ε, hε, h5, h6⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ |l.im - ε * (2 * π / 3)| ≤ π / 3 ∧
      |l.im - ε * (π / 3)| ≤ π / 3 := by
    obtain ⟨h7, h8⟩ := abs_le.1 hl
    rcases le_or_gt 0 l.im with h | h
    · rw [abs_of_nonneg h] at h1
      refine ⟨1, .inl rfl, ?_, ?_⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
    · rw [abs_of_neg h] at h1
      refine ⟨-1, .inr rfl, ?_, ?_⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
  have im1 : ∀ x : ℝ, (l - ε * (x * I)).im = l.im - ε * x ∧ (l - ε * (x * I)).re = l.re := by
    intro x
    constructor <;> simp
  obtain ⟨i1, r1⟩ := im1 (2 * π / 3)
  obtain ⟨i2, r2⟩ := im1 (π / 3)
  obtain ⟨a1, b1⟩ := hC (l - ε * ((2 * π / 3 : ℝ) * I)) (by rwa [i1])
  obtain ⟨a2, b2⟩ := hC (l - ε * ((π / 3 : ℝ) * I)) (by rwa [i2])
  rw [r1] at a1 b1
  rw [r2] at a2 b2
  obtain ⟨c1, c2⟩ := airyCol_connection hε l
  push_cast at a1 b1 a2 b2
  have hε1 : ‖(ε : ℂ) * I‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hle : C * Real.exp (-(3 * l.re)) ≤ C := by
    have : Real.exp (-(3 * l.re)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have big : ∀ x : ℂ, ‖x - 1‖ ≤ C * Real.exp (-(3 * l.re)) → ‖x‖ ≤ C + 1 := fun x hx ↦ by
    have := norm_add_le (x - 1) 1
    rw [sub_add_cancel, norm_one] at this
    linarith
  have fin : ∀ x : ℂ, ‖x‖ ≤ C + 1 → ‖ε * I * x * exp (4 / 3 * exp (3 * l))‖ ≤
      (C + 1) * 2 * Real.exp (-(3 * l.re)) := fun x hx ↦ by
    rw [norm_mul, norm_mul, hε1, one_mul, mul_assoc]
    gcongr
  constructor
  · rw [c1, add_sub_right_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add a1 (fin _ (big _ a2)))
  · rw [c2, sub_right_comm, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add b1 (fin _ (big _ b2)))

/-! ### The expansion of a sector piece at the shifted point -/

/-- The data of a first column `a • (y_j, -i y_j')` of the Airy parametrix. -/
structure AiryPhase₁ (a : ℂ) (j : ℕ) (γ : ℝ) : Prop where
  pow : cubeRoot ^ j = exp (2 * γ * I)
  fst : a * cubeRoot ^ j = exp (γ * I / 2)
  snd : a * cubeRoot ^ (2 * j) = exp (-(γ * I / 2))
  cube : exp (3 * (γ * I)) = 1

/-- The data of a second column `b • (y_k, -i y_k')` of the Airy parametrix. -/
structure AiryPhase₂ (b : ℂ) (k : ℕ) (γ : ℝ) : Prop where
  pow : cubeRoot ^ k = exp (2 * γ * I)
  fst : b * cubeRoot ^ k = I * exp (γ * I / 2)
  snd : b * cubeRoot ^ (2 * k) = -(I * exp (-(γ * I / 2)))
  cube : exp (3 * (γ * I)) = -1

private theorem sqrt_facts : (Real.sqrt 2 : ℂ)⁻¹ * (2 * (Real.sqrt π : ℂ)) =
    (Real.sqrt (2 * π) : ℂ) := by
  have h : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  rw [← sqrt_two_mul_sqrt, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- The first column in terms of `airyColA`, `airyColB`. -/
theorem airyPhase₁_col {a : ℂ} {j : ℕ} {γ : ℝ} (h : AiryPhase₁ a j γ) (l : ℂ) :
    (Real.sqrt (2 * π) : ℂ) * (a * airyY j (exp l)) = (Real.sqrt 2 : ℂ)⁻¹ *
      (exp (-(l / 4)) * exp (-(2 / 3 * exp (3 / 2 * l))) * airyColA (l / 2 + γ * I)) ∧
    (Real.sqrt (2 * π) : ℂ) * (-I * (a * airyY' j (exp l))) = (Real.sqrt 2 : ℂ)⁻¹ *
      (I * exp (l / 4) * exp (-(2 / 3 * exp (3 / 2 * l))) * airyColB (l / 2 + γ * I)) := by
  have e1 : exp (2 * (l / 2 + γ * I)) = cubeRoot ^ j * exp l := by
    rw [h.pow, ← exp_add]; congr 1; ring
  have e2 : exp (3 * (l / 2 + γ * I)) = exp (3 / 2 * l) := by
    rw [← mul_one (exp (3 / 2 * l)), ← h.cube, ← exp_add]; congr 1; ring
  have e3 : exp ((l / 2 + γ * I) / 2) = exp (l / 4) * (a * cubeRoot ^ j) := by
    rw [h.fst, ← exp_add]; congr 1; ring
  have e4 : exp (-((l / 2 + γ * I) / 2)) = exp (-(l / 4)) * (a * cubeRoot ^ (2 * j)) := by
    rw [h.snd, ← exp_add]; congr 1; ring
  have e5 : exp (-(l / 4)) * exp (l / 4) = 1 := by rw [← exp_add]; simp
  have e6 : exp (-(2 / 3 * exp (3 / 2 * l))) * exp (2 / 3 * exp (3 / 2 * l)) = 1 := by
    rw [← exp_add]; simp
  rw [airyColA, airyColB, e1, e2, e3, e4, airyY, airyY', ← sqrt_facts]
  set S := (Real.sqrt 2 : ℂ)⁻¹
  set T := (Real.sqrt π : ℂ)
  generalize exp (-(2 / 3 * exp (3 / 2 * l))) = E at *
  generalize exp (2 / 3 * exp (3 / 2 * l)) = E' at *
  constructor
  · linear_combination (-S * 2 * T * a * cubeRoot ^ j * airyAi (cubeRoot ^ j * exp l)) *
      (E * E' * e5 + e6)
  · linear_combination (S * 2 * T * I * a * cubeRoot ^ (2 * j) *
      deriv airyAi (cubeRoot ^ j * exp l)) * (E * E' * e5 + e6)

/-- The second column in terms of `airyColA`, `airyColB`. -/
theorem airyPhase₂_col {b : ℂ} {k : ℕ} {γ : ℝ} (h : AiryPhase₂ b k γ) (l : ℂ) :
    (Real.sqrt (2 * π) : ℂ) * (b * airyY k (exp l)) = (Real.sqrt 2 : ℂ)⁻¹ *
      (I * exp (-(l / 4)) * exp (2 / 3 * exp (3 / 2 * l)) * airyColA (l / 2 + γ * I)) ∧
    (Real.sqrt (2 * π) : ℂ) * (-I * (b * airyY' k (exp l))) = (Real.sqrt 2 : ℂ)⁻¹ *
      (exp (l / 4) * exp (2 / 3 * exp (3 / 2 * l)) * airyColB (l / 2 + γ * I)) := by
  have e1 : exp (2 * (l / 2 + γ * I)) = cubeRoot ^ k * exp l := by
    rw [h.pow, ← exp_add]; congr 1; ring
  have e2 : exp (3 * (l / 2 + γ * I)) = -exp (3 / 2 * l) := by
    rw [← mul_neg_one (exp (3 / 2 * l)), ← h.cube, ← exp_add]; congr 1; ring
  have e3 : I * exp ((l / 2 + γ * I) / 2) = exp (l / 4) * (b * cubeRoot ^ k) := by
    rw [h.fst, mul_left_comm, ← exp_add]; congr 2; ring
  have e4 : exp (-((l / 2 + γ * I) / 2)) = I * exp (-(l / 4)) * (b * cubeRoot ^ (2 * k)) := by
    have : exp (-((l / 2 + γ * I) / 2)) = exp (-(l / 4)) * exp (-(γ * I / 2)) := by
      rw [← exp_add]; congr 1; ring
    rw [h.snd, this]
    linear_combination exp (-(l / 4)) * exp (-(γ * I / 2)) * I_sq
  have e5 : exp (-(l / 4)) * exp (l / 4) = 1 := by rw [← exp_add]; simp
  have e6 : exp (-(2 / 3 * exp (3 / 2 * l))) * exp (2 / 3 * exp (3 / 2 * l)) = 1 := by
    rw [← exp_add]; simp
  rw [airyColA, airyColB, e1, e2, e4, airyY, airyY', ← sqrt_facts, mul_neg]
  set S := (Real.sqrt 2 : ℂ)⁻¹
  set T := (Real.sqrt π : ℂ)
  generalize exp (-(2 / 3 * exp (3 / 2 * l))) = E at *
  generalize exp (2 / 3 * exp (3 / 2 * l)) = E' at *
  constructor
  · linear_combination (-S * 2 * T * b * cubeRoot ^ k * airyAi (cubeRoot ^ k * exp l)) *
      (E * E' * e5 + e6) - S * 2 * T * exp (-(l / 4)) * E' * E *
      airyAi (cubeRoot ^ k * exp l) * e3
  · linear_combination (S * 2 * T * I * b * cubeRoot ^ (2 * k) *
      deriv airyAi (cubeRoot ^ k * exp l)) * (E * E' * e5 + e6)

/-- The inverse of the right factor, with `x = ζ ^ (1/4)`. -/
private theorem p34Gauge_inv' {s ζ : ℂ} (h : ζ ≠ 0) (x : ℂ) (hx : x = exp (log ζ / 4)) :
    (p34Gauge s ζ)⁻¹ = !![(Real.sqrt 2 : ℂ)⁻¹ * x * exp (2 / 3 * x ^ 6 + s * x ^ 2),
      -((Real.sqrt 2 : ℂ)⁻¹ * (I * x⁻¹) * exp (2 / 3 * x ^ 6 + s * x ^ 2));
      -((Real.sqrt 2 : ℂ)⁻¹ * (I * x) * exp (-(2 / 3 * x ^ 6 + s * x ^ 2))),
      (Real.sqrt 2 : ℂ)⁻¹ * x⁻¹ * exp (-(2 / 3 * x ^ 6 + s * x ^ 2))] := by
  have h1 : ζ ^ (1 / 4 : ℂ) = x := by
    rw [hx, cpow_def_of_ne_zero h]; congr 1; ring
  rw [inv_eq_of_det_one (det_p34Gauge h), p34Gauge_eq, h1, p34G]
  simp

/-- A sector piece at `ζ + s = exp l`, `l = log ζ + η`, times the inverse right factor. -/
theorem airyMat_mul_gauge {a b : ℂ} {j k : ℕ} {γ₁ γ₂ : ℝ} (h₁ : AiryPhase₁ a j γ₁)
    (h₂ : AiryPhase₂ b k γ₂) {s ζ η x D q : ℂ} (h0 : ζ ≠ 0) (hx : x = exp (log ζ / 4))
    (hη : exp (log ζ + η) = ζ + s) (hq : q = exp (η / 4))
    (hD : D = 2 / 3 * exp (3 / 2 * (log ζ + η)) - (2 / 3 * x ^ 6 + s * x ^ 2)) :
    airyMat a j b k (ζ + s) * (p34Gauge s ζ)⁻¹ =
      !![q⁻¹ * (airyColA ((log ζ + η) / 2 + γ₁ * I) * exp (-D) +
          airyColA ((log ζ + η) / 2 + γ₂ * I) * exp D) / 2,
        q⁻¹ * (x ^ 2)⁻¹ * I * (airyColA ((log ζ + η) / 2 + γ₂ * I) * exp D -
          airyColA ((log ζ + η) / 2 + γ₁ * I) * exp (-D)) / 2;
        q * x ^ 2 * I * (airyColB ((log ζ + η) / 2 + γ₁ * I) * exp (-D) -
          airyColB ((log ζ + η) / 2 + γ₂ * I) * exp D) / 2,
        q * (airyColB ((log ζ + η) / 2 + γ₁ * I) * exp (-D) +
          airyColB ((log ζ + η) / 2 + γ₂ * I) * exp D) / 2] := by
  obtain ⟨u0, u1⟩ := airyPhase₁_col h₁ (log ζ + η)
  obtain ⟨v0, v1⟩ := airyPhase₂_col h₂ (log ζ + η)
  have hx0 : x ≠ 0 := hx ▸ exp_ne_zero _
  have hq0 : q ≠ 0 := hq ▸ exp_ne_zero _
  have e1 : exp ((log ζ + η) / 4) = x * q := by rw [hx, hq, ← exp_add]; congr 1; ring
  have e2 : exp (-((log ζ + η) / 4)) = (x * q)⁻¹ := by rw [exp_neg, e1]
  have hS := sqrt_two_inv_sq
  rw [p34Gauge_inv' h0 x hx, ← hη, airyMat, u0, u1, v0, v1, e1, e2]
  have d1 : exp (-(2 / 3 * exp (3 / 2 * (log ζ + η)))) * exp (2 / 3 * x ^ 6 + s * x ^ 2) =
      exp (-D) := by rw [hD, ← exp_add]; congr 1; ring
  have d2 : exp (2 / 3 * exp (3 / 2 * (log ζ + η))) * exp (-(2 / 3 * x ^ 6 + s * x ^ 2)) =
      exp D := by rw [hD, ← exp_add]; congr 1
  rw [← d1, ← d2]
  generalize exp (2 / 3 * x ^ 6 + s * x ^ 2) = F
  generalize exp (-(2 / 3 * x ^ 6 + s * x ^ 2)) = F'
  generalize exp (2 / 3 * exp (3 / 2 * (log ζ + η))) = G
  generalize exp (-(2 / 3 * exp (3 / 2 * (log ζ + η)))) = G'
  generalize airyColA ((log ζ + η) / 2 + γ₁ * I) = A₁
  generalize airyColA ((log ζ + η) / 2 + γ₂ * I) = A₂
  generalize airyColB ((log ζ + η) / 2 + γ₁ * I) = B₁
  generalize airyColB ((log ζ + η) / 2 + γ₂ * I) = B₂
  generalize (Real.sqrt 2 : ℂ)⁻¹ = S at *
  have hxi : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0
  rw [Matrix.mul_fin_two, mul_inv, ← inv_pow]
  have hI := I_sq
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val', Fin.zero_eta,
    Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination (q⁻¹ * (A₁ * G' * F - I ^ 2 * A₂ * G * F')) * (x⁻¹ * x * hS + hxi / 2) -
      q⁻¹ * A₂ * G * F' / 2 * hI
  · linear_combination (q⁻¹ * x⁻¹ ^ 2 * I * (A₂ * G * F' - A₁ * G' * F)) * hS
  · linear_combination (q * x ^ 2 * I * (B₁ * G' * F - B₂ * G * F')) * hS
  · linear_combination (q * (B₂ * G * F' - I ^ 2 * B₁ * G' * F)) * (x⁻¹ * x * hS + hxi / 2) -
      q * B₁ * G' * F / 2 * hI

/-- The constant left factor `[[1, 0], [i s² / 4, 1]]`. -/
noncomputable def p34AiryLeft (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; I * s ^ 2 / 4, 1]

/-- **The expansion of a sector piece at `ζ + s`**, relative to the right factor at `ζ`. -/
theorem airyMat_shift_isBigO {a b : ℂ} {j k : ℕ} {γ₁ γ₂ : ℝ} (h₁ : AiryPhase₁ a j γ₁)
    (h₂ : AiryPhase₂ b k γ₂) {S : Set ℂ} (hS₁ : ∀ z ∈ S, |arg z / 2 + γ₁| ≤ π / 3)
    (hS₂ : ∀ z ∈ S, |arg z / 2 + γ₂| ≤ π / 3) (s : ℂ) :
    (fun ζ ↦ p34AiryLeft s * airyMat a j b k (ζ + s) * (p34Gauge s ζ)⁻¹ - 1)
      =O[cobounded ℂ ⊓ 𝓟 S] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)) := by
  have hπ := Real.pi_pos
  set F := cobounded ℂ ⊓ 𝓟 S with hF
  have hFc : F ≤ cobounded ℂ := inf_le_left
  let x : ℂ → ℂ := fun ζ ↦ exp (log ζ / 4)
  let V : ℂ → ℂ := fun ζ ↦ (x ζ ^ 2)⁻¹
  let η : ℂ → ℂ := fun ζ ↦ log (1 + s * V ζ ^ 2)
  let q : ℂ → ℂ := fun ζ ↦ exp (η ζ / 4)
  let l : ℂ → ℂ := fun ζ ↦ log ζ + η ζ
  let D : ℂ → ℂ := fun ζ ↦ 2 / 3 * exp (3 / 2 * l ζ) - (2 / 3 * x ζ ^ 6 + s * x ζ ^ 2)
  have hx0 : ∀ ζ, x ζ ≠ 0 := fun ζ ↦ exp_ne_zero _
  have hne : ∀ᶠ ζ in F, ζ ≠ 0 :=
    ((tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).mono
      fun z hz ↦ norm_pos_iff.1 hz).filter_mono hFc
  have hx4 : ∀ {ζ : ℂ}, ζ ≠ 0 → x ζ ^ 4 = ζ := fun {ζ} h ↦ by
    change exp (log ζ / 4) ^ 4 = ζ
    rw [← exp_natCast_mul, show ((4 : ℕ) : ℂ) * (log ζ / 4) = log ζ by push_cast; ring, exp_log h]
  have hV2 : ∀ {ζ : ℂ}, ζ ≠ 0 → V ζ ^ 2 = ζ⁻¹ := fun {ζ} h ↦ by
    change ((x ζ ^ 2)⁻¹) ^ 2 = _
    rw [inv_pow, ← pow_mul]; congr 1; exact hx4 h
  -- `V → 0`
  have tV2 : Tendsto (fun ζ ↦ V ζ ^ 2) F (𝓝 0) :=
    (tendsto_inv₀_cobounded.mono_left hFc).congr' (hne.mono fun ζ h ↦ (hV2 h).symm)
  have tV : Tendsto V F (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at tV2 ⊢
    have := (Real.continuous_sqrt.tendsto 0).comp tV2
    rw [Real.sqrt_zero] at this
    refine this.congr fun ζ ↦ ?_
    simp [Real.sqrt_sq (norm_nonneg _)]
  have ty : Tendsto (fun ζ ↦ s * V ζ ^ 2) F (𝓝 0) := by simpa using tV2.const_mul s
  have t1 : Tendsto (fun ζ ↦ 1 + s * V ζ ^ 2) F (𝓝 1) := by simpa using ty.const_add 1
  have tη : Tendsto η F (𝓝 0) := by
    have h2 := (continuousAt_clog one_mem_slitPlane).tendsto.comp t1
    rw [log_one] at h2
    exact h2
  have h1 : ∀ᶠ ζ in F, 1 + s * V ζ ^ 2 ≠ 0 := t1.eventually_ne one_ne_zero
  have oV : ∀ {m n : ℕ}, m ≤ n → (fun ζ ↦ V ζ ^ n) =O[F] fun ζ ↦ V ζ ^ m := fun {m n} h ↦ by
    have h2 : (fun y : ℂ ↦ y ^ n) =O[𝓝 0] fun y ↦ y ^ m := by
      rcases h.eq_or_lt with rfl | h
      · exact isBigO_refl _ _
      · exact (isLittleO_pow_pow h).isBigO
    exact h2.comp_tendsto tV
  have oy : (fun ζ ↦ s * V ζ ^ 2) =O[F] fun ζ ↦ V ζ ^ 2 :=
    (isBigO_refl _ _).const_mul_left s
  -- the shift of the logarithm
  have hl : ∀ᶠ ζ in F, exp (l ζ) = ζ + s := by
    filter_upwards [hne, h1] with ζ h0 h1
    change exp (log ζ + log (1 + s * V ζ ^ 2)) = _
    rw [exp_add, exp_log h0, exp_log h1, hV2 h0]; field_simp
  -- `q = 1 + O(V²)`
  have tq : Tendsto q F (𝓝 1) := by
    have h2 : Continuous fun z : ℂ ↦ exp (z / 4) := by fun_prop
    have h3 := (h2.tendsto 0).comp tη
    rw [zero_div, exp_zero] at h3
    exact h3
  have oq : (fun ζ ↦ q ζ - 1) =O[F] fun ζ ↦ V ζ ^ 2 := by
    refine (((one_add_cpow_isBigO_one (1 / 4)).comp_tendsto ty).trans oy).congr' ?_ .rfl
    filter_upwards [h1] with ζ h1
    simp only [Function.comp]
    rw [cpow_def_of_ne_zero h1]
    change _ = exp (log (1 + s * V ζ ^ 2) / 4) - 1
    congr 2; ring
  have oqi : (fun ζ ↦ (q ζ)⁻¹ - 1) =O[F] fun ζ ↦ V ζ ^ 2 := by
    refine (((one_add_cpow_isBigO_one (-(1 / 4))).comp_tendsto ty).trans oy).congr' ?_ .rfl
    filter_upwards [h1] with ζ h1
    simp only [Function.comp]
    rw [cpow_def_of_ne_zero h1]
    change _ = (exp (log (1 + s * V ζ ^ 2) / 4))⁻¹ - 1
    rw [← exp_neg]
    congr 2; ring
  have bq : q =O[F] fun _ ↦ (1 : ℂ) := tq.isBigO_one ℂ
  have bqi : (fun ζ ↦ (q ζ)⁻¹) =O[F] fun _ ↦ (1 : ℂ) := (tq.inv₀ one_ne_zero).isBigO_one ℂ
  -- the difference of the phases
  set h : ℂ := s ^ 2 / 4 with hh
  have oD : (fun ζ ↦ D ζ - h * V ζ) =O[F] fun ζ ↦ V ζ ^ 3 := by
    have h2 := ((one_add_cpow_isBigO (3 / 2)).comp_tendsto ty).trans (oy.pow 3)
    have h3 := ((isBigO_refl (fun ζ ↦ x ζ ^ 6) F).mul h2).const_mul_left (2 / 3)
    refine (h3.congr' ?_ (.of_forall fun ζ ↦ ?_))
    · filter_upwards [h1, hne] with ζ h1 h0
      have e1 : exp (3 / 2 * l ζ) = x ζ ^ 6 * (1 + s * V ζ ^ 2) ^ (3 / 2 : ℂ) := by
        change exp (3 / 2 * (log ζ + log (1 + s * V ζ ^ 2))) = exp (log ζ / 4) ^ 6 * _
        rw [cpow_def_of_ne_zero h1, ← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
      have e2 : V ζ * x ζ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (hx0 ζ))
      simp only [Function.comp]
      change _ = 2 / 3 * exp (3 / 2 * l ζ) - (2 / 3 * x ζ ^ 6 + s * x ζ ^ 2) - h * V ζ
      rw [e1, hh]
      linear_combination (-s * x ζ ^ 2 * (V ζ * x ζ ^ 2 + 1) -
        s ^ 2 / 4 * V ζ * (V ζ ^ 2 * x ζ ^ 4 + V ζ * x ζ ^ 2 + 1)) * e2
    · have e2 : V ζ * x ζ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (hx0 ζ))
      change x ζ ^ 6 * (V ζ ^ 2) ^ 3 = V ζ ^ 3
      linear_combination V ζ ^ 3 * (V ζ ^ 2 * x ζ ^ 4 + V ζ * x ζ ^ 2 + 1) * e2
  have oD1 : D =O[F] V := by
    have h2 : (fun ζ ↦ V ζ ^ 3) =O[F] V := by simpa using oV (show 1 ≤ 3 by norm_num)
    refine ((oD.trans h2).add ((isBigO_refl V F).const_mul_left h)).congr_left fun ζ ↦ ?_
    ring
  have tD : Tendsto D F (𝓝 0) := oD1.trans_tendsto tV
  have oE : ∀ ε : ℂ, ε ^ 2 = 1 → (fun ζ ↦ exp (ε * D ζ) - (1 + ε * h * V ζ + h ^ 2 / 2 * V ζ ^ 2))
      =O[F] fun ζ ↦ V ζ ^ 3 := by
    intro ε hε
    have t2 : Tendsto (fun ζ ↦ ε * D ζ) F (𝓝 0) := by simpa using tD.const_mul ε
    have h2 : (fun z : ℂ ↦ exp z - (1 + z + z ^ 2 / 2)) =O[𝓝 0] fun z ↦ z ^ 3 := by
      refine (exp_sub_sum_range_isBigO_pow 3).congr_left fun z ↦ ?_
      simp [Finset.sum_range_succ, Nat.factorial]
    have h3 := (h2.comp_tendsto t2).trans ((oD1.const_mul_left ε).pow 3)
    have h4 : (fun ζ ↦ D ζ + h * V ζ) =O[F] fun _ ↦ (1 : ℂ) := by
      have : Tendsto (fun ζ ↦ D ζ + h * V ζ) F (𝓝 (0 + h * 0)) := tD.add (tV.const_mul h)
      exact this.isBigO_one ℂ
    have h5 := (oD.mul h4).const_mul_left (1 / 2)
    refine ((h3.add (oD.const_mul_left ε)).add (h5.congr_right fun _ ↦ mul_one _)).congr_left
      fun ζ ↦ ?_
    simp only [Function.comp]
    linear_combination (-(D ζ ^ 2) / 2) * hε
  -- the Airy functions
  obtain ⟨C, hC0, hC⟩ := exists_airyCol_bound
  have hcol : ∀ γ : ℝ, (∀ z ∈ S, |arg z / 2 + γ| ≤ π / 3) →
      (fun ζ ↦ airyColA (l ζ / 2 + γ * I) - 1) =O[F] (fun ζ ↦ V ζ ^ 3) ∧
      (fun ζ ↦ airyColB (l ζ / 2 + γ * I) - 1) =O[F] (fun ζ ↦ V ζ ^ 3) := by
    intro γ hγ
    have hη : ∀ᶠ ζ in F, |(η ζ).im| ≤ π / 12 ∧ |(η ζ).re| ≤ 1 := by
      have h2 := ((continuous_im.tendsto 0).comp tη).abs
      have h3 := ((continuous_re.tendsto 0).comp tη).abs
      rw [zero_im, abs_zero] at h2
      rw [zero_re, abs_zero] at h3
      exact ((h2.eventually (gt_mem_nhds (by positivity))).mono fun _ h ↦ le_of_lt h).and
        ((h3.eventually (gt_mem_nhds one_pos)).mono fun _ h ↦ le_of_lt h)
    have hbig : ∀ᶠ ζ in F, 1 ≤ Real.log ‖ζ‖ :=
      (Real.tendsto_log_atTop.comp
        (tendsto_norm_cobounded_atTop.mono_left hFc)).eventually_ge_atTop 1
    have hmem : ∀ᶠ ζ in F, ζ ∈ S := mem_inf_of_right (mem_principal_self S)
    have key : ∀ᶠ ζ in F, 0 ≤ (l ζ / 2 + γ * I).re ∧ |(l ζ / 2 + γ * I).im| ≤ π / 3 + π / 24 ∧
        Real.exp (-(3 * (l ζ / 2 + γ * I).re)) ≤ Real.exp (3 / 2) * ‖V ζ ^ 3‖ := by
      filter_upwards [hη, hbig, hmem] with ζ h2 h3 h4
      have e1 : (l ζ / 2 + γ * I).re = (Real.log ‖ζ‖ + (η ζ).re) / 2 := by
        change ((log ζ + η ζ) / 2 + γ * I).re = _
        simp [log_re]
      have e2 : (l ζ / 2 + γ * I).im = (arg ζ / 2 + γ) + (η ζ).im / 2 := by
        change ((log ζ + η ζ) / 2 + γ * I).im = _
        simp [log_im]; ring
      obtain ⟨h5, h6⟩ := abs_le.1 h2.2
      refine ⟨by rw [e1]; linarith, ?_, ?_⟩
      · rw [e2]
        refine (abs_add_le _ _).trans (add_le_add (hγ ζ h4) ?_)
        rw [abs_div, abs_two]; linarith [h2.1]
      · have e3 : ‖V ζ ^ 3‖ = Real.exp (-(3 / 2 * Real.log ‖ζ‖)) := by
          change ‖((exp (log ζ / 4) ^ 2)⁻¹) ^ 3‖ = _
          rw [← exp_natCast_mul, ← exp_neg, ← exp_natCast_mul, norm_exp]
          congr 1
          rw [show ((3 : ℕ) : ℂ) * -(((2 : ℕ) : ℂ) * (log ζ / 4)) = ((-(3 / 2) : ℝ) : ℂ) * log ζ by
            push_cast; ring, re_ofReal_mul, log_re]; ring
        rw [e3, ← Real.exp_add, e1]
        refine Real.exp_le_exp.2 ?_
        linarith
    constructor <;> refine .of_bound (C * Real.exp (3 / 2)) ?_ <;>
      filter_upwards [key] with ζ ⟨k1, k2, k3⟩
    · refine (hC _ k1 k2).1.trans ?_
      rw [mul_assoc]; gcongr
    · refine (hC _ k1 k2).2.trans ?_
      rw [mul_assoc]; gcongr
  obtain ⟨a1, b1⟩ := hcol γ₁ hS₁
  obtain ⟨a2, b2⟩ := hcol γ₂ hS₂
  -- the products
  have prod : ∀ (W : ℂ → ℂ) (ε : ℂ), ε ^ 2 = 1 → (fun ζ ↦ W ζ - 1) =O[F] (fun ζ ↦ V ζ ^ 3) →
      (fun ζ ↦ W ζ * exp (ε * D ζ) - (1 + ε * h * V ζ + h ^ 2 / 2 * V ζ ^ 2))
        =O[F] fun ζ ↦ V ζ ^ 3 := by
    intro W ε hε hW
    have h2 : (fun ζ ↦ exp (ε * D ζ)) =O[F] fun _ ↦ (1 : ℂ) := by
      have t2 : Tendsto (fun ζ ↦ ε * D ζ) F (𝓝 0) := by simpa using tD.const_mul ε
      exact ((continuous_exp.tendsto 0).comp t2).isBigO_one ℂ
    refine (((hW.mul h2).congr_right fun _ ↦ mul_one _).add (oE ε hε)).congr_left fun ζ ↦ ?_
    ring
  have A1 := prod _ (-1) (by norm_num) a1
  have A2 := prod _ 1 (by norm_num) a2
  have B1 := prod _ (-1) (by norm_num) b1
  have B2 := prod _ 1 (by norm_num) b2
  have O32 := oV (show 2 ≤ 3 by norm_num)
  have fin : (fun ζ ↦ V ζ ^ 2) =O[F] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)) := by
    refine .of_bound 1 ?_
    filter_upwards [hne] with ζ h0
    rw [hV2 h0, norm_inv, Real.rpow_neg_one, norm_inv, norm_norm, one_mul]
  have form : ∀ᶠ ζ in F, airyMat a j b k (ζ + s) * (p34Gauge s ζ)⁻¹ =
      !![(q ζ)⁻¹ * (airyColA (l ζ / 2 + γ₁ * I) * exp (-D ζ) +
          airyColA (l ζ / 2 + γ₂ * I) * exp (D ζ)) / 2,
        (q ζ)⁻¹ * (x ζ ^ 2)⁻¹ * I * (airyColA (l ζ / 2 + γ₂ * I) * exp (D ζ) -
          airyColA (l ζ / 2 + γ₁ * I) * exp (-D ζ)) / 2;
        q ζ * x ζ ^ 2 * I * (airyColB (l ζ / 2 + γ₁ * I) * exp (-D ζ) -
          airyColB (l ζ / 2 + γ₂ * I) * exp (D ζ)) / 2,
        q ζ * (airyColB (l ζ / 2 + γ₁ * I) * exp (-D ζ) +
          airyColB (l ζ / 2 + γ₂ * I) * exp (D ζ)) / 2] := by
    filter_upwards [hne, hl] with ζ h0 h2
    exact airyMat_mul_gauge h₁ h₂ h0 (x := x ζ) (η := η ζ) (D := D ζ) (q := q ζ) rfl h2 rfl rfl
  have hVi : ∀ ζ, (x ζ ^ 2)⁻¹ = V ζ := fun _ ↦ rfl
  have hVx : ∀ ζ, V ζ * x ζ ^ 2 = 1 := fun ζ ↦ inv_mul_cancel₀ (pow_ne_zero 2 (hx0 ζ))
  clear_value D q l η V x
  -- the four entries
  have E00 : (fun ζ ↦ (q ζ)⁻¹ * (airyColA (l ζ / 2 + γ₁ * I) * exp (-1 * D ζ) +
      airyColA (l ζ / 2 + γ₂ * I) * exp (1 * D ζ)) / 2 - 1) =O[F] fun ζ ↦ V ζ ^ 2 := by
    have h2 := (((A1.add A2).trans O32).const_mul_left (1 / 2)).add
      ((isBigO_refl (fun ζ ↦ V ζ ^ 2) F).const_mul_left (h ^ 2 / 2))
    refine (oqi.add ((bqi.mul h2).congr_right fun _ ↦ one_mul _)).congr_left fun ζ ↦ ?_
    ring
  have E11 : (fun ζ ↦ q ζ * (airyColB (l ζ / 2 + γ₁ * I) * exp (-1 * D ζ) +
      airyColB (l ζ / 2 + γ₂ * I) * exp (1 * D ζ)) / 2 - 1) =O[F] fun ζ ↦ V ζ ^ 2 := by
    have h2 := (((B1.add B2).trans O32).const_mul_left (1 / 2)).add
      ((isBigO_refl (fun ζ ↦ V ζ ^ 2) F).const_mul_left (h ^ 2 / 2))
    refine (oq.add ((bq.mul h2).congr_right fun _ ↦ one_mul _)).congr_left fun ζ ↦ ?_
    ring
  have E01 : (fun ζ ↦ (q ζ)⁻¹ * (x ζ ^ 2)⁻¹ * I * (airyColA (l ζ / 2 + γ₂ * I) * exp (1 * D ζ) -
      airyColA (l ζ / 2 + γ₁ * I) * exp (-1 * D ζ)) / 2) =O[F] fun ζ ↦ V ζ ^ 2 := by
    have h2 : (fun ζ ↦ V ζ ^ 3) =O[F] V := by simpa using oV (show 1 ≤ 3 by norm_num)
    have h3 := (((A2.sub A1).trans h2).const_mul_left (I / 2)).add
      ((isBigO_refl V F).const_mul_left (I * h))
    refine (((bqi.mul ((isBigO_refl V F).mul h3))).congr_right fun ζ ↦ ?_).congr_left fun ζ ↦ ?_
    · ring
    · rw [hVi]
      ring
  have E10 : (fun ζ ↦ q ζ * x ζ ^ 2 * I * (airyColB (l ζ / 2 + γ₁ * I) * exp (-1 * D ζ) -
      airyColB (l ζ / 2 + γ₂ * I) * exp (1 * D ζ)) / 2 + I * h) =O[F] fun ζ ↦ V ζ ^ 2 := by
    have h2 := (bq.mul ((isBigO_refl (fun ζ ↦ x ζ ^ 2) F).mul (B1.sub B2))).const_mul_left (I / 2)
    refine ((h2.congr_right fun ζ ↦ ?_).add (oq.const_mul_left (-I * h))).congr_left fun ζ ↦ ?_
    · linear_combination V ζ ^ 2 * hVx ζ
    · linear_combination (I * h * q ζ) * hVx ζ
  refine isBigO_matrix fun i j ↦ IsBigO.trans ?_ fin
  match i, j with
  | 0, 0 =>
    refine E00.congr' ?_ .rfl
    filter_upwards [form] with ζ hζ
    rw [Matrix.mul_assoc, hζ, p34AiryLeft, Matrix.mul_fin_two, neg_one_mul, one_mul]
    simp
  | 0, 1 =>
    refine E01.congr' ?_ .rfl
    filter_upwards [form] with ζ hζ
    rw [Matrix.mul_assoc, hζ, p34AiryLeft, Matrix.mul_fin_two, neg_one_mul, one_mul]
    simp
  | 1, 0 =>
    refine (E10.add (E00.const_mul_left (I * h))).congr' ?_ .rfl
    filter_upwards [form] with ζ hζ
    rw [Matrix.mul_assoc, hζ, p34AiryLeft, Matrix.mul_fin_two, neg_one_mul, one_mul]
    simp [hh]
    ring
  | 1, 1 =>
    refine (E11.add (E01.const_mul_left (I * h))).congr' ?_ .rfl
    filter_upwards [form] with ζ hζ
    rw [Matrix.mul_assoc, hζ, p34AiryLeft, Matrix.mul_fin_two, neg_one_mul, one_mul]
    simp [hh]
    ring

/-! ### The solution -/

/-- The entire matrices of the Airy parametrix, in the order `Ω₃, Ω₄, Ω₁, Ω₂` of `p34Sector`. -/
noncomputable def airyPiece : Fin 4 → ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  ![airyMat (-1) 2 1 1, airyMat 1 0 1 1, airyMat 1 0 (-1) 2, airyMat (-1) 1 (-1) 2]

/-- They are the sector pieces of `airyPsi`. -/
theorem airyPsi_eq_piece (ζ : ℂ) : airyPsi ζ = airyPiece (p34Sector ζ) ζ := by
  unfold airyPsi p34Sector
  split_ifs <;> rfl

/-- **The solution**: `[[1, 0], [i s² / 4, 1]]` times the Airy parametrix at `ζ + s`, with the
sector chosen by `arg ζ`. -/
noncomputable def p34Airy (s ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  p34AiryLeft s * airyPiece (p34Sector ζ) (ζ + s)

/-- If `ζ` and `ζ + s` have the same sector, then the Airy parametrix itself appears. -/
theorem p34Airy_eq_airyPsi {s ζ : ℂ} (h : p34Sector (ζ + s) = p34Sector ζ) :
    p34Airy s ζ = p34AiryLeft s * airyPsi (ζ + s) := by
  rw [p34Airy, airyPsi_eq_piece, h]

theorem p34Airy_isSectorial (s : ℂ) : IsSectorial p34Angle (p34Airy s)
    fun k ζ ↦ p34AiryLeft s * airyPiece k (ζ + s) := fun k ζ _ h ↦ by
  rw [p34Airy, p34Sector_eq h]

theorem differentiable_airyPiece (k : Fin 4) : Differentiable ℂ (airyPiece k) := by
  match k with
  | 0 | 1 | 2 | 3 => exact differentiable_airyMat _ _ _ _

private theorem differentiable_p34Piece (s : ℂ) (k : Fin 4) :
    Differentiable ℂ fun ζ ↦ p34AiryLeft s * airyPiece k (ζ + s) :=
  ((differentiable_airyPiece k).comp (differentiable_id.add_const s)).const_mul _

theorem p34Rho_zero : p34Rho 0 = 1 := by simp [p34Rho]

/-- The jump relations between the entire matrices, at every point. -/
theorem airyPiece_jump (w : ℂ) :
    (∀ j : Fin 3, airyPiece j.succ w = airyPiece j.castSucc w * p34Jump 0 1 j.castSucc) ∧
      airyPiece 0 w = airyPiece 3 w * p34Jump 0 1 3 := by
  have hs := airyY_sum w
  have hs' := airyY'_sum w
  have h0 : airyPiece 0 = airyMat (-1) 2 1 1 := rfl
  have h1 : airyPiece 1 = airyMat 1 0 1 1 := rfl
  have h2 : airyPiece 2 = airyMat 1 0 (-1) 2 := rfl
  have h3 : airyPiece 3 = airyMat (-1) 1 (-1) 2 := rfl
  constructor
  · intro j
    match j with
    | 0 =>
      change airyPiece 1 w = airyPiece 0 w * !![1, 0; -(p34Rho 0)⁻¹, 1]
      rw [h0, h1, p34Rho_zero, airyMat, airyMat, Matrix.mul_fin_two]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination (Real.sqrt 2 * Real.sqrt π : ℂ) * hs
      · linear_combination -(Real.sqrt 2 * Real.sqrt π : ℂ) * I * hs'
    | 1 =>
      change airyPiece 2 w = airyPiece 1 w * !![1, 1; 0, 1]
      rw [h1, h2, airyMat, airyMat, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination -(Real.sqrt 2 * Real.sqrt π : ℂ) * hs
      · linear_combination (Real.sqrt 2 * Real.sqrt π : ℂ) * I * hs'
    | 2 =>
      change airyPiece 3 w = airyPiece 2 w * !![1, 0; -p34Rho 0, 1]
      rw [h2, h3, p34Rho_zero, airyMat, airyMat, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination -(Real.sqrt 2 * Real.sqrt π : ℂ) * hs
      · linear_combination (Real.sqrt 2 * Real.sqrt π : ℂ) * I * hs'
  · change airyPiece 0 w = airyPiece 3 w * !![0, -1; 1, 0]
    rw [h0, h3, airyMat, airyMat, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The jumps are those of the Painlevé XXXIV problem. -/
theorem p34Airy_hasJump (s : ℂ) : (p34JumpData 0 1).HasJump (p34Airy s) := by
  have hc := fun k z ↦ (differentiable_p34Piece s k).continuous.continuousAt (x := z)
  exact (p34Airy_isSectorial s).hasJump p34Angle_sector (fun _ ↦ rfl)
    (fun k z _ _ ↦ hc k z) (fun k z _ _ ↦ hc _ z) (fun z _ _ ↦ hc 0 z)
    (fun j z _ _ ↦ by
      rw [(airyPiece_jump (z + s)).1 j, ← Matrix.mul_assoc]; rfl)
    fun z _ _ ↦ by
      rw [(airyPiece_jump (z + s)).2, ← Matrix.mul_assoc]; rfl

/-- Each piece is the one of `Ω₄` times the connection matrix of the sector. -/
private theorem airyPiece_conn (k : Fin 4) (w : ℂ) :
    airyPiece k w = airyPiece 1 w * p34Conn 0 1 k := by
  obtain ⟨h, -⟩ := airyPiece_jump w
  have h1 : airyPiece 1 w = airyPiece 0 w * p34Jump 0 1 0 := h 0
  have h2 : airyPiece 2 w = airyPiece 1 w * p34Jump 0 1 1 := h 1
  have h3 : airyPiece 3 w = airyPiece 2 w * p34Jump 0 1 2 := h 2
  match k with
  | 0 =>
    rw [h1, Matrix.mul_assoc]
    have : p34Jump 0 1 0 * p34Conn 0 1 0 = 1 := by
      change !![1, 0; -(p34Rho 0)⁻¹, 1] * !![1, 0; (p34Rho 0)⁻¹, 1] = 1
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
    rw [this, Matrix.mul_one]
  | 1 => exact (Matrix.mul_one _).symm
  | 2 => exact h2
  | 3 =>
    rw [h3, h2, Matrix.mul_assoc]
    congr 1
    change !![1, 1; 0, 1] * !![1, 0; -p34Rho 0, 1] = !![1 - 1 * p34Rho 0, 1; -p34Rho 0, 1]
    rw [Matrix.mul_fin_two]; simp [sub_eq_add_neg]

/-- For `α = 0`, `b = 1` there is no logarithm. -/
theorem P34Rel.log_eq_zero {κ c : ℂ} (h : P34Rel 0 1 κ c) : κ = 0 := by
  have h1 := h.const
  rw [p34Rho_zero] at h1
  have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  refine (mul_eq_zero.1 (?_ : (2 * π * I : ℂ) * κ = 0)).resolve_left h2
  linear_combination h1

/-- The local form at the origin. -/
theorem p34Airy_local {κ c : ℂ} (h : P34Rel 0 1 κ c) (s : ℂ) :
    HasLocalForm (p34Local 0 1 κ c) (p34Airy s) (p34JumpData 0 1).contour 0 := by
  have hκ := h.log_eq_zero
  subst hκ
  refine ⟨fun ζ ↦ p34AiryLeft s * airyPiece 1 (ζ + s) * !![1, -c; 0, 1],
    .of_forall fun z ↦ ((differentiable_p34Piece s 1).mul_const _) z, ?_⟩
  refine .of_forall fun z ↦ ?_
  have e : p34Pow 0 0 c (log z) = !![1, c; 0, 1] := by simp [p34Pow]
  rw [p34Local, e, p34Airy, airyPiece_conn]
  have e1 : !![1, -c; 0, 1] * !![1, c; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  rw [← Matrix.mul_assoc (_ * !![1, -c; 0, 1]), Matrix.mul_assoc _ !![1, -c; 0, 1], e1,
    Matrix.mul_one, Matrix.mul_assoc]

/-! ### The behaviour at infinity -/

private theorem phase_10 : AiryPhase₁ 1 0 0 := by constructor <;> simp

private theorem phase_11 : AiryPhase₁ (-1) 1 (-(2 * π / 3)) := by
  constructor <;> try simp only [cubeRoot_exp, ← exp_natCast_mul, neg_one_mul, neg_exp']
  · exact exp_shift 1 (by push_cast; ring)
  · exact exp_shift 1 (by push_cast; ring)
  · exact exp_shift 1 (by push_cast; ring)
  · rw [← exp_zero]; exact exp_shift (-1) (by push_cast; ring)

private theorem phase_12 : AiryPhase₁ (-1) 2 (2 * π / 3) := by
  constructor <;> try simp only [cubeRoot_exp, ← exp_natCast_mul, neg_one_mul, neg_exp']
  · exact exp_shift 0 (by push_cast; ring)
  · exact exp_shift 1 (by push_cast; ring)
  · exact exp_shift 2 (by push_cast; ring)
  · rw [← exp_zero]; exact exp_shift 1 (by push_cast; ring)

private theorem I_mul_exp (x : ℂ) : I * exp x = exp (π / 2 * I + x) := by
  rw [exp_add, exp_pi_div_two_mul_I]

private theorem phase_22 : AiryPhase₂ (-1) 2 (-(π / 3)) := by
  constructor <;> try simp only [cubeRoot_exp, ← exp_natCast_mul, neg_one_mul, I_mul_exp,
    neg_exp']
  · exact exp_shift 1 (by push_cast; ring)
  · exact exp_shift 1 (by push_cast; ring)
  · exact exp_shift 1 (by push_cast; ring)
  · rw [← exp_pi_mul_I]; exact exp_shift (-1) (by push_cast; ring)

private theorem phase_21 : AiryPhase₂ 1 1 (π / 3) := by
  constructor <;> try simp only [cubeRoot_exp, ← exp_natCast_mul, one_mul, I_mul_exp,
    neg_exp']
  · exact exp_shift 0 (by push_cast; ring)
  · exact exp_shift 0 (by push_cast; ring)
  · exact exp_shift 0 (by push_cast; ring)
  · rw [← exp_pi_mul_I]; exact exp_shift 0 (by push_cast; ring)

/-- The behaviour at infinity in each sector. -/
theorem p34Airy_isBigO_sector (s : ℂ) (k : Fin 4) :
    (fun ζ ↦ p34AiryLeft s * airyPiece k (ζ + s) * (p34Gauge s ζ)⁻¹ - 1)
      =O[cobounded ℂ ⊓ 𝓟 {z | arg z ∈ Ioo (sectorLo p34Angle k) (p34Angle k)}]
        fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)) := by
  have hπ := Real.pi_pos
  match k with
  | 0 =>
    refine airyMat_shift_isBigO phase_12 phase_21 (fun z hz ↦ ?_) (fun z hz ↦ ?_) s <;>
    · have h1 : -π < arg z := hz.1
      have h2 : arg z < -(2 * π / 3) := hz.2
      rw [abs_le]; constructor <;> linarith
  | 1 =>
    refine airyMat_shift_isBigO phase_10 phase_21 (fun z hz ↦ ?_) (fun z hz ↦ ?_) s <;>
    · have h1 : -(2 * π / 3) < arg z := hz.1
      have h2 : arg z < 0 := hz.2
      rw [abs_le]; constructor <;> linarith
  | 2 =>
    refine airyMat_shift_isBigO phase_10 phase_22 (fun z hz ↦ ?_) (fun z hz ↦ ?_) s <;>
    · have h1 : 0 < arg z := hz.1
      have h2 : arg z < 2 * π / 3 := hz.2
      rw [abs_le]; constructor <;> linarith
  | 3 =>
    refine airyMat_shift_isBigO phase_11 phase_22 (fun z hz ↦ ?_) (fun z hz ↦ ?_) s <;>
    · have h1 : 2 * π / 3 < arg z := hz.1
      have h2 : arg z < π := hz.2
      rw [abs_le]; constructor <;> linarith

/-- The behaviour at infinity. -/
theorem p34Airy_isBigO (s : ℂ) : (fun ζ ↦ p34Airy s ζ * (p34Gauge s ζ)⁻¹ - 1)
    =O[cobounded ℂ ⊓ 𝓟 (p34JumpData 0 1).contourᶜ] fun ζ ↦ ‖ζ‖ ^ (-(1 : ℝ)) := by
  refine isBigO_of_cover
    (S := fun k ↦ {z | arg z ∈ Ioo (sectorLo p34Angle k) (p34Angle k)}) (fun k ↦ ?_) ?_
  · have hle : cobounded ℂ ⊓ 𝓟 (p34JumpData 0 1).contourᶜ ⊓
        𝓟 {z | arg z ∈ Ioo (sectorLo p34Angle k) (p34Angle k)} ≤
        cobounded ℂ ⊓ 𝓟 {z | arg z ∈ Ioo (sectorLo p34Angle k) (p34Angle k)} :=
      inf_le_inf_right _ inf_le_left
    refine ((p34Airy_isBigO_sector s k).mono hle).congr' ?_ .rfl
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    rw [p34Airy, p34Sector_eq hz]
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    exact (p34Angle_sector.exists_sector (fun _ ↦ rfl) hz).2

/-- For all admissible constants `κ`, `c` of the local form, that is `κ = 0` and any `c`. -/
theorem p34Airy_isSolution_of_rel {κ c : ℂ} (h : P34Rel 0 1 κ c) (s : ℂ) :
    (p34RHP 0 1 κ c s).IsSolution (p34Airy s) where
  differentiableOn := (p34Airy_isSectorial s).differentiableOn p34Angle_sector (fun _ ↦ rfl)
    fun k z _ _ ↦ differentiable_p34Piece s k z
  hasJump := p34Airy_hasJump s
  localBehavior := p34Airy_local h s
  isBigO := by
    refine (p34Airy_isBigO s).congr_left fun ζ ↦ ?_
    simp [p34RHP]

/-- **Painlevé XXXIV with `α = 0`, `b = 1` is the Airy parametrix.** For every complex `s`, the
function `[[1, 0], [i s² / 4, 1]] Ψ_Ai (ζ + s)`, with the sector chosen by `arg ζ`, solves the model
problem with the constants of the chapter. -/
theorem p34Airy_isSolution (s : ℂ) :
    (p34RHP 0 1 (p34Log 0) (p34Const 0) s).IsSolution (p34Airy s) :=
  p34Airy_isSolution_of_rel (p34Rel_std 0) s

/-- **Every solution of the Painlevé XXXIV problem with `α = 0`, `b = 1` is the Airy parametrix** at
`ζ + s`, up to the constant left factor. -/
theorem p34_eq_airy {s : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (p34RHP 0 1 (p34Log 0) (p34Const 0) s).IsSolution Ψ) :
    ∀ ζ ∈ (p34RHP 0 1 (p34Log 0) (p34Const 0) s).contourᶜ,
      Ψ ζ = !![1, 0; I * s ^ 2 / 4, 1] * airyPiece (p34Sector ζ) (ζ + s) :=
  p34_unique h (p34Airy_isSolution s)

end RiemannHilbert
