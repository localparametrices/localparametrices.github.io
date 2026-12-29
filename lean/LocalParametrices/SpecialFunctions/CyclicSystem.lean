module

public import LocalParametrices.SpecialFunctions.TailEstimate
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Formal and actual solutions of a cyclic linear system at infinity

The equation `∏ (ϑ - b j) f = (-1) ^ q z f`, written in the variable `t = z ^ (1 / q)` for the
functions `X j = exp (q t) t ^ (-g) (-t) ^ (-j) ϑ ^ j f`, becomes the system

`X j' = q (X j - X (j + 1)) - (g + j) / t * X j`, for `j < q`, with
`X q = X 0 - ∑ m < q, e m (-t) ^ (m - q) X m`,

where `e m` are the coefficients of the polynomial `∏ (x - b j)`. We put `q = r + 1`.

* `cyclicQ`: the coefficients of the formal solution `X j = ∑ n, Q n j t ^ (-n)`.
* `IsCyclicSolution`: the system.
* `IsCyclicSolution.exists_norm_sub_le`: if a solution tends to a constant `c` along rays, in a
  direction in which the other modes grow, then it is asymptotic to `c` times the formal solution.
-/

@[expose] public section

open Complex Filter Topology Set Finset
open scoped Real

namespace RiemannHilbert

/-! ### The formal solution -/

/-- The coefficients of the formal solution. The first index is the power of `1 / t`. -/
noncomputable def cyclicQ (r : ℕ) (g : ℂ) (e : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | n + 1, j =>
    (∑ l ∈ range (r + 1), (g + l - (n + 1)) / (r + 1) *
        -∑ i ∈ range l, (g + i - n) / (r + 1) * cyclicQ r g e n i +
      e r * -∑ i ∈ range r, (g + i - n) / (r + 1) * cyclicQ r g e n i -
      ∑ i ∈ range (n + 1), if i + 1 ≤ r then
        e (r - 1 - i) * (-1) ^ i * cyclicQ r g e (n - i) (r - 1 - i) else 0) / (n + 1) +
    -∑ i ∈ range j, (g + i - n) / (r + 1) * cyclicQ r g e n i
  termination_by n => n
  decreasing_by all_goals omega

variable {r : ℕ} {g : ℂ} {e : ℕ → ℂ}

@[simp] theorem cyclicQ_zero (j : ℕ) : cyclicQ r g e 0 j = 1 := by rw [cyclicQ]

/-- The recursion in the second index. -/
theorem cyclicQ_succ_succ (n j : ℕ) : cyclicQ r g e (n + 1) (j + 1) =
    cyclicQ r g e (n + 1) j - (g + j - n) / (r + 1) * cyclicQ r g e n j := by
  rw [cyclicQ, cyclicQ, sum_range_succ _ j]; ring

theorem cyclicQ_eq_sub_sum (n j : ℕ) : cyclicQ r g e (n + 1) j =
    cyclicQ r g e (n + 1) 0 - ∑ i ∈ range j, (g + i - n) / (r + 1) * cyclicQ r g e n i := by
  induction j with
  | zero => simp
  | succ j ih => rw [cyclicQ_succ_succ, ih, sum_range_succ]; ring

theorem sum_exponents (hg : g = -e r - r / 2) (x : ℂ) :
    ∑ l ∈ range (r + 1), (g + l - x) / (r + 1) = -e r - x := by
  have h0 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast r.succ_ne_zero
  have h1 : ∑ l ∈ range (r + 1), (l : ℂ) = r * (r + 1) / 2 := by
    have := congrArg (Nat.cast (R := ℂ)) (Finset.sum_range_id_mul_two (r + 1))
    push_cast at this
    rw [eq_div_iff two_ne_zero, this]; ring
  simp only [div_eq_mul_inv _ ((r : ℂ) + 1)]
  rw [← Finset.sum_mul, sum_sub_distrib, sum_add_distrib, h1, hg]
  simp only [sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- The closing relation, in the form which determines the coefficients. -/
theorem cyclicQ_closing_aux (hg : g = -e r - r / 2) (n : ℕ) :
    ∑ l ∈ range (r + 1), (g + l - n) / (r + 1) * cyclicQ r g e n l =
      -e r * cyclicQ r g e n r + ∑ i ∈ range n, if i + 1 ≤ r then
        e (r - 1 - i) * (-1) ^ i * cyclicQ r g e (n - 1 - i) (r - 1 - i) else 0 := by
  cases n with
  | zero =>
    have := sum_exponents hg 0
    simpa using this
  | succ n =>
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    set T : ℕ → ℂ := fun j ↦ -∑ i ∈ range j, (g + i - n) / (r + 1) * cyclicQ r g e n i with hT
    set V := ∑ i ∈ range (n + 1), if i + 1 ≤ r then
        e (r - 1 - i) * (-1) ^ i * cyclicQ r g e (n - i) (r - 1 - i) else 0 with hV
    set W := ∑ l ∈ range (r + 1), (g + l - (n + 1)) / (r + 1) * T l with hW
    set M := (W + e r * T r - V) / (n + 1) with hM
    have h1 : ∀ j, cyclicQ r g e (n + 1) j = M + T j := fun j ↦ by rw [cyclicQ]
    have h2 := sum_exponents hg ((n : ℂ) + 1)
    have h3 : M * (n + 1) = W + e r * T r - V := by rw [hM]; field_simp
    simp only [h1, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
    simp only [mul_add, sum_add_distrib, ← Finset.sum_mul, h2]
    rw [← hW]
    clear_value M W V T
    linear_combination hV - h3

/-- **The closing relation** of the formal solution. -/
theorem cyclicQ_closing (hg : g = -e r - r / 2) (n : ℕ) :
    cyclicQ r g e (n + 1) (r + 1) = cyclicQ r g e (n + 1) 0 -
      ∑ i ∈ range (n + 1), if i ≤ r then
        e (r - i) * (-1) ^ (i + 1) * cyclicQ r g e (n - i) (r - i) else 0 := by
  rw [cyclicQ_eq_sub_sum, cyclicQ_closing_aux hg n, sum_range_succ']
  have : ∀ i, (if i + 1 ≤ r then e (r - (i + 1)) * (-1) ^ (i + 1 + 1) *
      cyclicQ r g e (n - (i + 1)) (r - (i + 1)) else 0) = if i + 1 ≤ r then
      e (r - 1 - i) * (-1) ^ i * cyclicQ r g e (n - 1 - i) (r - 1 - i) else 0 := fun i ↦ by
    split_ifs
    · rw [show r - (i + 1) = r - 1 - i by omega, show n - (i + 1) = n - 1 - i by omega]; ring
    · rfl
  simp only [this]
  simp
  ring

/-- A partial sum of the formal solution. -/
noncomputable def cyclicSum (r : ℕ) (g : ℂ) (e : ℕ → ℂ) (N j : ℕ) (t : ℂ) : ℂ :=
  ∑ n ∈ range N, cyclicQ r g e n j * t⁻¹ ^ n

theorem hasDerivAt_cyclicSum (N j : ℕ) {t : ℂ} (ht : t ≠ 0) :
    HasDerivAt (cyclicSum r g e (N + 1) j)
      ((r + 1) * (cyclicSum r g e (N + 1) j t - cyclicSum r g e (N + 1) (j + 1) t) -
        (g + j) / t * cyclicSum r g e (N + 1) j t +
        (g + j - N) * cyclicQ r g e N j * t⁻¹ ^ (N + 1)) t := by
  have h0 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast r.succ_ne_zero
  have h1 : HasDerivAt (cyclicSum r g e (N + 1) j)
      (∑ n ∈ range (N + 1), -(n * cyclicQ r g e n j * t⁻¹ ^ (n + 1))) t := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    refine (((hasDerivAt_inv ht).fun_pow n).const_mul (cyclicQ r g e n j)).congr_deriv ?_
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, ← inv_pow]; push_cast; ring
  refine h1.congr_deriv ?_
  have h2 : (r + 1 : ℂ) * (cyclicSum r g e (N + 1) j t - cyclicSum r g e (N + 1) (j + 1) t) =
      ∑ n ∈ range N, (g + j - n) * cyclicQ r g e n j * t⁻¹ ^ (n + 1) := by
    rw [cyclicSum, cyclicSum, ← sum_sub_distrib, sum_range_succ', mul_add, mul_sum]
    simp only [cyclicQ_zero, sub_self, mul_zero, add_zero]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [cyclicQ_succ_succ]
    field_simp
    ring
  rw [h2, cyclicSum, mul_sum, sum_range_succ, sum_range_succ (fun n ↦ (g + j) / t * _),
    add_comm (∑ n ∈ range N, (g + j) / t * _), ← sub_sub, sub_right_comm, ← sum_sub_distrib]
  have h3 : ∀ n : ℕ, (g + j - n) * cyclicQ r g e n j * t⁻¹ ^ (n + 1) -
      (g + j) / t * (cyclicQ r g e n j * t⁻¹ ^ n) = -(n * cyclicQ r g e n j * t⁻¹ ^ (n + 1)) :=
    fun n ↦ by rw [pow_succ]; ring
  simp only [h3]
  rw [pow_succ]
  ring

/-- The defect of the closing relation for a partial sum. -/
noncomputable def cyclicDefect (r : ℕ) (g : ℂ) (e : ℕ → ℂ) (N : ℕ) (t : ℂ) : ℂ :=
  cyclicSum r g e (N + 1) (r + 1) t - cyclicSum r g e (N + 1) 0 t +
    ∑ m ∈ range (r + 1), e m * (-t)⁻¹ ^ (r + 1 - m) * cyclicSum r g e (N + 1) m t

theorem exists_norm_cyclicDefect_le (hg : g = -e r - r / 2) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℂ, 1 ≤ ‖t‖ →
      ‖cyclicDefect r g e N t‖ ≤ K * (‖t‖⁻¹) ^ (N + 1) := by
  set F : ℕ → ℕ → ℂ := fun i p ↦ e (r - i) * (-1) ^ (i + 1) * cyclicQ r g e p (r - i) with hF
  refine ⟨∑ i ∈ range (r + 1), ∑ p ∈ range (N + 1), ‖F i p‖, by positivity, fun t ht ↦ ?_⟩
  have h1 : ∑ m ∈ range (r + 1), e m * (-t)⁻¹ ^ (r + 1 - m) * cyclicSum r g e (N + 1) m t =
      ∑ i ∈ range (r + 1), ∑ p ∈ range (N + 1), F i p * t⁻¹ ^ (i + p + 1) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show r + 1 - 1 - i = r - i by omega, show r + 1 - (r - i) = i + 1 by omega, cyclicSum,
      mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [hF]
    rw [inv_neg, neg_pow, show i + p + 1 = i + 1 + p by ring, pow_add _ (i + 1) p]
    ring
  have h2 : cyclicSum r g e (N + 1) (r + 1) t - cyclicSum r g e (N + 1) 0 t =
      -∑ i ∈ range (r + 1), ∑ p ∈ range (N + 1),
        if i + p < N then F i p * t⁻¹ ^ (i + p + 1) else 0 := by
    have h3 : cyclicSum r g e (N + 1) (r + 1) t - cyclicSum r g e (N + 1) 0 t =
        -∑ n ∈ range N, ∑ i ∈ range (n + 1),
          if i ≤ r then F i (n - i) * t⁻¹ ^ (n + 1) else 0 := by
      rw [cyclicSum, cyclicSum, ← sum_sub_distrib, sum_range_succ', ← sum_neg_distrib]
      simp only [cyclicQ_zero, sub_self, add_zero]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [cyclicQ_closing hg, sub_mul, sub_sub_cancel_left, sum_mul]
      refine congrArg Neg.neg (sum_congr rfl fun i _ ↦ ?_)
      split_ifs
      · rfl
      · rw [zero_mul]
    rw [h3]
    refine congrArg Neg.neg ?_
    rw [sum_sigma', sum_sigma', ← sum_filter, ← sum_filter]
    refine sum_nbij' (fun x ↦ ⟨x.2, x.1 - x.2⟩) (fun x ↦ ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, i⟩ h
      simp only [mem_filter, mem_sigma, Finset.mem_range] at h ⊢
      omega
    · rintro ⟨i, p⟩ h
      simp only [mem_filter, mem_sigma, Finset.mem_range] at h ⊢
      omega
    · rintro ⟨n, i⟩ h
      simp only [mem_filter, mem_sigma, Finset.mem_range] at h
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
    · rintro ⟨i, p⟩ h
      simp
    · rintro ⟨n, i⟩ h
      simp only [mem_filter, mem_sigma, Finset.mem_range] at h
      simp only
      rw [show i + (n - i) + 1 = n + 1 by omega]
  rw [cyclicDefect, h1, h2, neg_add_eq_sub, ← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_)
  have h4 : 0 ≤ ‖t‖⁻¹ := by positivity
  have h5 : ‖t‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  split_ifs with h
  · rw [sub_self, norm_zero]; positivity
  · rw [sub_zero, norm_mul, norm_pow, norm_inv]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h4 h5 (by omega)) (norm_nonneg _)

/-! ### Discrete Fourier transform -/

/-- The primitive root of unity `exp (2 π i / (r + 1))`. -/
noncomputable def cyclicRoot (r : ℕ) : ℂ := exp (2 * π * I / (r + 1 : ℕ))

theorem isPrimitiveRoot_cyclicRoot (r : ℕ) : IsPrimitiveRoot (cyclicRoot r) (r + 1) :=
  Complex.isPrimitiveRoot_exp _ r.succ_ne_zero

theorem norm_cyclicRoot (r : ℕ) : ‖cyclicRoot r‖ = 1 :=
  (isPrimitiveRoot_cyclicRoot r).norm'_eq_one r.succ_ne_zero

/-- The modes of a vector `z 0, …, z r`. -/
noncomputable def cyclicMode (r k : ℕ) (z : ℕ → ℂ) : ℂ :=
  ∑ j ∈ range (r + 1), cyclicRoot r ^ (k * j) * z j

theorem sum_cyclicRoot_pow {j l : ℕ} (hj : j ≤ r) (hl : l ≤ r) :
    ∑ k ∈ range (r + 1), (cyclicRoot r ^ (k * j))⁻¹ * cyclicRoot r ^ (k * l) =
      if j = l then (r + 1 : ℂ) else 0 := by
  have h := isPrimitiveRoot_cyclicRoot r
  have h0 : cyclicRoot r ≠ 0 := h.ne_zero r.succ_ne_zero
  split_ifs with hjl
  · subst hjl
    simp [inv_mul_cancel₀ (pow_ne_zero _ h0)]
  · set x := (cyclicRoot r ^ j)⁻¹ * cyclicRoot r ^ l
    have h1 : x ≠ 1 := by
      intro hx
      rw [inv_mul_eq_one₀ (pow_ne_zero _ h0)] at hx
      exact hjl (h.pow_inj (by omega) (by omega) hx)
    have h2 : x ^ (r + 1) = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm l, pow_mul, pow_mul,
        h.pow_eq_one]
      simp
    have h3 : ∀ k, (cyclicRoot r ^ (k * j))⁻¹ * cyclicRoot r ^ (k * l) = x ^ k := fun k ↦ by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm l]
    simp only [h3]
    have := geom_sum_mul x (r + 1)
    rw [h2, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)

/-- Inversion of the discrete Fourier transform. -/
theorem sum_cyclicMode {j : ℕ} (hj : j ≤ r) (z : ℕ → ℂ) :
    ∑ k ∈ range (r + 1), (cyclicRoot r ^ (k * j))⁻¹ * cyclicMode r k z = (r + 1) * z j := by
  simp only [cyclicMode, mul_sum]
  rw [sum_comm]
  have h1 : ∀ l ∈ range (r + 1), ∑ k ∈ range (r + 1),
      (cyclicRoot r ^ (k * j))⁻¹ * (cyclicRoot r ^ (k * l) * z l) =
        if j = l then (r + 1) * z l else 0 := by
    intro l hl
    simp only [← mul_assoc]
    rw [← sum_mul, sum_cyclicRoot_pow hj (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)), ite_mul,
      zero_mul]
  rw [sum_congr rfl h1, sum_ite_eq,
    ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))]

/-- The mean value `z j - a / (r + 1)`, with `a` the neutral mode, only involves the other
modes. -/
theorem norm_sub_cyclicMode_zero_le {j : ℕ} (hj : j ≤ r) {z : ℕ → ℂ} {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ k < r, ‖cyclicMode r (k + 1) z‖ ≤ U) : ‖z j - cyclicMode r 0 z / (r + 1)‖ ≤ U := by
  have h0 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast r.succ_ne_zero
  have h1 := sum_cyclicMode hj z
  rw [sum_range_succ'] at h1
  simp only [zero_mul, pow_zero, inv_one, one_mul] at h1
  have h2 : z j - cyclicMode r 0 z / (r + 1) = (∑ k ∈ range r,
      (cyclicRoot r ^ ((k + 1) * j))⁻¹ * cyclicMode r (k + 1) z) / (r + 1) := by
    rw [eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0]; linear_combination -h1
  have h3 : ‖((r : ℂ) + 1)‖ = r + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; ring
  rw [h2, norm_div, h3, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ U fun k hk ↦ ?_).trans ?_)
  · rw [norm_mul, norm_inv, norm_pow, norm_cyclicRoot]
    simpa using h k (Finset.mem_range.1 hk)
  · rw [card_range, nsmul_eq_mul]; nlinarith

theorem norm_le_of_cyclicMode {j : ℕ} (hj : j ≤ r) {z : ℕ → ℂ} {S : ℝ}
    (h0 : ‖cyclicMode r 0 z‖ ≤ S) (h : ∀ k < r, ‖cyclicMode r (k + 1) z‖ ≤ S) : ‖z j‖ ≤ S := by
  have hr0 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast r.succ_ne_zero
  have h1 := sum_cyclicMode hj z
  have h3 : ‖((r : ℂ) + 1)‖ = r + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; ring
  have h4 : ‖((r : ℂ) + 1) * z j‖ ≤ (r + 1) * S := by
    rw [← h1]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ S fun k hk ↦ ?_).trans ?_)
    · rw [norm_mul, norm_inv, norm_pow, norm_cyclicRoot, one_pow, inv_one, one_mul]
      cases k with
      | zero => exact h0
      | succ k => exact h k (by simpa using hk)
    · rw [card_range, nsmul_eq_mul]; push_cast; rfl
  rw [norm_mul, h3] at h4
  exact le_of_mul_le_mul_left h4 (by positivity)

theorem norm_cyclicMode_le (k : ℕ) {z : ℕ → ℂ} {S : ℝ} (h : ∀ j ≤ r, ‖z j‖ ≤ S) :
    ‖cyclicMode r k z‖ ≤ (r + 1) * S := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ S fun j hj ↦ ?_).trans ?_)
  · rw [norm_mul, norm_pow, norm_cyclicRoot, one_pow, one_mul]
    exact h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · rw [card_range, nsmul_eq_mul]; push_cast; rfl

/-- The modes of the shifted vector. -/
theorem cyclicMode_shift (k : ℕ) (z : ℕ → ℂ) :
    cyclicMode r k (fun j ↦ z (j + 1)) =
      (cyclicRoot r ^ k)⁻¹ * (cyclicMode r k z + z (r + 1) - z 0) := by
  have h := isPrimitiveRoot_cyclicRoot r
  have h0 : cyclicRoot r ≠ 0 := h.ne_zero r.succ_ne_zero
  have h1 : ∑ j ∈ range (r + 1), cyclicRoot r ^ (k * (j + 1)) * z (j + 1) =
      cyclicMode r k z + z (r + 1) - z 0 := by
    have h2 := sum_range_succ' (fun j ↦ cyclicRoot r ^ (k * j) * z j) (r + 1)
    rw [sum_range_succ] at h2
    have h3 : cyclicRoot r ^ (k * (r + 1)) = 1 := by
      rw [mul_comm, pow_mul, h.pow_eq_one, one_pow]
    rw [h3] at h2
    simp only [mul_zero, pow_zero, one_mul] at h2
    rw [cyclicMode]
    linear_combination -h2
  rw [← h1, cyclicMode, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_add, mul_one, pow_add]
  field_simp

/-! ### Actual solutions -/

/-- The cyclic system in the variable `t = z ^ (1 / (r + 1))`. -/
structure IsCyclicSolution (r : ℕ) (g : ℂ) (e : ℕ → ℂ) (U : Set ℂ) (X : ℕ → ℂ → ℂ) : Prop where
  hasDerivAt : ∀ t ∈ U, ∀ j ≤ r,
    HasDerivAt (X j) ((r + 1) * (X j t - X (j + 1) t) - (g + j) / t * X j t) t
  closing : ∀ t ∈ U, X (r + 1) t = X 0 t - ∑ m ∈ range (r + 1), e m * (-t)⁻¹ ^ (r + 1 - m) * X m t

theorem norm_natCast_add_one (r : ℕ) : ‖((r : ℂ) + 1)‖ = r + 1 := by
  rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; ring

/-- The inhomogeneous term of the `k`-th mode. -/
noncomputable def cyclicForce (r : ℕ) (g t : ℂ) (z δ : ℕ → ℂ) (k : ℕ) : ℂ :=
  -((r + 1) * (cyclicRoot r ^ k)⁻¹ * (z (r + 1) - z 0)) -
    cyclicMode r k (fun j ↦ (g + j) / t * z j + δ j)

theorem norm_coeff_le (g : ℂ) {j : ℕ} (hj : j ≤ r) (t : ℂ) :
    ‖(g + j) / t‖ ≤ (‖g‖ + r) / ‖t‖ := by
  rw [norm_div]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_natCast]
  gcongr

theorem norm_cyclicForce_le {t : ℂ} (ht : 1 ≤ ‖t‖) {z δ : ℕ → ℂ} {Δ : ℂ} {S K : ℝ}
    (hz : ∀ j ≤ r, ‖z j‖ ≤ S)
    (hc : z (r + 1) = z 0 - ∑ m ∈ range (r + 1), e m * (-t)⁻¹ ^ (r + 1 - m) * z m - Δ)
    (hΔ : ‖Δ‖ ≤ K) (hδ : ∀ j ≤ r, ‖δ j‖ ≤ K) (k : ℕ) :
    ‖cyclicForce r g t z δ k‖ ≤
      (r + 1) * (∑ m ∈ range (r + 1), ‖e m‖ + ‖g‖ + r) / ‖t‖ * S + 2 * (r + 1) * K := by
  have ht0 : 0 < ‖t‖ := by linarith
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have h1 : ‖∑ m ∈ range (r + 1), e m * (-t)⁻¹ ^ (r + 1 - m) * z m‖ ≤
      (∑ m ∈ range (r + 1), ‖e m‖) / ‖t‖ * S := by
    rw [div_eq_mul_inv, sum_mul, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm ↦ ?_)
    have hm' : m ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [norm_mul, norm_mul, norm_pow, norm_inv, norm_neg]
    gcongr
    · exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) (by omega)
    · exact hz m hm'
  have h2 : ‖z (r + 1) - z 0‖ ≤ (∑ m ∈ range (r + 1), ‖e m‖) / ‖t‖ * S + K := by
    rw [hc, show ∀ x y w : ℂ, x - y - w - x = -(y + w) by intros; ring, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add h1 hΔ)
  have h3 : ‖cyclicMode r k (fun j ↦ (g + j) / t * z j + δ j)‖ ≤
      (r + 1) * ((‖g‖ + r) / ‖t‖ * S + K) := by
    refine norm_cyclicMode_le k fun j hj ↦ (norm_add_le _ _).trans (add_le_add ?_ (hδ j hj))
    rw [norm_mul]
    exact mul_le_mul (norm_coeff_le g hj t) (hz j hj) (norm_nonneg _) (by positivity)
  rw [cyclicForce]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul, norm_natCast_add_one, norm_inv, norm_pow, norm_cyclicRoot,
    one_pow, inv_one, mul_one]
  calc _ ≤ (r + 1) * ((∑ m ∈ range (r + 1), ‖e m‖) / ‖t‖ * S + K) +
        (r + 1) * ((‖g‖ + r) / ‖t‖ * S + K) := by gcongr
    _ = _ := by ring

/-- In the neutral mode, the terms of order `1 / t` cancel. -/
theorem norm_cyclicForce_zero_le (hg : g = -e r - r / 2) {t : ℂ} (ht : 1 ≤ ‖t‖) {z δ : ℕ → ℂ}
    {Δ : ℂ} {S U K : ℝ} (hS : 0 ≤ S) (hz : ∀ j ≤ r, ‖z j‖ ≤ S)
    (hU : ∀ j ≤ r, ‖z j - cyclicMode r 0 z / (r + 1)‖ ≤ U)
    (hc : z (r + 1) = z 0 - ∑ m ∈ range (r + 1), e m * (-t)⁻¹ ^ (r + 1 - m) * z m - Δ)
    (hΔ : ‖Δ‖ ≤ K) (hδ : ∀ j ≤ r, ‖δ j‖ ≤ K) :
    ‖cyclicForce r g t z δ 0‖ ≤ (r + 1) * (∑ m ∈ range (r + 1), ‖e m‖ + ‖g‖ + r) / ‖t‖ * U +
      (r + 1) * (∑ m ∈ range (r + 1), ‖e m‖ + ‖g‖ + r) / ‖t‖ ^ 2 * S + 2 * (r + 1) * K := by
  have ht0 : 0 < ‖t‖ := by linarith
  have ht1 : t ≠ 0 := norm_pos_iff.1 ht0
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hr1 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast r.succ_ne_zero
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 r.zero_le)
  set a := cyclicMode r 0 z / (r + 1)
  set w : ℕ → ℂ := fun j ↦ z j - a
  set E := ∑ m ∈ range (r + 1), ‖e m‖
  have hE : ∑ m ∈ range r, ‖e m‖ ≤ E := by
    simp only [E]; rw [sum_range_succ]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hEr : ‖e r‖ ≤ E := by
    simp only [E]; rw [sum_range_succ]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ norm_nonneg _)
  -- the decomposition
  have h1 : cyclicForce r g t z δ 0 =
      (r + 1) * (∑ m ∈ range r, e m * (-t)⁻¹ ^ (r + 1 - m) * z m) + (r + 1) * Δ -
      ∑ j ∈ range (r + 1), δ j -
      ((r + 1) * e r / t * w r + ∑ j ∈ range (r + 1), (g + j) / t * w j) := by
    have h2 : ∑ j ∈ range (r + 1), (g + j) / t * z j =
        ∑ j ∈ range (r + 1), (g + j) / t * w j - (r + 1) * e r / t * a := by
      have h3 : ∑ j ∈ range (r + 1), (g + j) / t * a = -((r + 1) * e r / t * a) := by
        have h4 := sum_exponents hg 0
        simp only [sub_zero] at h4
        have h5 : ∀ j ∈ range (r + 1), (g + j) / t * a =
            (g + j) / (r + 1) * ((r + 1) / t * a) := fun j _ ↦ by field_simp
        rw [sum_congr rfl h5, ← sum_mul, h4]; ring
      rw [sub_eq_add_neg, ← h3, ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by simp only [w]; ring
    have h6 : cyclicMode r 0 (fun j ↦ (g + j) / t * z j + δ j) =
        ∑ j ∈ range (r + 1), (g + j) / t * z j + ∑ j ∈ range (r + 1), δ j := by
      simp [cyclicMode, sum_add_distrib]
    rw [cyclicForce, h6, h2, hc, sum_range_succ (fun m ↦ e m * (-t)⁻¹ ^ (r + 1 - m) * z m)]
    simp only [w, pow_zero, inv_one, mul_one, Nat.add_sub_cancel_left, pow_one, inv_neg]
    ring
  have h2 : ‖∑ m ∈ range r, e m * (-t)⁻¹ ^ (r + 1 - m) * z m‖ ≤ E / ‖t‖ ^ 2 * S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hE (by positivity : 0 ≤ ‖t‖ ^ 2)) hS)
    rw [div_eq_mul_inv, sum_mul, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm ↦ ?_)
    have hm' : m < r := Finset.mem_range.1 hm
    rw [norm_mul, norm_mul, norm_pow, norm_inv, norm_neg, ← inv_pow]
    gcongr ‖e m‖ * ?_ * ?_
    · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) (by omega)
    · exact hz m hm'.le
  have h3 : ‖∑ j ∈ range (r + 1), δ j‖ ≤ (r + 1) * K := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ K fun j hj ↦
      hδ j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans ?_)
    rw [card_range, nsmul_eq_mul]; push_cast; rfl
  have h4 : ‖∑ j ∈ range (r + 1), (g + j) / t * w j‖ ≤ (r + 1) * ((‖g‖ + r) / ‖t‖ * U) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((‖g‖ + r) / ‖t‖ * U)
      fun j hj ↦ ?_).trans ?_)
    · have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [norm_mul]
      exact mul_le_mul (norm_coeff_le g hj' t) (hU j hj') (norm_nonneg _) (by positivity)
    · rw [card_range, nsmul_eq_mul]; push_cast; rfl
  have h5 : ‖(r + 1) * e r / t * w r‖ ≤ (r + 1) * E / ‖t‖ * U := by
    rw [norm_mul, norm_div, norm_mul, norm_natCast_add_one]
    gcongr
    exact hU r le_rfl
  rw [h1]
  have h6 : ‖(r + 1 : ℂ) * ∑ m ∈ range r, e m * (-t)⁻¹ ^ (r + 1 - m) * z m‖ ≤
      (r + 1) * (E / ‖t‖ ^ 2 * S) := by
    rw [norm_mul, norm_natCast_add_one]; gcongr
  have h7 : ‖(r + 1 : ℂ) * Δ‖ ≤ (r + 1) * K := by
    rw [norm_mul, norm_natCast_add_one]; gcongr
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h6 h7)) h3)) ((norm_add_le _ _).trans
    (add_le_add h5 h4))).trans ?_)
  have h8 : 0 ≤ (r + 1) * (‖g‖ + r) / ‖t‖ ^ 2 * S := by positivity
  have h9 : (r + 1) * (E + ‖g‖ + r) / ‖t‖ ^ 2 * S =
      (r + 1) * (E / ‖t‖ ^ 2 * S) + (r + 1) * (‖g‖ + r) / ‖t‖ ^ 2 * S := by ring
  rw [h9]
  have h10 : (r + 1) * (E + ‖g‖ + r) / ‖t‖ * U = (r + 1) * E / ‖t‖ * U +
      (r + 1) * ((‖g‖ + r) / ‖t‖ * U) := by ring
  rw [h10]
  linarith

theorem tendsto_cyclicSum {l : Filter ℝ} {f : ℝ → ℂ} (hf : Tendsto (fun x ↦ ‖f x‖) l atTop)
    (N j : ℕ) : Tendsto (fun x ↦ cyclicSum r g e (N + 1) j (f x)) l (𝓝 1) := by
  have h1 : Tendsto (fun x ↦ (f x)⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hf
  have h2 : Tendsto (fun x ↦ ∑ n ∈ range (N + 1), cyclicQ r g e n j * (f x)⁻¹ ^ n) l
      (𝓝 (∑ n ∈ range (N + 1), cyclicQ r g e n j * 0 ^ n)) :=
    tendsto_finsetSum _ fun n _ ↦ (h1.pow n).const_mul _
  rw [sum_range_succ'] at h2
  simpa [cyclicSum] using h2

/-- **Solutions along a ray.** If a solution of the cyclic system tends to a constant `c` along the
rays `t + ρ d`, and if the other modes grow in the direction `d`, then the solution is asymptotic
to `c` times the formal solution, uniformly in the starting point `t` of the ray. -/
theorem IsCyclicSolution.exists_norm_sub_le {U : Set ℂ} {X : ℕ → ℂ → ℂ}
    (hX : IsCyclicSolution r g e U X) (hr : 0 < r) (hg : g = -e r - r / 2)
    (c : ℂ) {d : ℂ} (hd : ‖d‖ = 1)
    {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hmode : ∀ k < r, η ≤ (d * ((r + 1) * (1 - (cyclicRoot r ^ (k + 1))⁻¹))).re) {N : ℕ}
    (hN : 0 < N) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ t₀ : ℂ, R ≤ ‖t₀‖ →
      (∀ ρ : ℝ, 0 ≤ ρ → t₀ + ρ * d ∈ U ∧ κ * (‖t₀‖ + ρ) ≤ ‖t₀ + ρ * d‖) →
      (∀ j ≤ r, Tendsto (fun ρ : ℝ ↦ X j (t₀ + ρ * d)) atTop (𝓝 c)) →
      ∀ j ≤ r, ‖X j t₀ - c * cyclicSum r g e N j t₀‖ ≤ C / ‖t₀‖ ^ N := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_norm_cyclicDefect_le hg N
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  set D := ∑ j ∈ range (r + 1), ‖(g + j - N) * cyclicQ r g e N j‖
  set K₂ := ‖c‖ * (K₁ + D)
  set β := (r + 1) * (∑ m ∈ range (r + 1), ‖e m‖ + ‖g‖ + r)
  have hD : 0 ≤ D := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hβ : 0 ≤ β := by positivity
  obtain ⟨C, T₀, hC, hT₀, h2⟩ := exists_tail_estimate (κ := Fin r) (β := β / κ ^ 2)
    (K := 2 * (r + 1) * K₂ / κ ^ (N + 1)) (by positivity) (by positivity) hη hN
  refine ⟨C + ‖c‖ * ∑ j ∈ range (r + 1), ‖cyclicQ r g e N j‖, max T₀ (1 / κ), by positivity,
    fun t₀ ht₀ hray hlim ↦ ?_⟩
  set T := ‖t₀‖
  have hT : T₀ ≤ T := (le_max_left _ _).trans ht₀
  have hT1 : 1 ≤ κ * T := by
    have := (le_max_right _ _).trans ht₀
    rwa [div_le_iff₀ hκ, mul_comm] at this
  have hT0 : 0 < T := by linarith
  set γ : ℝ → ℂ := fun ρ ↦ t₀ + ρ * d
  have hγ : ∀ ρ, HasDerivAt γ d ρ := fun ρ ↦ by
    have h3 := (((hasDerivAt_id ρ).ofReal_comp).mul_const d).const_add t₀
    simp only [ofReal_one, one_mul, id] at h3
    exact h3
  have hγU : ∀ ρ, 0 ≤ ρ → γ ρ ∈ U := fun ρ hρ ↦ (hray ρ hρ).1
  have hγn : ∀ ρ, 0 ≤ ρ → κ * (T + ρ) ≤ ‖γ ρ‖ := fun ρ hρ ↦ (hray ρ hρ).2
  have hγ1 : ∀ ρ, 0 ≤ ρ → 1 ≤ ‖γ ρ‖ := fun ρ hρ ↦ by
    have := hγn ρ hρ
    have := mul_nonneg hκ.le hρ
    linarith
  have hγ0 : ∀ ρ, 0 ≤ ρ → γ ρ ≠ 0 := fun ρ hρ ↦ norm_pos_iff.1 (by linarith [hγ1 ρ hρ])
  have hγt : Tendsto (fun ρ ↦ ‖γ ρ‖) atTop atTop := by
    refine tendsto_atTop_mono' _ (f₁ := fun ρ ↦ κ * (T + ρ)) ?_
      ((tendsto_atTop_add_const_left _ _ tendsto_id).const_mul_atTop hκ)
    filter_upwards [eventually_ge_atTop 0] with ρ hρ using hγn ρ hρ
  -- the difference with the formal solution
  set z : ℝ → ℕ → ℂ := fun ρ j ↦ X j (γ ρ) - c * cyclicSum r g e (N + 1) j (γ ρ)
  set δ : ℝ → ℕ → ℂ := fun ρ j ↦ c * ((g + j - N) * cyclicQ r g e N j * (γ ρ)⁻¹ ^ (N + 1))
  set Δ : ℝ → ℂ := fun ρ ↦ c * cyclicDefect r g e N (γ ρ)
  have hz' : ∀ ρ, 0 ≤ ρ → ∀ j ≤ r, HasDerivAt (fun ρ ↦ z ρ j)
      (d * ((r + 1) * (z ρ j - z ρ (j + 1)) - ((g + j) / γ ρ * z ρ j + δ ρ j))) ρ := by
    intro ρ hρ j hj
    have h3 := (hX.hasDerivAt _ (hγU ρ hρ) j hj).sub
      ((hasDerivAt_cyclicSum (r := r) (g := g) (e := e) N j (hγ0 ρ hρ)).const_mul c)
    refine (h3.scomp ρ (hγ ρ)).congr_deriv ?_
    simp only [z, δ, smul_eq_mul]; ring
  have hclose : ∀ ρ, 0 ≤ ρ → z ρ (r + 1) = z ρ 0 -
      ∑ m ∈ range (r + 1), e m * (-γ ρ)⁻¹ ^ (r + 1 - m) * z ρ m - Δ ρ := by
    intro ρ hρ
    simp only [z, Δ, cyclicDefect]
    rw [hX.closing _ (hγU ρ hρ)]
    simp only [mul_sub, sum_sub_distrib, mul_add, mul_sum]
    rw [← sub_eq_zero]
    have h3 : ∑ m ∈ range (r + 1), e m * (-γ ρ)⁻¹ ^ (r + 1 - m) *
        (c * cyclicSum r g e (N + 1) m (γ ρ)) = ∑ m ∈ range (r + 1),
        c * (e m * (-γ ρ)⁻¹ ^ (r + 1 - m) * cyclicSum r g e (N + 1) m (γ ρ)) :=
      sum_congr rfl fun m _ ↦ by ring
    rw [h3]; ring
  -- the modes
  have hmode' : ∀ ρ, 0 ≤ ρ → ∀ k, HasDerivAt (fun ρ ↦ cyclicMode r k (z ρ))
      (d * ((r + 1) * (1 - (cyclicRoot r ^ k)⁻¹)) * cyclicMode r k (z ρ) +
        d * cyclicForce r g (γ ρ) (z ρ) (δ ρ) k) ρ := by
    intro ρ hρ k
    have h3 : HasDerivAt (fun ρ ↦ cyclicMode r k (z ρ)) (∑ j ∈ range (r + 1),
        cyclicRoot r ^ (k * j) * (d * ((r + 1) * (z ρ j - z ρ (j + 1)) -
          ((g + j) / γ ρ * z ρ j + δ ρ j)))) ρ :=
      HasDerivAt.fun_sum fun j hj ↦
        (hz' ρ hρ j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).const_mul _
    refine h3.congr_deriv ?_
    have h4 := cyclicMode_shift (r := r) k (z ρ)
    have h5 : ∑ j ∈ range (r + 1), cyclicRoot r ^ (k * j) * (d * ((r + 1) *
        (z ρ j - z ρ (j + 1)) - ((g + j) / γ ρ * z ρ j + δ ρ j))) =
        d * ((r + 1) * (cyclicMode r k (z ρ) - cyclicMode r k (fun j ↦ z ρ (j + 1))) -
          cyclicMode r k (fun j ↦ (g + j) / γ ρ * z ρ j + δ ρ j)) := by
      simp only [cyclicMode]
      rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [h5, h4, cyclicForce]; ring
  -- the bounds of the inhomogeneous terms
  have hinv : ∀ ρ, 0 ≤ ρ → ‖γ ρ‖⁻¹ ≤ (κ * (T + ρ))⁻¹ := fun ρ hρ ↦
    inv_anti₀ (by positivity) (hγn ρ hρ)
  have hK₂' : ∀ ρ, 0 ≤ ρ → 0 ≤ K₂ * ‖γ ρ‖⁻¹ ^ (N + 1) := fun ρ _ ↦ by positivity
  have hΔ : ∀ ρ, 0 ≤ ρ → ‖Δ ρ‖ ≤ K₂ * ‖γ ρ‖⁻¹ ^ (N + 1) := fun ρ hρ ↦ by
    rw [norm_mul]
    calc _ ≤ ‖c‖ * (K₁ * ‖γ ρ‖⁻¹ ^ (N + 1)) := by gcongr; exact h1 _ (hγ1 ρ hρ)
      _ ≤ ‖c‖ * ((K₁ + D) * ‖γ ρ‖⁻¹ ^ (N + 1)) := by gcongr; linarith
      _ = _ := by ring
  have hδ : ∀ ρ, 0 ≤ ρ → ∀ j ≤ r, ‖δ ρ j‖ ≤ K₂ * ‖γ ρ‖⁻¹ ^ (N + 1) := fun ρ hρ j hj ↦ by
    have h3 : ‖(g + j - N) * cyclicQ r g e N j‖ ≤ D :=
      single_le_sum (f := fun j ↦ ‖(g + j - N) * cyclicQ r g e N j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))
    simp only [δ]
    rw [norm_mul, norm_mul, norm_pow, norm_inv]
    calc _ ≤ ‖c‖ * ((K₁ + D) * ‖γ ρ‖⁻¹ ^ (N + 1)) := by gcongr; linarith
      _ = _ := by ring
  have hK₃ : ∀ ρ, 0 ≤ ρ → 2 * (r + 1) * (K₂ * ‖γ ρ‖⁻¹ ^ (N + 1)) ≤
      2 * (r + 1) * K₂ / κ ^ (N + 1) / (T + ρ) ^ (N + 1) := fun ρ hρ ↦ by
    calc _ ≤ 2 * (r + 1) * (K₂ * (κ * (T + ρ))⁻¹ ^ (N + 1)) := by
          gcongr; exact hγn ρ hρ
      _ = _ := by rw [inv_pow, mul_pow]; field_simp
  have hβ1 : ∀ ρ, 0 ≤ ρ → β / ‖γ ρ‖ ≤ β / κ ^ 2 / (T + ρ) := fun ρ hρ ↦ by
    have h3 : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ).2 hκ1
    have h4 : 0 < T + ρ := by linarith
    calc _ ≤ β * (κ * (T + ρ))⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (hinv ρ hρ) hβ
      _ = β * κ⁻¹ / (T + ρ) * 1 := by field_simp
      _ ≤ β * κ⁻¹ / (T + ρ) * κ⁻¹ := by gcongr
      _ = _ := by field_simp
  have hβ2 : ∀ ρ, 0 ≤ ρ → β / ‖γ ρ‖ ^ 2 ≤ β / κ ^ 2 / (T + ρ) ^ 2 := fun ρ hρ ↦ by
    have h4 : 0 < T + ρ := by linarith
    calc _ ≤ β / (κ * (T + ρ)) ^ 2 := by gcongr; exact hγn ρ hρ
      _ = _ := by rw [mul_pow, div_div]
  have hzlim : ∀ j ≤ r, Tendsto (fun ρ ↦ z ρ j) atTop (𝓝 0) := fun j hj ↦ by
    have := (hlim j hj).sub ((tendsto_cyclicSum (r := r) (g := g) (e := e) hγt N j).const_mul c)
    rwa [mul_one, sub_self] at this
  have hmlim : ∀ k, Tendsto (fun ρ ↦ cyclicMode r k (z ρ)) atTop (𝓝 0) := fun k ↦ by
    have := tendsto_finsetSum (range (r + 1)) fun j hj ↦
      (hzlim j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).const_mul (cyclicRoot r ^ (k * j))
    simpa [cyclicMode] using this
  have hF : ∀ ρ, 0 ≤ ρ → ∀ S, ‖cyclicMode r 0 (z ρ)‖ ≤ S →
      (∀ k : Fin r, ‖cyclicMode r (k + 1) (z ρ)‖ ≤ S) → ∀ k : Fin r,
      ‖d * cyclicForce r g (γ ρ) (z ρ) (δ ρ) (k + 1)‖ ≤ β / κ ^ 2 / (T + ρ) * S +
        2 * (r + 1) * K₂ / κ ^ (N + 1) / (T + ρ) ^ (N + 1) := by
    intro ρ hρ S hS1 hS2 k
    have hS0 : 0 ≤ S := (norm_nonneg _).trans hS1
    have hzS : ∀ j ≤ r, ‖z ρ j‖ ≤ S := fun j hj ↦
      norm_le_of_cyclicMode hj hS1 fun k hk ↦ hS2 ⟨k, hk⟩
    rw [norm_mul, hd, one_mul]
    refine (norm_cyclicForce_le (hγ1 ρ hρ) hzS (hclose ρ hρ) (hΔ ρ hρ) (hδ ρ hρ) _).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (hβ1 ρ hρ) hS0) (hK₃ ρ hρ)
  have hF0 : ∀ ρ, 0 ≤ ρ → ∀ S V, ‖cyclicMode r 0 (z ρ)‖ ≤ S →
      (∀ k : Fin r, ‖cyclicMode r (k + 1) (z ρ)‖ ≤ V) → V ≤ S →
      ‖d * cyclicForce r g (γ ρ) (z ρ) (δ ρ) 0‖ ≤ β / κ ^ 2 / (T + ρ) * V +
        β / κ ^ 2 / (T + ρ) ^ 2 * S + 2 * (r + 1) * K₂ / κ ^ (N + 1) / (T + ρ) ^ (N + 1) := by
    intro ρ hρ S V hS1 hS2 hVS
    have hS0 : 0 ≤ S := (norm_nonneg _).trans hS1
    have hzS : ∀ j ≤ r, ‖z ρ j‖ ≤ S := fun j hj ↦
      norm_le_of_cyclicMode hj hS1 fun k hk ↦ (hS2 ⟨k, hk⟩).trans hVS
    rw [norm_mul, hd, one_mul]
    have hV : 0 ≤ V := (norm_nonneg _).trans (hS2 ⟨0, hr⟩)
    refine (norm_cyclicForce_zero_le hg (hγ1 ρ hρ) hS0 hzS (fun j hj ↦
      norm_sub_cyclicMode_zero_le hj hV fun k hk ↦ hS2 ⟨k, hk⟩) (hclose ρ hρ) (hΔ ρ hρ)
      (hδ ρ hρ)).trans ?_
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hβ1 ρ hρ) hV)
      (mul_le_mul_of_nonneg_right (hβ2 ρ hρ) hS0)) (hK₃ ρ hρ)
  obtain ⟨h3, h4⟩ := h2 T hT (fun ρ ↦ cyclicMode r 0 (z ρ))
    (fun ρ ↦ d * cyclicForce r g (γ ρ) (z ρ) (δ ρ) 0)
    (fun k ρ ↦ cyclicMode r (k + 1) (z ρ))
    (fun k ρ ↦ d * cyclicForce r g (γ ρ) (z ρ) (δ ρ) (k + 1))
    (fun k ↦ d * ((r + 1) * (1 - (cyclicRoot r ^ ((k : ℕ) + 1))⁻¹))) (fun k ↦ hmode k k.isLt)
    (fun ρ hρ ↦ (hmode' ρ hρ 0).congr_deriv (by simp)) (fun k ρ hρ ↦ hmode' ρ hρ (k + 1))
    hF hF0 (hmlim 0)
    (fun k ↦ hmlim (k + 1))
  intro j hj
  have h5 : ‖z 0 j‖ ≤ C / T ^ N := norm_le_of_cyclicMode hj h3 fun k hk ↦ h4 ⟨k, hk⟩
  have h6 : X j t₀ - c * cyclicSum r g e N j t₀ = z 0 j +
      c * (cyclicQ r g e N j * t₀⁻¹ ^ N) := by
    simp only [z, γ, cyclicSum, sum_range_succ _ N, ofReal_zero, zero_mul, add_zero]; ring
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  rw [add_div]
  refine add_le_add h5 ?_
  rw [norm_mul, norm_mul, norm_pow, norm_inv, inv_pow, mul_div_assoc, ← div_eq_mul_inv]
  gcongr
  exact single_le_sum (f := fun j ↦ ‖cyclicQ r g e N j‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))

end RiemannHilbert
