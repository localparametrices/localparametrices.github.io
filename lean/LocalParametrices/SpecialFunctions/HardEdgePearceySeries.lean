module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases

/-!
# The formal solution of the hard-edge Pearcey equation at infinity

With `ζ = t ^ 3` the formal solutions are `exp θ(t) t ^ (α - 1 - j) S_j(1 / t)` for the function and
its derivatives, `θ(t) = -3 t² / 2 + σ t`. The series `S_j` are related by the operator `hepT`,
and `hepOp S = 0` is the equation. We use polynomials which satisfy it up to order `X ^ M`.

* `exists_isHepSeries`: the existence of these polynomials, with their first two coefficients.
-/

@[expose] public section

open Polynomial

namespace RiemannHilbert

/-- The operator of the derivative on formal solutions. -/
noncomputable def hepT (σ b : ℂ) (S : ℂ[X]) : ℂ[X] :=
  S - C (σ / 3) * (X * S) - C (b / 3) * (X ^ 2 * S) + C (1 / 3) * (X ^ 3 * derivative S)

/-- The formal series of the derivative of order `j`. -/
noncomputable def hepS (σ α : ℂ) (S : ℂ[X]) : ℕ → ℂ[X]
  | 0 => S
  | j + 1 => hepT σ (α - 1 - j) (hepS σ α S j)

/-- The defect of the equation. -/
noncomputable def hepOp (σ α : ℂ) (S : ℂ[X]) : ℂ[X] :=
  hepS σ α S 3 - S + C σ * (X * hepS σ α S 1) - C (2 - α) * (X ^ 2 * hepS σ α S 2)

/-- The first coefficient. -/
noncomputable def hepD1 (σ α : ℂ) : ℂ := σ * (σ ^ 2 + 9 * α) / 27

/-- The second coefficient. -/
noncomputable def hepD2 (σ α : ℂ) : ℂ :=
  (9 * α ^ 2 - 9 * α - 3 * σ ^ 2 - 3 + hepD1 σ α * σ * (σ ^ 2 + 9 * α + 9)) / 54

variable (σ α b : ℂ) (S : ℂ[X])

theorem coeff_hepT_zero : (hepT σ b S).coeff 0 = S.coeff 0 := by
  simp [hepT, mul_coeff_zero]

theorem coeff_hepT_one : (hepT σ b S).coeff 1 = S.coeff 1 - σ / 3 * S.coeff 0 := by
  have h1 : (X * S).coeff 1 = S.coeff 0 := coeff_X_mul S 0
  have h2 : (X ^ 2 * S).coeff 1 = 0 := by rw [coeff_X_pow_mul']; simp
  have h3 : (X ^ 3 * derivative S).coeff 1 = 0 := by rw [coeff_X_pow_mul']; simp
  simp only [hepT, coeff_add, coeff_sub, coeff_C_mul, h1, h2, h3]; ring

theorem coeff_hepT_add_two (n : ℕ) : (hepT σ b S).coeff (n + 2) =
    S.coeff (n + 2) - σ / 3 * S.coeff (n + 1) + (n - b) / 3 * S.coeff n := by
  have h1 : (X * S).coeff (n + 2) = S.coeff (n + 1) := coeff_X_mul S (n + 1)
  have h2 : (X ^ 2 * S).coeff (n + 2) = S.coeff n := coeff_X_pow_mul S 2 n
  have h3 : (X ^ 3 * derivative S).coeff (n + 2) = n * S.coeff n := by
    rw [coeff_X_pow_mul']
    rcases n with _ | n
    · simp
    · rw [ite_eq_left (by omega), show n + 1 + 2 - 3 = n by omega, coeff_derivative]
      push_cast; ring
  simp only [hepT, coeff_add, coeff_sub, coeff_C_mul, h1, h2, h3]; ring

theorem coeff_hepOp_zero : (hepOp σ α S).coeff 0 = 0 := by
  simp [hepOp, hepS, mul_coeff_zero, coeff_hepT_zero]

theorem coeff_hepOp_one : (hepOp σ α S).coeff 1 = 0 := by
  have h1 : (X * hepS σ α S 1).coeff 1 = (hepS σ α S 1).coeff 0 := coeff_X_mul _ 0
  have h2 : (X ^ 2 * hepS σ α S 2).coeff 1 = 0 := by rw [coeff_X_pow_mul']; simp
  simp only [hepOp, coeff_add, coeff_sub, coeff_C_mul, h1, h2]
  simp only [hepS, coeff_hepT_zero, coeff_hepT_one]
  ring

theorem coeff_hepOp_add_two (n : ℕ) : (hepOp σ α S).coeff (n + 2) =
    (hepS σ α S 3).coeff (n + 2) - S.coeff (n + 2) + σ * (hepS σ α S 1).coeff (n + 1) -
      (2 - α) * (hepS σ α S 2).coeff n := by
  have h1 : (X * hepS σ α S 1).coeff (n + 2) = (hepS σ α S 1).coeff (n + 1) := coeff_X_mul _ _
  have h2 : (X ^ 2 * hepS σ α S 2).coeff (n + 2) = (hepS σ α S 2).coeff n := coeff_X_pow_mul _ 2 n
  simp only [hepOp, coeff_add, coeff_sub, coeff_C_mul, h1, h2]

/-! ### Linearity -/

theorem hepT_add (S S' : ℂ[X]) : hepT σ b (S + S') = hepT σ b S + hepT σ b S' := by
  simp only [hepT, derivative_add]; ring

theorem hepT_C_mul (a : ℂ) : hepT σ b (C a * S) = C a * hepT σ b S := by
  simp only [hepT, derivative_C_mul]; ring

theorem hepS_add (S S' : ℂ[X]) (j : ℕ) :
    hepS σ α (S + S') j = hepS σ α S j + hepS σ α S' j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [hepS, ih, hepT_add]

theorem hepS_C_mul (a : ℂ) (j : ℕ) : hepS σ α (C a * S) j = C a * hepS σ α S j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [hepS, ih, hepT_C_mul]

theorem hepOp_add (S S' : ℂ[X]) : hepOp σ α (S + S') = hepOp σ α S + hepOp σ α S' := by
  simp only [hepOp, hepS_add]; ring

theorem hepOp_C_mul (a : ℂ) : hepOp σ α (C a * S) = C a * hepOp σ α S := by
  simp only [hepOp, hepS_C_mul]; ring

/-! ### The recursion for the coefficients -/

/-- The three lowest coefficients are `1`, `p`, `q`, from the degree `n` on. -/
structure LeadAt (n : ℕ) (p q : ℂ) (A : ℂ[X]) : Prop where
  lt : ∀ d < n, A.coeff d = 0
  zero : A.coeff n = 1
  one : A.coeff (n + 1) = p
  two : A.coeff (n + 2) = q

theorem LeadAt.hepT {n : ℕ} {p q : ℂ} {A : ℂ[X]} (h : LeadAt n p q A) (hn : 2 ≤ n) :
    LeadAt n (p - σ / 3) (q - σ / 3 * p + (n - b) / 3) (hepT σ b A) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨fun d hd ↦ ?_, ?_, ?_, ?_⟩
  · rcases d with _ | _ | d
    · rw [coeff_hepT_zero, h.lt 0 hd]
    · rw [coeff_hepT_one, h.lt _ hd, h.lt 0 (by omega)]; ring
    · rw [coeff_hepT_add_two, h.lt _ hd, h.lt (d + 1) (by omega), h.lt d (by omega)]; ring
  · rw [coeff_hepT_add_two, h.zero, h.lt (m + 1) (by omega), h.lt m (by omega)]; ring
  · rw [show m + 2 + 1 = m + 1 + 2 by ring, coeff_hepT_add_two, show m + 1 + 2 = m + 2 + 1 by ring,
      h.one, show m + 1 + 1 = m + 2 by ring, h.zero, h.lt (m + 1) (by omega)]; ring
  · rw [coeff_hepT_add_two, h.two, h.one, h.zero]; ring

theorem coeff_hepOp_X_pow {n : ℕ} (hn : 2 ≤ n) :
    (∀ d < n + 2, (hepOp σ α (X ^ n)).coeff d = 0) ∧ (hepOp σ α (X ^ n)).coeff (n + 2) = n := by
  have h0 : LeadAt n 0 0 (X ^ n : ℂ[X]) := by
    constructor
    · intro d hd; rw [coeff_X_pow, ite_eq_right hd.ne]
    all_goals simp [coeff_X_pow]
  have h1 := h0.hepT σ (α - 1 - (0 : ℕ)) hn
  have h2 := h1.hepT σ (α - 1 - (1 : ℕ)) hn
  have h3 := h2.hepT σ (α - 1 - (2 : ℕ)) hn
  change LeadAt _ _ _ (hepS σ α (X ^ n) 1) at h1
  change LeadAt _ _ _ (hepS σ α (X ^ n) 2) at h2
  change LeadAt _ _ _ (hepS σ α (X ^ n) 3) at h3
  constructor
  · intro d hd
    rcases d with _ | _ | d
    · exact coeff_hepOp_zero σ α _
    · exact coeff_hepOp_one σ α _
    · have hd' : d < n := by omega
      rw [coeff_hepOp_add_two, h2.lt d hd']
      rcases lt_trichotomy (d + 1) n with h | h | h
      · rw [h1.lt _ h]
        rcases (Nat.succ_le_of_lt h).lt_or_eq with h' | h'
        · rw [h3.lt _ h', h0.lt _ h']; ring
        · rw [show d + 2 = n from h', h3.zero, h0.zero]; ring
      · rw [show d + 2 = n + 1 by omega, h, h1.zero, h3.one, h0.one]; ring
      · omega
  · rw [coeff_hepOp_add_two, h3.two, h0.two, h1.one, h2.zero]
    push_cast; ring

/-- The polynomials of degree two which solve the equation up to the order four. -/
theorem coeff_hepOp_base (d : ℕ) (hd : d < 5) :
    (hepOp σ α (1 + C (hepD1 σ α) * X + C (hepD2 σ α) * X ^ 2)).coeff d = 0 := by
  set S : ℂ[X] := 1 + C (hepD1 σ α) * X + C (hepD2 σ α) * X ^ 2 with hS
  have s0 : S.coeff 0 = 1 := by simp [hS]
  have s1 : S.coeff 1 = hepD1 σ α := by simp [hS, coeff_one, coeff_X_pow]
  have s2 : S.coeff 2 = hepD2 σ α := by simp [hS, coeff_one]
  have s3 : S.coeff 3 = 0 := by simp [hS, coeff_one, coeff_X_pow]
  have s4 : S.coeff 4 = 0 := by simp [hS, coeff_one, coeff_X_pow]
  have t2 := fun (b : ℂ) (S : ℂ[X]) ↦ coeff_hepT_add_two σ b S 0
  have t3 := fun (b : ℂ) (S : ℂ[X]) ↦ coeff_hepT_add_two σ b S 1
  have t4 := fun (b : ℂ) (S : ℂ[X]) ↦ coeff_hepT_add_two σ b S 2
  norm_num at t2 t3 t4
  interval_cases d
  · exact coeff_hepOp_zero σ α S
  · exact coeff_hepOp_one σ α S
  · rw [show 2 = 0 + 2 from rfl, coeff_hepOp_add_two]
    simp only [hepS, zero_add, t2, coeff_hepT_zero, coeff_hepT_one, s0, s1, s2]
    push_cast; ring
  · rw [show 3 = 1 + 2 from rfl, coeff_hepOp_add_two]
    simp only [hepS, Nat.reduceAdd, t2, t3, coeff_hepT_zero, coeff_hepT_one, s0, s1, s2, s3,
      hepD1]
    push_cast; ring
  · rw [show 4 = 2 + 2 from rfl, coeff_hepOp_add_two]
    simp only [hepS, Nat.reduceAdd, t2, t3, t4, coeff_hepT_zero, coeff_hepT_one, s0, s1, s2, s3,
      s4, hepD2, hepD1]
    push_cast; ring

/-- A polynomial which solves the equation up to the order `M`. -/
structure IsHepSeries (σ α : ℂ) (M : ℕ) (S : ℂ[X]) : Prop where
  zero : S.coeff 0 = 1
  one : S.coeff 1 = hepD1 σ α
  two : S.coeff 2 = hepD2 σ α
  dvd : X ^ M ∣ hepOp σ α S

/-- **Existence of the formal solution.** -/
theorem exists_isHepSeries (M : ℕ) : ∃ S, IsHepSeries σ α M S := by
  suffices h : ∀ M : ℕ, ∃ S, IsHepSeries σ α (M + 5) S by
    obtain ⟨S, hS⟩ := h M
    exact ⟨S, hS.zero, hS.one, hS.two, (pow_dvd_pow X (by omega)).trans hS.dvd⟩
  intro M
  induction M with
  | zero =>
    refine ⟨1 + C (hepD1 σ α) * X + C (hepD2 σ α) * X ^ 2, by simp,
      by simp [coeff_one, coeff_X_pow], by simp [coeff_one], ?_⟩
    exact X_pow_dvd_iff.2 fun d hd ↦ coeff_hepOp_base σ α d hd
  | succ M ih =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨h1, h2⟩ := coeff_hepOp_X_pow σ α (n := M + 3) (by omega)
    set a : ℂ := -(hepOp σ α S).coeff (M + 5) / (M + 3 : ℕ)
    refine ⟨S + C a * X ^ (M + 3), ?_, ?_, ?_, X_pow_dvd_iff.2 fun d hd ↦ ?_⟩
    · rw [coeff_add, hS.zero, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega)]; ring
    · rw [coeff_add, hS.one, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega)]; ring
    · rw [coeff_add, hS.two, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega)]; ring
    · rw [hepOp_add, hepOp_C_mul, coeff_add, coeff_C_mul]
      rcases (Nat.lt_succ_iff.1 hd).lt_or_eq with h | h
      · rw [X_pow_dvd_iff.1 hS.dvd d h, h1 d h]; ring
      · have h3 : ((M + 3 : ℕ) : ℂ) ≠ 0 := by positivity
        rw [h, show M + 5 = M + 3 + 2 by ring, h2]
        simp only [a]
        rw [show M + 5 = M + 3 + 2 by ring]
        field_simp; ring

/-! ### The change of sign -/

theorem hepT_comp_neg : hepT (-σ) b (S.comp (-X)) = (hepT σ b S).comp (-X) := by
  simp only [hepT, derivative_comp, add_comp, sub_comp, mul_comp, C_comp, X_comp, pow_comp,
    derivative_X, neg_div, map_neg]
  ring

theorem hepS_comp_neg (j : ℕ) :
    hepS (-σ) α (S.comp (-X)) j = (hepS σ α S j).comp (-X) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [hepS, ih, hepT_comp_neg]

theorem hepOp_comp_neg : hepOp (-σ) α (S.comp (-X)) = (hepOp σ α S).comp (-X) := by
  simp only [hepOp, hepS_comp_neg, add_comp, sub_comp, mul_comp, C_comp, X_comp, pow_comp, map_neg]
  ring

theorem coeff_comp_neg (n : ℕ) : (S.comp (-X)).coeff n = (-1) ^ n * S.coeff n := by
  rw [show (-X : ℂ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, mul_comm]

variable {σ α S} in
/-- The series for the parameter `-σ`. -/
theorem IsHepSeries.comp_neg {M : ℕ} (h : IsHepSeries σ α M S) :
    IsHepSeries (-σ) α M (S.comp (-X)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_comp_neg, h.zero]; simp
  · rw [coeff_comp_neg, h.one, hepD1, hepD1]; ring
  · rw [coeff_comp_neg, h.two, hepD2, hepD2, hepD1, hepD1]; ring
  · rw [hepOp_comp_neg]
    obtain ⟨Q, hQ⟩ := h.dvd
    refine ⟨C ((-1) ^ M) * Q.comp (-X), ?_⟩
    rw [hQ, mul_comp, pow_comp, X_comp, neg_pow (X : ℂ[X]), map_pow, map_neg, map_one]; ring

end RiemannHilbert
