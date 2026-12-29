module

public import LocalParametrices.Model.GeneralMeijer

/-!
# Chapter 16: the explicit solution and its jumps

All functions are entire functions of `ℓ = log ζ`.

* `meijerSheet b k`: the function `u k`, which is `G^{q,0}_{0,q}` at `ζ exp (i π (2 k - r))` up to
  the factor `exp (-i π (2 k - r) γ)`.
* `meijerRho_sum`: the connection formula, `∑ l, ρ l m * u l` is a Meijer function.
* `meijerFrame`: the normalized Wronskian matrix of a row of functions.
* `meijerPsi φ b`: the explicit solution, `C₀⁻¹` times a Wronskian matrix in each sector.
* `meijerPsi_hasJump`: the jump relations.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {r : ℕ}

/-! ### The functions in the columns -/

/-- The function `G^{q,0}_{0,q}` on the `k`-th sheet, normalized. -/
noncomputable def meijerSheet (b : Fin (r + 1) → ℝ) (k : ℕ) (ℓ : ℂ) : ℂ :=
  exp (-(I * π * (2 * k - r) * meijerShift b)) *
    meijerG b Finset.univ (ℓ + I * π * (2 * k - r))

theorem differentiable_meijerSheet (b : Fin (r + 1) → ℝ) (k : ℕ) :
    Differentiable ℂ (meijerSheet b k) :=
  ((differentiable_meijerG b Finset.univ).comp (differentiable_id.add_const _)).const_mul _

theorem meijerSheet_add (b : Fin (r + 1) → ℝ) (k : ℕ) (ℓ : ℂ) :
    meijerSheet b k (ℓ + 2 * π * I) =
      exp (2 * π * I * meijerShift b) * meijerSheet b (k + 1) ℓ := by
  rw [meijerSheet, meijerSheet, ← mul_assoc, ← exp_add]
  congr 2 <;> push_cast <;> ring

/-- **The connection formula.** -/
theorem meijerRho_sum (b : Fin (r + 1) → ℝ) {m : ℕ} (hm : m ≤ r) (ℓ : ℂ) :
    ∑ l : Fin (r + 1), meijerSheet b l ℓ * meijerRho b l m =
      (2 * π * I) ^ m * meijerG b (tailSet r m)ᶜ (ℓ - I * π * (r - m)) := by
  have hc : (tailSet r m).card = m := card_tailSet (by omega)
  have h1 := meijerG_eq_sum b (tailSet r m)ᶜ (ℓ - I * π * (r - m))
  rw [compl_compl, hc] at h1
  rw [h1, Fin.sum_univ_eq_sum_range (fun l ↦ meijerSheet b l ℓ * meijerRho b l m), Finset.mul_sum]
  have h2 : Finset.range (m + 1) ⊆ Finset.range (r + 1) :=
    Finset.range_subset_range.2 (by omega)
  rw [← Finset.sum_subset h2 fun l _ hl ↦ by
    rw [meijerRho_of_lt b hm (by simpa using hl), mul_zero]]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h3 : ℓ - I * π * (r - m) - I * π * (m - 2 * l) = ℓ + I * π * (2 * l - r) := by ring
  have h4 : exp (-(I * π * (2 * l - r) * meijerShift b)) *
      exp (I * π * (2 * l - r) * meijerShift b) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  rw [h3, meijerSheet, meijerRho]
  linear_combination ((-1) ^ l * exp (I * π * ∑ j ∈ tailSet r m, (b j : ℂ)) *
    expEsymm b (tailSet r m) l * meijerG b Finset.univ (ℓ + I * π * (2 * l - r))) * h4

/-- The function `G^{1,0}_{0,q}` with the factor `(2 π i) ^ r`. -/
noncomputable def meijerG0 (b : Fin (r + 1) → ℝ) (ℓ : ℂ) : ℂ :=
  (2 * π * I) ^ r * meijerG b {0} ℓ

theorem differentiable_meijerG0 (b : Fin (r + 1) → ℝ) : Differentiable ℂ (meijerG0 b) :=
  (differentiable_meijerG b _).const_mul _

/-- **The master connection formula** `(2 π i) ^ r g₀ = ∑ k, c k * u k`. -/
theorem meijerG0_eq_sum (b : Fin (r + 1) → ℝ) (ℓ : ℂ) :
    meijerG0 b ℓ = ∑ l : Fin (r + 1), meijerSheet b l ℓ * meijerRho b l r := by
  rw [meijerRho_sum b le_rfl, tailSet_self, compl_compl, meijerG0, sub_self, mul_zero, sub_zero]

theorem meijerG0_add {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b) (ℓ : ℂ) :
    meijerG0 b (ℓ + 2 * π * I) = exp (2 * π * I * b 0) * meijerG0 b ℓ := by
  have h1 := meijerG_singleton_sub hb.lt (ℓ + 2 * π * I)
  rw [add_sub_cancel_right] at h1
  have h2 : exp (2 * π * I * b 0) * exp (-(2 * π * I * b 0)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [meijerG0, meijerG0, h1]
  linear_combination (-(2 * π * I) ^ r * meijerG b {0} (ℓ + 2 * π * I)) * h2

/-- The columns in the three sectors, listed by increasing angle. -/
noncomputable def meijerCol (b : Fin (r + 1) → ℝ) : Fin 3 → Fin (r + 1) → ℂ → ℂ :=
  ![fun k ↦ if k = 0 then fun ℓ ↦ meijerG0 b ℓ * (meijerRho b 0 r)⁻¹ else meijerSheet b k,
    fun k ↦ meijerSheet b k,
    fun k ↦ if k = Fin.last r then fun ℓ ↦ meijerG0 b ℓ * (meijerRho b r r)⁻¹
      else meijerSheet b k]

theorem differentiable_meijerCol (b : Fin (r + 1) → ℝ) (s : Fin 3) (k : Fin (r + 1)) :
    Differentiable ℂ (meijerCol b s k) := by
  fin_cases s
  · change Differentiable ℂ (if k = 0 then _ else _)
    split_ifs
    · exact (differentiable_meijerG0 b).mul_const _
    · exact differentiable_meijerSheet b k
  · exact differentiable_meijerSheet b k
  · change Differentiable ℂ (if k = Fin.last r then _ else _)
    split_ifs
    · exact (differentiable_meijerG0 b).mul_const _
    · exact differentiable_meijerSheet b k

theorem meijerCol_J1 (b : Fin (r + 1) → ℝ) (m : Fin (r + 1)) (ℓ : ℂ) :
    meijerCol b 2 m ℓ = ∑ l, meijerCol b 1 l ℓ * meijerJ1 b l m := by
  change (if m = Fin.last r then _ else _ : ℂ → ℂ) ℓ =
    ∑ l : Fin (r + 1), meijerSheet b l ℓ * meijerJ1 b l m
  simp only [meijerJ1, Matrix.of_apply]
  split_ifs with h
  · beta_reduce
    rw [meijerG0_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [div_eq_mul_inv, mul_assoc]
  · simp

theorem meijerCol_J3 (b : Fin (r + 1) → ℝ) (m : Fin (r + 1)) (ℓ : ℂ) :
    meijerCol b 1 m ℓ = ∑ l, meijerCol b 0 l ℓ * meijerJ3 b l m := by
  change meijerSheet b m ℓ = ∑ l : Fin (r + 1), (if l = 0 then _ else _ : ℂ → ℂ) ℓ * meijerJ3 b l m
  have h0 := meijerRho_zero_ne_zero b r
  rw [Fin.sum_univ_succ]
  simp only [meijerJ3, Matrix.of_apply, ite_true, Fin.succ_ne_zero, ite_false]
  by_cases h : m = 0
  · simp only [h, ite_true]
    have h1 := meijerG0_eq_sum b ℓ
    rw [Fin.sum_univ_succ, Fin.val_zero] at h1
    rw [h1]
    have h2 : ∑ l : Fin r, meijerSheet b (l.succ : Fin (r + 1)) ℓ *
        -(meijerRho b (l.succ : Fin (r + 1)) r / meijerRho b 0 r) =
        -(∑ l : Fin r, meijerSheet b (l.succ : Fin (r + 1)) ℓ *
          meijerRho b (l.succ : Fin (r + 1)) r) * (meijerRho b 0 r)⁻¹ := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h2, Fin.val_zero, add_mul, mul_assoc (meijerSheet b 0 ℓ), mul_inv_cancel₀ h0]; ring
  · obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 h
    simp [(Fin.succ_ne_zero m).symm]

theorem meijerJ2_const (b : Fin (r + 1) → ℝ) : exp (2 * π * I * meijerSigma b) *
    exp (2 * π * I * meijerShift b) * exp (I * π * r / (r + 1)) = 1 := by
  have h : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast r.succ_ne_zero
  have h1 := congrArg (ofReal : ℝ → ℂ) (meijerSigma_eq b)
  push_cast at h1
  rw [← exp_add, ← exp_add, h1, ← exp_zero]
  congr 1; field_simp; ring

theorem meijerJ2_const' (b : Fin (r + 1) → ℝ) : exp (2 * π * I * meijerSigma b) *
    exp (2 * π * I * b 0) * exp (I * π * r / (r + 1)) * meijerRho b 0 r = meijerRho b r r := by
  have h : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast r.succ_ne_zero
  have h1 := congrArg (ofReal : ℝ → ℂ) (meijerSigma_eq b)
  have h2 := congrArg (ofReal : ℝ → ℂ) (meijerShift_eq b)
  push_cast at h1 h2
  have h3 : ∑ j, (b j : ℂ) = b 0 + ∑ j ∈ tailSet r r, (b j : ℂ) := by
    rw [tailSet_self, ← Finset.sum_add_sum_compl {0}, Finset.sum_singleton]
  have h4 : (-1 : ℂ) ^ r = exp (I * π * r) := by
    rw [← exp_pi_mul_I, ← exp_natCast_mul]; congr 1; ring
  rw [meijerRho_zero, meijerRho_self b le_rfl, h4]
  simp only [← exp_add]
  have h5 : exp (2 * π * I * ((r : ℂ) * 0)) = 1 := by simp
  congr 1
  have h6 : (meijerSigma b : ℂ) * (2 * (r + 1)) = -meijerShift b * (2 * (r + 1)) - r := by
    rw [h1]; field_simp
  have h7 : (r : ℂ) / (r + 1) = -2 * meijerSigma b - 2 * meijerShift b := by
    rw [div_eq_iff h]; linear_combination h6
  have h8 : I * π * r / (r + 1) = I * π * (-2 * meijerSigma b - 2 * meijerShift b) := by
    rw [← h7]; ring
  rw [h8]
  linear_combination -(2 * π * I) * h3 - (2 * π * I) * h2

theorem meijerCol_J2 {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b) (m : Fin (r + 1)) (ℓ : ℂ) :
    meijerCol b 0 m ℓ = ∑ l, exp (2 * π * I * meijerSigma b) *
      meijerCol b 2 l (ℓ + 2 * π * I) * meijerJ2 r l m := by
  have h1 : ∀ l : Fin (r + 1), l + 1 = m ↔ l = m - 1 := fun l ↦ eq_sub_iff_add_eq.symm
  have h2 : ∑ l, exp (2 * π * I * meijerSigma b) *
      meijerCol b 2 l (ℓ + 2 * π * I) * meijerJ2 r l m = exp (2 * π * I * meijerSigma b) *
      meijerCol b 2 (m - 1) (ℓ + 2 * π * I) * exp (I * π * r / (r + 1)) := by
    simp only [meijerJ2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h1]
    rw [Finset.sum_eq_single (m - 1)]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  rw [h2]
  change (if m = 0 then _ else _ : ℂ → ℂ) ℓ =
    _ * (if m - 1 = Fin.last r then _ else _ : ℂ → ℂ) _ * _
  have h3 : m - 1 = Fin.last r ↔ m = 0 := by
    rw [sub_eq_iff_eq_add, Fin.last_add_one]
  simp only [h3]
  split_ifs with h
  · beta_reduce
    rw [meijerG0_add hb]
    have h4 := meijerRho_zero_ne_zero b r
    have h5 := meijerRho_self_ne_zero b (le_refl r)
    have h6 := meijerJ2_const' b
    have h7 : exp (2 * π * I * meijerSigma b) * exp (2 * π * I * b 0) *
        exp (I * π * r / (r + 1)) * (meijerRho b r r)⁻¹ = (meijerRho b 0 r)⁻¹ := by
      rw [← h6, mul_inv, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero (exp_ne_zero _)
        (exp_ne_zero _)) (exp_ne_zero _)), one_mul]
    linear_combination (-meijerG0 b ℓ) * h7
  · obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 h
    have h4 : m.succ - 1 = m.castSucc := by
      rw [sub_eq_iff_eq_add, Fin.coeSucc_eq_succ]
    rw [h4, meijerSheet_add, Fin.val_succ, Fin.val_castSucc]
    linear_combination (-meijerSheet b (m + 1) ℓ) * meijerJ2_const b

/-! ### Wronskian matrices -/

/-- The normalized Wronskian matrix of a row of functions of `ℓ = log ζ`. -/
noncomputable def meijerFrame (b : Fin (r + 1) → ℝ) (f : Fin (r + 1) → ℂ → ℂ) (ℓ : ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun j k ↦ ((√(2 * π) : ℂ) ^ r)⁻¹ * I ^ (j : ℕ) * exp (meijerSigma b * ℓ) *
    iteratedDeriv j (f k) ℓ

theorem meijerFrame_eq_mul (b : Fin (r + 1) → ℝ) {f f' : Fin (r + 1) → ℂ → ℂ}
    (hf : ∀ k, Differentiable ℂ (f k)) {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (h : ∀ m ℓ, f' m ℓ = ∑ l, f l ℓ * A l m) (ℓ : ℂ) :
    meijerFrame b f' ℓ = meijerFrame b f ℓ * A := by
  ext j m
  have h1 : iteratedDeriv j (f' m) ℓ = ∑ l, iteratedDeriv j (f l) ℓ * A l m := by
    have h2 : f' m = fun ℓ ↦ ∑ l, A l m * f l ℓ := funext fun ℓ ↦ by
      rw [h]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [h2, iteratedDeriv_fun_sum fun l _ ↦ (contDiff_const.mul (hf l).contDiff).contDiffAt]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [iteratedDeriv_const_mul_field, mul_comm]
  simp only [meijerFrame, Matrix.mul_apply, Matrix.of_apply]
  rw [h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ (mul_assoc _ _ _).symm

theorem meijerFrame_shift (b : Fin (r + 1) → ℝ) (f : Fin (r + 1) → ℂ → ℂ) (ℓ : ℂ) :
    meijerFrame b (fun k ℓ ↦ exp (2 * π * I * meijerSigma b) * f k (ℓ + 2 * π * I)) ℓ =
      meijerFrame b f (ℓ + 2 * π * I) := by
  ext j k
  simp only [meijerFrame, Matrix.of_apply]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_add_const, mul_add, exp_add,
    mul_comm (meijerSigma b : ℂ) (2 * π * I)]
  ring

theorem differentiable_meijerFrame (b : Fin (r + 1) → ℝ) {f : Fin (r + 1) → ℂ → ℂ}
    (hf : ∀ k, Differentiable ℂ (f k)) : Differentiable ℂ (meijerFrame b f) := fun z ↦
  (ModelRHP.differentiableWithinAt_matrix (s := univ) fun j k ↦
    (((Differentiable.const_mul (by fun_prop) _).mul
      (fun ℓ ↦ (hasDerivAt_iteratedDeriv (hf k) j ℓ).differentiableAt)) z
        ).differentiableWithinAt).differentiableAt univ_mem

/-- The Wronskian matrix in the three sectors, as an entire function of `ℓ = log ζ`. -/
noncomputable def meijerW (b : Fin (r + 1) → ℝ) (s : Fin 3) (ℓ : ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := meijerFrame b (meijerCol b s) ℓ

theorem differentiable_meijerW (b : Fin (r + 1) → ℝ) (s : Fin 3) :
    Differentiable ℂ (meijerW b s) := differentiable_meijerFrame b (differentiable_meijerCol b s)

theorem meijerW_J1 (b : Fin (r + 1) → ℝ) (ℓ : ℂ) : meijerW b 2 ℓ = meijerW b 1 ℓ * meijerJ1 b :=
  meijerFrame_eq_mul b (differentiable_meijerCol b 1) (meijerCol_J1 b) ℓ

theorem meijerW_J3 (b : Fin (r + 1) → ℝ) (ℓ : ℂ) : meijerW b 1 ℓ = meijerW b 0 ℓ * meijerJ3 b :=
  meijerFrame_eq_mul b (differentiable_meijerCol b 0) (meijerCol_J3 b) ℓ

theorem meijerW_J2 {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b) (ℓ : ℂ) :
    meijerW b 0 ℓ = meijerW b 2 (ℓ + 2 * π * I) * meijerJ2 r := by
  rw [meijerW, meijerW, ← meijerFrame_shift]
  exact meijerFrame_eq_mul b (fun k ↦ ((differentiable_meijerCol b 2 k).comp
    (differentiable_id.add_const _)).const_mul _) (meijerCol_J2 hb) ℓ

/-! ### The solution -/

/-- **The explicit solution** of the general Meijer-G problem. -/
noncomputable def meijerPsi (φ : ℝ) (b : Fin (r + 1) → ℝ) (ζ : ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  (meijerC b 0)⁻¹ * if arg ζ < -φ then meijerW b 0 (log ζ)
    else if arg ζ < φ then meijerW b 1 (log ζ) else meijerW b 2 (log ζ)

/-- The logarithm used in each of the three sectors. -/
noncomputable def meijerLog : Fin 3 → ℂ → ℂ :=
  ![fun ζ ↦ log (-ζ) - π * I, log, fun ζ ↦ log (-ζ) + π * I]

/-- The solution in each sector, continued across its boundary. -/
noncomputable def meijerPiece (b : Fin (r + 1) → ℝ) (s : Fin 3) (ζ : ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := (meijerC b 0)⁻¹ * meijerW b s (meijerLog s ζ)

theorem log_neg_of_pos {ζ : ℂ} (h0 : ζ ≠ 0) (h : 0 < arg ζ) : log (-ζ) + π * I = log ζ := by
  rw [log, log, norm_neg]
  rcases eq_or_ne (arg ζ) π with h1 | h1
  · have h2 : arg (-ζ) = 0 := by
      have h3 := (arg_eq_pi_iff.1 h1)
      rw [arg_eq_zero_iff]
      exact ⟨by rw [neg_re]; linarith, by rw [neg_im, h3.2, neg_zero]⟩
    rw [h1, h2]; simp
  · have h2 : 0 < ζ.im := by
      rcases (arg_nonneg_iff.1 h.le).lt_or_eq with h3 | h3
      · exact h3
      · exfalso
        rcases lt_trichotomy ζ.re 0 with h4 | h4 | h4
        · exact h1 (arg_eq_pi_iff.2 ⟨h4, h3.symm⟩)
        · exact h0 (Complex.ext h4 h3.symm)
        · exact h.ne' (arg_eq_zero_iff.2 ⟨h4.le, h3.symm⟩)
    rw [arg_neg_eq_arg_sub_pi_of_im_pos h2]; push_cast; ring

theorem log_neg_of_neg {ζ : ℂ} (h : arg ζ < 0) : log (-ζ) - π * I = log ζ := by
  rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg (arg_neg_iff.1 h)]
  push_cast; ring

theorem meijerPsi_isSectorial {φ : ℝ} (h0 : 0 < φ) (b : Fin (r + 1) → ℝ) :
    IsSectorial (meijerAngle φ) (meijerPsi φ b) (meijerPiece b) := by
  intro k z hz hk
  obtain ⟨h1, h2⟩ := hk
  fin_cases k
  · change arg z < -φ at h2
    rw [meijerPsi, ite_eq_left h2]
    change _ = _ * meijerW b 0 (log (-z) - π * I)
    rw [log_neg_of_neg (by linarith)]
  · change -φ < arg z at h1
    change arg z < φ at h2
    rw [meijerPsi, ite_eq_right (by linarith), ite_eq_left h2]
    rfl
  · change φ < arg z at h1
    rw [meijerPsi, ite_eq_right (by linarith), ite_eq_right (by linarith)]
    change _ = _ * meijerW b 2 (log (-z) + π * I)
    rw [log_neg_of_pos hz (by linarith)]

theorem differentiableAt_meijerPiece (b : Fin (r + 1) → ℝ) (s : Fin 3) {ζ : ℂ}
    (h : DifferentiableAt ℂ (meijerLog s) ζ) : DifferentiableAt ℂ (meijerPiece b s) ζ :=
  (((differentiable_meijerW b s) _).comp ζ h).const_mul _

theorem mem_slitPlane_of_arg {ζ : ℂ} (h0 : ζ ≠ 0) (h : arg ζ ≠ π) : ζ ∈ slitPlane :=
  mem_slitPlane_iff_arg.2 ⟨h, h0⟩

theorem neg_mem_slitPlane {ζ : ℂ} (h : arg ζ ≠ 0) : -ζ ∈ slitPlane := by
  rw [mem_slitPlane_iff, neg_re, neg_im]
  by_contra! h1
  refine h (arg_eq_zero_iff.2 ⟨by linarith, by linarith [h1.2]⟩)

theorem differentiableAt_meijerLog_zero {ζ : ℂ} (h : arg ζ ≠ 0) :
    DifferentiableAt ℂ (meijerLog 0) ζ :=
  (differentiableAt_id.fun_neg.clog (neg_mem_slitPlane h)).sub_const _

theorem differentiableAt_meijerLog_one {ζ : ℂ} (h0 : ζ ≠ 0) (h : arg ζ ≠ π) :
    DifferentiableAt ℂ (meijerLog 1) ζ := differentiableAt_log (mem_slitPlane_of_arg h0 h)

theorem differentiableAt_meijerLog_two {ζ : ℂ} (h : arg ζ ≠ 0) :
    DifferentiableAt ℂ (meijerLog 2) ζ :=
  (differentiableAt_id.fun_neg.clog (neg_mem_slitPlane h)).add_const _

theorem meijerPsi_differentiableOn {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (b : Fin (r + 1) → ℝ)
    (μ : Fin (r + 1) → ℕ) : DifferentiableOn ℂ (meijerPsi φ b) (meijerRHP φ b μ).contourᶜ := by
  refine (meijerPsi_isSectorial h0 b).differentiableOn (meijerAngle_isSectorAngles h0 h1)
    (fun _ ↦ rfl) fun k z hz hk ↦ differentiableAt_meijerPiece b k ?_
  obtain ⟨h2, h3⟩ := hk
  fin_cases k
  · change arg z < -φ at h3
    exact differentiableAt_meijerLog_zero (by linarith)
  · change arg z < φ at h3
    exact differentiableAt_meijerLog_one hz (by linarith)
  · change φ < arg z at h2
    exact differentiableAt_meijerLog_two (by linarith)

theorem meijerPsi_hasJump {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) {b : Fin (r + 1) → ℝ}
    (hb : IsMeijerParam b) (μ : Fin (r + 1) → ℕ) :
    (meijerRHP φ b μ).HasJump (meijerPsi φ b) := by
  have hπ := Real.pi_pos
  refine (meijerPsi_isSectorial h0 b).hasJump (meijerAngle_isSectorAngles h0 h1) (fun _ ↦ rfl)
    (fun k z hz hk ↦ (differentiableAt_meijerPiece b k ?_).continuousAt)
    (fun j z hz hj ↦ (differentiableAt_meijerPiece b _ ?_).continuousAt)
    (fun z hz h ↦ (differentiableAt_meijerPiece b _ ?_).continuousAt) (fun j z hz hj ↦ ?_)
    fun z hz h ↦ ?_
  · fin_cases k
    · change arg z = -φ at hk
      exact differentiableAt_meijerLog_zero (by linarith)
    · change arg z = φ at hk
      exact differentiableAt_meijerLog_one hz (by linarith)
    · change arg z = π at hk
      exact differentiableAt_meijerLog_two (by linarith)
  · fin_cases j
    · change arg z = -φ at hj
      exact differentiableAt_meijerLog_one hz (by linarith)
    · change arg z = φ at hj
      exact differentiableAt_meijerLog_two (by linarith)
  · exact differentiableAt_meijerLog_zero (by linarith)
  · fin_cases j
    · change arg z = -φ at hj
      change _ * meijerW b 1 (log z) = _ * meijerW b 0 (log (-z) - π * I) * meijerJ3 b
      rw [log_neg_of_neg (by linarith), meijerW_J3, Matrix.mul_assoc]
    · change arg z = φ at hj
      change _ * meijerW b 2 (log (-z) + π * I) = _ * meijerW b 1 (log z) * meijerJ1 b
      rw [log_neg_of_pos hz (by linarith), meijerW_J1, Matrix.mul_assoc]
  · change _ * meijerW b 0 (log (-z) - π * I) =
      _ * meijerW b 2 (log (-z) + π * I) * meijerJ2 r
    have h2 : log (-z) - π * I + 2 * π * I = log (-z) + π * I := by ring
    rw [meijerW_J2 hb, h2, Matrix.mul_assoc]

end RiemannHilbert
