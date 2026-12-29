module

public import LocalParametrices.RiemannHilbert.Basic

/-!
# Expansions in powers of `1 / z`

`HasExpansion l N c M` says that `M z = ∑ k < N, c k / z ^ k + O(‖z‖ ^ (-N))` along the filter `l`,
usually a neighbourhood of infinity off a contour. Expansions can be added, multiplied by constants
and shifted, and the coefficients are unique. This is what is needed to compare coefficients in a
differential equation.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator ComplexConjugate

namespace RiemannHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `M z = ∑ k < N, c k / z ^ k + O(‖z‖ ^ (-N))` along `l`. -/
def HasExpansion (l : Filter ℂ) (N : ℕ) (c : ℕ → E) (M : ℂ → E) : Prop :=
  (fun z ↦ M z - ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • c k) =O[l] fun z ↦ (‖z‖ ^ N)⁻¹

/-- The coefficients of `z⁻¹ M z`. -/
def shiftCoeff (c : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => c k

namespace HasExpansion

variable {l : Filter ℂ} {N : ℕ} {c c' : ℕ → E} {M M' : ℂ → E}

theorem congr (h : HasExpansion l N c M) (hM : M =ᶠ[l] M') (hc : ∀ k < N, c k = c' k) :
    HasExpansion l N c' M' := by
  refine IsBigO.congr' h ?_ .rfl
  filter_upwards [hM] with z hz
  rw [hz, Finset.sum_congr rfl fun k hk ↦ by rw [hc k (Finset.mem_range.1 hk)]]

theorem add (h : HasExpansion l N c M) (h' : HasExpansion l N c' M') :
    HasExpansion l N (fun k ↦ c k + c' k) fun z ↦ M z + M' z := by
  refine (IsBigO.add h h').congr_left fun z ↦ ?_
  simp only [smul_add, Finset.sum_add_distrib]
  abel

theorem sub (h : HasExpansion l N c M) (h' : HasExpansion l N c' M') :
    HasExpansion l N (fun k ↦ c k - c' k) fun z ↦ M z - M' z := by
  refine (IsBigO.sub h h').congr_left fun z ↦ ?_
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

/-- Expansions are mapped to expansions by continuous linear maps. -/
theorem map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (h : HasExpansion l N c M)
    (T : E →L[ℂ] F) : HasExpansion l N (fun k ↦ T (c k)) fun z ↦ T (M z) := by
  refine ((T.isBigO_comp _ l).trans h).congr_left fun z ↦ ?_
  simp [map_sum]

theorem const_smul (h : HasExpansion l N c M) (a : ℂ) :
    HasExpansion l N (fun k ↦ a • c k) fun z ↦ a • M z :=
  h.map (a • ContinuousLinearMap.id ℂ E)

private theorem isBigO_smul {f : ℂ → E} {g : ℂ → ℝ} (a : ℂ → ℂ) (h : f =O[l] g) :
    (fun z ↦ a z • f z) =O[l] fun z ↦ ‖a z‖ * g z := by
  have h1 := (isBigO_refl (fun z ↦ ‖a z‖) l).mul h.norm_left
  exact (h1.congr_left fun z ↦ (norm_smul _ _).symm).of_norm_left

/-- Division by `z` shifts the coefficients and improves the error. -/
theorem shift (h : HasExpansion l N c M) :
    HasExpansion l (N + 1) (shiftCoeff c) fun z ↦ z⁻¹ • M z := by
  refine (isBigO_smul (fun z ↦ z⁻¹) h).congr (fun z ↦ ?_) fun z ↦ ?_
  · rw [Finset.sum_range_succ', smul_sub, Finset.smul_sum]
    change _ = _ - (_ + (z ^ 0)⁻¹ • (0 : E))
    rw [smul_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, pow_succ, mul_inv, mul_comm]
    rfl
  · rw [norm_inv, pow_succ, mul_inv, mul_comm]

theorem mono {N' : ℕ} (h : HasExpansion l N c M) (hN : N' ≤ N) (hl : l ≤ cobounded ℂ) :
    HasExpansion l N' c M := by
  have h0 : ∀ᶠ z in l, 1 ≤ ‖z‖ :=
    (tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono hl
  have hp : ∀ k, N' ≤ k → (fun z : ℂ ↦ (‖z‖ ^ k)⁻¹) =O[l] fun z ↦ (‖z‖ ^ N')⁻¹ := by
    intro k hk
    refine .of_bound 1 ?_
    filter_upwards [h0] with z hz
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    gcongr
  have h1 : (fun z ↦ ∑ k ∈ Finset.Ico N' N, (z ^ k)⁻¹ • c k) =O[l] fun z ↦ (‖z‖ ^ N')⁻¹ := by
    refine IsBigO.fun_sum fun k hk ↦ ?_
    have h2 : (fun z : ℂ ↦ (z ^ k)⁻¹ • c k) =O[l] fun z ↦ (‖z‖ ^ k)⁻¹ := by
      refine .of_bound ‖c k‖ (.of_forall fun z ↦ ?_)
      rw [norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg (by positivity), mul_comm]
    exact h2.trans (hp k (Finset.mem_Ico.1 hk).1)
  refine ((IsBigO.trans h (hp N hN)).add h1).congr_left fun z ↦ ?_
  rw [← Finset.sum_range_add_sum_Ico _ hN]
  abel

/-- The expansion of `z (M z - c 0)`. -/
theorem unshift (h : HasExpansion l (N + 1) c M) (hz : ∀ᶠ z in l, z ≠ 0) :
    HasExpansion l N (fun k ↦ c (k + 1)) fun z ↦ z • (M z - c 0) := by
  refine (isBigO_smul (fun z ↦ z) h).congr' ?_ ?_
  · filter_upwards [hz] with z hz
    rw [Finset.sum_range_succ', pow_zero, inv_one, one_smul, add_comm, ← sub_sub, smul_sub,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, pow_succ, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  · filter_upwards [hz] with z hz
    rw [pow_succ, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz), mul_one]

/-- If the first coefficients vanish, the function is small. -/
theorem isBigO (h : HasExpansion l N c M) (hc : ∀ k < N, c k = 0) :
    M =O[l] fun z ↦ (‖z‖ ^ N)⁻¹ := by
  refine IsBigO.congr_left h fun z ↦ ?_
  rw [Finset.sum_eq_zero fun k hk ↦ by rw [hc k (Finset.mem_range.1 hk), smul_zero], sub_zero]

theorem tendsto (h : HasExpansion l (N + 1) c M) (hl : l ≤ cobounded ℂ) :
    Tendsto M l (𝓝 (c 0)) := by
  have h1 := h.mono (N' := 1) (by omega) hl
  have h2 : Tendsto (fun z : ℂ ↦ (‖z‖ ^ 1)⁻¹) l (𝓝 0) := by
    simp only [pow_one]
    exact tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop.mono_left hl)
  have h3 := (IsBigO.trans_tendsto h1 h2).add_const (c 0)
  simpa using h3

/-- The coefficients of an expansion are unique. -/
theorem eq_zero [l.NeBot] (hl : l ≤ cobounded ℂ) (h : HasExpansion l N c fun _ ↦ 0) :
    ∀ k < N, c k = 0 := by
  induction N generalizing c with
  | zero => intro k hk; omega
  | succ N ih =>
    have h0 : c 0 = 0 := tendsto_nhds_unique (h.tendsto hl) tendsto_const_nhds
    have hz : ∀ᶠ z : ℂ in l, z ≠ 0 := by
      filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl] with z hz
      exact norm_pos_iff.1 hz
    have h1 : HasExpansion l N (fun k ↦ c (k + 1)) fun _ ↦ 0 := by
      refine (isBigO_smul (fun z ↦ z) h).congr' ?_ ?_
      · filter_upwards [hz] with z hz
        rw [Finset.sum_range_succ', h0, smul_zero, add_zero, zero_sub, smul_neg, Finset.smul_sum,
          zero_sub]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, pow_succ, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hz, mul_one]
      · filter_upwards [hz] with z hz
        rw [pow_succ, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz),
          mul_one]
    intro k hk
    match k with
    | 0 => exact h0
    | k + 1 => exact ih h1 k (by omega)

theorem unique [l.NeBot] (hl : l ≤ cobounded ℂ) (h : HasExpansion l N c M)
    (h' : HasExpansion l N c' M) : ∀ k < N, c k = c' k := by
  intro k hk
  have := (h.sub h').congr (M' := fun _ ↦ 0) (.of_forall fun z ↦ sub_self _) (fun _ _ ↦ rfl)
  exact sub_eq_zero.1 (this.eq_zero hl k hk)

theorem comp_neg (h : HasExpansion l N c M) (hl : Tendsto (fun z : ℂ ↦ -z) l l) :
    HasExpansion l N (fun k ↦ (-1 : ℂ) ^ k • c k) fun z ↦ M (-z) := by
  refine (IsBigO.comp_tendsto h hl).congr (fun z ↦ ?_) fun z ↦ by simp
  simp only [Function.comp_apply, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_pow, mul_inv, ← inv_pow, inv_neg_one, mul_comm]

end HasExpansion

/-! ### Matrix-valued expansions -/

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {l : Filter ℂ} {N : ℕ} {c : ℕ → Matrix n n ℂ}
  {M : ℂ → Matrix n n ℂ}

set_option linter.unusedDecidableInType false in
theorem HasExpansion.const_mul (h : HasExpansion l N c M) (A : Matrix n n ℂ) :
    HasExpansion l N (fun k ↦ A * c k) fun z ↦ A * M z :=
  h.map (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) A)

set_option linter.unusedDecidableInType false in
theorem HasExpansion.mul_const (h : HasExpansion l N c M) (A : Matrix n n ℂ) :
    HasExpansion l N (fun k ↦ c k * A) fun z ↦ M z * A :=
  h.map ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip A)

set_option linter.unusedDecidableInType false in
theorem HasExpansion.apply (h : HasExpansion l N c M) (i j : n) :
    HasExpansion l N (fun k ↦ c k i j) fun z ↦ M z i j :=
  h.map (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j))

set_option linter.unusedDecidableInType false in
/-- The expansion of the complex conjugate of `M (conj z)`. -/
theorem HasExpansion.comp_conj (h : HasExpansion l N c M)
    (hl : Tendsto (fun z : ℂ ↦ conj z) l l) :
    HasExpansion l N (fun k ↦ (c k).map conj) fun z ↦ (M (conj z)).map conj := by
  refine isBigO_matrix fun i j ↦ ?_
  have h1 := (isBigO_entry (IsBigO.comp_tendsto h hl) i j).norm_left
  refine IsBigO.of_norm_left (h1.congr (fun z ↦ ?_) fun z ↦ by simp)
  simp only [Function.comp_apply]
  rw [← norm_conj]
  congr 1
  simp [Matrix.sum_apply]

/-- The coefficients of a product. -/
def mulCoeff (c c' : ℕ → Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ :=
  ∑ p ∈ Finset.antidiagonal k, c p.1 * c' p.2

set_option linter.unusedDecidableInType false in
/-- The product of two expansions. -/
theorem HasExpansion.mul {c' : ℕ → Matrix n n ℂ} {M' : ℂ → Matrix n n ℂ}
    (h : HasExpansion l N c M) (h' : HasExpansion l N c' M') (hl : l ≤ cobounded ℂ) :
    HasExpansion l N (mulCoeff c c') fun z ↦ M z * M' z := by
  induction N generalizing c M with
  | zero =>
    have h1 : M =O[l] fun _ ↦ (1 : ℝ) := by simpa [HasExpansion] using h
    have h2 : M' =O[l] fun _ ↦ (1 : ℝ) := by simpa [HasExpansion] using h'
    simpa [HasExpansion] using h1.mul h2
  | succ N ih =>
    have hz : ∀ᶠ z : ℂ in l, z ≠ 0 := by
      filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono hl] with z hz
      exact norm_pos_iff.1 hz
    refine ((h'.const_mul (c 0)).add (ih (h.unshift hz) (h'.mono (by omega) hl)).shift).congr ?_ ?_
    · filter_upwards [hz] with z hz
      rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hz, one_smul, Matrix.sub_mul]
      abel
    · intro k _
      match k with
      | 0 => simp [mulCoeff, shiftCoeff]
      | k + 1 =>
        rw [mulCoeff, Finset.Nat.sum_antidiagonal_succ]
        rfl

end Matrix

end RiemannHilbert
