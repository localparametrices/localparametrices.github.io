module

public import LocalParametrices.Model.GeneralMeijerAsymptotics

/-!
# Chapter 16: existence and uniqueness

* `meijerPsi_isBigO`: `Ψ = (1 + M₁ / ζ + O(ζ⁻²)) P₀ L₀ D` in all three sectors.
* `meijerPsi_isSolution`: the explicit matrix solves the model problem.
* `meijerPsi_det`, `meijer_unique`: its determinant is one, and it is the only solution. This holds
  for all parameters with `ν 0 + ν j > -1`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {r : ℕ}

/-! ### The three sectors -/

theorem meijerCol_J3' (b : Fin (r + 1) → ℝ) (m : Fin (r + 1)) (ℓ : ℂ) :
    meijerCol b 0 m ℓ = ∑ l, meijerCol b 1 l ℓ * (Matrix.of fun i j : Fin (r + 1) ↦
      if j = 0 then meijerRho b i r / meijerRho b 0 r else if i = j then 1 else 0) l m := by
  change (if m = 0 then _ else _ : ℂ → ℂ) ℓ = ∑ l : Fin (r + 1), meijerSheet b l ℓ * _
  simp only [Matrix.of_apply]
  split_ifs with h
  · beta_reduce
    rw [meijerG0_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [div_eq_mul_inv, mul_assoc]
  · simp

/-- In each sector the Wronskian matrix is the one of the first sector times a constant matrix,
whose nonzero entries belong to exponentially small terms. -/
theorem exists_meijerW_eq_mul {φ : ℝ} (h0 : 0 < φ) (b : Fin (r + 1) → ℝ) (s : Fin 3) :
    ∃ A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ, (∀ k, A k k = 1) ∧
      (∀ ℓ, meijerW b s ℓ = meijerW b 1 ℓ * A) ∧
      ∀ ζ ∈ sector (sectorLo (meijerAngle φ) s) (meijerAngle φ s), ∀ l k : Fin (r + 1), l ≠ k →
        A l k = 0 ∨ ‖exp (meijerPhase r l ζ - meijerPhase r k ζ)‖ ≤
          Real.exp (-(meijerGap r φ * ‖qRoot r ζ‖)) := by
  fin_cases s
  · refine ⟨.of fun i j ↦ if j = 0 then meijerRho b i r / meijerRho b 0 r else
      if i = j then 1 else 0, fun k ↦ ?_, fun ℓ ↦ meijerFrame_eq_mul b
        (differentiable_meijerCol b 1) (meijerCol_J3' b) ℓ, fun ζ hζ l k hlk ↦ ?_⟩
    · simp only [Matrix.of_apply, ite_true]
      split_ifs with h
      · rw [h, Fin.val_zero, div_self (meijerRho_zero_ne_zero b r)]
      · rfl
    · by_cases hk : k = 0
      · right
        have h2 : arg ζ < -φ := hζ.2.2
        rw [hk] at hlk ⊢
        exact norm_exp_phase_zero h0 hζ.1 h2 (Nat.pos_of_ne_zero fun h ↦ hlk (Fin.ext h))
          (Nat.lt_succ_iff.1 l.isLt)
      · left; simp [hk, hlk]
  · exact ⟨1, fun k ↦ Matrix.one_apply_eq k, fun ℓ ↦ (Matrix.mul_one _).symm,
      fun ζ _ l k hlk ↦ Or.inl (Matrix.one_apply_ne hlk)⟩
  · refine ⟨meijerJ1 b, fun k ↦ ?_, fun ℓ ↦ meijerW_J1 b ℓ, fun ζ hζ l k hlk ↦ ?_⟩
    · simp only [meijerJ1, Matrix.of_apply, ite_true]
      split_ifs with h
      · rw [h, Fin.val_last, div_self (meijerRho_self_ne_zero b le_rfl)]
      · rfl
    · by_cases hk : k = Fin.last r
      · right
        have h2 : φ < arg ζ := hζ.2.1
        rw [hk] at hlk ⊢
        refine norm_exp_phase_two h0 hζ.1 h2 (lt_of_le_of_ne (Nat.lt_succ_iff.1 l.isLt) fun h ↦ ?_)
        exact hlk (Fin.ext h)
      · left; simp [meijerJ1, hk, hlk]

/-- **The error in each sector**, before the normalization. -/
theorem exists_meijer_error {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (hr : 0 < r)
    (b : Fin (r + 1) → ℝ) (s : Fin 3) : ∃ K R : ℝ, 0 ≤ K ∧ 1 ≤ R ∧
      ∀ ζ ∈ sector (sectorLo (meijerAngle φ) s) (meijerAngle φ s), arg ζ ≠ π →
        R ≤ ‖qRoot r ζ‖ → ∀ j k : Fin (r + 1),
        ‖meijerW b s (log ζ) j k * exp (-meijerPhase r k ζ) - meijerFormal b ζ j k‖ ≤
          K * (‖meijerPref r ζ‖ * (‖qRoot r ζ‖ ^ (2 * (r + 1)))⁻¹) := by
  obtain ⟨K, R, hK, hR, h2⟩ := exists_meijer_sheet_bounds hr b
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_meijerW_eq_mul h0 b s
  have hc := meijerGap_pos hr h0 h1
  set M : ℝ := ((r + 2 * (r + 1)).factorial : ℝ) / meijerGap r φ ^ (r + 2 * (r + 1))
  have hM : 0 ≤ M := by positivity
  set S := ∑ l, ∑ k, ‖A l k‖
  have hS : ∀ k, ∑ l ∈ Finset.univ.erase k, ‖A l k‖ ≤ S := fun k ↦ by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ ↦ norm_nonneg _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    exact Finset.single_le_sum (f := fun k ↦ ‖A l k‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ k)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨K + S * (K * M), R, by positivity, hR, fun ζ hζ hπ hx j k ↦ ?_⟩
  have hx0 : 0 < ‖qRoot r ζ‖ := by linarith
  set p := ‖meijerPref r ζ‖
  set x := ‖qRoot r ζ‖
  have h3 := h2 ζ hζ.1 hπ hx j
  have h4 : meijerW b s (log ζ) j k * exp (-meijerPhase r k ζ) =
      meijerW b 1 (log ζ) j k * exp (-meijerPhase r k ζ) +
      ∑ l ∈ Finset.univ.erase k, meijerW b 1 (log ζ) j l * exp (-meijerPhase r l ζ) *
        (A l k * exp (meijerPhase r l ζ - meijerPhase r k ζ)) := by
    rw [hA2, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hA1, mul_one,
      add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have : exp (-meijerPhase r k ζ) = exp (-meijerPhase r l ζ) *
        exp (meijerPhase r l ζ - meijerPhase r k ζ) := by rw [← exp_add]; congr 1; ring
    rw [this]; ring
  have h5 : ∀ l ∈ Finset.univ.erase k, ‖meijerW b 1 (log ζ) j l * exp (-meijerPhase r l ζ) *
      (A l k * exp (meijerPhase r l ζ - meijerPhase r k ζ))‖ ≤
        ‖A l k‖ * (K * M * (p * (x ^ (2 * (r + 1)))⁻¹)) := by
    intro l hl
    rcases hA3 ζ hζ l k (Finset.ne_of_mem_erase hl) with h6 | h6
    · rw [h6]; simp
    · have h7 := h6.trans (exp_neg_mul_pow_le hc hx0 (r + 2 * (r + 1)))
      rw [norm_mul, norm_mul (A l k)]
      calc _ ≤ K * (p * x ^ r) * (‖A l k‖ * (M * (x ^ (r + 2 * (r + 1)))⁻¹)) := by
            gcongr
            exact (h3 l).2
        _ = _ := by rw [pow_add]; field_simp
  rw [h4, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add (h3 k).1 ((norm_sum_le _ _).trans ((Finset.sum_le_sum h5).trans ?_))
  rw [← Finset.sum_mul, mul_assoc S]
  exact mul_le_mul_of_nonneg_right (hS k) (by positivity)

/-! ### Normalization -/

theorem det_meijerC_zero (b : Fin (r + 1) → ℝ) : (meijerC b 0).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun j _ ↦ ?_
    simp [meijerC, meijerQ]
  · intro i j (hij : i < j)
    simp only [meijerC, Matrix.of_apply, mul_zero, add_zero]
    exact ite_eq_right (not_le.2 hij)

theorem isUnit_det_meijerC_zero (b : Fin (r + 1) → ℝ) : IsUnit (meijerC b 0).det := by
  rw [det_meijerC_zero]; exact isUnit_one

theorem det_meijerP0_mul_L0 {ζ : ℂ} (h : ζ ≠ 0) : (meijerP0 r ζ * meijerL0 r).det = 1 := by
  rw [Matrix.det_mul, det_meijerP0 r h, det_meijerL0, one_mul]

theorem norm_inv_P0_L0_le {ζ : ℂ} (h : ζ ≠ 0) (hx : 1 ≤ ‖qRoot r ζ‖) (l k : Fin (r + 1)) :
    ‖(meijerP0 r ζ * meijerL0 r)⁻¹ l k‖ ≤ ‖meijerL0 r k l‖ * ‖meijerPref r ζ‖⁻¹ := by
  have h1 : (meijerP0 r ζ * meijerL0 r)⁻¹ = (meijerL0 r).conjTranspose *
      Matrix.diagonal fun j : Fin (r + 1) ↦ (meijerPref r ζ * qRoot r ζ ^ (j : ℕ))⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    have h2 : (Matrix.diagonal fun j : Fin (r + 1) ↦
        (meijerPref r ζ * qRoot r ζ ^ (j : ℕ))⁻¹) * meijerP0 r ζ = 1 := by
      rw [meijerP0, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext j
      rw [meijerP0_apply h]
      exact inv_mul_cancel₀ (mul_ne_zero (meijerPref_ne_zero h) (pow_ne_zero _ (qRoot_ne_zero h)))
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (meijerP0 r ζ), h2, Matrix.one_mul,
      meijerL0_conjTranspose_mul]
  rw [h1, Matrix.mul_diagonal, Matrix.conjTranspose_apply, norm_mul, norm_star, norm_inv, norm_mul,
    norm_pow, mul_inv]
  gcongr
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hx))

/-- The normalized solution, in terms of the error matrix. -/
theorem meijer_normalized {b : Fin (r + 1) → ℝ} {ζ : ℂ} (h : ζ ≠ 0)
    (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    (meijerC b 0)⁻¹ * W * (meijerRight r ζ)⁻¹ - (1 + ζ⁻¹ • meijerM1 b) =
      (meijerC b 0)⁻¹ * (ζ⁻¹ ^ 2 • meijerC b 2 +
        (W * (Matrix.diagonal fun k : Fin (r + 1) ↦ exp (-meijerPhase r k ζ)) -
          meijerFormal b ζ) * (meijerP0 r ζ * meijerL0 r)⁻¹) := by
  have h1 : (Matrix.diagonal fun k : Fin (r + 1) ↦ exp (meijerPhase r k ζ))⁻¹ =
      Matrix.diagonal fun k : Fin (r + 1) ↦ exp (-meijerPhase r k ζ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext k
    rw [← exp_add, neg_add_cancel, exp_zero]
  have h2 : IsUnit (meijerP0 r ζ * meijerL0 r).det := by
    rw [det_meijerP0_mul_L0 h]; exact isUnit_one
  have h3 := Matrix.nonsing_inv_mul _ (isUnit_det_meijerC_zero b)
  rw [meijerRight, Matrix.mul_inv_rev, h1, meijerFormal, Matrix.sub_mul,
    Matrix.mul_nonsing_inv_cancel_right _ _ h2, meijerM1]
  simp only [Matrix.mul_add, Matrix.mul_sub, h3, Matrix.mul_smul, Matrix.mul_assoc]
  abel

theorem eventually_le_norm_qRoot (r : ℕ) (R : ℝ) :
    ∀ᶠ ζ in cobounded ℂ, R ≤ ‖qRoot r ζ‖ := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (|R| ^ (r + 1))] with ζ hζ
  rw [← norm_qRoot_pow r ζ] at hζ
  exact (le_abs_self R).trans (le_of_pow_le_pow_left₀ r.succ_ne_zero (norm_nonneg _) hζ)

/-- **The asymptotics of the solution at infinity.** -/
theorem meijerPsi_isBigO {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (hr : 0 < r) (b : Fin (r + 1) → ℝ)
    (μ : Fin (r + 1) → ℕ) :
    (fun z ↦ ((meijerRHP φ b μ).leftFactor z)⁻¹ * meijerPsi φ b z *
      ((meijerRHP φ b μ).rightFactor z)⁻¹ - (meijerRHP φ b μ).expansion z)
        =O[(meijerRHP φ b μ).atInfinity] fun z ↦ ‖z‖ ^ (-(meijerRHP φ b μ).decay) := by
  -- it is enough to consider one sector
  suffices h : ∀ s : Fin 3, (fun z ↦ (meijerC b 0)⁻¹ * meijerW b s (log z) *
      (meijerRight r z)⁻¹ - (1 + z⁻¹ • meijerM1 b)) =O[cobounded ℂ ⊓
        𝓟 (sector (sectorLo (meijerAngle φ) s) (meijerAngle φ s))] fun z ↦ ‖z‖ ^ (-2 : ℝ) by
    choose c hc using fun s ↦ (h s).bound
    refine .of_bound (∑ s, |c s|) ?_
    have h2 := eventually_all.2 fun s ↦ eventually_inf_principal.1 (hc s)
    refine eventually_inf_principal.2 ?_
    filter_upwards [h2] with z hz hzc
    obtain ⟨h3, s, h4⟩ := (meijerAngle_isSectorAngles h0 h1).exists_sector (fun _ ↦ rfl) hzc
    have h5 := hz s ⟨h3, h4⟩
    have h6 : meijerPsi φ b z = (meijerC b 0)⁻¹ * meijerW b s (log z) := by
      obtain ⟨h7, h8⟩ := h4
      fin_cases s
      · change arg z < -φ at h8
        rw [meijerPsi, ite_eq_left h8]; rfl
      · change -φ < arg z at h7
        change arg z < φ at h8
        rw [meijerPsi, ite_eq_right (by linarith), ite_eq_left h8]; rfl
      · change φ < arg z at h7
        rw [meijerPsi, ite_eq_right (by linarith), ite_eq_right (by linarith)]; rfl
    change ‖(1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)⁻¹ * meijerPsi φ b z * (meijerRight r z)⁻¹ -
      (1 + z⁻¹ • meijerM1 b)‖ ≤ _ * ‖‖z‖ ^ (-2 : ℝ)‖
    rw [inv_one, one_mul, h6]
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun s ↦ |c s|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s))
  intro s
  obtain ⟨K, R, hK, hR, h2⟩ := exists_meijer_error h0 h1 hr b s
  set l := cobounded ℂ ⊓ 𝓟 (sector (sectorLo (meijerAngle φ) s) (meijerAngle φ s))
  have hev : ∀ᶠ z in l, z ∈ sector (sectorLo (meijerAngle φ) s) (meijerAngle φ s) ∧
      R ≤ ‖qRoot r z‖ :=
    (eventually_inf_principal.2 (.of_forall fun _ h ↦ h)).and
      ((eventually_le_norm_qRoot r R).filter_mono inf_le_left)
  have hang : ∀ z ∈ sector (sectorLo (meijerAngle φ) s) (meijerAngle φ s), arg z ≠ π := by
    intro z hz
    have h3 := (meijerAngle_isSectorAngles h0 h1).mem s
    exact (hz.2.2.trans_le h3.2).ne
  have hpow : ∀ z : ℂ, z ≠ 0 → ‖z‖ ^ (-2 : ℝ) = ‖z⁻¹ ^ 2‖ := fun z hz ↦ by
    rw [norm_pow, norm_inv, Real.rpow_neg (norm_nonneg _), inv_pow]; norm_cast
  refine (isBigO_matrix fun i k ↦ ?_).congr' (hev.mono fun z hz ↦ (meijer_normalized hz.1.1
    (meijerW b s (log z))).symm) .rfl
  simp only [Matrix.mul_apply (M := (meijerC b 0)⁻¹), Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine .fun_sum fun j _ ↦ IsBigO.const_mul_left (IsBigO.add ?_ ?_) _
  · refine .of_bound ‖meijerC b 2 j k‖ ?_
    filter_upwards [hev] with z hz
    rw [hpow z hz.1.1, norm_mul, norm_norm, mul_comm]
  · simp only [Matrix.mul_apply (N := (_ * _)⁻¹)]
    refine .fun_sum fun m _ ↦ .of_bound (K * ‖meijerL0 r k m‖) ?_
    filter_upwards [hev] with z ⟨hz, hzR⟩
    have hx : 1 ≤ ‖qRoot r z‖ := hR.trans hzR
    have h3 := h2 z hz (hang z hz) hzR j m
    have h4 := norm_inv_P0_L0_le hz.1 hx m k
    have h5 : 0 < ‖meijerPref r z‖ := norm_pos_iff.2 (meijerPref_ne_zero hz.1)
    have h6 : ‖z⁻¹ ^ 2‖ = (‖qRoot r z‖ ^ (2 * (r + 1)))⁻¹ := by
      rw [norm_pow, norm_inv, ← norm_qRoot_pow r z, inv_pow, ← pow_mul, mul_comm]
    rw [norm_mul, hpow z hz.1, norm_norm, h6, Matrix.sub_apply, Matrix.mul_diagonal]
    calc _ ≤ K * (‖meijerPref r z‖ * (‖qRoot r z‖ ^ (2 * (r + 1)))⁻¹) *
          (‖meijerL0 r k m‖ * ‖meijerPref r z‖⁻¹) := by gcongr
      _ = _ := by field_simp

/-! ### The main theorem -/

/-- **The explicit matrix solves the general Meijer-G model problem**, for the exact powers of the
logarithm, and for all larger ones. -/
theorem meijerPsi_isSolution {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (hr : 0 < r)
    {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b) {μ : Fin (r + 1) → ℕ}
    (hμ : ∀ m, meijerMult b m ≤ μ m) : (meijerRHP φ b μ).IsSolution (meijerPsi φ b) where
  differentiableOn := meijerPsi_differentiableOn h0 h1 b μ
  hasJump := meijerPsi_hasJump h0 h1 hb μ
  localBehavior := meijerPsi_localBehavior h0 hb hμ
  isBigO := meijerPsi_isBigO h0 h1 hr b μ

theorem meijerPsi_det {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (hr : 0 < r) {b : Fin (r + 1) → ℝ}
    (hb : IsMeijerParam b) (μ : Fin (r + 1) → ℕ) :
    ∀ z ∈ (meijerRHP φ b μ).contourᶜ, (meijerPsi φ b z).det = 1 :=
  (meijerPsi_isSolution h0 h1 hr hb (fun _ ↦ le_rfl)).det_eq_one_of_weak
    (meijer_isUnimodular h0 h1 hr b _) (meijer_weak_det h0 h1 hb _)

/-- **Uniqueness**: every solution is the explicit one. The powers `μ` of the logarithm in the
local condition are arbitrary. -/
theorem meijer_unique {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (hr : 0 < r) {b : Fin (r + 1) → ℝ}
    (hb : IsMeijerParam b) {μ : Fin (r + 1) → ℕ} {Ψ : ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (h : (meijerRHP φ b μ).IsSolution Ψ) :
    ∀ z ∈ (meijerRHP φ b μ).contourᶜ, Ψ z = meijerPsi φ b z := by
  -- compare for powers of the logarithm which are large enough for both
  set μ' : Fin (r + 1) → ℕ := fun m ↦ max (μ m) (meijerMult b m)
  have h' : (meijerRHP φ b μ').IsSolution Ψ := by
    refine ⟨h.differentiableOn, h.hasJump, fun k i m ↦ (h.localBehavior k i m).trans ?_, h.isBigO⟩
    refine .of_bound 1 (.of_forall fun z ↦ ?_)
    have h2 : (1 : ℝ) ≤ 1 + |Real.log ‖z‖| := by linarith [abs_nonneg (Real.log ‖z‖)]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2 (le_max_left _ _)) (by positivity)
  exact h'.eq_of_weak (meijerPsi_isSolution h0 h1 hr hb fun m ↦ le_max_right _ _)
    (meijer_isUnimodular h0 h1 hr b μ') (meijerPsi_det h0 h1 hr hb μ')
    (meijer_weak_mul_adjugate h0 h1 hb μ' h'.localBehavior)

/-- Every solution has determinant one. -/
theorem meijer_det_eq_one {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (hr : 0 < r) {b : Fin (r + 1) → ℝ}
    (hb : IsMeijerParam b) {μ : Fin (r + 1) → ℕ} {Ψ : ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (h : (meijerRHP φ b μ).IsSolution Ψ) :
    ∀ z ∈ (meijerRHP φ b μ).contourᶜ, (Ψ z).det = 1 := fun z hz ↦ by
  rw [meijer_unique h0 h1 hr hb h z hz, meijerPsi_det h0 h1 hr hb μ z hz]

end RiemannHilbert
