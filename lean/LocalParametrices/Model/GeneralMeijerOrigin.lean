module

public import LocalParametrices.Model.GeneralMeijerSolution
public import LocalParametrices.RiemannHilbert.AlmostPower
public import LocalParametrices.RiemannHilbert.Reference

/-!
# Chapter 16: the solution at the origin

* `meijerPsi_mul_R`: in each sector `Ψ R_k` is the Wronskian matrix of the functions `meijerV b m`,
  multiples of the Meijer functions `G^{q-m,0}_{0,q}`.
* `meijerPsi_localBehavior`: the bounds at the origin.
* `exists_isOriginO_meijerV_sub`: after subtraction of a multiple of the last column, the column
  `m` has the size of `ζ ^ (σ + b (r - m))`, also if `b 0` is smaller than `b (r - m)`.
* `meijer_weak_mul_adjugate`: `Ψ' Ψ⁻¹` has a removable singularity at the origin, for every `Ψ'`
  which satisfies the local condition.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {r : ℕ}

/-! ### The columns of `Ψ R_k` -/

/-- The constant in front of the Meijer function in the `m`-th column. -/
noncomputable def meijerVConst (b : Fin (r + 1) → ℝ) (m : ℕ) : ℂ :=
  (2 * π * I) ^ m * (meijerRho b m m)⁻¹

theorem meijerVConst_ne_zero (b : Fin (r + 1) → ℝ) {m : ℕ} (hm : m ≤ r) :
    meijerVConst b m ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ two_pi_I_ne_zero) (inv_ne_zero (meijerRho_self_ne_zero b hm))

/-- The functions in the columns of `Ψ R_k`. -/
noncomputable def meijerV (b : Fin (r + 1) → ℝ) (m : Fin (r + 1)) (ℓ : ℂ) : ℂ :=
  meijerVConst b m * meijerG b (tailSet r m)ᶜ (ℓ + -(I * π * (r - (m : ℕ))))

theorem differentiable_meijerV (b : Fin (r + 1) → ℝ) (m : Fin (r + 1)) :
    Differentiable ℂ (meijerV b m) :=
  ((differentiable_meijerG b _).comp (differentiable_id.add_const _)).const_mul _

theorem meijerV_last (b : Fin (r + 1) → ℝ) (ℓ : ℂ) :
    meijerV b (Fin.last r) ℓ = meijerVConst b r * meijerG b {0} ℓ := by
  rw [meijerV, Fin.val_last, tailSet_self, compl_compl, sub_self, mul_zero, neg_zero, add_zero]

theorem meijerV_eq (b : Fin (r + 1) → ℝ) (m : Fin (r + 1)) (ℓ : ℂ) :
    meijerV b m ℓ = ∑ l, meijerCol b 2 l ℓ * meijerR2 b l m := by
  change _ = ∑ l : Fin (r + 1), (if l = Fin.last r then _ else _ : ℂ → ℂ) ℓ * _
  simp only [meijerR2, Matrix.of_apply]
  by_cases hm : m = Fin.last r
  · subst hm
    simp only [ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    rw [meijerV_last, meijerG0, meijerVConst]; ring
  · have hm' : (m : ℕ) < r := by
      have := Nat.lt_succ_iff.1 m.isLt
      exact lt_of_le_of_ne this fun h ↦ hm (Fin.ext h)
    simp only [hm, ite_false]
    have h1 : ∀ l : Fin (r + 1), (if l = Fin.last r then
        (fun ℓ ↦ meijerG0 b ℓ * (meijerRho b r r)⁻¹) else meijerSheet b l : ℂ → ℂ) ℓ *
          (meijerRho b l m / meijerRho b m m) =
        (meijerSheet b l ℓ * meijerRho b l m) * (meijerRho b m m)⁻¹ := by
      intro l
      split_ifs with hl
      · rw [hl, Fin.val_last, meijerRho_of_lt b hm'.le hm']; simp
      · rw [div_eq_mul_inv, mul_assoc]
    rw [Finset.sum_congr rfl fun l _ ↦ h1 l, ← Finset.sum_mul, meijerRho_sum b hm'.le, meijerV,
      meijerVConst, sub_eq_add_neg]
    ring_nf

theorem meijerW_mul_R2 (b : Fin (r + 1) → ℝ) (ℓ : ℂ) :
    meijerW b 2 ℓ * meijerR2 b = meijerFrame b (meijerV b) ℓ :=
  (meijerFrame_eq_mul b (differentiable_meijerCol b 2) (meijerV_eq b) ℓ).symm

/-- The logarithm to be used for `Ψ R_k` in the three sectors. -/
noncomputable def meijerLogV (k : Fin 3) (ζ : ℂ) : ℂ := log ζ + if k = 0 then 2 * π * I else 0

theorem meijerLogV_re (k : Fin 3) (ζ : ℂ) : (meijerLogV k ζ).re = Real.log ‖ζ‖ := by
  rw [meijerLogV]; split_ifs <;> simp [log_re]

theorem abs_meijerLogV_im_le (k : Fin 3) (ζ : ℂ) : |(meijerLogV k ζ).im| ≤ 3 * π := by
  have h1 := abs_arg_le_pi ζ
  have hπ := Real.pi_pos
  rw [meijerLogV]
  split_ifs
  · have : (log ζ + 2 * π * I).im = arg ζ + 2 * π := by simp [log_im]
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < 2 * π)]; linarith
  · rw [add_zero, log_im]; linarith

theorem meijerPsi_mul_R {φ : ℝ} (h0 : 0 < φ) {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b)
    (k : Fin 3) {ζ : ℂ} (hζ : ζ ∈ sector (sectorLo (meijerAngle φ) k) (meijerAngle φ k)) :
    meijerPsi φ b ζ * meijerR b k =
      (meijerC b 0)⁻¹ * meijerFrame b (meijerV b) (meijerLogV k ζ) := by
  obtain ⟨hz, h1, h2⟩ := hζ
  fin_cases k
  · change arg ζ < -φ at h2
    rw [meijerPsi, ite_eq_left h2]
    change _ * meijerW b 0 (log ζ) * ((meijerJ2 r)⁻¹ * meijerR2 b) =
      _ * meijerFrame b _ (log ζ + 2 * π * I)
    rw [meijerW_J2 hb, ← meijerW_mul_R2, Matrix.mul_assoc, ← Matrix.mul_assoc _ (meijerJ2 r)⁻¹,
      Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_det_meijerJ2 r)]
  · change -φ < arg ζ at h1
    change arg ζ < φ at h2
    rw [meijerPsi, ite_eq_right (by linarith), ite_eq_left h2]
    change _ * meijerW b 1 (log ζ) * (meijerJ1 b * meijerR2 b) =
      _ * meijerFrame b _ (log ζ + 0)
    rw [add_zero, ← meijerW_mul_R2, meijerW_J1]
    simp only [Matrix.mul_assoc]
  · change φ < arg ζ at h1
    rw [meijerPsi, ite_eq_right (by linarith), ite_eq_right (by linarith)]
    change _ * meijerW b 2 (log ζ) * meijerR2 b = _ * meijerFrame b _ (log ζ + 0)
    rw [add_zero, ← meijerW_mul_R2, Matrix.mul_assoc]

/-! ### Bounds for Wronskian matrices -/

theorem IsOriginO.iteratedDeriv {β : ℝ} {n : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : IsOriginO β n f) (j : ℕ) : IsOriginO β n (iteratedDeriv j f) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv fun ℓ ↦ (hasDerivAt_iteratedDeriv hf j ℓ).differentiableAt

theorem nhdsWithin_sector_le (α β : ℝ) : 𝓝[sector α β] (0 : ℂ) ≤ 𝓝[≠] 0 :=
  nhdsWithin_mono _ fun _ h ↦ h.1

theorem isBigO_meijerFrame {b : Fin (r + 1) → ℝ} {f : Fin (r + 1) → ℂ → ℂ} {m : Fin (r + 1)}
    (hf : Differentiable ℂ (f m)) {β : ℝ} {n : ℕ} (h : IsOriginO β n (f m))
    (C : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (i : Fin (r + 1)) (k : Fin 3) {l : Filter ℂ}
    (hl : l ≤ 𝓝[≠] 0) :
    (fun ζ ↦ (C * meijerFrame b f (meijerLogV k ζ)) i m) =O[l]
      fun ζ ↦ ‖ζ‖ ^ (meijerSigma b + β) * (1 + |Real.log ‖ζ‖|) ^ n := by
  simp only [Matrix.mul_apply]
  refine .fun_sum fun j _ ↦ IsBigO.const_mul_left ?_ _
  obtain ⟨K, hK, h1⟩ := h.iteratedDeriv hf j (3 * π)
  set c := ‖((√(2 * π) : ℂ) ^ r)⁻¹ * I ^ (j : ℕ)‖
  refine .of_bound (c * K) ?_
  filter_upwards [eventually_norm_pos hl, eventually_norm_le_one hl] with ζ hζ hζ1
  have h2 := h1 (meijerLogV k ζ) (by
    rw [meijerLogV_re]; exact (Real.log_nonpos hζ.le hζ1).trans (by positivity))
    (abs_meijerLogV_im_le k ζ)
  have h3 : ‖exp (meijerSigma b * meijerLogV k ζ)‖ = ‖ζ‖ ^ meijerSigma b := by
    rw [norm_exp, re_ofReal_mul, meijerLogV_re, Real.rpow_def_of_pos hζ, mul_comm]
  have h4 : Real.exp (β * Real.log ‖ζ‖) = ‖ζ‖ ^ β := by
    rw [Real.rpow_def_of_pos hζ, mul_comm]
  rw [meijerLogV_re, h4] at h2
  simp only [meijerFrame, Matrix.of_apply]
  rw [norm_mul, norm_mul, h3, Real.norm_of_nonneg (by positivity), Real.rpow_add hζ]
  calc _ ≤ c * ‖ζ‖ ^ meijerSigma b * (K * (‖ζ‖ ^ β * (1 + |Real.log ‖ζ‖|) ^ n)) := by gcongr
    _ = _ := by ring

/-! ### The size of the columns -/

theorem mem_tailSet_compl {m j : Fin (r + 1)} : j ∈ (tailSet r m)ᶜ ↔ j ≤ m.rev := by
  have := Nat.lt_succ_iff.1 m.isLt
  rw [Finset.mem_compl, mem_tailSet, Fin.le_def, Fin.val_rev]; omega

theorem meijerBeta_le {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b) (m : Fin (r + 1)) :
    ∀ j ∈ (tailSet r m)ᶜ, meijerBeta b m ≤ b j := by
  intro j hj
  rcases eq_or_ne j 0 with rfl | h
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (hb.anti j _ h (mem_tailSet_compl.1 hj))

/-- The number of parameters among `b 0, …, b (r - m)` which are equal to `β m`, minus one. -/
noncomputable def meijerMult (b : Fin (r + 1) → ℝ) (m : Fin (r + 1)) : ℕ :=
  ((Finset.univ.filter fun j ↦ j ≤ m.rev ∧ b j = meijerBeta b m)).card - 1

theorem isOriginO_meijerV {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b) (m : Fin (r + 1)) :
    IsOriginO (meijerBeta b m) (meijerMult b m) (meijerV b m) := by
  have h1 := isOriginO_meijerG b (tailSet r m)ᶜ (meijerBeta_le hb m)
  have h2 : ((tailSet r m)ᶜ.filter fun j ↦ b j = meijerBeta b m) =
      Finset.univ.filter fun j ↦ j ≤ m.rev ∧ b j = meijerBeta b m := by
    ext j; simp only [Finset.mem_filter, mem_tailSet_compl, Finset.mem_univ, true_and]
  rw [h2] at h1
  exact (h1.comp_add _).const_mul _

/-- **The behaviour of the solution at the origin**, with the exact power of the logarithm, or
with every larger one. -/
theorem meijerPsi_localBehavior {φ : ℝ} (h0 : 0 < φ) {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b)
    {μ : Fin (r + 1) → ℕ} (hμ : ∀ m, meijerMult b m ≤ μ m) :
    (meijerRHP φ b μ).localBehavior (meijerPsi φ b) := by
  intro k i m
  refine (isBigO_meijerFrame (differentiable_meijerV b m)
    ((isOriginO_meijerV hb m).mono_pow (hμ m)) (meijerC b 0)⁻¹ i k
      (nhdsWithin_sector_le _ _)).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  rw [meijerPsi_mul_R h0 hb k hζ]

/-- After subtraction of a multiple of the last column, the `m`-th column has the size of
`ζ ^ b (r - m)`. -/
theorem exists_isOriginO_meijerV_sub {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b)
    (m : Fin (r + 1)) : ∃ (a : ℂ) (n : ℕ), (b m.rev ≤ b 0 → a = 0) ∧
      IsOriginO (b m.rev) n fun ℓ ↦ meijerV b m ℓ - a * meijerV b (Fin.last r) ℓ := by
  rcases le_or_gt (b m.rev) (b 0) with h | h
  · refine ⟨0, meijerMult b m, fun _ ↦ rfl, ?_⟩
    have h1 := isOriginO_meijerV hb m
    rw [meijerBeta, min_eq_right h] at h1
    exact h1.congr fun ℓ ↦ by ring
  · have h2 : b m.rev < b 0 + 1 := hb.lt _
    have h3 : (0 : Fin (r + 1)) ∈ (tailSet r m)ᶜ := mem_tailSet_compl.2 (Fin.zero_le _)
    obtain ⟨a, h4⟩ := exists_sub_isOriginO_meijerG b h3 h h2 fun j hj ↦
      hb.anti j _ (Finset.ne_of_mem_erase hj)
        (mem_tailSet_compl.1 (Finset.mem_of_mem_erase hj))
    obtain ⟨κ, h5, h6⟩ := exists_between h2
    have h7 := (isOriginO_meijerG_singleton_sub_exp hb.lt h6).mono_exp h5
    have h8 := meijerSeriesCoeff_zero_ne_zero hb.lt
    have h9 := meijerVConst_ne_zero b (le_refl r)
    set s : ℂ := -(I * π * (r - (m : ℕ)))
    set n := (((tailSet r m)ᶜ.erase 0).filter fun j ↦ b j = b m.rev).card - 1
    set a' := meijerVConst b m * a * exp (b 0 * s) *
      (meijerVConst b r * meijerSeriesCoeff b 0 0)⁻¹
    refine ⟨a', n, fun h' ↦ absurd h' (not_le.2 h), ?_⟩
    refine (((h4.comp_add s).const_mul (meijerVConst b m)).add
      ((h7.const_mul (-(a' * meijerVConst b r))).mono_pow n.zero_le)).congr fun ℓ ↦ ?_
    rw [meijerV_last, meijerV]
    have e1 : exp (b 0 * (ℓ + s)) = exp (b 0 * ℓ) * exp (b 0 * s) := by
      rw [← exp_add]; congr 1; ring
    have e2 : a' * meijerVConst b r * meijerSeriesCoeff b 0 0 =
        meijerVConst b m * a * exp (b 0 * s) := by
      simp only [a']; field_simp
    rw [e1]
    linear_combination exp (b 0 * ℓ) * e2

/-! ### Comparison with an arbitrary solution -/

/-- Subtraction of multiples of the last column. -/
def lastColMatrix (a : Fin (r + 1) → ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun i m ↦ if i = m then 1 else if i = Fin.last r then -a m else 0

theorem mul_lastColMatrix {a : Fin (r + 1) → ℂ} (ha : a (Fin.last r) = 0)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (i m : Fin (r + 1)) :
    (M * lastColMatrix a) i m = M i m - a m * M i (Fin.last r) := by
  have h1 : ∀ l, M i l * lastColMatrix a l m =
      (if l = m then M i l else 0) + if l = Fin.last r then -a m * M i l else 0 := by
    intro l
    simp only [lastColMatrix, Matrix.of_apply]
    split_ifs with h2 h3 h3
    · rw [← h2, h3, ha]; ring
    · ring
    · ring
    · ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun l _ ↦ h1 l, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    ite_eq_left (Finset.mem_univ _)]
  ring

theorem det_lastColMatrix (a : Fin (r + 1) → ℂ) : (lastColMatrix a).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · exact Finset.prod_eq_one fun j _ ↦ by simp [lastColMatrix]
  · intro i j (hij : i < j)
    simp only [lastColMatrix, Matrix.of_apply]
    rw [ite_eq_right hij.ne, ite_eq_right (hij.trans_le (Fin.le_last j)).ne]

theorem mul_adjugate_eq {n : Type*} [Fintype n] [DecidableEq n] (A B M : Matrix n n ℂ)
    (hM : M.det = 1) : A * M * (B * M).adjugate = A * B.adjugate := by
  rw [Matrix.adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc M, Matrix.mul_adjugate, hM,
    one_smul, Matrix.one_mul]

/-- The bounds after subtraction of the last column, in one sector. -/
theorem exists_meijer_columns {φ : ℝ} (h0 : 0 < φ) {b : Fin (r + 1) → ℝ} (hb : IsMeijerParam b) :
    ∃ a : Fin (r + 1) → ℂ, (∀ m, b m.rev ≤ b 0 → a m = 0) ∧ ∀ (k : Fin 3) (i m : Fin (r + 1)),
      IsAlmostO (𝓝[sector (sectorLo (meijerAngle φ) k) (meijerAngle φ k)] 0)
        (meijerSigma b + b m.rev)
        fun ζ ↦ (meijerPsi φ b ζ * (meijerR b k * lastColMatrix a)) i m := by
  choose a n h1 h2 using exists_isOriginO_meijerV_sub hb
  refine ⟨a, h1, fun k i m ↦ ?_⟩
  have ha : a (Fin.last r) = 0 := h1 _ (by rw [Fin.rev_last])
  have hl := nhdsWithin_sector_le (sectorLo (meijerAngle φ) k) (meijerAngle φ k)
  refine (isAlmostO_of_isBigO hl (isBigO_meijerFrame (b := b)
    (f := fun m ℓ ↦ meijerV b m ℓ - a m * meijerV b (Fin.last r) ℓ)
    ((differentiable_meijerV b m).fun_sub ((differentiable_meijerV b _).const_mul _)) (h2 m)
    (meijerC b 0)⁻¹ i k hl)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  have h3 : meijerFrame b (fun m ℓ ↦ meijerV b m ℓ - a m * meijerV b (Fin.last r) ℓ)
      (meijerLogV k ζ) = meijerFrame b (meijerV b) (meijerLogV k ζ) * lastColMatrix a := by
    refine meijerFrame_eq_mul b (differentiable_meijerV b) (fun m ℓ ↦ ?_) _
    have := mul_lastColMatrix ha (.of fun _ l ↦ meijerV b l ℓ) 0 m
    rw [Matrix.mul_apply] at this
    exact this.symm
  rw [h3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, meijerPsi_mul_R h0 hb k hζ]

/-- Estimates near the origin can be checked sector by sector. -/
theorem meijer_isLittleO_of_sectors {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (b : Fin (r + 1) → ℝ)
    (μ : Fin (r + 1) → ℕ) {E : Type*} [NormedAddCommGroup E] {F : ℂ → E} {g : ℂ → ℂ}
    (h : ∀ k, F =o[𝓝[sector (sectorLo (meijerAngle φ) k) (meijerAngle φ k)] 0] g) :
    F =o[𝓝[(meijerRHP φ b μ).contourᶜ] 0] g := by
  refine isLittleO_iff.2 fun c hc ↦ ?_
  have h2 : ∀ k, ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ sector (sectorLo (meijerAngle φ) k) (meijerAngle φ k) →
      ‖F z‖ ≤ c * ‖g z‖ := fun k ↦ eventually_nhdsWithin_iff.1 (isLittleO_iff.1 (h k) hc)
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [eventually_all.2 h2] with z hz hzc
  obtain ⟨h3, k, h4⟩ := (meijerAngle_isSectorAngles h0 h1).exists_sector (fun _ ↦ rfl) hzc
  exact hz k ⟨h3, h4⟩

theorem meijer_isUnimodular {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (hr : 0 < r)
    (b : Fin (r + 1) → ℝ) (μ : Fin (r + 1) → ℕ) : (meijerRHP φ b μ).IsUnimodular where
  isPiecewiseLinear := JumpData.isPiecewiseLinear _ (meijerAngle_isSectorAngles h0 h1).disjoint
  det_jump k _ _ _ := det_meijerJump b k
  leftFactor _ := rfl
  det_rightFactor := by
    filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
    exact det_meijerRight hr hz
  tendsto_expansion := by
    have h1 : Tendsto (fun z : ℂ ↦ z⁻¹) (meijerRHP φ b μ).atInfinity (𝓝 0) :=
      tendsto_inv₀_cobounded.mono_left inf_le_left
    have h2 := (h1.smul_const (meijerM1 b)).const_add 1
    rw [zero_smul, add_zero] at h2
    exact h2
  decay_pos := two_pos

theorem sum_meijerSigma_rev (b : Fin (r + 1) → ℝ) :
    ∑ m : Fin (r + 1), (meijerSigma b + b m.rev) = 0 := by
  rw [← sum_meijerSigma b]
  exact Equiv.sum_comp Fin.revPerm fun j ↦ meijerSigma b + b j

theorem neBot_meijer_contour {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (b : Fin (r + 1) → ℝ)
    (μ : Fin (r + 1) → ℕ) : (𝓝[(meijerRHP φ b μ).contourᶜ] (0 : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (((meijerRHP φ b μ).isPiecewiseLinear
    (meijerAngle_isSectorAngles h0 h1).disjoint).dense_compl 0)

theorem meijer_weak_det {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) {b : Fin (r + 1) → ℝ}
    (hb : IsMeijerParam b) (μ : Fin (r + 1) → ℕ) :
    ∀ s ∈ (meijerRHP φ b μ).basePoints,
      HasWeakSingularity (fun z ↦ (meijerPsi φ b z).det) (meijerRHP φ b μ).contour s := by
  rw [meijer_basePoints]
  rintro _ rfl
  have := neBot_meijer_contour h0 h1 b μ
  refine .of_isLittleO ?_
  simp only [sub_zero]
  refine meijer_isLittleO_of_sectors h0 h1 b μ fun k ↦ ?_
  obtain ⟨a, _, ha⟩ := exists_meijer_columns h0 hb
  have hl := nhdsWithin_sector_le (sectorLo (meijerAngle φ) k) (meijerAngle φ k)
  have h2 := IsAlmostO.det hl (ha k)
  rw [sum_meijerSigma_rev] at h2
  refine (h2.isLittleO_inv hl (by norm_num)).congr_left fun z ↦ ?_
  rw [Matrix.det_mul, Matrix.det_mul, det_meijerR, det_lastColMatrix, mul_one, mul_one]

/-- A matrix-valued function is `o(g)` if its entries are. -/
theorem isLittleO_matrix {X n : Type*} [Fintype n] [DecidableEq n] {F : X → Matrix n n ℂ}
    {l : Filter X} {g : X → ℂ} (h : ∀ i j, (fun z ↦ F z i j) =o[l] g) : F =o[l] g := by
  have e : F = fun z ↦ ∑ i, ∑ j, F z i j • Matrix.single i j (1 : ℂ) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (F z)]
    simp
  rw [e]
  refine .fun_sum fun i _ ↦ .fun_sum fun j _ ↦ ?_
  have h1 := (h i j).smul_isBigO (isBigO_refl (fun _ ↦ Matrix.single i j (1 : ℂ)) l)
  refine h1.trans_isBigO ?_
  refine .of_bound ‖Matrix.single i j (1 : ℂ)‖ (.of_forall fun x ↦ ?_)
  rw [norm_smul, mul_comm]

/-- **Comparison at the origin** of an arbitrary matrix which satisfies the local condition with
the explicit solution. -/
theorem meijer_weak_mul_adjugate {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) {b : Fin (r + 1) → ℝ}
    (hb : IsMeijerParam b) (μ : Fin (r + 1) → ℕ) {Ψ : ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hΨ : (meijerRHP φ b μ).localBehavior Ψ) :
    ∀ s ∈ (meijerRHP φ b μ).basePoints, HasWeakSingularity
      (fun z ↦ Ψ z * (meijerPsi φ b z).adjugate) (meijerRHP φ b μ).contour s := by
  rw [meijer_basePoints]
  rintro _ rfl
  have := neBot_meijer_contour h0 h1 b μ
  refine .of_isLittleO ?_
  simp only [sub_zero]
  refine meijer_isLittleO_of_sectors h0 h1 b μ fun k ↦ ?_
  obtain ⟨a, ha0, ha⟩ := exists_meijer_columns h0 hb
  have hl := nhdsWithin_sector_le (sectorLo (meijerAngle φ) k) (meijerAngle φ k)
  have hlast : a (Fin.last r) = 0 := ha0 _ (by rw [Fin.rev_last])
  -- the columns of the other matrix
  have h2 : ∀ i m, IsAlmostO (𝓝[sector (sectorLo (meijerAngle φ) k) (meijerAngle φ k)] 0)
      (meijerSigma b + meijerBeta b m)
      fun ζ ↦ (Ψ ζ * (meijerR b k * lastColMatrix a)) i m := by
    intro i m
    have h3 : ∀ m, IsAlmostO (𝓝[sector (sectorLo (meijerAngle φ) k) (meijerAngle φ k)] 0)
        (meijerSigma b + meijerBeta b m) fun ζ ↦ (Ψ ζ * meijerR b k) i m :=
      fun m ↦ isAlmostO_of_isBigO hl (hΨ k i m)
    have h4 : IsAlmostO (𝓝[sector (sectorLo (meijerAngle φ) k) (meijerAngle φ k)] 0)
        (meijerSigma b + meijerBeta b m)
        fun ζ ↦ -a m * (Ψ ζ * meijerR b k) i (Fin.last r) := by
      rcases le_or_gt (b m.rev) (b 0) with h | h
      · rw [ha0 m h]
        exact IsAlmostO.zero.congr' (.of_forall fun z ↦ by ring)
      · have h5 : meijerBeta b m = meijerBeta b (Fin.last r) := by
          rw [meijerBeta, meijerBeta, Fin.rev_last, min_eq_left h.le, min_self]
        rw [h5]
        exact (h3 _).const_mul _
    refine ((h3 m).add h4).congr' (.of_forall fun ζ ↦ ?_)
    beta_reduce
    rw [← Matrix.mul_assoc, mul_lastColMatrix hlast]; ring
  have h3 := IsAlmostO.adjugate hl (ha k)
  rw [sum_meijerSigma_rev] at h3
  have h4 : (fun z ↦ Ψ z * (meijerPsi φ b z).adjugate) = fun z ↦
      Ψ z * (meijerR b k * lastColMatrix a) *
        (meijerPsi φ b z * (meijerR b k * lastColMatrix a)).adjugate := by
    funext z
    rw [mul_adjugate_eq]
    rw [Matrix.det_mul, det_meijerR, det_lastColMatrix, one_mul]
  rw [h4]
  have h5 : ∀ i j, (fun z ↦ (Ψ z * (meijerR b k * lastColMatrix a) *
      (meijerPsi φ b z * (meijerR b k * lastColMatrix a)).adjugate) i j)
        =o[𝓝[sector (sectorLo (meijerAngle φ) k) (meijerAngle φ k)] 0] fun z ↦ z⁻¹ := by
    intro i j
    simp only [Matrix.mul_apply (M := Ψ _ * _)]
    refine .fun_sum fun m _ ↦ ((h2 i m).mul hl (h3 m j)).isLittleO_inv hl ?_
    have h6 : b m.rev < b 0 + 1 := hb.lt _
    rcases min_cases (b 0) (b m.rev) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rw [meijerBeta, h7] <;> linarith
  exact isLittleO_matrix h5

end RiemannHilbert
