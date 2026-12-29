module

public import LocalParametrices.RiemannHilbert.Sectors
public import LocalParametrices.SpecialFunctions.MeijerInfinity
public import LocalParametrices.SpecialFunctions.MeijerSeries
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Chapter 16: the general Meijer-G hard-edge parametrix, the problem

The size is `q = r + 1`. The parameters are `b 0 = ν 0` and `b j = -ν j`, and `b 1, …, b r` are
listed in decreasing order. This is no restriction: the problem only depends on the set of the
numbers `ν 1, …, ν r`.

* `meijerRHP φ b μ`: the model Riemann-Hilbert problem, with three rays oriented outward, at the
  angles `-φ`, `φ` and `π`. The numbers `μ m` are the powers of the logarithm in the local
  condition.
* `IsMeijerParam`: the conditions `ν 0 + ν j > -1` and `b 1 ≥ … ≥ b r`.
* `det_meijerJump`, `det_meijerR`, `det_meijerRight`: all determinants are one.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

variable {r : ℕ}

/-! ### The data -/

/-- The conditions on the parameters: `ν 0 + ν j > -1`, and `b 1 ≥ … ≥ b r`. -/
structure IsMeijerParam (b : Fin (r + 1) → ℝ) : Prop where
  lt : ∀ j, b j < b 0 + 1
  anti : ∀ i j, i ≠ 0 → i ≤ j → b j ≤ b i

/-- The number `γ = (∑ b j - r / 2) / q`. -/
noncomputable def meijerShift (b : Fin (r + 1) → ℝ) : ℝ := meijerGamma b / (r + 1)

/-- The number `σ = -(∑ b j) / q`. -/
noncomputable def meijerSigma (b : Fin (r + 1) → ℝ) : ℝ := -(∑ j, b j) / (r + 1)

/-- The angles of the three rays. -/
noncomputable def meijerAngle (φ : ℝ) : Fin 3 → ℝ := ![-φ, φ, π]

/-- The last `m` indices. -/
def tailSet (r m : ℕ) : Finset (Fin (r + 1)) := Finset.univ.filter fun j ↦ r < j + m

/-- The connection coefficients `ρ l m`. For `m = r` these are the numbers `c l`. -/
noncomputable def meijerRho (b : Fin (r + 1) → ℝ) (l m : ℕ) : ℂ :=
  (-1) ^ l * exp (I * π * ∑ j ∈ tailSet r m, (b j : ℂ)) * expEsymm b (tailSet r m) l *
    exp (I * π * (2 * l - r) * meijerShift b)

/-- The upper triangular jump on the ray of angle `φ`. -/
noncomputable def meijerJ1 (b : Fin (r + 1) → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun i j ↦ if j = Fin.last r then meijerRho b i r / meijerRho b r r
    else if i = j then 1 else 0

/-- The cyclic jump on the negative axis. -/
noncomputable def meijerJ2 (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  exp (I * π * r / (r + 1)) • .of fun i j ↦ if i + 1 = j then 1 else 0

/-- The lower triangular jump on the ray of angle `-φ`. -/
noncomputable def meijerJ3 (b : Fin (r + 1) → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun i j ↦ if j = 0 then if i = 0 then 1 else -(meijerRho b i r / meijerRho b 0 r)
    else if i = j then 1 else 0

/-- The three jump matrices, in the order of the angles. -/
noncomputable def meijerJump (b : Fin (r + 1) → ℝ) :
    Fin 3 → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  ![meijerJ3 b, meijerJ1 b, meijerJ2 r]

/-- Rays and jumps. -/
noncomputable def meijerJumpData (φ : ℝ) (b : Fin (r + 1) → ℝ) :
    JumpData (Fin (r + 1)) (Fin 3) where
  ray k := Ray.ofAngle (meijerAngle φ k)
  jump k _ := meijerJump b k

/-- The matrix which mixes the columns, for the condition at the origin. -/
noncomputable def meijerR2 (b : Fin (r + 1) → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun i m ↦ if m = Fin.last r then if i = Fin.last r then 1 else 0
    else meijerRho b i m / meijerRho b m m

/-- The mixing matrices in the sectors `Ω₃`, `Ω₁`, `Ω₂`, listed by increasing angle. -/
noncomputable def meijerR (b : Fin (r + 1) → ℝ) :
    Fin 3 → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  ![(meijerJ2 r)⁻¹ * meijerR2 b, meijerJ1 b * meijerR2 b, meijerR2 b]

/-- The exponent `β m = min (b 0, b 1, …, b (r - m))`. As the parameters `b 1, …, b r` decrease,
this is the smaller one of `b 0` and `b (r - m)`. -/
noncomputable def meijerBeta (b : Fin (r + 1) → ℝ) (m : Fin (r + 1)) : ℝ := min (b 0) (b m.rev)

/-- The open sector of angles between two consecutive rays. -/
def sector (α β : ℝ) : Set ℂ := {ζ | ζ ≠ 0 ∧ arg ζ ∈ Ioo α β}

/-- The numbers `ξ k = exp (i π (2 k - r) / q)`. -/
noncomputable def meijerXi (r k : ℕ) : ℂ := exp (I * π * (2 * k - r) / (r + 1))

/-- `diag (ζ ^ ((2 j - r) / (2 q)))`. -/
noncomputable def meijerP0 (r : ℕ) (ζ : ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.diagonal fun j ↦ ζ ^ ((2 * (j : ℕ) - r) / (2 * (r + 1)) : ℂ)

/-- The unitary matrix `L₀`. -/
noncomputable def meijerL0 (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun j k ↦ (√(r + 1) : ℂ)⁻¹ * (-I * meijerXi r k) ^ (j : ℕ)

/-- The phases `θ k = -q ξ k ζ ^ (1 / q)`. -/
noncomputable def meijerPhase (r k : ℕ) (ζ : ℂ) : ℂ :=
  -((r + 1) * meijerXi r k * ζ ^ (1 / (r + 1) : ℂ))

/-- The factor `P₀ L₀ D` of the asymptotics. -/
noncomputable def meijerRight (r : ℕ) (ζ : ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  meijerP0 r ζ * meijerL0 r * Matrix.diagonal fun k : Fin (r + 1) ↦ exp (meijerPhase r k ζ)

/-- The coefficients `Q j n` of the expansion of `G^{q,0}_{0,q}` and of its derivatives. For
`j = 0` these are the numbers `M n`. -/
noncomputable def meijerQ (b : Fin (r + 1) → ℝ) (j n : ℕ) : ℂ :=
  cyclicQ r (meijerGamma b) (meijerCoeff b) n j

/-- The coefficient of `ζ ^ (-m)` in the expansion of the Wronskian matrix. -/
noncomputable def meijerC (b : Fin (r + 1) → ℝ) (m : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  .of fun j l ↦ if (l : ℕ) ≤ j + (r + 1) * m then
    (-I) ^ (j + (r + 1) * m - l) * meijerQ b j (j + (r + 1) * m - l) *
      ((-1) ^ r * I ^ (r + 1)) ^ m else 0

/-- The coefficient of `1 / ζ` in the expansion of the solution. -/
noncomputable def meijerM1 (b : Fin (r + 1) → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  (meijerC b 0)⁻¹ * meijerC b 1

/-- **The general Meijer-G hard-edge model Riemann-Hilbert problem.** At the origin, the columns
of `Ψ R_k` are bounded by powers of `ζ` and of its logarithm. At infinity,
`Ψ = (1 + M₁ / ζ + O(ζ⁻²)) P₀ L₀ D`. -/
noncomputable def meijerRHP (φ : ℝ) (b : Fin (r + 1) → ℝ) (μ : Fin (r + 1) → ℕ) :
    ModelRHP (Fin (r + 1)) (Fin 3) where
  toJumpData := meijerJumpData φ b
  localBehavior Ψ := ∀ (k : Fin 3) (i m : Fin (r + 1)),
    (fun ζ ↦ (Ψ ζ * meijerR b k) i m)
      =O[𝓝[sector (sectorLo (meijerAngle φ) k) (meijerAngle φ k)] 0]
        fun ζ ↦ ‖ζ‖ ^ (meijerSigma b + meijerBeta b m) * (1 + |Real.log ‖ζ‖|) ^ μ m
  leftFactor _ := 1
  rightFactor := meijerRight r
  expansion ζ := 1 + ζ⁻¹ • meijerM1 b
  decay := 2

/-! ### Elementary facts -/

theorem meijerAngle_isSectorAngles {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) :
    IsSectorAngles (meijerAngle φ) where
  strictMono := by
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j
    · change -φ < φ; linarith
    · exact h1
  neg_pi_lt := by change -π < -φ; linarith
  last := rfl

theorem meijer_basePoints (φ : ℝ) (b : Fin (r + 1) → ℝ) (μ : Fin (r + 1) → ℕ) :
    (meijerRHP φ b μ).basePoints = {0} := by
  ext s
  constructor
  · rintro ⟨k, rfl⟩; rfl
  · rintro rfl; exact ⟨0, rfl⟩

theorem mem_tailSet {m : ℕ} {j : Fin (r + 1)} : j ∈ tailSet r m ↔ r < j + m := by
  simp [tailSet]

theorem card_tailSet {m : ℕ} (hm : m ≤ r + 1) : (tailSet r m).card = m := by
  have h1 : (tailSet r m).map Fin.valEmbedding = Finset.Ico (r + 1 - m) (r + 1) := by
    ext j
    simp only [Finset.mem_map, mem_tailSet, Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, i.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨j, h2⟩, by simp only; omega, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h1, Nat.card_Ico]; omega

theorem tailSet_self (r : ℕ) : tailSet r r = {0}ᶜ := by
  ext j
  rw [mem_tailSet, Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
  omega

section Coefficients

variable {ι : Type*}

theorem expEsymm_zero (b : ι → ℝ) (S : Finset ι) : expEsymm b S 0 = 1 := Multiset.esymm_zero _

theorem expEsymm_of_card_lt (b : ι → ℝ) {S : Finset ι} {k : ℕ} (h : S.card < k) :
    expEsymm b S k = 0 := Multiset.esymm_of_card_lt (by simpa using h)

theorem expEsymm_card (b : ι → ℝ) (S : Finset ι) :
    expEsymm b S S.card = exp (-(2 * π * I * ∑ j ∈ S, (b j : ℂ))) := by
  rw [expEsymm, Finset.esymm_map_val, Finset.powersetCard_self, Finset.sum_singleton, ← exp_sum,
    Finset.mul_sum, Finset.sum_neg_distrib]

end Coefficients

theorem meijerRho_self (b : Fin (r + 1) → ℝ) {m : ℕ} (hm : m ≤ r) : meijerRho b m m =
    (-1) ^ m * exp (-(I * π * ∑ j ∈ tailSet r m, (b j : ℂ))) *
      exp (I * π * (2 * m - r) * meijerShift b) := by
  have h1 := expEsymm_card b (tailSet r m)
  rw [card_tailSet (by omega)] at h1
  rw [meijerRho, h1, mul_assoc ((-1) ^ m : ℂ), ← exp_add]
  congr 3; ring

theorem meijerRho_self_ne_zero (b : Fin (r + 1) → ℝ) {m : ℕ} (hm : m ≤ r) :
    meijerRho b m m ≠ 0 := by
  rw [meijerRho_self b hm]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (exp_ne_zero _))
    (exp_ne_zero _)

theorem meijerRho_zero (b : Fin (r + 1) → ℝ) (m : ℕ) : meijerRho b 0 m =
    exp (I * π * ∑ j ∈ tailSet r m, (b j : ℂ)) * exp (-(I * π * r * meijerShift b)) := by
  rw [meijerRho, expEsymm_zero, pow_zero, one_mul, mul_one]
  congr 2; push_cast; ring

theorem meijerRho_zero_ne_zero (b : Fin (r + 1) → ℝ) (m : ℕ) : meijerRho b 0 m ≠ 0 := by
  rw [meijerRho_zero]; exact mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)

theorem meijerRho_of_lt (b : Fin (r + 1) → ℝ) {l m : ℕ} (hm : m ≤ r) (h : m < l) :
    meijerRho b l m = 0 := by
  rw [meijerRho, expEsymm_of_card_lt b (by rwa [card_tailSet (by omega)])]; simp

theorem meijerShift_eq (b : Fin (r + 1) → ℝ) :
    ((r : ℝ) + 1) * meijerShift b = ∑ j, b j - r / 2 := by
  have : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [meijerShift, mul_div_cancel₀ _ this, meijerGamma, Fintype.card_fin]; push_cast; ring

theorem meijerSigma_eq (b : Fin (r + 1) → ℝ) :
    meijerSigma b = -meijerShift b - r / (2 * (r + 1)) := by
  have h : (r : ℝ) + 1 ≠ 0 := by positivity
  have h1 := meijerShift_eq b
  rw [meijerSigma, div_eq_iff h, sub_mul, neg_mul, mul_comm _ ((r : ℝ) + 1), h1]
  field_simp
  ring

/-- The exponents at the origin add up to zero. -/
theorem sum_meijerSigma (b : Fin (r + 1) → ℝ) : ∑ j : Fin (r + 1), (meijerSigma b + b j) = 0 := by
  have h : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    meijerSigma]
  push_cast; field_simp; ring

/-! ### Determinants -/

theorem det_meijerJ1 (b : Fin (r + 1) → ℝ) : (meijerJ1 b).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun j _ ↦ ?_
    simp only [meijerJ1, Matrix.of_apply, ite_true]
    split_ifs with h
    · rw [h, Fin.val_last, div_self (meijerRho_self_ne_zero b le_rfl)]
    · rfl
  · intro i j (hij : j < i)
    simp only [meijerJ1, Matrix.of_apply]
    rw [ite_eq_right (hij.trans_le (Fin.le_last i)).ne, ite_eq_right hij.ne']

theorem det_meijerJ3 (b : Fin (r + 1) → ℝ) : (meijerJ3 b).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun j _ ↦ ?_
    simp only [meijerJ3, Matrix.of_apply, ite_true]
    split_ifs <;> rfl
  · intro i j (hij : i < j)
    simp only [meijerJ3, Matrix.of_apply]
    rw [ite_eq_right (i.zero_le.trans_lt hij).ne', ite_eq_right hij.ne]

theorem det_meijerJ2 (r : ℕ) : (meijerJ2 r).det = 1 := by
  have h1 : (Matrix.of fun i j : Fin (r + 1) ↦ if i + 1 = j then (1 : ℂ) else 0) =
      (finRotate (r + 1)).permMatrix ℂ := by
    ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  have h2 : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast r.succ_ne_zero
  rw [meijerJ2, Matrix.det_smul, h1, Matrix.det_permutation, sign_finRotate, Fintype.card_fin,
    ← exp_natCast_mul]
  have h3 : ((r + 1 : ℕ) : ℂ) * (I * π * r / (r + 1)) = r * (π * I) := by
    push_cast; field_simp
  rw [h3, exp_natCast_mul, exp_pi_mul_I]
  push_cast
  rw [← mul_pow]; simp

theorem det_meijerR2 (b : Fin (r + 1) → ℝ) : (meijerR2 b).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun j _ ↦ ?_
    simp only [meijerR2, Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact div_self (meijerRho_self_ne_zero b (Nat.lt_succ_iff.1 j.isLt))
  · intro i j (hij : j < i)
    simp only [meijerR2, Matrix.of_apply]
    rw [ite_eq_right (hij.trans_le (Fin.le_last i)).ne,
      meijerRho_of_lt b (Nat.lt_succ_iff.1 j.isLt) hij, zero_div]

theorem det_meijerJump (b : Fin (r + 1) → ℝ) (k : Fin 3) : (meijerJump b k).det = 1 := by
  fin_cases k
  · exact det_meijerJ3 b
  · exact det_meijerJ1 b
  · exact det_meijerJ2 r

theorem isUnit_det_meijerJ2 (r : ℕ) : IsUnit (meijerJ2 r).det := by
  rw [det_meijerJ2]; exact isUnit_one

theorem det_meijerR (b : Fin (r + 1) → ℝ) (k : Fin 3) : (meijerR b k).det = 1 := by
  fin_cases k
  · change ((meijerJ2 r)⁻¹ * meijerR2 b).det = 1
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, det_meijerJ2, det_meijerR2, Ring.inverse_one,
      one_mul]
  · change (meijerJ1 b * meijerR2 b).det = 1
    rw [Matrix.det_mul, det_meijerJ1, det_meijerR2, one_mul]
  · exact det_meijerR2 b

theorem sum_two_mul_sub (r : ℕ) : ∑ j : Fin (r + 1), (2 * ((j : ℕ) : ℂ) - r) = 0 := by
  have h1 := Finset.sum_range_id_mul_two (r + 1)
  rw [Nat.add_sub_cancel] at h1
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ 2 * (j : ℂ) - r), Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 := congrArg (Nat.cast : ℕ → ℂ) h1
  push_cast at h2 ⊢
  linear_combination h2

theorem det_meijerP0 (r : ℕ) {ζ : ℂ} (h : ζ ≠ 0) : (meijerP0 r ζ).det = 1 := by
  rw [meijerP0, Matrix.det_diagonal]
  simp only [cpow_def_of_ne_zero h]
  rw [← exp_sum, ← Finset.mul_sum, ← Finset.sum_div, sum_two_mul_sub, zero_div, mul_zero, exp_zero]

theorem meijerXi_eq (r k : ℕ) : meijerXi r k =
    exp (-(I * π * r / (r + 1))) * cyclicRoot r ^ k := by
  rw [meijerXi, cyclicRoot, ← exp_natCast_mul, ← exp_add]
  congr 1; push_cast; ring

theorem sum_meijerXi {r : ℕ} (hr : 0 < r) : ∑ k : Fin (r + 1), meijerXi r k = 0 := by
  simp only [meijerXi_eq]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ cyclicRoot r ^ k),
    (isPrimitiveRoot_cyclicRoot r).geom_sum_eq_zero (by omega), mul_zero]

theorem norm_meijerXi (r k : ℕ) : ‖meijerXi r k‖ = 1 := by
  have : I * π * (2 * k - r) / (r + 1) = ((π * (2 * k - r) / (r + 1) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [meijerXi, this, norm_exp_ofReal_mul_I]

/-- The matrix `L₀` is unitary. -/
theorem meijerL0_conjTranspose_mul (r : ℕ) :
    (meijerL0 r).conjTranspose * meijerL0 r = 1 := by
  have hs : (√(r + 1) : ℂ) * √(r + 1) = r + 1 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hr : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast r.succ_ne_zero
  have hs0 : (√(r + 1) : ℂ) ≠ 0 := fun h ↦ hr (by rw [← hs, h, zero_mul])
  ext k l
  have hk := Nat.lt_succ_iff.1 k.isLt
  have hl := Nat.lt_succ_iff.1 l.isLt
  have h1 : ∀ j : Fin (r + 1), star (meijerL0 r j k) * meijerL0 r j l =
      (r + 1 : ℂ)⁻¹ * ((cyclicRoot r ^ ((j : ℕ) * k))⁻¹ * cyclicRoot r ^ ((j : ℕ) * l)) := by
    intro j
    have h2 : star (cyclicRoot r) = (cyclicRoot r)⁻¹ := by
      rw [inv_def, normSq_eq_norm_sq, norm_cyclicRoot]; simp
    have h3 : star (-I * meijerXi r k) * (-I * meijerXi r l) =
        (cyclicRoot r ^ (k : ℕ))⁻¹ * cyclicRoot r ^ (l : ℕ) := by
      have h4 : star (exp (-(I * π * r / (r + 1)))) * exp (-(I * π * r / (r + 1))) = 1 := by
        rw [star_def, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_exp]
        have : (-(I * π * r / (r + 1)) : ℂ).re = 0 := by
          have : (-(I * π * r / (r + 1)) : ℂ) = ((-(π * r / (r + 1)) : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [this, re_ofReal_mul, I_re, mul_zero]
        rw [this]; simp
      have h5 : star I = -I := conj_I
      rw [meijerXi_eq, meijerXi_eq, star_mul, star_mul, star_neg, star_pow, h2, h5, inv_pow]
      linear_combination (cyclicRoot r ^ (k : ℕ))⁻¹ * cyclicRoot r ^ (l : ℕ) * h4 -
        (cyclicRoot r ^ (k : ℕ))⁻¹ * cyclicRoot r ^ (l : ℕ) *
        (star (exp (-(I * π * r / (r + 1)))) * exp (-(I * π * r / (r + 1)))) * I_sq
    have h6 : star (√(r + 1) : ℂ) = √(r + 1) := conj_ofReal _
    simp only [meijerL0, Matrix.of_apply]
    rw [star_mul, star_pow, star_inv₀, h6, pow_mul', pow_mul', ← inv_pow, ← mul_pow, ← h3, mul_pow,
      ← hs, mul_inv]
    ring
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, h1]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun j ↦ (cyclicRoot r ^ (j * (k : ℕ)))⁻¹ * cyclicRoot r ^ (j * (l : ℕ))),
    sum_cyclicRoot_pow hk hl, Matrix.one_apply]
  simp only [Fin.ext_iff]
  split_ifs
  · exact inv_mul_cancel₀ hr
  · exact mul_zero _

theorem meijerXi_sub (r j k : ℕ) : -I * meijerXi r k - -I * meijerXi r j =
    exp (I * π * (j + k - r) / (r + 1)) * (2 * Real.sin (π * (k - j) / (r + 1)) : ℝ) := by
  have h1 : meijerXi r k = exp (I * π * (j + k - r) / (r + 1)) *
      exp ((π * (k - j) / (r + 1) : ℝ) * I) := by
    rw [meijerXi, ← exp_add]; congr 1; push_cast; ring
  have h2 : meijerXi r j = exp (I * π * (j + k - r) / (r + 1)) *
      exp (-(π * (k - j) / (r + 1) : ℝ) * I) := by
    rw [meijerXi, ← exp_add]; congr 1; push_cast; ring
  rw [h1, h2, ofReal_mul, ofReal_sin, Complex.sin]
  push_cast
  linear_combination 0 * I_sq

theorem sum_pairs (r : ℕ) : ∑ i : Fin (r + 1), ∑ j ∈ Finset.Ioi i,
    (((i : ℕ) : ℂ) + (j : ℕ) - r) = 0 := by
  have h1 : ∑ i : Fin (r + 1), ∑ j ∈ Finset.Ioi i, (((i : ℕ) : ℂ) + (j : ℕ) - r) =
      ∑ p : Fin (r + 1) × Fin (r + 1), if p.1 < p.2 then (((p.1 : ℕ) : ℂ) + (p.2 : ℕ) - r)
        else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  have h2 := Equiv.sum_comp ((Equiv.prodComm (Fin (r + 1)) (Fin (r + 1))).trans
    (Equiv.prodCongr Fin.revPerm Fin.revPerm)) fun p : Fin (r + 1) × Fin (r + 1) ↦
      if p.1 < p.2 then (((p.1 : ℕ) : ℂ) + (p.2 : ℕ) - r) else 0
  have h3 : ∀ p : Fin (r + 1) × Fin (r + 1),
      (if (p.2.rev : Fin (r + 1)) < p.1.rev then (((p.2.rev : ℕ) : ℂ) + (p.1.rev : ℕ) - r) else 0) =
        -(if p.1 < p.2 then (((p.1 : ℕ) : ℂ) + (p.2 : ℕ) - r) else 0) := by
    intro p
    simp only [Fin.rev_lt_rev]
    split_ifs with h
    · have e1 := Nat.lt_succ_iff.1 p.1.isLt
      have e2 := Nat.lt_succ_iff.1 p.2.isLt
      rw [Fin.val_rev, Fin.val_rev, Nat.succ_sub_succ, Nat.succ_sub_succ, Nat.cast_sub e1,
        Nat.cast_sub e2]
      ring
    · simp
  have h4 := (Finset.sum_congr rfl fun p _ ↦ h3 p).symm.trans h2
  rw [Finset.sum_neg_distrib] at h4
  rw [h1]
  linear_combination (-1 / 2 : ℂ) * h4

theorem det_meijerL0 (r : ℕ) : (meijerL0 r).det = 1 := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have h1 : meijerL0 r = (√(r + 1) : ℂ)⁻¹ •
      (Matrix.vandermonde fun k : Fin (r + 1) ↦ -I * meijerXi r k).transpose := by
    ext j k; simp [meijerL0, Matrix.vandermonde_apply]
  set P : ℝ := ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
    (2 * Real.sin (π * ((j : ℕ) - (i : ℕ)) / (r + 1)))
  have hP : 0 < P := by
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ mul_pos two_pos ?_
    have e1 : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast Finset.mem_Ioi.1 hj
    have e2 : ((j : ℕ) : ℝ) < r + 1 := by exact_mod_cast j.isLt
    have e3 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (by linarith)) hr) ?_
    rw [div_lt_iff₀ hr]
    exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  have h2 : (meijerL0 r).det = (((√(r + 1))⁻¹ ^ (r + 1) * P : ℝ) : ℂ) := by
    rw [h1, Matrix.det_smul, Matrix.det_transpose, Matrix.det_vandermonde, Fintype.card_fin]
    have h3 : ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, (-I * meijerXi r j - -I * meijerXi r i) =
        (P : ℂ) := by
      simp only [meijerXi_sub, Finset.prod_mul_distrib]
      have h4 : ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
          exp (I * π * ((i : ℕ) + (j : ℕ) - r) / (r + 1)) = 1 := by
        simp only [← exp_sum]
        have h5 : ∀ i j : Fin (r + 1), I * π * (((i : ℕ) : ℂ) + (j : ℕ) - r) / (r + 1) =
            I * π / (r + 1) * (((i : ℕ) : ℂ) + (j : ℕ) - r) := fun i j ↦ by ring
        simp only [h5, ← Finset.mul_sum]
        rw [sum_pairs, mul_zero, exp_zero]
      rw [h4, one_mul]
      simp only [P, ofReal_prod]
    rw [h3]; push_cast; rfl
  have h3 := congrArg Matrix.det (meijerL0_conjTranspose_mul r)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, h2, star_def, conj_ofReal,
    ← ofReal_mul] at h3
  have h4 : (√(r + 1))⁻¹ ^ (r + 1) * P = 1 := by
    have h5 : 0 < (√(r + 1))⁻¹ ^ (r + 1) * P := by
      have := Real.sqrt_pos.2 hr
      positivity
    have h6 : ((√(r + 1))⁻¹ ^ (r + 1) * P) * ((√(r + 1))⁻¹ ^ (r + 1) * P) = 1 := by
      exact_mod_cast h3
    nlinarith
  rw [h2, h4, ofReal_one]

theorem det_meijerRight {r : ℕ} (hr : 0 < r) {ζ : ℂ} (h : ζ ≠ 0) : (meijerRight r ζ).det = 1 := by
  have h1 : ∑ k : Fin (r + 1), meijerPhase r k ζ = 0 := by
    have h2 : ∀ k : Fin (r + 1), meijerPhase r k ζ =
        -((r + 1) * ζ ^ (1 / (r + 1) : ℂ)) * meijerXi r k := fun k ↦ by rw [meijerPhase]; ring
    simp only [h2]
    rw [← Finset.mul_sum, sum_meijerXi hr, mul_zero]
  rw [meijerRight, Matrix.det_mul, Matrix.det_mul, det_meijerP0 r h, det_meijerL0,
    Matrix.det_diagonal, ← exp_sum, h1, exp_zero, one_mul, one_mul]

end RiemannHilbert
