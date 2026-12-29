module

public import LocalParametrices.SpecialFunctions.GaussHypergeometric
public import LocalParametrices.RiemannHilbert.StarEquation
public import LocalParametrices.RiemannHilbert.Fuchsian

/-!
# The Fuchsian equation with three singular points (chapter 21)

The equation `Ψ' = (A₀ / ζ + A₁ / (ζ - 1)) Ψ` with `A₀ + A₁ = - θ σ₃` and its explicit solution near
infinity in terms of Gauss hypergeometric functions, in the variable `w = 1 / ζ`.

* `hgA₀`, `hgA₁`: the residues, with eigenvalues `± θ₀` and `± θ₁`.
* `hgMat`: the matrix of `₂F₁` functions; `hasDerivAt_hgMat` is its equation.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Matrix.Norms.Operator

namespace RiemannHilbert

/-- The parameters of the hypergeometric model problem: `θ₀`, `θ₁`, `θ = θ_∞` and the two
off-diagonal coefficients `p₁₂`, `p₂₁`, whose product is fixed. -/
structure HGData where
  /-- The exponent at the origin. -/
  θ₀ : ℂ
  /-- The exponent at one. -/
  θ₁ : ℂ
  /-- The exponent at infinity. -/
  θ : ℂ
  /-- The upper right coefficient. -/
  p : ℂ
  /-- The lower left coefficient. -/
  q : ℂ
  /-- The exponent at infinity is not a half-integer. -/
  two_θ : ∀ k : ℤ, 2 * θ ≠ k
  /-- The product of the off-diagonal coefficients. -/
  prod_eq : 4 * θ ^ 2 * (4 * θ ^ 2 - 1) * (p * q) =
    (θ₀ ^ 2 - θ₁ ^ 2 - θ ^ 2) ^ 2 - 4 * θ ^ 2 * θ₁ ^ 2

namespace HGData

variable (P : HGData)

/-- The upper left entry of `A₁`. -/
noncomputable def a₁ : ℂ := (P.θ₀ ^ 2 - P.θ₁ ^ 2 - P.θ ^ 2) / (2 * P.θ)

/-- The residue at `1`. -/
noncomputable def A₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![P.a₁, (2 * P.θ - 1) * P.p; -((2 * P.θ + 1) * P.q), -P.a₁]

/-- The residue at `0`. -/
noncomputable def A₀ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-P.θ - P.a₁, -((2 * P.θ - 1) * P.p); (2 * P.θ + 1) * P.q, P.θ + P.a₁]

theorem θ_ne_zero : P.θ ≠ 0 := fun h ↦ P.two_θ 0 (by simp [h])

theorem A₀_add_A₁ : P.A₀ + P.A₁ = !![-P.θ, 0; 0, P.θ] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, A₁]

theorem det_A₁ : P.A₁.det = -P.θ₁ ^ 2 := by
  have h := P.θ_ne_zero
  have h1 := P.prod_eq
  rw [A₁, Matrix.det_fin_two_of, a₁]
  field_simp
  linear_combination h1

theorem det_A₀ : P.A₀.det = -P.θ₀ ^ 2 := by
  have h := P.θ_ne_zero
  have h1 := P.prod_eq
  rw [A₀, Matrix.det_fin_two_of, a₁]
  field_simp
  linear_combination h1

/-- The symmetry `θ ↦ -θ`, which exchanges the two columns. -/
def swap : HGData where
  θ₀ := P.θ₀
  θ₁ := P.θ₁
  θ := -P.θ
  p := P.q
  q := P.p
  two_θ k h := P.two_θ (-k) (by push_cast; linear_combination -h)
  prod_eq := by linear_combination P.prod_eq

/-- The function on the diagonal. -/
noncomputable def diagFun (w : ℂ) : ℂ :=
  (1 - w) ^ P.θ₁ * ₂F₁ (P.θ + P.θ₁ + P.θ₀) (P.θ + P.θ₁ - P.θ₀) (2 * P.θ) w

/-- The function off the diagonal, without its coefficient. -/
noncomputable def offFun (w : ℂ) : ℂ :=
  (1 - w) ^ P.θ₁ * (w * ₂F₁ (P.θ + P.θ₁ + P.θ₀ + 1) (P.θ + P.θ₁ - P.θ₀ + 1) (2 * P.θ + 2) w)

theorem two_θ_ne (k : ℕ) : 2 * P.θ ≠ -k := by simpa using P.two_θ (-k)

theorem one_sub_mem {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  have := (abs_re_le_norm w).trans_lt hw
  rw [sub_re, one_re]
  linarith [le_abs_self w.re]

theorem hasDerivAt_one_sub_cpow {w : ℂ} (hw : ‖w‖ < 1) (s : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (1 - w) ^ s) (-(s * (1 - w) ^ s / (1 - w))) w := by
  have h := one_sub_mem hw
  refine (((hasDerivAt_id w).const_sub 1).cpow_const h).congr_deriv ?_
  simp only [id]
  rw [cpow_sub _ _ (slitPlane_ne_zero h), cpow_one]
  ring

theorem hasDerivAt_diagFun {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt P.diagFun ((w - 1)⁻¹ * (P.a₁ * P.diagFun w +
      (2 * P.θ - 1) * (P.p * P.q) * P.offFun w)) w := by
  have hc := P.two_θ_ne
  have h0 := P.θ_ne_zero
  have h1 : (2 * P.θ + 1) ≠ 0 := by simpa using GaussHypergeometric.add_nat_ne_zero hc 1
  have h2 := slitPlane_ne_zero (one_sub_mem hw)
  have h3 : w - 1 ≠ 0 := fun h ↦ h2 (by linear_combination -h)
  refine ((hasDerivAt_one_sub_cpow hw P.θ₁).mul
    (GaussHypergeometric.hasDerivAt_gauss (a := P.θ + P.θ₁ + P.θ₀) (b := P.θ + P.θ₁ - P.θ₀)
      hc hw)).congr_deriv ?_
  have h4 := GaussHypergeometric.gauss_contiguous (a := P.θ + P.θ₁ + P.θ₀)
    (b := P.θ + P.θ₁ - P.θ₀) hc hw
  have h5 := P.prod_eq
  simp only [diagFun, offFun, a₁]
  set F := ₂F₁ (P.θ + P.θ₁ + P.θ₀) (P.θ + P.θ₁ - P.θ₀) (2 * P.θ) w
  set U := ₂F₁ (P.θ + P.θ₁ + P.θ₀ + 1) (P.θ + P.θ₁ - P.θ₀ + 1) (2 * P.θ + 1) w
  set G := ₂F₁ (P.θ + P.θ₁ + P.θ₀ + 1) (P.θ + P.θ₁ - P.θ₀ + 1) (2 * P.θ + 2) w
  set X := (1 - w) ^ P.θ₁
  have h6 : (1 - w) * U = F - (2 * P.θ - (P.θ + P.θ₁ + P.θ₀)) * (2 * P.θ - (P.θ + P.θ₁ - P.θ₀)) /
      (2 * P.θ * (2 * P.θ + 1)) * (w * G) := by
    field_simp
    field_simp at h4
    linear_combination h4
  have h7 : U = (F - (2 * P.θ - (P.θ + P.θ₁ + P.θ₀)) * (2 * P.θ - (P.θ + P.θ₁ - P.θ₀)) /
      (2 * P.θ * (2 * P.θ + 1)) * (w * G)) / (1 - w) := by rw [← h6]; field_simp
  have h8 : (2 * P.θ - 1) * (P.p * P.q) = ((P.θ₀ ^ 2 - P.θ₁ ^ 2 - P.θ ^ 2) ^ 2 -
      4 * P.θ ^ 2 * P.θ₁ ^ 2) / (4 * P.θ ^ 2 * (2 * P.θ + 1)) := by
    rw [← h5]; field_simp; ring
  rw [h7, h8, ← neg_sub 1 w, inv_neg]
  field_simp
  ring

theorem hasDerivAt_offFun {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    HasDerivAt P.offFun (-(2 * P.θ * P.offFun w / w) +
      (w - 1)⁻¹ * (-(2 * P.θ + 1) * P.diagFun w - P.a₁ * P.offFun w)) w := by
  have hc := P.two_θ_ne
  have h0 := P.θ_ne_zero
  have h1 : (2 * P.θ + 1) ≠ 0 := by simpa using GaussHypergeometric.add_nat_ne_zero hc 1
  have h2 := slitPlane_ne_zero (one_sub_mem hw)
  have e2 : 2 * P.θ + 2 = 2 * P.θ + 1 + 1 := by ring
  have hc2 := GaussHypergeometric.succ_ne hc
  refine ((hasDerivAt_one_sub_cpow hw P.θ₁).mul ((hasDerivAt_id' w).fun_mul
    (e2 ▸ GaussHypergeometric.hasDerivAt_gauss (a := P.θ + P.θ₁ + P.θ₀ + 1)
      (b := P.θ + P.θ₁ - P.θ₀ + 1) (GaussHypergeometric.succ_ne hc2) hw))).congr_deriv ?_
  have h4 := GaussHypergeometric.gauss_contiguous (a := P.θ + P.θ₁ + P.θ₀)
    (b := P.θ + P.θ₁ - P.θ₀) hc hw
  have h5 := GaussHypergeometric.gauss_lower (a := P.θ + P.θ₁ + P.θ₀ + 1)
    (b := P.θ + P.θ₁ - P.θ₀ + 1) hc2 hw
  simp only [diagFun, offFun, a₁]
  rw [e2] at h4 ⊢
  set F := ₂F₁ (P.θ + P.θ₁ + P.θ₀) (P.θ + P.θ₁ - P.θ₀) (2 * P.θ) w
  set U := ₂F₁ (P.θ + P.θ₁ + P.θ₀ + 1) (P.θ + P.θ₁ - P.θ₀ + 1) (2 * P.θ + 1) w
  set G := ₂F₁ (P.θ + P.θ₁ + P.θ₀ + 1) (P.θ + P.θ₁ - P.θ₀ + 1) (2 * P.θ + 1 + 1) w
  set V := w * ((P.θ + P.θ₁ + P.θ₀ + 1) * (P.θ + P.θ₁ - P.θ₀ + 1) / (2 * P.θ + 1 + 1) *
    ₂F₁ (P.θ + P.θ₁ + P.θ₀ + 1 + 1) (P.θ + P.θ₁ - P.θ₀ + 1 + 1) (2 * P.θ + 1 + 1 + 1) w)
  set X := (1 - w) ^ P.θ₁
  have h6 : V = (2 * P.θ + 1) * U - (2 * P.θ + 1) * G := by linear_combination h5
  have h7 : U = (F - (2 * P.θ - (P.θ + P.θ₁ + P.θ₀)) * (2 * P.θ - (P.θ + P.θ₁ - P.θ₀)) /
      (2 * P.θ * (2 * P.θ + 1)) * (w * G)) / (1 - w) := by
    field_simp
    field_simp at h4
    linear_combination h4
  rw [h6, h7, ← neg_sub 1 w, inv_neg]
  field_simp
  ring

/-- **The matrix of hypergeometric functions** of chapter 21, as a function of `w = 1 / ζ`. -/
noncomputable def hgMat (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![P.diagFun w, P.p * P.swap.offFun w; P.q * P.offFun w, P.swap.diagFun w]

theorem hgMat_zero : P.hgMat 0 = 1 := by
  simp [hgMat, diagFun, offFun, Matrix.one_fin_two]

/-- **The equation in the variable `w = 1 / ζ`**, after removing the power at infinity. -/
theorem hasDerivAt_hgMat {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    HasDerivAt P.hgMat (w⁻¹ • (!![P.θ, 0; 0, -P.θ] * P.hgMat w - P.hgMat w * !![P.θ, 0; 0, -P.θ]) +
      (w - 1)⁻¹ • (P.A₁ * P.hgMat w)) w := by
  have ha : P.swap.a₁ = -P.a₁ := by
    have := P.θ_ne_zero
    simp only [a₁, swap]; field_simp
  refine hasDerivAt_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · refine (P.hasDerivAt_diagFun hw).congr_deriv ?_
    simp [hgMat, A₁]; ring
  · refine ((P.swap.hasDerivAt_offFun hw hw0).const_mul P.p).congr_deriv ?_
    rw [ha]
    simp [hgMat, A₁, show P.swap.θ = -P.θ from rfl]; ring
  · refine ((P.hasDerivAt_offFun hw hw0).const_mul P.q).congr_deriv ?_
    simp [hgMat, A₁]; ring
  · refine (P.swap.hasDerivAt_diagFun hw).congr_deriv ?_
    rw [ha]
    simp [hgMat, A₁, show P.swap.θ = -P.θ from rfl, show P.swap.p = P.q from rfl,
      show P.swap.q = P.p from rfl]; ring

end HGData

end RiemannHilbert
