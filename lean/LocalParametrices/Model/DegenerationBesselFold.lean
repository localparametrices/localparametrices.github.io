module

public import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# Bessel origin to hard-edge Bessel, by `ζ ↦ ζ²`

The Bessel kernel at the origin of the spectrum lives on the whole real line. With the functions
`J_{α ± 1/2}` its even and odd parts are hard-edge Bessel kernels of order `α ∓ 1/2` in the
squared variables. The function `J` is Mathlib's `Complex.besselJ`.

* `besselOriginKernel α x y`: the kernel `K°_α`, for all real `x, y`.
* `besselOriginKernel_pos`, `besselOriginKernel_neg`: the formulas for `K°_α(x, y)` and
  `K°_α(x, -y)`, `x, y > 0`.
* `besselHardKernel ν u v`: the hard-edge Bessel kernel `K^Be_ν`.
* `hasDerivAt_besselJ_sub_one`, `hasDerivAt_besselJ_add_one`: the two recurrences for `J_ν'`.
* `besselOriginKernel_add`, `besselOriginKernel_sub`: the even and the odd part.

The order may be any complex number.
-/

@[expose] public section

open Complex

namespace RiemannHilbert

/-! ### The recurrences -/

/-- `J_ν' = J_{ν-1} - (ν / x) J_ν` [DLMF 10.6.2]. -/
theorem hasDerivAt_besselJ_sub_one (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJ ν) (besselJ (ν - 1) x - ν / x * besselJ ν x) x := by
  have hs : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
  have h0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  refine (analyticAt_besselJ ν hs).differentiableAt.hasDerivAt.congr_deriv ?_
  have h := mul_deriv_besselJ_eq_besselJ_sub_one ν hs
  field_simp
  linear_combination h

/-- `J_ν' = -J_{ν+1} + (ν / x) J_ν` [DLMF 10.6.2]. -/
theorem hasDerivAt_besselJ_add_one (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJ ν) (-besselJ (ν + 1) x + ν / x * besselJ ν x) x := by
  have hs : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
  have h0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  refine (analyticAt_besselJ ν hs).differentiableAt.hasDerivAt.congr_deriv ?_
  have h := mul_deriv_besselJ_eq_besselJ_add_one ν hs
  field_simp
  linear_combination h

/-! ### The kernels -/

/-- The Bessel kernel at the origin of the spectrum,
`(√|x| √|y| / 2) (sgn x J_{α+1/2}(|x|) J_{α-1/2}(|y|) - sgn y J_{α-1/2}(|x|) J_{α+1/2}(|y|))`
divided by `x - y`. -/
noncomputable def besselOriginKernel (α : ℂ) (x y : ℝ) : ℂ :=
  (√(|x| * |y|) : ℝ) / 2 *
    ((SignType.sign x : ℝ) * besselJ (α + 1 / 2) (|x| : ℝ) * besselJ (α - 1 / 2) (|y| : ℝ) -
      (SignType.sign y : ℝ) * besselJ (α - 1 / 2) (|x| : ℝ) * besselJ (α + 1 / 2) (|y| : ℝ)) /
    (x - y)

/-- The hard-edge Bessel kernel
`(J_ν(√u) √v J_ν'(√v) - √u J_ν'(√u) J_ν(√v)) / (2 (u - v))`. -/
noncomputable def besselHardKernel (ν : ℂ) (u v : ℝ) : ℂ :=
  (besselJ ν (√u : ℝ) * ((√v : ℝ) * deriv (besselJ ν) (√v : ℝ)) -
    (√u : ℝ) * deriv (besselJ ν) (√u : ℝ) * besselJ ν (√v : ℝ)) / (2 * (u - v))

/-- `K°_α(x, y)` for `x, y > 0`. -/
theorem besselOriginKernel_pos (α : ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    besselOriginKernel α x y = (√(x * y) : ℝ) / 2 *
      (besselJ (α + 1 / 2) x * besselJ (α - 1 / 2) y -
        besselJ (α - 1 / 2) x * besselJ (α + 1 / 2) y) / (x - y) := by
  simp [besselOriginKernel, abs_of_pos hx, abs_of_pos hy, sign_pos hx, sign_pos hy]

/-- `K°_α(x, -y)` for `x, y > 0`. -/
theorem besselOriginKernel_neg (α : ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    besselOriginKernel α x (-y) = (√(x * y) : ℝ) / 2 *
      (besselJ (α + 1 / 2) x * besselJ (α - 1 / 2) y +
        besselJ (α - 1 / 2) x * besselJ (α + 1 / 2) y) / (x + y) := by
  simp [besselOriginKernel, abs_of_pos hx, abs_of_pos hy, sign_pos hx, sign_neg (neg_neg_of_pos hy)]

/-! ### The even and the odd part -/

private theorem sub_ne {x y : ℝ} (hxy : x ≠ y) : (x - y : ℂ) ≠ 0 := by
  rw [← ofReal_sub, ofReal_ne_zero]; exact sub_ne_zero.2 hxy

private theorem add_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : (x + y : ℂ) ≠ 0 := by
  rw [← ofReal_add, ofReal_ne_zero]; positivity

/-- **The even part**: `K°_α(x, y) + K°_α(x, -y) = 2 √(xy) K^Be_{α-1/2}(x², y²)`. -/
theorem besselOriginKernel_add (α : ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    besselOriginKernel α x y + besselOriginKernel α x (-y) =
      2 * (√(x * y) : ℝ) * besselHardKernel (α - 1 / 2) (x ^ 2) (y ^ 2) := by
  have h1 := sub_ne hxy
  have h2 := add_ne hx hy
  have h3 : (x ^ 2 - y ^ 2 : ℂ) ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero h2 h1
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [besselOriginKernel_pos α hx hy, besselOriginKernel_neg α hx hy, besselHardKernel,
    Real.sqrt_sq hx.le, Real.sqrt_sq hy.le, (hasDerivAt_besselJ_add_one _ hx).deriv,
    (hasDerivAt_besselJ_add_one _ hy).deriv, show α - 1 / 2 + 1 = α + 1 / 2 by ring]
  push_cast
  field_simp
  ring

/-- **The odd part**: `K°_α(x, y) - K°_α(x, -y) = 2 √(xy) K^Be_{α+1/2}(x², y²)`. -/
theorem besselOriginKernel_sub (α : ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    besselOriginKernel α x y - besselOriginKernel α x (-y) =
      2 * (√(x * y) : ℝ) * besselHardKernel (α + 1 / 2) (x ^ 2) (y ^ 2) := by
  have h1 := sub_ne hxy
  have h2 := add_ne hx hy
  have h3 : (x ^ 2 - y ^ 2 : ℂ) ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero h2 h1
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [besselOriginKernel_pos α hx hy, besselOriginKernel_neg α hx hy, besselHardKernel,
    Real.sqrt_sq hx.le, Real.sqrt_sq hy.le, (hasDerivAt_besselJ_sub_one _ hx).deriv,
    (hasDerivAt_besselJ_sub_one _ hy).deriv, show α + 1 / 2 - 1 = α - 1 / 2 by ring]
  push_cast
  field_simp
  ring

end RiemannHilbert
