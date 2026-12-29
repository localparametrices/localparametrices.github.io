module

public import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# The function `₀F₁`

Two consequences of Mathlib's results on `regularizedHGFun` for one lower parameter.
-/

@[expose] public section

namespace Complex

theorem hasDerivAt_regularizedHGFun_zero_singleton (u z : ℂ) :
    HasDerivAt (regularizedHGFun 0 {u}) (regularizedHGFun 0 {u + 1} z) z := by
  simpa using hasDerivAt_regularizedHGFun (a := 0) (b := {u}) (z := z) (by simp)

theorem regularizedHGFun_zero_singleton_zero (u : ℂ) :
    regularizedHGFun 0 {u} 0 = (Gamma u)⁻¹ := by
  simp [regularizedHGFunCoeff]

end Complex
