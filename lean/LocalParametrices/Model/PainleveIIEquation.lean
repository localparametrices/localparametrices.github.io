module

public import LocalParametrices.Model.PainleveIILax

/-!
# The Painlevé II equation from the model problem

Let `Ψ(ζ; s)` be solutions of the Painlevé II model problem, holomorphic in `s`, whose expansion
`1 + Ψ₁ / ζ + Ψ₂ / ζ² + Ψ₃ / ζ³ + O(ζ⁻⁴)` is locally uniform in `s` (`IsPIIFamily`). Comparing
coefficients in the two linear equations gives the following, with `u = 2i (Ψ₁)₁₂`.

* `IsPIIFamily.hasDerivAt_piiU`, `IsPIIFamily.hasDerivAt_piiV`: `u' = v` and
  `v' = s u + 2 u³ - α`, where `v = 4 ((Ψ₂)₁₂ + (Ψ₁)₁₁ (Ψ₁)₁₂)`.
* `IsPIIFamily.equation`: `u'' = s u + 2 u³ - α`.
* `IsPIIFamily.coeff_one`, `IsPIIFamily.coeff_two`: `Ψ₁` and `Ψ₂` in terms of `u`, `u'` and the
  Hamiltonian `H = u'² / 2 - s u² / 2 - u⁴ / 2 + α u`.
* `IsPIIFamily.hasDerivAt_hamiltonian`: `H' = -u² / 2`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {α s₁ s₂ s₃ s : ℂ}

/-- The Hamiltonian of the Painlevé II equation, with `v` in the place of `u'`. -/
noncomputable def piiHamiltonian (α s u v : ℂ) : ℂ :=
  v ^ 2 / 2 - s * u ^ 2 / 2 - u ^ 4 / 2 + α * u

/-! ### Relations between the coefficients -/

section Relations

variable {c c' : ℕ → Matrix (Fin 2) (Fin 2) ℂ}

private theorem defectB_two {u : ℂ} (h : piiDefectBCoeff u c c' 2 = 0)
    (h1 : c 1 1 0 = -c 1 0 1) (h1' : c 1 1 1 = -c 1 0 0) :
    c' 1 0 0 + u * c 1 0 1 = 0 ∧ c' 1 0 1 + u * c 1 0 0 + 2 * I * c 2 0 1 = 0 := by
  have e0 := congrFun (congrFun h 0) 0
  have e1 := congrFun (congrFun h 0) 1
  simp only [piiDefectBCoeff, shiftCoeff, pauli₁, pauli₃, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.zero_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h1, h1'] at e0 e1
  exact ⟨by linear_combination e0, by linear_combination e1⟩

private theorem defectB_three {u : ℂ} (h : piiDefectBCoeff u c c' 3 = 0)
    (h2 : c 2 1 1 = c 2 0 0) : c' 2 0 1 - u * c 2 0 0 + 2 * I * c 3 0 1 = 0 := by
  have e1 := congrFun (congrFun h 0) 1
  simp only [piiDefectBCoeff, shiftCoeff, pauli₁, pauli₃, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.zero_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h2] at e1
  linear_combination e1

private theorem defect_three {u v : ℂ} (h0 : c 0 = 1)
    (h : piiDefectCoeff α s u v c (derivCoeff c) 3 = 0)
    (h1' : c 1 1 1 = -c 1 0 0) (h2 : c 2 1 1 = c 2 0 0) :
    8 * I * c 3 0 1 + 2 * I * s * c 1 0 1 + 2 * I * u ^ 2 * c 1 0 1 - 4 * u * c 2 0 0 +
      2 * I * v * c 1 0 0 - α = 0 := by
  have e1 := congrFun (congrFun h 0) 1
  simp only [piiDefectCoeff, shiftCoeff, derivCoeff, pauli₁, pauli₂, pauli₃, h0,
    Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.zero_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.one_apply_eq, h1', h2] at e1
  simp at e1
  linear_combination e1

private theorem defect_four {u v : ℂ} (h : (shiftCoeff (shiftCoeff fun k ↦ derivCoeff c k -
      (I * s) • (c k * pauli₃) - ((-I * (s + 2 * u ^ 2)) • pauli₃ - (2 * v) • pauli₂) * c k) 4 -
      shiftCoeff (fun k ↦ (4 * u) • (pauli₁ * c k)) 4 -
      shiftCoeff (shiftCoeff (shiftCoeff fun k ↦ α • (pauli₁ * c k))) 4) 0 0 = 0) :
    -c 1 0 0 + 2 * I * u ^ 2 * c 2 0 0 - 2 * I * v * c 2 1 0 - 4 * u * c 3 1 0 -
      α * c 1 1 0 = 0 := by
  simp only [shiftCoeff, derivCoeff, pauli₁, pauli₂, pauli₃, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  simp at h
  linear_combination h

/-- The diagonal entries of the equation in `ζ` can be compared to one order more, since
`M σ₃ - σ₃ M` has no diagonal. -/
theorem pii_coeff_diag {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hσ : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    (hΨ : (piiRHP α s₁ s₂ s₃ s).IsSolution Ψ) (hc : HasExpansion piiInf 4 c (piiM s Ψ)) {u v : ℂ}
    (hu : u = 2 * I * c 1 0 1) (hv : v = 4 * (c 2 0 1 + c 1 0 0 * c 1 0 1)) :
    -c 1 0 0 + 2 * I * u ^ 2 * c 2 0 0 - 2 * I * v * c 2 1 0 - 4 * u * c 3 1 0 -
      α * c 1 1 0 = 0 := by
  have hl := piiInf_le
  have hc' := pii_expansion_deriv hΨ hc
  have h1 := ((((hc'.sub ((hc.mul_const pauli₃).const_smul (I * s))).sub
    (hc.const_mul ((-I * (s + 2 * u ^ 2)) • pauli₃ - (2 * v) • pauli₂))).shift.shift.mono
      (N' := 5) (by omega) hl).sub (((hc.const_mul pauli₁).const_smul (4 * u)).shift)).sub
        (((hc.const_mul pauli₁).const_smul α).shift.shift.shift.mono (N' := 5) (by omega) hl)
  refine defect_four (HasExpansion.eq_zero hl ((h1.apply 0 0).congr ?_ fun _ _ ↦ rfl) 4
    (by norm_num))
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
  have h2 := piiDefect_eq hΨ u v hζ
  have h3 := (pii_lax_zeta hα hσ hΨ (hc.mono (by omega) hl) ζ
    (by rw [piiRHP_contour]; exact hζ)).deriv
  rw [h3, ← hu, ← hv, sub_self, Matrix.zero_mul] at h2
  have h4 := congrFun (congrFun ((smul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hζ.1)) 0) 0
  have h5 : (piiM s Ψ ζ * pauli₃) 0 0 = (pauli₃ * piiM s Ψ ζ) 0 0 := by
    simp [pauli₃, Matrix.mul_apply]
  simp only [piiDefect, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h5,
    Matrix.zero_apply] at h4 ⊢
  linear_combination h4

end Relations

set_option linter.flexible false in
/-- The relation `2 (Ψ₂)₁₁ = (Ψ₁)₁₁² - (Ψ₁)₁₂²`, which comes from the determinant. -/
theorem pii_coeff_det {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {N : ℕ}
    {c : ℕ → Matrix (Fin 2) (Fin 2) ℂ} (hN : 2 < N) (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hΨ : (piiRHP α s₁ s₂ s₃ s).IsSolution Ψ) (hc : HasExpansion piiInf N c (piiM s Ψ)) :
    2 * c 2 0 0 = c 1 0 0 ^ 2 - c 1 0 1 ^ 2 := by
  obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h0 := pii_coeff_zero hα hΨ hc
  have h1 := pii_coeff_entries hα hΨ hc (k := 1) (by omega)
  have h2 := pii_coeff_entries hα hΨ hc (k := 2) (by omega)
  set J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have ht : HasExpansion piiInf (N + 1) (fun k ↦ (c k).transpose)
      fun ζ ↦ (piiM s Ψ ζ).transpose :=
    hc.map (LinearMap.toContinuousLinearMap
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap)
  have he := (hc.mul_const J).mul ht piiInf_le
  have hJ : HasExpansion piiInf (N + 1) (fun k ↦ if k = 0 then J else 0) fun _ ↦ J := by
    refine (isBigO_zero _ _).congr_left fun ζ ↦ ?_
    simp
  have h3 := (he.congr (c' := mulCoeff (fun k ↦ c k * J) fun k ↦ (c k).transpose) (M' := fun _ ↦ J)
    (by
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
      have hd : (piiM s Ψ ζ).det = 1 := by
        rw [piiM, Matrix.det_mul, Matrix.det_nonsing_inv, det_piiGauge,
          (pii_admissible hα).det_eq_one hΨ ζ (by rw [piiRHP_contour]; exact hζ)]
        simp
      rw [Matrix.det_fin_two] at hd
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination hd | linear_combination -hd | ring) fun _ _ ↦ rfl).unique
    piiInf_le hJ 2 (by omega)
  have h4 := congrFun (congrFun h3 0) 1
  simp [mulCoeff, Finset.Nat.antidiagonal_succ, J, Matrix.mul_apply, Fin.sum_univ_two, h0] at h4
  simp only [h1.1, h1.2, h2.1] at h4
  linear_combination h4

namespace IsPIIFamily

variable {U : Set ℂ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {c : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

theorem coeff_entries (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k) (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c)
    (hs : s ∈ U) : (c 1 s 1 1 = -c 1 s 0 0 ∧ c 1 s 1 0 = -c 1 s 0 1) ∧
      c 2 s 1 1 = c 2 s 0 0 ∧ c 2 s 1 0 = c 2 s 0 1 := by
  have hp := fun k hk ↦ pii_coeff_entries (c := fun k ↦ c k s) hα (h.isSolution s hs)
    (h.expansion s hs).hasExpansion (k := k) hk
  have h1 := hp 1 (by norm_num)
  have h2 := hp 2 (by norm_num)
  simp only [pow_one, neg_mul, one_mul, neg_one_sq] at h1 h2
  exact ⟨h1, h2⟩

/-- The coefficients are holomorphic in `s`. -/
theorem hasDerivAt_coeff (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) {k : ℕ} (hk : k < 4)
    (i j : Fin 2) : HasDerivAt (fun t ↦ c k t i j) (deriv (c k) s i j) s := by
  have h1 : DifferentiableAt ℂ (c k) s :=
    (differentiableAt_coeff piiInf_le (h.eventually_differentiableAt hs)
      (h.expansion s hs)).self_of_nhds k hk
  exact (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt s h1.hasDerivAt

theorem coeff_one_entry (c : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) :
    c 1 s 0 1 = -(I / 2) * piiU c s := by
  rw [piiU]; linear_combination (c 1 s 0 1) * I_sq

theorem deriv_coeff_one (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hσ : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) :
    deriv (c 1) s 0 0 = I / 2 * piiU c s ^ 2 ∧ deriv (c 1) s 0 1 = -(I / 2) * piiV c s := by
  obtain ⟨⟨h1, h1'⟩, -⟩ := h.coeff_entries hα hs
  obtain ⟨e0, e1⟩ := defectB_two ((h.coeff_relations hα hσ hs).2 2 (by norm_num)) h1' h1
  have e2 := coeff_one_entry c s
  simp only [e2] at e0
  refine ⟨by linear_combination e0, ?_⟩
  rw [piiU] at e1
  rw [piiV]
  linear_combination e1

/-- `u' = 4 ((Ψ₂)₁₂ + (Ψ₁)₁₁ (Ψ₁)₁₂)`. -/
theorem hasDerivAt_piiU (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hσ : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) : HasDerivAt (piiU c) (piiV c s) s := by
  refine ((h.hasDerivAt_coeff hs (k := 1) (by norm_num) 0 1).const_mul (2 * I)).congr_deriv ?_
  rw [(h.deriv_coeff_one hα hσ hs).2]
  linear_combination (-piiV c s) * I_sq

theorem hasDerivAt_piiV (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hσ : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) :
    HasDerivAt (piiV c) (s * piiU c s + 2 * piiU c s ^ 3 - α) s := by
  have d := fun k hk ↦ h.hasDerivAt_coeff hs (k := k) hk
  obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := h.coeff_entries hα hs
  obtain ⟨r, r'⟩ := h.coeff_relations hα hσ hs
  have e2 := defectB_three (r' 3 (by norm_num)) h2
  have e3 := defect_three (h.coeff_zero hα hs) (r 3 (by norm_num)) h1 h2
  obtain ⟨d1, d2⟩ := h.deriv_coeff_one hα hσ hs
  refine (((d 2 (by norm_num) 0 1).add
    ((d 1 (by norm_num) 0 0).mul (d 1 (by norm_num) 0 1))).const_mul 4).congr_deriv ?_
  rw [d1, d2]
  have e4 := coeff_one_entry c s
  simp only [e4] at e3 ⊢
  linear_combination 4 * e2 - e3 + (- s * piiU c s - 2 * piiU c s ^ 3) * I_sq

/-- **The Painlevé II equation.** -/
theorem equation (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hσ : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) :
    iteratedDeriv 2 (piiU c) s = s * piiU c s + 2 * piiU c s ^ 3 - α := by
  have h1 : deriv (piiU c) =ᶠ[𝓝 s] piiV c := by
    filter_upwards [h.isOpen.mem_nhds hs] with t ht using (h.hasDerivAt_piiU hα hσ ht).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact h1.deriv_eq.trans (h.hasDerivAt_piiV hα hσ hs).deriv

/-- `H' = -u² / 2`. -/
theorem hasDerivAt_hamiltonian (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hσ : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) :
    HasDerivAt (fun t ↦ piiHamiltonian α t (piiU c t) (piiV c t)) (-(piiU c s ^ 2 / 2)) s := by
  have hu := h.hasDerivAt_piiU hα hσ hs
  have hv := h.hasDerivAt_piiV hα hσ hs
  refine (((((hv.pow 2).div_const 2).sub (((hasDerivAt_id s).mul (hu.pow 2)).div_const 2)).sub
    ((hu.pow 4).div_const 2)).add (hu.const_mul α)).congr_deriv ?_
  simp
  ring

/-- `(Ψ₁)₁₁ = -i H`. -/
theorem coeff_one_diag (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hσ : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) :
    c 1 s 0 0 = -I * piiHamiltonian α s (piiU c s) (piiV c s) := by
  have hsol := h.isSolution s hs
  have hexp := (h.expansion s hs).hasExpansion
  obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := h.coeff_entries hα hs
  have h3' : c 3 s 1 0 = -c 3 s 0 1 := by
    have := (pii_coeff_entries (c := fun k ↦ c k s) (k := 3) hα hsol hexp (by norm_num)).2
    linear_combination this
  obtain ⟨r, -⟩ := h.coeff_relations hα hσ hs
  have e3 := defect_three (h.coeff_zero hα hs) (r 3 (by norm_num)) h1 h2
  have e4 := pii_coeff_diag (c := fun k ↦ c k s) (u := piiU c s) (v := piiV c s) hα hσ hsol hexp
    rfl rfl
  have e6 := coeff_one_entry c s
  have e7 : c 2 s 0 1 = piiV c s / 4 - c 1 s 0 0 * c 1 s 0 1 := by rw [piiV]; ring
  simp only [h1', h2', h3', e7, e6] at e3 e4
  rw [piiHamiltonian]
  linear_combination -e4 - I / 2 * piiU c s * e3 + (4 * piiU c s * c 3 s 0 1 -
    I / 2 * (s * piiU c s ^ 2 + piiU c s ^ 4)) * I_sq

/-- **The first coefficient** in terms of `u` and the Hamiltonian. -/
theorem coeff_one (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hσ : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) :
    c 1 s = !![-I * piiHamiltonian α s (piiU c s) (piiV c s), -(I / 2) * piiU c s;
      I / 2 * piiU c s, I * piiHamiltonian α s (piiU c s) (piiV c s)] := by
  obtain ⟨⟨h1, h1'⟩, -⟩ := h.coeff_entries hα hs
  have h2 := h.coeff_one_diag hα hσ hs
  have h3 := coeff_one_entry c s
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, h1', h2, h3, true_and, and_self]
  constructor <;> ring

/-- **The second coefficient** in terms of `u`, `u'` and the Hamiltonian. -/
theorem coeff_two (hα : α = 0 ∨ ∀ k : ℤ, 2 * α ≠ k)
    (hσ : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * α))
    (h : IsPIIFamily α s₁ s₂ s₃ U Ψ c) (hs : s ∈ U) {H : ℂ}
    (hH : H = piiHamiltonian α s (piiU c s) (piiV c s)) :
    c 2 s = !![piiU c s ^ 2 / 8 - H ^ 2 / 2, piiV c s / 4 + piiU c s * H / 2;
      piiV c s / 4 + piiU c s * H / 2, piiU c s ^ 2 / 8 - H ^ 2 / 2] := by
  obtain ⟨-, h1, h1'⟩ := h.coeff_entries hα hs
  have h2 := h.coeff_one_diag hα hσ hs
  have h3 := coeff_one_entry c s
  have h4 : c 2 s 0 1 = piiV c s / 4 - c 1 s 0 0 * c 1 s 0 1 := by rw [piiV]; ring
  have h5 := pii_coeff_det (c := fun k ↦ c k s) (by norm_num) hα (h.isSolution s hs)
    (h.expansion s hs).hasExpansion
  rw [← hH] at h2
  simp only [h2, h3] at h4 h5
  have h6 : c 2 s 0 0 = piiU c s ^ 2 / 8 - H ^ 2 / 2 := by
    linear_combination h5 / 2 + (H ^ 2 / 2 - piiU c s ^ 2 / 8) * I_sq
  have h7 : c 2 s 0 1 = piiV c s / 4 + piiU c s * H / 2 := by
    linear_combination h4 - (piiU c s * H / 2) * I_sq
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, h1', h6, h7, and_self]

end IsPIIFamily

end RiemannHilbert
