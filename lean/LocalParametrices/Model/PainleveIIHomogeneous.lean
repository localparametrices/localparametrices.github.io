module

public import LocalParametrices.Model.PainleveIIEquation

/-!
# The homogeneous Painlevé II model problem

For `α = 0` the solution is bounded at the origin, and the equation is `u'' = s u + 2 u³`. If the
Stokes multipliers satisfy `s₁ + s₂ + s₃ + s₁ s₂ s₃ = 0`, then the bounded problem `piiHomRHP` is
equivalent to `piiRHP` with `α = 0`, so all results on the latter apply.

* `piiHom_isSolution_iff`: the two problems are equivalent.
* `IsPIIFamily.of_bounded`: families of bounded solutions, to which the Lax pair and the equation
  apply. `piiHom_equation` is the equation itself.
* `piiHom_schwarz`, `piiHom_schwarz_imag`: the symmetries for real `s`, if `s₃ = -conj s₁` and `s₂`
  is imaginary. Then `u` is real (`piiHom_coeff_real`).
* `piiHom_sign`: the symmetry `sⱼ ↦ -sⱼ`, `u ↦ -u`.
* `piiHom_trivial`: the solution for `s₁ = s₂ = s₃ = 0`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {s₁ s₂ s₃ s : ℂ} {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}

theorem piiHomRHP_contour : (piiHomRHP s₁ s₂ s₃ s).contourᶜ = offRays piiAngle 0 :=
  contour_compl_eq_offRays piiAngle_mem' fun _ ↦ rfl

theorem piiHomRHP_ray : (piiHomRHP s₁ s₂ s₃ s).ray = fun k ↦ Ray.ofAngle (piiAngle k) := rfl

theorem piiHomRHP_decay : (piiHomRHP s₁ s₂ s₃ s).decay = 1 := rfl

/-- The products `1, S₄, S₄ S₅, …, S₄ S₅ S₆ S₁ S₂ S₃`. -/
def piiPartial (s₁ s₂ s₃ : ℂ) : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ :=
  Fin.induction 1 fun j P ↦ P * piiStokes s₁ s₂ s₃ j

theorem piiPartial_last (h : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = 0) :
    piiPartial s₁ s₂ s₃ (Fin.last 6) = 1 := by
  have h1 := pii_cyclic_iff.2 h
  have h2 : (piiStokes s₁ s₂ s₃ 3 * piiStokes s₁ s₂ s₃ 4 * piiStokes s₁ s₂ s₃ 5) *
      (piiStokes s₁ s₂ s₃ 0 * piiStokes s₁ s₂ s₃ 1 * piiStokes s₁ s₂ s₃ 2) = 1 := by
    simpa only [Matrix.mul_assoc] using h1
  have h3 := mul_eq_one_comm.1 h2
  change 1 * piiStokes s₁ s₂ s₃ 0 * piiStokes s₁ s₂ s₃ 1 * piiStokes s₁ s₂ s₃ 2 *
    piiStokes s₁ s₂ s₃ 3 * piiStokes s₁ s₂ s₃ 4 * piiStokes s₁ s₂ s₃ 5 = 1
  rw [Matrix.one_mul]
  simpa only [Matrix.mul_assoc] using h3

theorem powDiag_zero (z : ℂ) : powDiag ![(0 : ℂ), -0] z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [powDiag]

/-- The bounded problem is the problem with `α = 0`. -/
theorem piiHom_isSolution_iff (h : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = 0) :
    (piiHomRHP s₁ s₂ s₃ s).IsSolution Ψ ↔ (piiRHP 0 s₁ s₂ s₃ s).IsSolution Ψ := by
  refine ⟨fun hΨ ↦ ⟨hΨ.differentiableOn, hΨ.hasJump, ?_, hΨ.isBigO⟩,
    fun hΨ ↦ ⟨hΨ.differentiableOn, hΨ.hasJump, ?_, hΨ.isBigO⟩⟩
  · have hb : Ψ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ) := hΨ.localBehavior
    obtain ⟨H, hH, -⟩ := exists_isFuchsian (θ := piiAngle) (J := piiStokes s₁ s₂ s₃)
      (a := ![(0 : ℂ), -0]) (E := piiPartial s₁ s₂ s₃) (D := (piiHomRHP s₁ s₂ s₃ s).toJumpData)
      piiAngle_strictMono piiAngle_mem (fun _ ↦ rfl) (fun _ _ ↦ rfl) det_piiStokes (by simp)
      Matrix.det_one (fun _ ↦ rfl) (by
        rw [piiPartial_last h, Matrix.mul_one]
        change (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
        ext i j
        fin_cases i <;> fin_cases j <;> simp) hΨ.differentiableOn hΨ.hasJump
      (piiHom_admissible.det_eq_one hΨ) (fun k ↦ by
        simp only [powDiag_zero, Matrix.one_mul]
        have h1 : 𝓝[arc piiAngle k ∩ {0}ᶜ] (0 : ℂ) ≤ 𝓝[offRays piiAngle 0] 0 := by
          refine nhdsWithin_mono _ fun z hz ↦ ⟨hz.2, fun j ↦ ?_⟩
          rw [sub_zero]
          rcases lt_or_ge j.castSucc k with h | h
          · exact ((hz.1 j).1 h).ne'
          · exact ((hz.1 j).2 h).ne
        have h2 : (fun z ↦ Ψ z * (piiPartial s₁ s₂ s₃ k)⁻¹) =O[𝓝[arc piiAngle k ∩ {0}ᶜ] 0]
            fun _ ↦ (1 : ℝ) := by
          simpa using (hb.mono h1).mul (isBigO_const_const (piiPartial s₁ s₂ s₃ k)⁻¹
            (one_ne_zero (α := ℝ)) _)
        refine h2.trans_isLittleO ((isLittleO_one_left_iff ℝ).2 ?_)
        exact (tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero).mono_left
          (nhdsWithin_mono _ fun z hz ↦ hz.2))
    exact ⟨H, _, hH⟩
  · obtain ⟨H, E, hH⟩ := hΨ.localBehavior
    change Ψ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ)
    have h1 : H =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ) :=
      (hH.differentiableAt.self_of_nhds.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).isBigO_one ℝ
    obtain ⟨C, hC⟩ := h1.bound
    refine IsBigO.of_bound (C * ∑ k, ‖E k‖) ?_
    filter_upwards [hC, hH.eventually_exists_arc piiAngle_strictMono] with z hz ⟨k, _, hk⟩
    rw [hk, powDiag_zero, Matrix.mul_one]
    rw [norm_one, mul_one] at hz ⊢
    refine (norm_mul_le _ _).trans (mul_le_mul hz ?_ (norm_nonneg _) ((norm_nonneg _).trans hz))
    exact Finset.single_le_sum (f := fun k ↦ ‖E k‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)

private theorem stokes_relation (h : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = 0) :
    s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = -2 * I * Complex.sin (π * 0) := by simp [h]

/-! ### The Lax pair and the equation -/

section Family

variable {U : Set ℂ} {Φ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {c : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- A holomorphic family of bounded solutions. -/
theorem IsPIIFamily.of_bounded (h : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = 0) (hU : IsOpen U)
    (hΦ : ∀ s ∈ U, (piiHomRHP s₁ s₂ s₃ s).IsSolution (Φ s))
    (hd : ∀ s ∈ U, ∀ ζ ∈ offRays piiAngle 0, DifferentiableAt ℂ (fun s ↦ Φ s ζ) s)
    (he : ∀ s ∈ U, HasUniformExpansion s piiInf 4 c fun s ↦ piiM s (Φ s)) :
    IsPIIFamily 0 s₁ s₂ s₃ U Φ c :=
  ⟨hU, fun s hs ↦ (piiHom_isSolution_iff h).1 (hΦ s hs), hd, he⟩

/-- The Lax pair for bounded solutions, with `v = u'`. -/
theorem piiHom_lax (h : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = 0) (hΦ : IsPIIFamily 0 s₁ s₂ s₃ U Φ c)
    (hs : s ∈ U) {ζ : ℂ} (hζ : ζ ∈ offRays piiAngle 0) :
    HasDerivAt (Φ s) (piiA 0 s (piiU c s) (deriv (piiU c) s) ζ * Φ s ζ) ζ ∧
      HasDerivAt (fun s ↦ Φ s ζ) (piiB (piiU c s) ζ * Φ s ζ) s := by
  have hζ' : ζ ∈ (piiRHP 0 s₁ s₂ s₃ s).contourᶜ := by rw [piiRHP_contour]; exact hζ
  rw [(hΦ.hasDerivAt_piiU (.inl rfl) (stokes_relation h) hs).deriv]
  exact ⟨pii_lax_zeta (c := fun k ↦ c k s) (.inl rfl) (stokes_relation h) (hΦ.isSolution s hs)
    ((hΦ.expansion s hs).hasExpansion.mono (by norm_num) piiInf_le) ζ hζ',
    hΦ.lax_param (.inl rfl) hs ζ hζ'⟩

/-- **The homogeneous Painlevé II equation** `u'' = s u + 2 u³`. -/
theorem piiHom_equation (h : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = 0)
    (hΦ : IsPIIFamily 0 s₁ s₂ s₃ U Φ c) (hs : s ∈ U) :
    iteratedDeriv 2 (piiU c) s = s * piiU c s + 2 * piiU c s ^ 3 := by
  rw [hΦ.equation (.inl rfl) (stokes_relation h) hs, sub_zero]

end Family

/-! ### Real `s` -/

theorem piiRay_dir_rev (k : Fin 6) : (Ray.ofAngle (piiAngle (Fin.rev k))).dir =
    conj (Ray.ofAngle (piiAngle k)).dir := by
  have h : piiAngle (Fin.rev k) = -piiAngle k := by fin_cases k <;> simp [piiAngle, Fin.rev]
  rw [Ray.dir_ofAngle, Ray.dir_ofAngle, h, ← exp_conj]
  simp

theorem conj_mem_offRays_pii {ζ : ℂ} (hζ : ζ ∈ offRays piiAngle 0) :
    conj ζ ∈ offRays piiAngle 0 := by
  refine ⟨by simpa using hζ.1, fun j ↦ ?_⟩
  rw [sub_zero, arg_conj]
  split_ifs with h1
  · exact (piiAngle_mem j).2.ne'
  · intro h2
    have h3 : piiAngle (Fin.rev j) = -piiAngle j := by fin_cases j <;> simp [piiAngle, Fin.rev]
    exact hζ.2 (Fin.rev j) (by rw [sub_zero, h3, ← h2, neg_neg])

theorem map_conj_fin_two (a b c d : ℂ) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ).map conj =
    !![conj a, conj b; conj c, conj d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem pauli₁_map_conj (a b c d : ℂ) :
    pauli₁ * (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₁ =
      !![conj d, conj c; conj b, conj a] := by
  rw [map_conj_fin_two, pauli₁, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp

theorem conj_piiPhase (hs : conj s = s) (z : ℂ) : conj (piiPhase s z) = piiPhase s (conj z) := by
  have h : conj (4 / 3 : ℂ) = 4 / 3 := by
    have := conj_ofReal (4 / 3)
    push_cast at this
    exact this
  rw [piiPhase, map_add, map_mul, map_mul, map_pow, h, hs, piiPhase]

theorem piiStokes_conj (h3 : s₃ = -conj s₁) (h2 : conj s₂ = -s₂) (k : Fin 6) :
    pauli₁ * (piiStokes s₁ s₂ s₃ (Fin.rev k)).map conj * pauli₁ * piiStokes s₁ s₂ s₃ k = 1 := by
  have h1 : conj s₃ = -s₁ := by rw [h3]; simp
  have up : ∀ x y : ℂ, conj x = -y →
      pauli₁ * (!![1, 0; x, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₁ * !![1, y; 0, 1] =
        1 := by
    intro x y h
    rw [pauli₁_map_conj, Matrix.mul_fin_two, h, Matrix.one_fin_two]
    simp
  have low : ∀ x y : ℂ, conj x = -y →
      pauli₁ * (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₁ * !![1, 0; y, 1] =
        1 := by
    intro x y h
    rw [pauli₁_map_conj, Matrix.mul_fin_two, h, Matrix.one_fin_two]
    simp
  have h4 : conj s₁ = -s₃ := by rw [h3, neg_neg]
  fin_cases k
  · exact up _ _ h1
  · exact low _ _ h2
  · exact up _ _ h4
  · exact low _ _ h1
  · exact up _ _ h2
  · exact low _ _ h4

/-- **Schwarz symmetry.** If `s` is real, `s₃ = -conj s₁` and `s₂` is imaginary, then
`σ₁ conj (Ψ (conj ζ)) σ₁ = Ψ ζ`. -/
theorem piiHom_schwarz (hΨ : (piiHomRHP s₁ s₂ s₃ s).IsSolution Ψ) (hs : conj s = s)
    (h3 : s₃ = -conj s₁) (h2 : conj s₂ = -s₂) {ζ : ℂ} (hζ : ζ ∈ offRays piiAngle 0) :
    pauli₁ * (Ψ (conj ζ)).map conj * pauli₁ = Ψ ζ := by
  have hΓ : ∀ z ∈ (piiHomRHP s₁ s₂ s₃ s).contourᶜ, conj z ∈ (piiHomRHP s₁ s₂ s₃ s).contourᶜ := by
    rw [piiHomRHP_contour]; exact fun z ↦ conj_mem_offRays_pii
  have h1 : (piiHomRHP s₁ s₂ s₃ s).IsSolution fun ζ ↦ pauli₁ * (Ψ (conj ζ)).map conj * pauli₁ := by
    refine hΨ.comp_conj (R' := piiHomRHP s₁ s₂ s₃ s) Fin.rev Fin.rev_surjective
      (fun k ↦ (map_zero _).symm)
      piiRay_dir_rev hΓ ?_ pauli₁_mul_self (fun k _ ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_)
      (fun z ↦ ?_) rfl ?_
    · exact (((piiHomRHP s₁ s₂ s₃ s).isPiecewiseLinear
        (piiRHP_disjoint (α := 0) (s := s))).isClosed).isOpen_compl
    · change pauli₁ * (piiStokes s₁ s₂ s₃ (Fin.rev k)).map conj * pauli₁ * piiStokes s₁ s₂ s₃ k = 1
      exact piiStokes_conj h3 h2 k
    · change 1 = pauli₁ * (1 : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₁
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, pauli₁_mul_self]
    · change piiGauge s z = pauli₁ * (piiGauge s (conj z)).map conj * pauli₁
      simp only [piiGauge, pauli₁_map_conj, ← exp_conj, map_mul, conj_piiPhase hs, conj_conj,
        map_neg, conj_I, map_zero, neg_neg]
    · change 1 = pauli₁ * (1 : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₁
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, pauli₁_mul_self]
    · change _ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ)
      have hb : Ψ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ) := hΨ.localBehavior
      have ht : Tendsto (fun z : ℂ ↦ conj z) (𝓝[offRays piiAngle 0] 0)
          (𝓝[offRays piiAngle 0] 0) := by
        have := (continuous_conj.tendsto (0 : ℂ)).inf
          (tendsto_principal_principal.2 fun z hz ↦ conj_mem_offRays_pii hz)
        rwa [map_zero] at this
      have h4 : (fun z ↦ (Ψ (conj z)).map conj) =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ) := by
        refine isBigO_matrix fun i j ↦ ?_
        have h5 := (isBigO_entry (hb.comp_tendsto ht) i j).norm_left
        exact (h5.congr_left fun z ↦ (norm_conj _).symm).of_norm_left
      simpa using ((isBigO_const_const pauli₁ (one_ne_zero (α := ℝ)) _).mul h4).mul
        (isBigO_const_const pauli₁ (one_ne_zero (α := ℝ)) _)
  exact (piiHom_admissible.unique hΨ h1 ζ (by rw [piiHomRHP_contour]; exact hζ)).symm

/-- The reflection in the imaginary axis: `conj (Ψ (-conj ζ)) = Ψ ζ`. -/
theorem piiHom_schwarz_imag (h : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = 0)
    (hΨ : (piiHomRHP s₁ s₂ s₃ s).IsSolution Ψ) (hs : conj s = s)
    (h3 : s₃ = -conj s₁) (h2 : conj s₂ = -s₂) {ζ : ℂ} (hζ : ζ ∈ offRays piiAngle 0) :
    (Ψ (-conj ζ)).map conj = Ψ ζ := by
  have e := pii_parity (.inl rfl) ((piiHom_isSolution_iff h).1 hΨ)
    (by rw [piiRHP_contour]; exact conj_mem_offRays_pii hζ)
  have e1 : pauli₁.map conj = pauli₁ := by rw [pauli₁, map_conj_fin_two]; simp
  rw [e, map_conj_mul, map_conj_mul, e1, piiHom_schwarz hΨ hs h3 h2 hζ]

/-- For real `s` the coefficients satisfy `σ₁ conj (Ψₖ) σ₁ = Ψₖ`. With parity: `Ψ₁` is imaginary
and `Ψ₂` is real. In particular `u = 2i (Ψ₁)₁₂` is real. -/
theorem piiHom_coeff_real (h : s₁ + s₂ + s₃ + s₁ * s₂ * s₃ = 0)
    (hΨ : (piiHomRHP s₁ s₂ s₃ s).IsSolution Ψ) (hs : conj s = s)
    (h3 : s₃ = -conj s₁) (h2 : conj s₂ = -s₂) {N : ℕ} {c : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (hc : HasExpansion piiInf N c (piiM s Ψ)) {k : ℕ} (hk : k < N) (i j : Fin 2) :
    conj (c k i j) = (-1) ^ k * c k i j := by
  have hl : Tendsto (fun z : ℂ ↦ -conj z) piiInf piiInf := by
    refine (Filter.tendsto_neg_cobounded.comp tendsto_conj_cobounded).inf
      (tendsto_principal_principal.2 fun z hz ↦ ?_)
    have h4 := neg_mem_piiRHP_contour_compl (α := 0) (s₁ := 0) (s₂ := 0) (s₃ := 0) (s := 0)
      (ζ := conj z) (by rw [piiRHP_contour]; exact conj_mem_offRays_pii hz)
    rwa [piiRHP_contour] at h4
  have hl1 : Tendsto (fun z : ℂ ↦ conj z) piiInf piiInf :=
    tendsto_conj_cobounded.inf (tendsto_principal_principal.2 fun z hz ↦ conj_mem_offRays_pii hz)
  have hl2 : Tendsto (fun z : ℂ ↦ -z) piiInf piiInf := by
    have := hl.comp hl1
    simpa [Function.comp_def] using this
  have h5 := (hc.comp_neg hl2).comp_conj hl1
  have h6 := h5.unique piiInf_le (hc.congr (M' := fun z ↦ (piiM s Ψ (-conj z)).map conj) (by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
    have e : (piiGauge s (-conj ζ)).map conj = piiGauge s ζ := by
      have e1 : conj (piiPhase s (-conj ζ)) = -piiPhase s ζ := by
        rw [conj_piiPhase hs, map_neg, conj_conj]; simp only [piiPhase]; ring
      simp only [piiGauge, map_conj_fin_two, ← exp_conj, map_mul, e1, map_neg, conj_I, map_zero,
        neg_neg, mul_neg, neg_mul]
    rw [piiM, piiM, map_conj_mul, ← map_conj_inv, e, piiHom_schwarz_imag h hΨ hs h3 h2 hζ])
    fun _ _ ↦ rfl) k hk
  have h7 := congrFun (congrFun h6 i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_neg,
    map_one] at h7
  have h8 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  linear_combination (-1) ^ k * h7 - conj (c k i j) * h8

/-! ### Change of sign and the trivial solution -/

theorem pauli₃_sandwich (a b c d : ℂ) : pauli₃ * !![a, b; c, d] * pauli₃ = !![a, -b; -c, d] := by
  rw [pauli₃, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp

/-- Changing the sign of the Stokes multipliers conjugates the solution by `σ₃`. -/
theorem piiHom_sign (hΨ : (piiHomRHP s₁ s₂ s₃ s).IsSolution Ψ) :
    (piiHomRHP (-s₁) (-s₂) (-s₃) s).IsSolution fun ζ ↦ pauli₃ * Ψ ζ * pauli₃ := by
  have h1 : pauli₃ * pauli₃ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli₃]
  refine hΨ.sandwich (R' := piiHomRHP (-s₁) (-s₂) (-s₃) s)
    (piiHomRHP_ray.trans piiHomRHP_ray.symm) h1 (fun k z ↦ ?_) (fun z ↦ ?_)
    (fun z ↦ ?_) (fun z ↦ ?_) (piiHomRHP_decay.trans piiHomRHP_decay.symm) ?_
  · change piiStokes (-s₁) (-s₂) (-s₃) k = pauli₃ * piiStokes s₁ s₂ s₃ k * pauli₃
    have h2 : ∀ a b : ℂ, pauli₃ * !![1, a; b, 1] * pauli₃ = !![1, -a; -b, 1] :=
      fun a b ↦ pauli₃_sandwich 1 a b 1
    fin_cases k
    · exact ((h2 s₁ 0).trans (by rw [neg_zero]; rfl)).symm
    · exact ((h2 0 s₂).trans (by rw [neg_zero]; rfl)).symm
    · exact ((h2 s₃ 0).trans (by rw [neg_zero]; rfl)).symm
    · exact ((h2 0 s₁).trans (by rw [neg_zero]; rfl)).symm
    · exact ((h2 s₂ 0).trans (by rw [neg_zero]; rfl)).symm
    · exact ((h2 0 s₃).trans (by rw [neg_zero]; rfl)).symm
  · change 1 = pauli₃ * 1 * pauli₃; rw [Matrix.mul_one, h1]
  · change piiGauge s z = pauli₃ * piiGauge s z * pauli₃
    rw [piiGauge, pauli₃_sandwich, neg_zero]
  · change 1 = pauli₃ * 1 * pauli₃; rw [Matrix.mul_one, h1]
  · change _ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ)
    have hb : Ψ =O[𝓝[offRays piiAngle 0] 0] fun _ ↦ (1 : ℝ) := hΨ.localBehavior
    simpa using ((isBigO_const_const pauli₃ (one_ne_zero (α := ℝ)) _).mul hb).mul
      (isBigO_const_const pauli₃ (one_ne_zero (α := ℝ)) _)

/-- The coefficients after the change of sign: `σ₃ Ψₖ σ₃`, so that `u` changes its sign and
`(Ψ₁)₁₁` does not. -/
theorem piiHom_sign_expansion {N : ℕ} {c : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (hc : HasExpansion piiInf N c (piiM s Ψ)) :
    HasExpansion piiInf N (fun k ↦ pauli₃ * c k * pauli₃)
      (piiM s fun ζ ↦ pauli₃ * Ψ ζ * pauli₃) := by
  refine ((hc.const_mul pauli₃).mul_const pauli₃).congr (.of_forall fun ζ ↦ ?_) fun _ _ ↦ rfl
  have e : pauli₃ * (piiGauge s ζ)⁻¹ = (piiGauge s ζ)⁻¹ * pauli₃ := by
    rw [piiGauge_inv]
    simp only [pauli₃, Matrix.mul_fin_two]
    simp
  simp only [piiM, Matrix.mul_assoc]
  rw [e]

/-- Without jumps, the solution is `exp (-iθ σ₃)`. -/
theorem piiHom_trivial : (piiHomRHP 0 0 0 s).IsSolution (piiGauge s) where
  differentiableOn := fun w _ ↦ (hasDerivAt_piiGauge w).differentiableAt.differentiableWithinAt
  hasJump k z _ _ := by
    have h1 : Continuous (piiGauge s) :=
      (show Differentiable ℂ (piiGauge s) from fun w ↦
        (hasDerivAt_piiGauge w).differentiableAt).continuous
    have h2 : (piiHomRHP 0 0 0 s).jump k z = 1 := by
      change piiStokes 0 0 0 k = 1
      rw [Matrix.one_fin_two]
      fin_cases k <;> rfl
    exact ⟨_, (h1.tendsto z).mono_left nhdsWithin_le_nhds, by
      rw [h2, Matrix.mul_one]; exact (h1.tendsto z).mono_left nhdsWithin_le_nhds⟩
  localBehavior := by
    have h1 : Continuous (piiGauge s) :=
      (show Differentiable ℂ (piiGauge s) from fun w ↦
        (hasDerivAt_piiGauge w).differentiableAt).continuous
    exact ((h1.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  isBigO := by
    refine (isBigO_zero _ _).congr_left fun z ↦ ?_
    have hu : IsUnit (piiGauge s z).det := by rw [det_piiGauge]; exact isUnit_one
    change 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * piiGauge s z * (piiGauge s z)⁻¹ - 1
    rw [inv_one, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu, sub_self]

end RiemannHilbert
