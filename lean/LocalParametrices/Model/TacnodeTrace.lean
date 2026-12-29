module

public import LocalParametrices.Model.TacnodeLax

/-!
# Trace identities for the tacnode problem

If `∂_ζ Ψ = P Ψ`, then `P` is conjugate to `Q + E`, where `Q = ∂_ζ R R⁻¹` comes from the right
factor and `ζ² E → -Ψ₁`. This gives the traces of the powers of `P` up to the first correction.

* `IsSolutionFamily.exists_conj`: the conjugation, for any Lax problem.
* `IsTacFamily.trace_two`: `tr (Ψ₁ L) = tr (Q₀ Q₁)`, from `tr U²`.
* `IsTacFamily.trace_four`: the value of `tr U₀⁴`, from `tr U⁴`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

section General

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Finite ι] {R : ℂ → ModelRHP n ι}
  {D : JumpData n ι} {J : ι → Matrix n n ℂ} {U : Set ℂ} {Q Q' : ℂ → ℂ → Matrix n n ℂ} {N : ℕ}
  {Ψ : ℂ → ℂ → Matrix n n ℂ} {c : ℕ → ℂ → Matrix n n ℂ} {s : ℂ}

/-- The matrix `P` of the equation in `z` is conjugate to `Q + E` with `z² E → -Ψ₁`. -/
theorem IsSolutionFamily.exists_conj (h : IsSolutionFamily R D U (N + 3) Ψ c)
    (hR : IsLaxProblem R D J U Q Q') (hs : s ∈ U) {P : ℂ → Matrix n n ℂ}
    (hP : ∀ z ∈ D.contourᶜ, HasDerivAt (Ψ s) (P z * Ψ s z) z) :
    ∃ e : ℂ → Matrix n n ℂ, Tendsto e (cobounded ℂ ⊓ 𝓟 D.contourᶜ) (𝓝 (-c 1 s)) ∧
      ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, ∃ g : Matrix n n ℂ, IsUnit g.det ∧
        P z * g = g * (Q s z + (z ^ 2)⁻¹ • e z) := by
  have hl : cobounded ℂ ⊓ 𝓟 D.contourᶜ ≤ cobounded ℂ := inf_le_left
  set l := cobounded ℂ ⊓ 𝓟 D.contourᶜ with hldef
  set G := fun z ↦ Ψ s z * ((R s).rightFactor z)⁻¹ with hG
  have hG1 : Tendsto G l (𝓝 1) := h.tendsto_one hR hs
  have hdet : ∀ᶠ z in l, (G z).det = 1 := by
    filter_upwards [hR.det_rightFactor, mem_inf_of_right (mem_principal_self _)] with z h2 h3
    rw [hG, Matrix.det_mul, h.det_eq_one hR hs z h3, Matrix.det_nonsing_inv, h2 s hs,
      Ring.inverse_one, one_mul]
  have hGi : Tendsto (fun z ↦ (G z)⁻¹) l (𝓝 1) := by
    have h1 : Tendsto (fun z ↦ (G z).adjugate) l (𝓝 1) := by
      have h1 := (ModelRHP.differentiable_adjugate.continuous.tendsto _).comp hG1
      rwa [Matrix.adjugate_one] at h1
    refine h1.congr' ?_
    filter_upwards [hdet] with z e
    rw [Matrix.inv_def, e, Ring.inverse_one, one_smul]
  have hG' : Tendsto (fun z ↦ z ^ 2 • deriv G z) l (𝓝 (-c 1 s)) := by
    have h1 := HasExpansion.tendsto_pow_smul hl (m := 2)
      ((h.expansion_z hR hs).mono (N' := 3) (by omega) hl) (by intro k hk; match k with
        | 0 => rfl
        | 1 => simp [derivCoeff])
    have e : derivCoeff (fun k ↦ c k s) 2 = -c 1 s := by simp [derivCoeff]
    rwa [e] at h1
  refine ⟨fun z ↦ (G z)⁻¹ * (z ^ 2 • deriv G z), by simpa using hGi.mul hG', ?_⟩
  filter_upwards [hR.hasDerivAt, hR.det_rightFactor, mem_inf_of_right (mem_principal_self _), hdet,
    (eventually_ne_cobounded (0 : ℂ)).filter_mono hl] with z h1 h2 hz e h0
  have hu : IsUnit (G z).det := by rw [e]; exact isUnit_one
  refine ⟨G z, hu, ?_⟩
  have h3 : deriv G z = P z * G z - G z * Q s z :=
    (hasDerivAt_mul_inv (hP z hz) (h1 s hs) (h2 s hs)).deriv
  rw [Matrix.mul_add, ← Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 h0), one_smul,
    ← Matrix.mul_assoc (G z) (G z)⁻¹, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, h3]
  abel

theorem trace_mul_self_of_conj {P S g : Matrix n n ℂ} (hg : IsUnit g.det) (h : P * g = g * S) :
    (P * P).trace = (S * S).trace ∧ (P * P * (P * P)).trace = (S * S * (S * S)).trace := by
  have key : ∀ {X Y : Matrix n n ℂ}, X * g = g * Y → X.trace = Y.trace := fun {X Y} h ↦ by
    rw [show X = g * Y * g⁻¹ by rw [← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hg,
      Matrix.mul_one], Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hg,
      Matrix.one_mul]
  have h2 : P * P * g = g * (S * S) := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  exact ⟨key h2, key (by rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h2, Matrix.mul_assoc])⟩

omit [DecidableEq n] in
theorem trace_add_mul_self (A F : Matrix n n ℂ) : ((A + F) * (A + F)).trace =
    (A * A).trace + 2 * (F * A).trace + (F * F).trace := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_mul_comm A F]
  ring

omit [DecidableEq n] in
theorem trace_add_pow_four (A E : Matrix n n ℂ) :
    ((A + E) * (A + E) * ((A + E) * (A + E))).trace = (A * A * (A * A)).trace +
      4 * (E * (A * (A * A))).trace + 2 * (E * E * (A * A)).trace +
        ((A * E + E * A + E * E) * (A * E + E * A + E * E)).trace := by
  have h1 : (A + E) * (A + E) = A * A + (A * E + E * A + E * E) := by noncomm_ring
  have h2 : (A * E * (A * A)).trace = (E * (A * (A * A))).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h1, trace_add_mul_self, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
    h2, Matrix.mul_assoc E A]
  ring

end General

variable {φ₁ φ₂ r₁ r₂ : ℝ} {s₁ s₂ τ g₁ g₂ g₃ : ℂ → ℂ} {t : ℂ} {U : Set ℂ} {N : ℕ}
  {Ψ : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ} {C : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ}

theorem tacL_mul_self : tacL r₁ r₂ * tacL r₁ r₂ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tacL]

/-- `ζ⁻¹ Q²`, if `L² = 0`. -/
theorem laurent_sq {m : Type*} [Fintype m] {L A B : Matrix m m ℂ} (hL : L * L = 0)
    {z : ℂ} (hz : z ≠ 0) : (z • L + A + z⁻¹ • B) * (z • L + A + z⁻¹ • B) =
      z • (L * A + A * L) + (A * A + (L * B + B * L)) + z⁻¹ • (A * B + B * A) +
        (z⁻¹ * z⁻¹) • (B * B) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
    hL, smul_zero, mul_inv_cancel₀ hz, inv_mul_cancel₀ hz, one_smul]
  abel

/-- The traces of the square and of the fourth power of `P z`, if it is conjugate to
`z L + A + z⁻¹ B + z⁻² e` with `e → -M`. -/
theorem tendsto_trace_laurent {m : Type*} [Fintype m] [DecidableEq m] {F : Filter ℂ}
    (hl : F ≤ cobounded ℂ) {L A B M : Matrix m m ℂ} {P : ℂ → Matrix m m ℂ} (hL2 : L * L = 0)
    {e : ℂ → Matrix m m ℂ}
    (he : Tendsto e F (𝓝 (-M))) (hcj : ∀ᶠ z in F, ∃ g : Matrix m m ℂ, IsUnit g.det ∧
      P z * g = g * ((z • L + A + z⁻¹ • B) + (z ^ 2)⁻¹ • e z)) :
    Tendsto (fun z : ℂ ↦ z * ((P z * P z).trace -
        ((z • L + A + z⁻¹ • B) * (z • L + A + z⁻¹ • B)).trace)) F (𝓝 (-2 * (M * L).trace)) ∧
    Tendsto (fun z : ℂ ↦ (P z * P z * (P z * P z)).trace -
        ((z • L + A + z⁻¹ • B) * (z • L + A + z⁻¹ • B) *
          ((z • L + A + z⁻¹ • B) * (z • L + A + z⁻¹ • B))).trace) F
      (𝓝 (-4 * (M * (L * (L * A + A * L))).trace)) := by
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) F (𝓝 0) := tendsto_inv₀_cobounded.mono_left hl
  have h0 : ∀ᶠ z in F, z ≠ 0 := (eventually_ne_cobounded (0 : ℂ)).filter_mono hl
  have hz1 : Tendsto (fun z : ℂ ↦ z⁻¹ * z⁻¹) F (𝓝 0) := by simpa using hinv.mul hinv
  have hz2 : Tendsto (fun z : ℂ ↦ z⁻¹ * z⁻¹ * z⁻¹) F (𝓝 0) := by simpa using hz1.mul hinv
  have hsm : ∀ {a : ℂ → ℂ} (X : Matrix m m ℂ), Tendsto a F (𝓝 0) →
      Tendsto (fun z ↦ a z • X) F (𝓝 0) := fun {a} X ha ↦ by
    have h1 := ha.smul (tendsto_const_nhds (x := X))
    rwa [zero_smul] at h1
  have hq : Tendsto (fun z : ℂ ↦ L + z⁻¹ • A + (z⁻¹ * z⁻¹) • B) F (𝓝 L) := by
    have h1 := (tendsto_const_nhds (x := L)).add ((hsm A hinv).add (hsm B hz1))
    rw [add_zero, add_zero] at h1
    exact h1.congr fun z ↦ (add_assoc _ _ _).symm
  have hq2 : Tendsto (fun z : ℂ ↦ (L * A + A * L) + z⁻¹ • (A * A + (L * B + B * L)) +
      (z⁻¹ * z⁻¹) • (A * B + B * A) + (z⁻¹ * z⁻¹ * z⁻¹) • (B * B)) F (𝓝 (L * A + A * L)) := by
    have h1 := (tendsto_const_nhds (x := L * A + A * L)).add
      ((hsm (A * A + (L * B + B * L)) hinv).add ((hsm (A * B + B * A) hz1).add (hsm (B * B) hz2)))
    rw [add_zero, add_zero, add_zero] at h1
    exact h1.congr fun z ↦ by simp only [add_assoc]
  set q := fun z : ℂ ↦ L + z⁻¹ • A + (z⁻¹ * z⁻¹) • B with hqd
  set q2 := fun z : ℂ ↦ (L * A + A * L) + z⁻¹ • (A * A + (L * B + B * L)) +
      (z⁻¹ * z⁻¹) • (A * B + B * A) + (z⁻¹ * z⁻¹ * z⁻¹) • (B * B) with hq2d
  have htr : Continuous (Matrix.trace : Matrix m m ℂ → ℂ) := continuous_id.matrix_trace
  have hQ : ∀ {z : ℂ}, z ≠ 0 → z • L + A + z⁻¹ • B = z • q z ∧
      (z • L + A + z⁻¹ • B) * (z • L + A + z⁻¹ • B) = z • q2 z := by
    intro z hz
    constructor
    · simp only [hqd, smul_add, smul_smul, mul_inv_cancel₀ hz, one_smul, ← mul_assoc, one_mul]
    · rw [laurent_sq hL2 hz]
      simp only [hq2d, smul_add, smul_smul, mul_inv_cancel₀ hz, one_smul, ← mul_assoc, one_mul]
  constructor
  · have h1 : Tendsto (fun z ↦ 2 * (e z * q z).trace + (z⁻¹ * z⁻¹ * z⁻¹) * (e z * e z).trace) F
        (𝓝 (2 * (-M * L).trace + 0 * 0 * 0 * (-M * -M).trace)) :=
      (((htr.tendsto _).comp (he.mul hq)).const_mul 2).add
        (((hinv.mul hinv).mul hinv).mul ((htr.tendsto _).comp (he.mul he)))
    rw [show 2 * (-M * L).trace + 0 * 0 * 0 * (-M * -M).trace =
      -2 * (M * L).trace by rw [Matrix.neg_mul, Matrix.trace_neg]; ring] at h1
    refine h1.congr' ?_
    filter_upwards [hcj, h0] with z ⟨g, hg, h2⟩ hz
    rw [(trace_mul_self_of_conj hg h2).1, trace_add_mul_self, (hQ hz).1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    field_simp
    ring
  · have hf : Tendsto (fun z ↦ q z * e z + e z * q z + (z⁻¹ * z⁻¹ * z⁻¹) • (e z * e z)) F
        (𝓝 (L * -M + -M * L + (0 * 0 * 0 : ℂ) • (-M * -M))) :=
      ((hq.mul he).add (he.mul hq)).add (((hinv.mul hinv).mul hinv).smul (he.mul he))
    set f := fun z ↦ q z * e z + e z * q z + (z⁻¹ * z⁻¹ * z⁻¹) • (e z * e z) with hfd
    have h1 := ((((htr.tendsto _).comp (he.mul (hq.mul hq2))).const_mul 4).add
      ((((hinv.mul hinv).mul hinv).const_mul 2).mul
        ((htr.tendsto _).comp ((he.mul he).mul hq2)))).add
      ((hinv.mul hinv).mul ((htr.tendsto _).comp (hf.mul hf)))
    simp only [mul_zero, zero_mul, add_zero, Matrix.neg_mul, Matrix.trace_neg, mul_neg] at h1
    rw [← neg_mul, neg_zero, neg_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hcj, h0] with z ⟨g, hg, h2⟩ hz
    have e1 : (z • L + A + z⁻¹ • B) * ((z ^ 2)⁻¹ • e z) + (z ^ 2)⁻¹ • e z * (z • L + A + z⁻¹ • B) +
        (z ^ 2)⁻¹ • e z * (z ^ 2)⁻¹ • e z = z⁻¹ • f z := by
      rw [(hQ hz).1]
      simp only [hfd, Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
    rw [(trace_mul_self_of_conj hg h2).2, trace_add_pow_four, e1, (hQ hz).2]
    nth_rw 1 [(hQ hz).1]
    simp only [Function.comp_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
    field_simp
    ring

namespace IsTacFamily

/-- The traces of the powers of `U`, up to the first correction. -/
theorem tendsto_trace (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) {L W A B : Matrix _ _ ℂ}
    (hL : L = tacL r₁ r₂) (hW : W = tacU₀ r₁ r₂ s₁ s₂ τ C t) (hA : A = tacA r₁ r₂ s₁ s₂ τ t)
    (hB : B = tacQ₁ (s₁ t) (s₂ t)) :
    Tendsto (fun z : ℂ ↦ z * (((z • L + W) * (z • L + W)).trace -
        ((z • L + A + z⁻¹ • B) * (z • L + A + z⁻¹ • B)).trace))
      (cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ) (𝓝 (-2 * (C 1 t * L).trace)) ∧
    Tendsto (fun z : ℂ ↦ ((z • L + W) * (z • L + W) * ((z • L + W) * (z • L + W))).trace -
        ((z • L + A + z⁻¹ • B) * (z • L + A + z⁻¹ • B) *
          ((z • L + A + z⁻¹ • B) * (z • L + A + z⁻¹ • B))).trace)
      (cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ)
      (𝓝 (-4 * (C 1 t * (L * (L * A + A * L))).trace)) := by
  obtain ⟨e, he, hconj⟩ := IsSolutionFamily.exists_conj h hD.isLaxProblem ht (lax_z h hD ht)
  refine tendsto_trace_laurent (P := fun z ↦ z • L + W) inf_le_left
    (by rw [hL, tacL_mul_self]) he ?_
  filter_upwards [hconj, (eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left]
    with z ⟨g, hg, h1⟩ hz
  refine ⟨g, hg, ?_⟩
  rw [tacQ_laurent hz] at h1
  rw [hL, hW, hA, hB]
  exact h1

/-- **The first trace identity.** -/
theorem trace_two (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) :
    (tacA r₁ r₂ s₁ s₂ τ t * tacQ₁ (s₁ t) (s₂ t)).trace = (C 1 t * tacL r₁ r₂).trace := by
  have h1 := (tendsto_trace h hD ht rfl rfl rfl rfl).1
  have := hD.isLaxProblem.neBot ht
  have hL2 := tacL_mul_self (r₁ := r₁) (r₂ := r₂)
  set L := tacL r₁ r₂
  set W := tacU₀ r₁ r₂ s₁ s₂ τ C t
  set A := tacA r₁ r₂ s₁ s₂ τ t
  set B := tacQ₁ (s₁ t) (s₂ t)
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ) (𝓝 0) :=
    tendsto_inv₀_cobounded.mono_left inf_le_left
  have h2 := h1.add (hinv.mul_const (B * B).trace)
  rw [zero_mul, add_zero] at h2
  have h3 := (coeff_of_tendsto inf_le_left 2 (coeffs [-2 * (A * B).trace,
    (W * W).trace - (A * A).trace - 2 * (L * B).trace,
    2 * (L * W).trace - 2 * (L * A).trace]) (h2.congr' ?_)).1
  · simp only [coeffs_zero] at h3
    linear_combination (-1 / 2) * h3
  · filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
    have e1 := laurent_sq (A := W) (B := 0) hL2 hz
    simp only [smul_zero, add_zero, Matrix.mul_zero, Matrix.zero_mul] at e1
    rw [laurent_sq hL2 hz, e1]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm W L,
      Matrix.trace_mul_comm A L, Matrix.trace_mul_comm B L, Matrix.trace_mul_comm B A,
      Finset.sum_range_succ, Finset.sum_range_zero, coeffs, List.getD]
    simp
    field_simp
    ring

/-- **The second trace identity.** -/
theorem trace_four (h : IsTacFamily φ₁ φ₂ r₁ r₂ s₁ s₂ τ U (N + 3) Ψ C)
    (hD : IsTacCurve φ₁ φ₂ r₁ r₂ s₁ s₂ τ g₁ g₂ g₃ U) (ht : t ∈ U) {L W A B : Matrix _ _ ℂ}
    (hL : L = tacL r₁ r₂) (hW : W = tacU₀ r₁ r₂ s₁ s₂ τ C t) (hA : A = tacA r₁ r₂ s₁ s₂ τ t)
    (hB : B = tacQ₁ (s₁ t) (s₂ t)) :
    (W * W * (W * W)).trace = ((A * A + (L * B + B * L)) * (A * A + (L * B + B * L))).trace +
      2 * ((L * A + A * L) * (A * B + B * A)).trace -
        4 * (C 1 t * (L * (L * A + A * L))).trace := by
  have h1 := (tendsto_trace h hD ht hL hW hA hB).2
  have := hD.isLaxProblem.neBot ht
  have hL2 : L * L = 0 := by rw [hL, tacL_mul_self]
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ) (𝓝 0) :=
    tendsto_inv₀_cobounded.mono_left inf_le_left
  have e1 : ∀ {z : ℂ}, z ≠ 0 → (z • L + W) * (z • L + W) = z • (L * W + W * L) + W * W := by
    intro z hz
    have e1 := laurent_sq (A := W) (B := 0) hL2 hz
    simpa only [smul_zero, add_zero, Matrix.mul_zero, Matrix.zero_mul] using e1
  have e2 := fun {z : ℂ} (hz : z ≠ 0) ↦ laurent_sq (A := A) (B := B) hL2 hz
  generalize L * W + W * L = KW at *
  generalize L * A + A * L = K at *
  generalize A * A + (L * B + B * L) = N₀ at *
  generalize A * B + B * A = N₁ at *
  generalize B * B = N₂ at *
  generalize W * W = W₂ at *
  have h2 := h1.add (((hinv.mul_const (2 * (K * N₂).trace + 2 * (N₀ * N₁).trace)).add
    ((hinv.mul hinv).mul_const ((N₁ * N₁).trace + 2 * (N₀ * N₂).trace))).add
    ((((hinv.mul hinv).mul hinv).mul_const (2 * (N₁ * N₂).trace)).add
      (((hinv.mul hinv).mul (hinv.mul hinv)).mul_const (N₂ * N₂).trace)))
  simp only [zero_mul, add_zero] at h2
  have h3 := (coeff_of_tendsto inf_le_left 2 (coeffs [(W₂ * W₂).trace - (N₀ * N₀).trace -
    2 * (K * N₁).trace, 2 * (KW * W₂).trace - 2 * (K * N₀).trace,
    (KW * KW).trace - (K * K).trace]) (h2.congr' ?_)).1
  · simp only [coeffs_zero] at h3
    linear_combination h3
  · filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
    rw [e2 hz, e1 hz]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm W₂ KW, Matrix.trace_mul_comm N₀ K,
      Matrix.trace_mul_comm N₁ K, Matrix.trace_mul_comm N₂ K, Matrix.trace_mul_comm N₁ N₀,
      Matrix.trace_mul_comm N₂ N₀, Matrix.trace_mul_comm N₂ N₁,
      Finset.sum_range_succ, Finset.sum_range_zero, coeffs, List.getD]
    simp
    field_simp
    ring

end IsTacFamily

end RiemannHilbert
