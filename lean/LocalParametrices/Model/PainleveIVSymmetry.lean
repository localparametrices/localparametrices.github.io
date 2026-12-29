module

public import LocalParametrices.Model.PainleveIVLax
public import LocalParametrices.Model.PainleveXXXIVSymmetry

/-!
# Schwarz symmetry of the Painlevé IV model problem

If `s` is real, `κ` and `ν` are imaginary, `c₀ = 0`, `s₅ = conj s₁`, `s₂ = conj s₄` and
`σ₂ conj C₀ σ₂ = D C₀` with a diagonal matrix `D`, then `σ₂ conj (Ψ (conj ξ)) σ₂ = Ψ ξ`
(`piv_schwarz`). Hence `p₂₁ = -conj p₁₂`, `q₂₁ = -conj q₁₂`, `p₁₁` and `z` are imaginary,
`c = -conj b` and `v = -conj u` (`piv_imag`).

The data `pivGlue` of the gluing recipe for the focusing nonlinear Schrödinger equation satisfy all
the conditions (`pivGlue_isData`, `pivGlue_isReal`).
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {q : PIVParam} {s : ℝ}

theorem pauli₂_mul_self : pauli₂ * pauli₂ = 1 := by
  rw [pauli₂, Matrix.mul_fin_two, Matrix.one_fin_two]; simp

theorem pauli₂_map_conj (a b c d : ℂ) :
    pauli₂ * (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₂ =
      !![conj d, -conj c; -conj b, conj a] := by
  rw [map_conj_fin_two, pauli₂, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val', Fin.zero_eta,
    Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination -conj d * I_sq
  · linear_combination conj c * I_sq
  · linear_combination conj b * I_sq
  · linear_combination -conj a * I_sq

private theorem pauli₂_one : pauli₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₂ = 1 := by
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, pauli₂_mul_self]

private theorem pauli₂_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : pauli₂ * (A * B).map conj * pauli₂ =
    pauli₂ * A.map conj * pauli₂ * (pauli₂ * B.map conj * pauli₂) := by
  rw [map_conj_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc pauli₂ pauli₂, pauli₂_mul_self, Matrix.one_mul]

/-- The reality conditions. The chapter has moreover real `s₁, s₂, s₄, s₅`. -/
structure PIVParam.IsReal (q : PIVParam) : Prop where
  s₅ : q.s₅ = conj q.s₁
  s₂ : q.s₂ = conj q.s₄
  κ : conj q.κ = -q.κ
  ν : conj q.ν = -q.ν
  c₀ : q.c₀ = 0
  C₀ : ∃ a d : ℂ, pauli₂ * q.C₀.map conj * pauli₂ = !![a, 0; 0, d] * q.C₀

private theorem conj_ne_pi {ξ : ℂ} (h : arg ξ ≠ π) : arg (conj ξ) = -arg ξ := by
  rw [arg_conj, ite_eq_right h]

theorem piv_conj_mem {ξ : ℂ} (h : ξ ∈ (pivJumpData q).contourᶜ) :
    conj ξ ∈ (pivJumpData q).contourᶜ := by
  rw [millerAngle_isSectorAngles.mem_contour_compl (pivRay q)] at h ⊢
  obtain ⟨h0, h1⟩ := h
  refine ⟨by simpa using h0, fun k ↦ ?_⟩
  rw [conj_ne_pi (h1 4)]
  match k with
  | 0 => exact fun h ↦ h1 3 (neg_injective h)
  | 1 => exact fun h ↦ h1 2 (neg_injective h)
  | 2 => exact fun h ↦ h1 1 (neg_eq_iff_eq_neg.1 h)
  | 3 => exact fun h ↦ h1 0 (neg_eq_iff_eq_neg.1 h)
  | 4 =>
    intro h
    have h3 : -arg ξ = π := h
    linarith [neg_pi_lt_arg ξ]

private theorem piv_mem_slitPlane {ξ : ℂ} (h : ξ ∈ (pivJumpData q).contourᶜ) : ξ ∈ slitPlane :=
  have h1 := (millerAngle_isSectorAngles.mem_contour_compl (pivRay q)).1 h
  mem_slitPlane_iff_arg.2 ⟨h1.2 4, h1.1⟩

/-- The reflection of the five rays. -/
def pivRefl : Fin 5 → Fin 5 := ![3, 2, 1, 0, 4]

theorem pivRay_refl (k : Fin 5) : (Ray.ofAngle (millerAngle (pivRefl k))).dir =
    conj (Ray.ofAngle (millerAngle k)).dir := by
  have h : ∀ x : ℝ, conj (exp (x * I)) = exp ((-x : ℝ) * I) := fun x ↦ by
    rw [← exp_conj]; simp
  rw [Ray.dir_ofAngle, Ray.dir_ofAngle, h]
  match k with
  | 0 => simp [pivRefl, millerAngle]
  | 1 => simp [pivRefl, millerAngle]
  | 2 => simp [pivRefl, millerAngle]
  | 3 => simp [pivRefl, millerAngle]
  | 4 =>
    change exp ((π : ℝ) * I) = exp ((-π : ℝ) * I)
    rw [ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I]; norm_num

private theorem conj_two_pi_I {κ : ℂ} (h : conj κ = -κ) :
    conj (exp (2 * π * I * κ)) = exp (2 * π * I * κ) ∧
      conj (exp (-(2 * π * I * κ))) = exp (-(2 * π * I * κ)) := by
  constructor <;> rw [← exp_conj] <;> simp [h, map_ofNat]

private theorem pivJump_conj (h : q.IsReal) (k : Fin 5) :
    pauli₂ * (q.jump (pivRefl k)).map conj * pauli₂ * q.jump k = 1 := by
  match k with
  | 0 =>
    change pauli₂ * (!![1, q.s₂; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₂ *
      !![1, 0; q.s₄, 1] = 1
    rw [pauli₂_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two, h.s₂]; simp
  | 1 =>
    change pauli₂ * (!![1, 0; q.s₁, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₂ *
      !![1, q.s₅; 0, 1] = 1
    rw [pauli₂_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two, h.s₅]; simp
  | 2 =>
    change pauli₂ * (!![1, q.s₅; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₂ *
      !![1, 0; q.s₁, 1] = 1
    rw [pauli₂_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two, h.s₅]; simp
  | 3 =>
    change pauli₂ * (!![1, 0; q.s₄, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₂ *
      !![1, q.s₂; 0, 1] = 1
    rw [pauli₂_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two, h.s₂]; simp
  | 4 =>
    change pauli₂ * q.J₃.map conj * pauli₂ * q.J₃ = 1
    obtain ⟨h1, h2⟩ := conj_two_pi_I h.κ
    rw [PIVParam.J₃, pauli₂_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two, h1, h2]
    simp [← exp_add]

private theorem pivConn_conj (h : q.IsReal) {a d : ℂ}
    (hC : pauli₂ * q.C₀.map conj * pauli₂ = !![a, 0; 0, d] * q.C₀) (k : Fin 5) :
    pauli₂ * (q.conn (4 - k)).map conj * pauli₂ = !![a, 0; 0, d] * q.conn k := by
  match k with
  | 0 =>
    change pauli₂ * (q.C₀ * !![1, 0; q.s₁, 1] * !![1, q.s₂; 0, 1]).map conj * pauli₂ =
      _ * (q.C₀ * !![1, -q.s₅; 0, 1] * !![1, 0; -q.s₄, 1])
    rw [pauli₂_mul, pauli₂_mul, hC, pauli₂_map_conj, pauli₂_map_conj, h.s₂, h.s₅]
    simp [Matrix.mul_assoc]
  | 1 =>
    change pauli₂ * (q.C₀ * !![1, 0; q.s₁, 1]).map conj * pauli₂ = _ * (q.C₀ * !![1, -q.s₅; 0, 1])
    rw [pauli₂_mul, hC, pauli₂_map_conj, h.s₅]
    simp
  | 2 => exact hC
  | 3 =>
    change pauli₂ * (q.C₀ * !![1, -q.s₅; 0, 1]).map conj * pauli₂ = _ * (q.C₀ * !![1, 0; q.s₁, 1])
    rw [pauli₂_mul, hC, pauli₂_map_conj, h.s₅]
    simp
  | 4 =>
    change pauli₂ * (q.C₀ * !![1, -q.s₅; 0, 1] * !![1, 0; -q.s₄, 1]).map conj * pauli₂ =
      _ * (q.C₀ * !![1, 0; q.s₁, 1] * !![1, q.s₂; 0, 1])
    rw [pauli₂_mul, pauli₂_mul, hC, pauli₂_map_conj, pauli₂_map_conj, h.s₂, h.s₅]
    simp [Matrix.mul_assoc]

/-- Complex conjugation reverses the order of the sectors. -/
theorem millerSector_conj {k : Fin 5} {ξ : ℂ}
    (hk : arg ξ ∈ Ioo (sectorLo millerAngle k) (millerAngle k)) :
    arg (conj ξ) ∈ Ioo (sectorLo millerAngle (4 - k)) (millerAngle (4 - k)) := by
  have hπ := Real.pi_pos
  rw [conj_ne_pi (hk.2.trans_le (millerAngle_isSectorAngles.mem k).2).ne]
  obtain ⟨h1, h2⟩ := hk
  match k with
  | 0 =>
    have h3 : arg ξ < -(3 * π / 4) := h2
    have h4 : -π < arg ξ := h1
    exact ⟨show 3 * π / 4 < _ by linarith, show _ < π by linarith⟩
  | 1 =>
    have h3 : arg ξ < -(π / 4) := h2
    have h4 : -(3 * π / 4) < arg ξ := h1
    exact ⟨show π / 4 < _ by linarith, show _ < 3 * π / 4 by linarith⟩
  | 2 =>
    have h3 : arg ξ < π / 4 := h2
    have h4 : -(π / 4) < arg ξ := h1
    exact ⟨show -(π / 4) < _ by linarith, show _ < π / 4 by linarith⟩
  | 3 =>
    have h3 : arg ξ < 3 * π / 4 := h2
    have h4 : π / 4 < arg ξ := h1
    exact ⟨show -(3 * π / 4) < _ by linarith, show _ < -(π / 4) by linarith⟩
  | 4 =>
    have h3 : arg ξ < π := h2
    have h4 : 3 * π / 4 < arg ξ := h1
    exact ⟨show -π < _ by linarith, show _ < -(3 * π / 4) by linarith⟩

/-- The local form under complex conjugation. -/
private theorem pivLocal_conj (h : q.IsReal) {a d : ℂ}
    (hC : pauli₂ * q.C₀.map conj * pauli₂ = !![a, 0; 0, d] * q.C₀) {ξ : ℂ}
    (hξ : ξ ∈ (pivJumpData q).contourᶜ) :
    pauli₂ * (pivLocal q (conj ξ)).map conj * pauli₂ = !![a, 0; 0, d] * pivLocal q ξ := by
  have hθ := millerAngle_isSectorAngles
  obtain ⟨h0, k, hk⟩ := hθ.exists_sector (pivRay q) hξ
  have hlog : conj (log (conj ξ)) = log ξ := by
    rw [log_conj _ (mem_slitPlane_iff_arg.1 (piv_mem_slitPlane hξ)).1, conj_conj]
  rw [pivLocal, sectorForm_isSectorial hθ _ _ _ _ (by simpa using h0) (millerSector_conj hk),
    sectorForm_isSectorial hθ _ _ k ξ h0 hk, pauli₂_mul, pivConn_conj h hC]
  simp only [logPow]
  rw [h.c₀, pauli₂_map_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  simp only [← exp_conj, map_mul, map_neg, h.ν, hlog, neg_mul, neg_neg, map_zero, zero_mul,
    mul_zero, neg_zero, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

private theorem pivRight_conj (h : conj q.κ = -q.κ) (s : ℝ) {ξ : ℂ} (hξ : ξ ∈ slitPlane) :
    pauli₂ * (pivRight q.κ s (conj ξ)).map conj * pauli₂ = pivRight q.κ s ξ := by
  have h1 := (mem_slitPlane_iff_arg.1 hξ).1
  have h0 := slitPlane_ne_zero hξ
  have hlog : conj (log (conj ξ)) = log ξ := by rw [log_conj _ h1, conj_conj]
  have hp : conj (pivPhase s (conj ξ)) = -pivPhase s ξ := by
    simp only [pivPhase, map_mul, map_div₀, conj_I, map_ofNat, map_add, map_pow, conj_conj,
      conj_ofReal]
    ring
  have e : ∀ {z : ℂ}, z ≠ 0 → pivRight q.κ s z = !![exp (-(q.κ * log z) - pivPhase s z), 0; 0,
      exp (q.κ * log z + pivPhase s z)] := fun hz ↦ by
    rw [pivRight_eq hz, cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hz, ← exp_add, ← exp_add]
    ring_nf
  rw [e h0, e (by simpa using h0), pauli₂_map_conj]
  simp only [← exp_conj, map_add, map_sub, map_neg, map_mul, hp, h, hlog, map_zero, neg_zero]
  ring_nf

/-- **Schwarz symmetry.** -/
theorem piv_schwarz (h : q.IsReal) (hdet : q.C₀.det = 1) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (pivRHP q s).IsSolution Ψ) {ξ : ℂ} (hξ : ξ ∈ (pivJumpData q).contourᶜ) :
    pauli₂ * (Ψ (conj ξ)).map conj * pauli₂ = Ψ ξ := by
  have h1 : (pivRHP q s).IsSolution fun ξ ↦ pauli₂ * (Ψ (conj ξ)).map conj * pauli₂ := by
    have hpl := (pivJumpData q).isPiecewiseLinear (piv_admissible (s := s) hdet).disjoint
    let R' : ModelRHP (Fin 2) (Fin 5) := { pivRHP q s with
      rightFactor := fun z ↦ pauli₂ * (pivRight q.κ s (conj z)).map conj * pauli₂ }
    have key : R'.IsSolution fun ξ ↦ pauli₂ * (Ψ (conj ξ)).map conj * pauli₂ := by
      refine hΨ.comp_conj (R' := R') pivRefl (by decide) (fun k ↦ (map_zero _).symm)
        pivRay_refl (fun z ↦ piv_conj_mem) hpl.isClosed.isOpen_compl pauli₂_mul_self
        (fun k _ ↦ pivJump_conj h k) (fun z ↦ pauli₂_one.symm) (fun z ↦ rfl)
        (fun z ↦ pauli₂_one.symm) rfl ?_
      obtain ⟨H, hH, hH'⟩ := hΨ.localBehavior
      obtain ⟨a, d, hC⟩ := h.C₀
      have ht0 : Tendsto (fun z : ℂ ↦ conj z) (𝓝 0) (𝓝 0) := by
        simpa using continuous_conj.tendsto (0 : ℂ)
      have ht : Tendsto (fun z : ℂ ↦ conj z) (𝓝[(pivJumpData q).contourᶜ] 0)
          (𝓝[(pivJumpData q).contourᶜ] 0) :=
        ht0.inf (tendsto_principal_principal.2 fun z hz ↦ piv_conj_mem hz)
      refine ⟨fun z ↦ pauli₂ * (H (conj z)).map conj * pauli₂ * !![a, 0; 0, d], ?_, ?_⟩
      · filter_upwards [ht0.eventually hH] with z hz
        exact (((differentiableAt_map_conj hz).const_mul _).mul_const _).mul_const _
      · filter_upwards [ht.eventually hH', self_mem_nhdsWithin] with z hz hzΓ
        rw [hz, pauli₂_mul, Matrix.mul_assoc _ _ (pivLocal _ _), pivLocal_conj h hC hzΓ]
    refine ⟨key.differentiableOn, key.hasJump, key.localBehavior, key.isBigO.congr' ?_ .rfl⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    have e : R'.rightFactor z = pivRight q.κ s z := pivRight_conj h.κ s (piv_mem_slitPlane hz)
    rw [e]; rfl
  exact (piv_unique hdet hΨ h1 ξ hξ).symm

variable {U : Set ℂ} {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The coefficients satisfy `σ₂ conj (Ψₖ) σ₂ = Ψₖ`. -/
theorem piv_coeff_conj (h : q.IsReal) (hf : IsPIVFamily q U N Ψ C) (hs : (s : ℂ) ∈ U) {k : ℕ}
    (hk : k < N + 3) : pauli₂ * (C k s).map conj * pauli₂ = C k s := by
  have := hf.isLaxProblem.neBot hs
  have hl : Tendsto (fun z : ℂ ↦ conj z) (cobounded ℂ ⊓ 𝓟 (pivJumpData q).contourᶜ)
      (cobounded ℂ ⊓ 𝓟 (pivJumpData q).contourᶜ) :=
    tendsto_conj_cobounded.inf (tendsto_principal_principal.2 fun z hz ↦ piv_conj_mem hz)
  have h1 := (hf.family.expansion s hs).hasExpansion
  refine (((h1.comp_conj hl).const_mul pauli₂).mul_const pauli₂ |>.congr ?_
    fun _ _ ↦ rfl).unique inf_le_left h1 k hk
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  have e1 := piv_schwarz h hf.isData.det (hf.family.isSolution s hs) hz
  have e2 := pivRight_conj h.κ s (piv_mem_slitPlane hz)
  change pauli₂ * (Ψ s (conj z) * (pivRight q.κ s (conj z))⁻¹).map conj * pauli₂ =
    Ψ s z * (pivRight q.κ s z)⁻¹
  rw [pauli₂_mul, e1, ← e2, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv pauli₂_mul_self, ← map_conj_inv]
  simp only [Matrix.mul_assoc]

/-- The reality of the coefficients: `p₂₁ = -conj p₁₂`, `q₂₁ = -conj q₁₂`, `p₁₁` and `z` are
imaginary, `c = -conj b` and `v = -conj u`. -/
theorem piv_imag (h : q.IsReal) (hf : IsPIVFamily q U N Ψ C) (hs : (s : ℂ) ∈ U) :
    C 1 s 1 0 = -conj (C 1 s 0 1) ∧ C 2 s 1 0 = -conj (C 2 s 0 1) ∧
      conj (C 1 s 0 0) = -C 1 s 0 0 ∧ conj (pivz q.κ C s) = -pivz q.κ C s ∧
      pivc C s = -conj (pivb C s) ∧ pivv C s = -conj (pivu C s) := by
  have key : ∀ k < 3, C k s 1 0 = -conj (C k s 0 1) ∧ conj (C k s 0 0) = C k s 1 1 := by
    intro k hk
    have h1 := piv_coeff_conj h hf hs (k := k) (by omega)
    rw [Matrix.eta_fin_two (C k s), pauli₂_map_conj] at h1
    have h2 := fun i j ↦ congrFun (congrFun h1 i) j
    exact ⟨(h2 1 0).symm, h2 1 1⟩
  obtain ⟨a1, a2⟩ := key 1 (by norm_num)
  obtain ⟨b1, -⟩ := key 2 (by norm_num)
  rw [hf.coeff_trace hs] at a2
  refine ⟨a1, b1, a2, ?_, ?_, ?_⟩
  · simp only [pivz, a1, map_sub, map_neg, map_mul, h.κ, conj_I, map_ofNat, conj_conj]
    ring
  · simp only [pivb, pivc, a1, map_mul, conj_I, map_ofNat]
    ring
  · simp only [pivu, pivv, a1, b1, a2, map_mul, map_add, conj_I, map_ofNat, conj_ofReal]
    ring

/-! ### The data of the gluing recipe -/

/-- `D_R = cosh a + cos (2θ) sinh a`, where `a = 2π μ / ζ`. -/
noncomputable def pivGlueD (θ a : ℝ) : ℝ := Real.cosh a + Real.cos (2 * θ) * Real.sinh a

/-- `m = -sin (2θ) sinh a`. -/
noncomputable def pivGlueM (θ a : ℝ) : ℝ := -(Real.sin (2 * θ) * Real.sinh a)

/-- The data `s₁ = s₅ = m`, `s₂ = s₄ = 0`, `κ = i log D_R / (2π)`, `ν = -i μ / ζ`, `c₀ = 0` and
`C₀ = G(θ) L_R⁻¹ D_R ^ (σ₃ / 2)`, with `a = 2π μ / ζ`. -/
noncomputable def pivGlue (θ a : ℝ) : PIVParam where
  s₁ := pivGlueM θ a
  s₂ := 0
  s₄ := 0
  s₅ := pivGlueM θ a
  κ := I / (2 * π) * Real.log (pivGlueD θ a)
  ν := -(I * a / (2 * π))
  c₀ := 0
  C₀ := !![((Real.cos θ : ℝ) : ℂ), (Real.sin θ : ℝ); (-Real.sin θ : ℝ), (Real.cos θ : ℝ)] *
    !![(1 : ℂ), 0; (-(pivGlueM θ a / pivGlueD θ a) : ℝ), 1] *
    !![((√(pivGlueD θ a) : ℝ) : ℂ), 0; 0, ((√(pivGlueD θ a))⁻¹ : ℝ)]

variable (θ a : ℝ)

private theorem pivGlue_rel :
    pivGlueD θ a * Real.cos θ - Real.sin θ * pivGlueM θ a = Real.cos θ * Real.exp a ∧
      pivGlueD θ a * Real.sin θ + Real.cos θ * pivGlueM θ a = Real.sin θ * Real.exp (-a) ∧
      pivGlueD θ a = Real.cos θ ^ 2 * Real.exp a + Real.sin θ ^ 2 * Real.exp (-a) := by
  have h1 := Real.sin_sq_add_cos_sq θ
  rw [← Real.cosh_add_sinh, ← Real.cosh_sub_sinh, pivGlueD, pivGlueM, Real.cos_two_mul,
    Real.sin_two_mul]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (2 * Real.cos θ * Real.sinh a) * h1
  · ring
  · linear_combination -(Real.cosh a - Real.sinh a) * h1

theorem pivGlueD_pos : 0 < pivGlueD θ a := by
  rw [(pivGlue_rel θ a).2.2]
  have h1 := Real.sin_sq_add_cos_sq θ
  rcases eq_or_ne (Real.cos θ) 0 with h | h
  · rw [h] at h1 ⊢
    have : Real.sin θ ^ 2 = 1 := by linear_combination h1
    rw [this]; positivity
  · positivity

private theorem pivGlue_C₀ : (pivGlue θ a).C₀ =
    !![((Real.cos θ * Real.exp a / √(pivGlueD θ a) : ℝ) : ℂ), (Real.sin θ / √(pivGlueD θ a) : ℝ);
      (-(Real.sin θ * Real.exp (-a) / √(pivGlueD θ a)) : ℝ),
      (Real.cos θ / √(pivGlueD θ a) : ℝ)] := by
  have hD := pivGlueD_pos θ a
  obtain ⟨h1, h2, -⟩ := pivGlue_rel θ a
  have hr : √(pivGlueD θ a) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have hr2 := Real.sq_sqrt hD.le
  have e1 : (Real.cos θ - Real.sin θ * (pivGlueM θ a / pivGlueD θ a)) * √(pivGlueD θ a) =
      Real.cos θ * Real.exp a / √(pivGlueD θ a) := by
    rw [← h1]; field_simp; linear_combination (pivGlueD θ a * Real.cos θ -
      Real.sin θ * pivGlueM θ a) * hr2
  have e2 : (-Real.sin θ - Real.cos θ * (pivGlueM θ a / pivGlueD θ a)) * √(pivGlueD θ a) =
      -(Real.sin θ * Real.exp (-a) / √(pivGlueD θ a)) := by
    rw [← h2]; field_simp; linear_combination -(pivGlueD θ a * Real.sin θ +
      Real.cos θ * pivGlueM θ a) * hr2
  rw [← e1, ← e2, pivGlue, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv, -mul_eq_mul_right_iff] <;> ring

private theorem pivGlue_exp : exp (2 * π * I * (pivGlue θ a).κ) = ((pivGlueD θ a)⁻¹ : ℝ) ∧
    exp (-(2 * π * I * (pivGlue θ a).κ)) = pivGlueD θ a := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h : 2 * π * I * (pivGlue θ a).κ = ((-Real.log (pivGlueD θ a) : ℝ) : ℂ) := by
    change 2 * π * I * (I / (2 * π) * Real.log (pivGlueD θ a)) = _
    push_cast; field_simp; linear_combination (Real.log (pivGlueD θ a) : ℂ) * I_sq
  rw [h, ← ofReal_neg, ← ofReal_exp, ← ofReal_exp, neg_neg, Real.exp_neg,
    Real.exp_log (pivGlueD_pos θ a)]
  exact ⟨rfl, rfl⟩

theorem pivGlue_isReal : (pivGlue θ a).IsReal where
  s₅ := (conj_ofReal _).symm
  s₂ := (map_zero _).symm
  κ := by simp [pivGlue, map_ofNat, neg_div]
  ν := by simp [pivGlue, map_ofNat, neg_div]
  c₀ := rfl
  C₀ := by
    refine ⟨(Real.exp (-a) : ℝ), (Real.exp a : ℝ), ?_⟩
    have h : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    rw [pivGlue_C₀, pauli₂_map_conj, Matrix.mul_fin_two]
    simp only [conj_ofReal, ← ofReal_neg, ← ofReal_mul, zero_mul, add_zero, zero_add, neg_neg]
    congr 5
    · linear_combination -(Real.cos θ / √(pivGlueD θ a)) * h
    · ring
    · linear_combination (Real.sin θ / √(pivGlueD θ a)) * h
    · ring_nf

theorem pivGlue_isData : (pivGlue θ a).IsData where
  det := by
    have hr2 := Real.sq_sqrt (pivGlueD_pos θ a).le
    have hr : √(pivGlueD θ a) ≠ 0 := (Real.sqrt_pos.2 (pivGlueD_pos θ a)).ne'
    have h := (pivGlue_rel θ a).2.2
    rw [pivGlue_C₀, Matrix.det_fin_two_of]
    norm_cast
    field_simp
    linear_combination -h - hr2
  log := .inl rfl
  «conj» := by
    have hD := (pivGlueD_pos θ a).ne'
    have hr : √(pivGlueD θ a) ≠ 0 := (Real.sqrt_pos.2 (pivGlueD_pos θ a)).ne'
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    obtain ⟨h1, h2, -⟩ := pivGlue_rel θ a
    have hE : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have hc : (pivGlue θ a).c₀ = 0 := rfl
    have hm : logMonodromy (pivGlue θ a).ν 0 =
        !![((Real.exp (-a) : ℝ) : ℂ), 0; 0, (Real.exp a : ℝ)] := by
      have e : 2 * π * I * (pivGlue θ a).ν = a := by
        change 2 * π * I * (-(I * a / (2 * π))) = _
        field_simp; linear_combination -(a : ℂ) * I_sq
      rw [logMonodromy_zero, e]; push_cast; rfl
    obtain ⟨t1, t2⟩ := pivGlue_exp θ a
    have hs₂ : (pivGlue θ a).s₂ = 0 := rfl
    have hs₄ : (pivGlue θ a).s₄ = 0 := rfl
    have hs₁ : (pivGlue θ a).s₁ = pivGlueM θ a := rfl
    have hs₅ : (pivGlue θ a).s₅ = pivGlueM θ a := rfl
    rw [pivCyclic_eq, hc, hm, pivGlue_C₀, t1, t2, hs₂, hs₄, hs₁, hs₅, Matrix.mul_fin_two,
      Matrix.mul_fin_two]
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, ← ofReal_mul, ← ofReal_add]
    congr 5
    · field_simp; linear_combination (Real.cos θ * pivGlueD θ a) * hE + h1
    · field_simp; linear_combination -pivGlueD θ a * h2 + pivGlueM θ a * h1
    · field_simp; linear_combination -pivGlueD θ a * Real.sin θ * hE - h2
    · refine congrArg ofReal ?_
      field_simp; linear_combination -pivGlueD θ a * h1 - pivGlueM θ a * h2

end RiemannHilbert
