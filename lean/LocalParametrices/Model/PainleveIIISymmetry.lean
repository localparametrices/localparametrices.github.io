module

public import LocalParametrices.Model.PainleveIIIEquation
public import LocalParametrices.Model.SqrtSymmetry

/-!
# Uniqueness and Schwarz symmetry for the hard-edge Painlevé III parametrix

* `piii_unique`, `piii_det_eq_one`: uniqueness and `det Ψ = 1`, for every `s` and all matrices `E k`
  with determinant one.
* `IsPIIIReflection`: the condition `σ₃ conj (E k') σ₃ = -E k` on the matrices in reflected sectors.
  Both choices of `Model/PainleveIII.lean` satisfy it.
* `piii_schwarz`: `σ₃ conj (Ψ (conj ζ)) σ₃ = Ψ ζ` for real `α`, `β` and `s`.
* `piii_real`: `y` is real.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {α β s : ℂ} {E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}

/-- **Uniqueness.** -/
theorem piii_unique (hE : ∀ k, (E k).det = 1) {Ψ Ψ' : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (piiiRHP α β E s).IsSolution Ψ) (h' : (piiiRHP α β E s).IsSolution Ψ') :
    ∀ ζ ∈ (piiiJumpData α).contourᶜ, Ψ ζ = Ψ' ζ :=
  (piii_admissible hE s).unique h h'

/-- **Determinant one.** -/
theorem piii_det_eq_one (hE : ∀ k, (E k).det = 1) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (piiiRHP α β E s).IsSolution Ψ) : ∀ ζ ∈ (piiiJumpData α).contourᶜ, (Ψ ζ).det = 1 :=
  (piii_admissible hE s).det_eq_one h

/-- The symmetry of the matrices `E k`. -/
def IsPIIIReflection (E : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ k, pauli₃ * (E (![2, 1, 0] k)).map conj * pauli₃ = -E k

theorem conj_exp_real (hα : conj α = α) : conj (exp (I * π * α)) = exp (-(I * π * α)) := by
  rw [← exp_conj, map_mul, map_mul, conj_I, conj_ofReal, hα]; congr 1; ring

theorem conj_exp_real' (hα : conj α = α) : conj (exp (-(I * π * α))) = exp (I * π * α) := by
  rw [← conj_exp_real hα, conj_conj]

theorem piiiJump_reflection (hα : conj α = α) :
    IsSqrtReflection (n := 1) piiiAngle (piiiJump α) ![1, 0, 2] := by
  have h1 := conj_exp_real hα
  have h2 := conj_exp_real' hα
  refine ⟨fun j ↦ ?_, rfl, fun k ↦ ?_⟩
  · fin_cases j
    · exact (neg_neg _).symm
    · rfl
  · fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [piiiJump, pauli₃_map_conj, h1, h2]

/-- Both choices of the matrices `E k` are symmetric. -/
theorem isPIIIReflection_conn (hα : conj α = α) {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : pauli₃ * S.map conj * pauli₃ = -S) : IsPIIIReflection (piiiConn α S) := by
  have key : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, pauli₃ * X.map conj * pauli₃ = Y →
      pauli₃ * (S * X).map conj * pauli₃ = -(S * Y) := fun X Y hXY ↦ by
    have e : pauli₃ * (S * X).map conj * pauli₃ =
        (pauli₃ * S.map conj * pauli₃) * (pauli₃ * X.map conj * pauli₃) := by
      rw [map_conj_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc pauli₃ pauli₃, pauli₃_mul_self, Matrix.one_mul]
    rw [e, hS, hXY, Matrix.neg_mul]
  have e0 : (piiiJump α 0)⁻¹ = !![1, 0; exp (-(I * π * α)), 1] := by
    change (!![1, 0; -exp (-(I * π * α)), 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = _
    rw [lower_inv, neg_neg]
  intro k
  fin_cases k
  · refine key _ _ ?_
    rw [e0]
    change pauli₃ * (!![1, 0; -exp (I * π * α), 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * _ = _
    rw [pauli₃_map_conj]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conj_exp_real hα]
  · exact hS
  · refine key _ _ ?_
    rw [e0, pauli₃_map_conj]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [piiiJump, conj_exp_real' hα]

theorem isPIIIReflection_neg (hα : conj α = α) :
    IsPIIIReflection (piiiConn α !![0, 1; -1, 0]) := by
  refine isPIIIReflection_conn hα ?_
  rw [pauli₃_map_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem isPIIIReflection_self (hα : conj α = α) :
    IsPIIIReflection (piiiConn α !![exp (I * π * α) - exp (-(I * π * α)), 1; -1, 0]) := by
  refine isPIIIReflection_conn hα ?_
  rw [pauli₃_map_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conj_exp_real hα, conj_exp_real' hα]

theorem piii_conj_mem (hα : conj α = α) {ζ : ℂ} (hζ : ζ ∈ (piiiJumpData α).contourᶜ) :
    conj ζ ∈ (piiiJumpData α).contourᶜ :=
  sqrt_conj_mem piiiAngle_sector (piiiJump_reflection hα) hζ

/-- The symmetry of the local form. -/
theorem piiiForm_conj (hβ : conj β = β) (hs : conj s = s) (hE : IsPIIIReflection E) {ζ : ℂ}
    (hζ : ζ ∈ (piiiJumpData α).contourᶜ) :
    pauli₃ * (piiiForm β E s (conj ζ)).map conj * pauli₃ = -piiiForm β E s ζ := by
  have hπ := Real.pi_pos
  have harg : arg ζ ≠ π := (mem_slitPlane_iff_arg.1 (piii_mem_slitPlane hζ)).1
  have h2 : arg (conj ζ) = -arg ζ := by rw [arg_conj, ite_eq_right harg]
  obtain ⟨-, k, hk⟩ := piiiAngle_sector.exists_sector (fun _ ↦ rfl) hζ
  have hk' : arg (conj ζ) ∈ Ioo (sectorLo piiiAngle (![2, 1, 0] k)) (piiiAngle (![2, 1, 0] k)) := by
    rw [h2]
    fin_cases k
    · change arg ζ ∈ Ioo (-π) (-(2 * π / 3)) at hk
      change -arg ζ ∈ Ioo (2 * π / 3) π
      constructor <;> linarith [hk.1, hk.2]
    · change arg ζ ∈ Ioo (-(2 * π / 3)) (2 * π / 3) at hk
      change -arg ζ ∈ Ioo (-(2 * π / 3)) (2 * π / 3)
      constructor <;> linarith [hk.1, hk.2]
    · change arg ζ ∈ Ioo (2 * π / 3) π at hk
      change -arg ζ ∈ Ioo (-π) (-(2 * π / 3))
      constructor <;> linarith [hk.1, hk.2]
  rw [piiiForm, essForm, essForm, sectorMat_eq piiiAngle_sector hk,
    sectorMat_eq piiiAngle_sector hk']
  have hG : pauli₃ * (essGauge ![β / 2, -(β / 2)] ![-(s / 2), s / 2] (conj ζ)).map conj * pauli₃ =
      essGauge ![β / 2, -(β / 2)] ![-(s / 2), s / 2] ζ := by
    have hlog : conj (log (conj ζ)) = log ζ := by rw [log_conj _ harg, conj_conj]
    have e : ∀ z, essGauge ![β / 2, -(β / 2)] ![-(s / 2), s / 2] z =
        !![exp (β / 2 * log z + -(s / 2) / z), 0; 0, exp (-(β / 2) * log z + s / 2 / z)] :=
      fun z ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [essGauge]
    have h3 : conj (2 : ℂ) = 2 := map_ofNat _ 2
    rw [e, e, pauli₃_map_conj]
    simp only [← exp_conj, map_add, map_mul, map_neg, map_div₀, hlog, hβ, hs, conj_conj, h3,
      map_zero, neg_zero]
  have e : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, pauli₃ * (X * Y).map conj * pauli₃ =
      (pauli₃ * X.map conj * pauli₃) * (pauli₃ * Y.map conj * pauli₃) := fun X Y ↦ by
    rw [map_conj_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc pauli₃ pauli₃, pauli₃_mul_self, Matrix.one_mul]
  rw [e, hG, hE k, Matrix.mul_neg]

/-- **Schwarz symmetry.** -/
theorem piii_schwarz (hdet : ∀ k, (E k).det = 1) (hα : conj α = α) (hβ : conj β = β)
    (hs : conj s = s) (hE : IsPIIIReflection E) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (piiiRHP α β E s).IsSolution Ψ) {ζ : ℂ} (hζ : ζ ∈ (piiiJumpData α).contourᶜ) :
    pauli₃ * (Ψ (conj ζ)).map conj * pauli₃ = Ψ ζ := by
  have hp : ∀ z : ℂ, conj ((fun _ _ ↦ (-2 : ℂ)) (0 : ℂ) (conj z)) = -2 := fun z ↦ by
    rw [map_neg, map_ofNat]
  have hpl := (piiiJumpData α).isPiecewiseLinear piii_disjoint
  have h1 : (piiiRHP α β E s).IsSolution fun ζ ↦ pauli₃ * (Ψ (conj ζ)).map conj * pauli₃ := by
    let R' : ModelRHP (Fin 2) (Fin 3) := { piiiRHP α β E s with
      rightFactor := fun z ↦ pauli₃ * (sqrtGauge (fun _ _ ↦ -2) 0 (conj z)).map conj * pauli₃ }
    have key : R'.IsSolution fun ζ ↦ pauli₃ * (Ψ (conj ζ)).map conj * pauli₃ := by
      have h1 : 1 = pauli₃ * (1 : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ := by
        rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, pauli₃_mul_self]
      refine hΨ.comp_conj (R' := R') ![1, 0, 2] (by decide)
        (fun k ↦ (map_zero _).symm)
        (sqrt_ray_refl piiiAngle_sector (piiiJump_reflection hα)) (fun z ↦ piii_conj_mem hα)
        hpl.isClosed.isOpen_compl pauli₃_mul_self (fun k _ ↦ (piiiJump_reflection hα).jump k)
        (fun z ↦ h1) (fun z ↦ rfl) (fun z ↦ h1) rfl ?_
      obtain ⟨Q, hQ1, hQ⟩ := hΨ.localBehavior
      have ht0 : Tendsto (fun z : ℂ ↦ conj z) (𝓝 0) (𝓝 0) := by
        simpa using continuous_conj.tendsto (0 : ℂ)
      have ht : Tendsto (fun z : ℂ ↦ conj z) (𝓝[(piiiJumpData α).contourᶜ] 0)
          (𝓝[(piiiJumpData α).contourᶜ] 0) :=
        ht0.inf (tendsto_principal_principal.2 fun z hz ↦ piii_conj_mem hα hz)
      refine ⟨-(pauli₃ * Q.map conj * pauli₃), ?_, ?_⟩
      · have h2 : (Q.map conj).det = 1 := by
          have h3 := ((starRingEnd ℂ).map_det Q).symm
          rw [RingHom.mapMatrix_apply] at h3
          rw [h3, hQ1, map_one]
        have h3 : pauli₃.det * pauli₃.det = 1 := by rw [← Matrix.det_mul, pauli₃_mul_self]; simp
        rw [Matrix.det_neg, Matrix.det_mul, Matrix.det_mul, h2]
        simp only [Fintype.card_fin, mul_one, h3]
        norm_num
      · have h2 := isBigO_map_conj (hQ.comp_tendsto ht)
        have h4 := (((isBigO_const_const pauli₃ (one_ne_zero (α := ℝ)) _).mul h2).mul
          (isBigO_const_const pauli₃ (one_ne_zero (α := ℝ)) _)).neg_left
        refine h4.congr' ?_ (.of_forall fun z ↦ by simp)
        filter_upwards [self_mem_nhdsWithin] with z hz
        have h5 := piiiForm_conj (α := α) hβ hs hE hz
        have h6 : piiiForm β E s z = -(pauli₃ * (piiiForm β E s (conj z)).map conj * pauli₃) := by
          rw [h5, neg_neg]
        have h7 : (piiiForm β E s z)⁻¹ =
            -(pauli₃ * (piiiForm β E s (conj z))⁻¹.map conj * pauli₃) := by
          have hu : IsUnit (piiiForm β E s (conj z)).det := by
            rw [det_piiiForm hdet]; exact isUnit_one
          refine Matrix.inv_eq_right_inv ?_
          rw [h6, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc pauli₃ pauli₃, pauli₃_mul_self, Matrix.one_mul,
            ← Matrix.mul_assoc (Matrix.map _ _), ← map_conj_mul, Matrix.mul_nonsing_inv _ hu,
            Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, pauli₃_mul_self]
        have h8 : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, (X - Y).map conj = X.map conj - Y.map conj :=
          fun X Y ↦ by ext; simp
        rw [h7, Function.comp_apply, h8, map_conj_mul, Matrix.mul_neg, Matrix.mul_sub,
          Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc pauli₃ pauli₃, pauli₃_mul_self, Matrix.one_mul]
        abel
    refine ⟨key.differentiableOn, key.hasJump, key.localBehavior, key.isBigO.congr' ?_ .rfl⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    have e : R'.rightFactor z = sqrtGauge (fun _ _ ↦ -2) 0 z :=
      sqrtGauge_conj hp (piii_mem_slitPlane hz)
    rw [e]; rfl
  exact ((piii_admissible hdet s).unique hΨ h1 ζ hζ).symm

variable {U : Set ℂ} {N : ℕ} {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {Q : ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The coefficients satisfy `σ₃ conj (Ψₖ) σ₃ = Ψₖ`. -/
theorem piii_coeff_conj (h : IsPIIIFamily α β E U N Ψ C Q) (hα : conj α = α) (hβ : conj β = β)
    (hE : IsPIIIReflection E) (hs : conj s = s) (hsU : s ∈ U) {k : ℕ} (hk : k < N + 2) :
    pauli₃ * (C k s).map conj * pauli₃ = C k s := by
  have hR := h.isLaxProblem hsU
  have := hR.neBot hsU
  have hl : Tendsto (fun z : ℂ ↦ conj z) (cobounded ℂ ⊓ 𝓟 (piiiJumpData α).contourᶜ)
      (cobounded ℂ ⊓ 𝓟 (piiiJumpData α).contourᶜ) :=
    tendsto_conj_cobounded.inf
      (tendsto_principal_principal.2 fun z hz ↦ piii_conj_mem hα hz)
  have h1 := (h.family.expansion s hsU).hasExpansion
  refine (((h1.comp_conj hl).const_mul pauli₃).mul_const pauli₃ |>.congr ?_
    fun _ _ ↦ rfl).unique inf_le_left h1 k hk
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  have e1 := piii_schwarz (h.isData s hsU).det_E hα hβ hs hE (h.family.isSolution s hsU) hz
  have e2 : pauli₃ * (sqrtGauge (fun _ _ ↦ -2) 0 (conj z)).map conj * pauli₃ =
      sqrtGauge (fun _ _ ↦ -2) 0 z :=
    sqrtGauge_conj (fun z ↦ by rw [map_neg, map_ofNat]) (piii_mem_slitPlane hz)
  change pauli₃ * (Ψ s (conj z) * (sqrtGauge (fun _ _ ↦ -2) 0 (conj z))⁻¹).map conj * pauli₃ =
    Ψ s z * (sqrtGauge (fun _ _ ↦ -2) 0 z)⁻¹
  rw [← e1, ← e2, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv pauli₃_mul_self, map_conj_mul, ← map_conj_inv]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc pauli₃ pauli₃, pauli₃_mul_self, Matrix.one_mul]

/-- **Reality.** For real `α` and `β`, `y` is real on the real axis. -/
theorem piii_real (h : IsPIIIFamily α β E U N Ψ C Q) (hα : conj α = α) (hβ : conj β = β)
    (hE : IsPIIIReflection E) {x : ℝ} (hx : (x : ℂ) ∈ U) : conj (piiiY C x) = piiiY C x := by
  have h1 : ∀ t : ℝ, (t : ℂ) ∈ U → conj (I * C 1 t 0 1) = I * C 1 t 0 1 := fun t ht ↦ by
    have h2 := piii_coeff_conj h hα hβ hE (conj_ofReal t) ht (k := 1) (by omega)
    rw [Matrix.eta_fin_two (C 1 t), pauli₃_map_conj] at h2
    have h3 : conj (C 1 t 0 1) = -C 1 t 0 1 := neg_eq_iff_eq_neg.1 (congrFun (congrFun h2 0) 1)
    rw [map_mul, h3, conj_I]; ring
  have h2 : HasDerivAt (fun s ↦ I * C 1 s 0 1) (piiiY C x) x :=
    (hasDerivAt_entry (h.differentiableAt_coeff hx (k := 1) (by omega)).hasDerivAt 0 1).const_mul I
  have h3 := h2.comp_ofReal
  have h4 : HasDerivAt (fun t : ℝ ↦ conj (I * C 1 t 0 1)) (conj (piiiY C x)) x := h3.star
  refine h4.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [continuous_ofReal.continuousAt.eventually_mem (h.isOpen.mem_nhds hx)] with t ht
    using h1 t ht

end RiemannHilbert
