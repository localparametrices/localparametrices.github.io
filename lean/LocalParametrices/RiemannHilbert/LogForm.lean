module

public import LocalParametrices.RiemannHilbert.LaxPair
public import LocalParametrices.RiemannHilbert.Sectors
public import LocalParametrices.RiemannHilbert.Fuchsian
public import LocalParametrices.SpecialFunctions.Powers

/-!
# Local forms with powers and logarithms

The local form `z ^ (ν σ₃) [[1, c log z], [0, 1]] E k`, `z` in the `k`-th sector, for a two by two
problem with constant jumps on rays from the origin, the last ray being the negative axis.

* `logPow ν c ℓ`: the matrix `z ^ (ν σ₃) [[1, c log z], [0, 1]]` in terms of `ℓ = log z`.
* `sectorForm θ G E`: the function `G (log z) * E k` in the `k`-th sector.
* `sectorForm_hasJump`: it has the jumps `J`, if `E (k + 1) = E k * J k` and the relation on the cut
  holds; `logPow_cut` reduces the latter to `C M = diag (t, t⁻¹) C` or to a unipotent form, where
  `M` is the cyclic product of the jumps.
* `exists_connection`: such a matrix `C` exists for every `M` with determinant one and trace
  `2 cos (2πν)`.
* `exists_logResidue`: `Ψ' Ψ⁻¹` has a simple pole whose residue has trace zero and determinant
  `-ν²`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### Functions given by a power of `z` and a matrix in each sector -/

section Sector

variable {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m] {θ : Fin (n + 1) → ℝ}

omit [Fintype m] in
/-- The matrix `E k` in the `k`-th sector. -/
noncomputable def sectorMat (θ : Fin (n + 1) → ℝ) (E : Fin (n + 1) → Matrix m m ℂ) (z : ℂ) :
    Matrix m m ℂ :=
  open Classical in if h : ∃ k, arg z ∈ Ioo (sectorLo θ k) (θ k) then E h.choose else 1

/-- The function `G (log z) * E k` in the `k`-th sector. -/
noncomputable def sectorForm (θ : Fin (n + 1) → ℝ) (G : ℂ → Matrix m m ℂ)
    (E : Fin (n + 1) → Matrix m m ℂ) (z : ℂ) : Matrix m m ℂ :=
  G (log z) * sectorMat θ E z

theorem IsSectorAngles.le_sectorLo (h : IsSectorAngles θ) {j k : Fin (n + 1)} (hjk : j < k) :
    θ j ≤ sectorLo θ k := by
  induction k using Fin.cases with
  | zero => exact absurd hjk (Fin.not_lt_zero j)
  | succ i => exact h.strictMono.monotone (Fin.le_castSucc_iff.2 hjk)

theorem IsSectorAngles.sector_unique (h : IsSectorAngles θ) {j k : Fin (n + 1)} {x : ℝ}
    (hj : x ∈ Ioo (sectorLo θ j) (θ j)) (hk : x ∈ Ioo (sectorLo θ k) (θ k)) : j = k := by
  rcases lt_trichotomy j k with h1 | h1 | h1
  · exact absurd (hj.2.trans_le (h.le_sectorLo h1)) hk.1.not_gt
  · exact h1
  · exact absurd (hk.2.trans_le (h.le_sectorLo h1)) hj.1.not_gt

omit [Fintype m] in
theorem sectorMat_eq (h : IsSectorAngles θ) {E : Fin (n + 1) → Matrix m m ℂ} {z : ℂ}
    {k : Fin (n + 1)} (hk : arg z ∈ Ioo (sectorLo θ k) (θ k)) : sectorMat θ E z = E k := by
  have h1 : ∃ k, arg z ∈ Ioo (sectorLo θ k) (θ k) := ⟨k, hk⟩
  rw [sectorMat, dite_eq_left h1, h.sector_unique h1.choose_spec hk]

theorem sectorForm_isSectorial (h : IsSectorAngles θ) (G : ℂ → Matrix m m ℂ)
    (E : Fin (n + 1) → Matrix m m ℂ) :
    IsSectorial θ (sectorForm θ G E) fun k z ↦ G (log z) * E k := fun k z _ hk ↦ by
  rw [sectorForm, sectorMat_eq h hk]

theorem det_sectorForm {G : ℂ → Matrix m m ℂ} {E : Fin (n + 1) → Matrix m m ℂ}
    (hG : ∀ ℓ, (G ℓ).det = 1) (hE : ∀ k, (E k).det = 1) (z : ℂ) : (sectorForm θ G E z).det = 1 := by
  classical
  rw [sectorForm, Matrix.det_mul, hG, one_mul, sectorMat]
  split_ifs
  exacts [hE _, Matrix.det_one]

/-- The logarithm on a sector which does not contain the negative axis. -/
private theorem log_rotate {z : ℂ} (h0 : z ≠ 0) {a : ℝ} (h : arg z + a ∈ Ioo (-π) π) :
    log (exp (a * I) * z) - a * I = log z ∧ ContinuousAt (fun z ↦ log (exp (a * I) * z) - a * I) z
      := by
  refine ⟨by rw [log_exp_mul h0 ⟨h.1, h.2.le⟩]; ring, ?_⟩
  refine ContinuousAt.sub (ContinuousAt.comp (g := log) (continuousAt_clog ?_) (by fun_prop))
    continuousAt_const
  refine mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero (exp_ne_zero _) h0⟩
  rw [arg_exp_mul h0 ⟨h.1, h.2.le⟩]
  exact h.2.ne

/-- The same on the negative axis, reached from below. -/
private theorem log_rotate_pi {z : ℂ} (h0 : z ≠ 0) (hz : arg z = π) {a : ℝ} (ha : 0 < a)
    (ha' : a < 2 * π) : log (exp (a * I) * z) - a * I = log z - 2 * π * I ∧
      ContinuousAt (fun z ↦ log (exp (a * I) * z) - a * I) z := by
  have h : arg z + (a - 2 * π : ℝ) ∈ Ioo (-π) π := by
    rw [hz]; constructor <;> linarith
  have e : exp ((a - 2 * π : ℝ) * I) = exp (a * I) := by
    push_cast
    rw [sub_mul, exp_sub, exp_two_pi_mul_I, div_one]
  have h1 := log_exp_mul h0 (γ := a - 2 * π) ⟨h.1, h.2.le⟩
  have h2 := arg_exp_mul h0 (γ := a - 2 * π) ⟨h.1, h.2.le⟩
  rw [e] at h1 h2
  refine ⟨by rw [h1]; push_cast; ring, ?_⟩
  refine ContinuousAt.sub (ContinuousAt.comp (g := log) (continuousAt_clog ?_) (by fun_prop))
    continuousAt_const
  refine mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero (exp_ne_zero _) h0⟩
  rw [h2]
  exact h.2.ne

/-- **Consistency of a local form.** -/
theorem sectorForm_hasJump {n : ℕ} {θ : Fin (n + 2) → ℝ} (h : IsSectorAngles θ)
    {D : JumpData m (Fin (n + 2))} (hD : ∀ k, D.ray k = Ray.ofAngle (θ k))
    {J : Fin (n + 2) → Matrix m m ℂ} (hJ : ∀ k z, D.jump k z = J k) {G : ℂ → Matrix m m ℂ}
    (hG : Continuous G) {E : Fin (n + 2) → Matrix m m ℂ}
    (hE : ∀ j : Fin (n + 1), E j.succ = E j.castSucc * J j.castSucc)
    (hcut : ∀ ℓ, G (ℓ - 2 * π * I) * E 0 = G ℓ * E (Fin.last _) * J (Fin.last _)) :
    D.HasJump (sectorForm θ G E) := by
  have hπ := Real.pi_pos
  -- a rotation which moves the cut away from the first sector
  set a : ℝ := (π - θ 0) / 2 with ha
  have h0π : θ 0 < π := h.lt_pi 0
  have h0π' := h.neg_pi_lt
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha1 : a < 2 * π := by rw [ha]; linarith
  set b : ℝ := (π + sectorLo θ (Fin.last _)) / 2 with hb
  have hlo : -π < sectorLo θ (Fin.last (n + 1)) := (h.mem _).1
  have hlo' : sectorLo θ (Fin.last (n + 1)) < π := h.lt_pi (Fin.last n)
  have hl0 : Fin.last (n + 1) ≠ 0 := Fin.last_pos.ne'
  obtain ⟨L, L0, Ll, Lm⟩ : ∃ L : Fin (n + 2) → ℂ → ℂ,
      (L 0 = fun z ↦ log (exp (a * I) * z) - a * I) ∧
      (L (Fin.last _) = fun z ↦ log (exp ((-b : ℝ) * I) * z) - (-b : ℝ) * I) ∧
      ∀ k, k ≠ 0 → k ≠ Fin.last _ → L k = log := by
    classical
    refine ⟨fun k ↦ if k = 0 then fun z ↦ log (exp (a * I) * z) - a * I
      else if k = Fin.last _ then fun z ↦ log (exp ((-b : ℝ) * I) * z) - (-b : ℝ) * I else log,
      ite_eq_left_iff.2 fun h ↦ absurd rfl h, ?_, fun k h1 h2 ↦ ?_⟩
    · beta_reduce
      rw [ite_eq_right hl0]
      exact ite_eq_left_iff.2 fun h ↦ absurd rfl h
    · beta_reduce
      rw [ite_eq_right h1, ite_eq_right h2]
  have key : ∀ k z, z ≠ 0 → arg z ∈ Icc (sectorLo θ k) (θ k) → (k = 0 → arg z < π) →
      L k z = log z ∧ ContinuousAt (L k) z := by
    intro k z hz hk hz1
    by_cases h1 : k = 0
    · subst h1
      rw [L0]
      exact log_rotate hz ⟨by linarith [neg_pi_lt_arg z], by have := hk.2; rw [ha]; linarith⟩
    by_cases h2 : k = Fin.last _
    · subst h2
      rw [Ll]
      have := hk.1
      exact log_rotate hz ⟨by rw [hb]; linarith, by linarith [arg_le_pi z]⟩
    · rw [Lm k h1 h2]
      refine ⟨rfl, continuousAt_clog (mem_slitPlane_iff_arg.2 ⟨fun e ↦ h2 ?_, hz⟩)⟩
      refine h.strictMono.injective ((le_antisymm (h.mem k).2 ?_).trans h.last.symm)
      rw [← e]; exact hk.2
  have hsec : IsSectorial θ (sectorForm θ G E) fun k z ↦ G (L k z) * E k := fun k z hz hk ↦ by
    beta_reduce
    rw [sectorForm, sectorMat_eq h hk, (key k z hz (Ioo_subset_Icc_self hk)
      fun e ↦ hk.2.trans_le (h.mem k).2).1]
  have hcont : ∀ k {z}, ContinuousAt (L k) z → ContinuousAt (fun z ↦ G (L k z) * E k) z :=
    fun k z hk ↦ (ContinuousAt.comp (g := G) hG.continuousAt hk).mul continuousAt_const
  have hr : ∀ k z, z ≠ 0 → arg z = θ k → L k z = log z ∧ ContinuousAt (L k) z := fun k z hz e ↦
    key k z hz ⟨e ▸ (h.sectorLo_lt k).le, e.le⟩ fun hk ↦ by rw [e, hk]; exact h0π
  have hl : ∀ (j : Fin (n + 1)) z, z ≠ 0 → arg z = θ j.castSucc →
      L j.succ z = log z ∧ ContinuousAt (L j.succ) z := fun j z hz e ↦
    key j.succ z hz ⟨e.ge, e ▸ (h.sectorLo_lt j.succ).le⟩ fun hk ↦
      absurd hk (Fin.succ_ne_zero j)
  refine hsec.hasJump h hD (fun k z hz e ↦ hcont k (hr k z hz e).2)
    (fun j z hz e ↦ hcont _ (hl j z hz e).2) (fun z hz e ↦ hcont 0 ?_) (fun j z hz e ↦ ?_)
    fun z hz e ↦ ?_
  · rw [L0]; exact (log_rotate_pi hz e ha0 ha1).2
  · rw [hJ, (hl j z hz e).1, (hr _ z hz e).1, hE, Matrix.mul_assoc]
  · have h1 := (log_rotate_pi hz e ha0 ha1).1
    rw [hJ, (hr _ z hz (e.trans h.last.symm)).1, L0]
    beta_reduce
    rw [h1, hcut]

/-- The differential equation of a local form. -/
theorem hasDerivAt_sectorForm (h : IsSectorAngles θ) {D : JumpData m (Fin (n + 1))}
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k)) {G K : ℂ → Matrix m m ℂ}
    (hG : ∀ ℓ, HasDerivAt G (K ℓ * G ℓ) ℓ) (E : Fin (n + 1) → Matrix m m ℂ) {z : ℂ}
    (hz : z ∈ D.contourᶜ) :
    HasDerivAt (sectorForm θ G E) (z⁻¹ • K (log z) * sectorForm θ G E z) z := by
  obtain ⟨h0, k, hk⟩ := h.exists_sector hD hz
  have hs : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨(hk.2.trans_le (h.mem k).2).ne, h0⟩
  have h1 := ((hG (log z)).scomp z (hasDerivAt_log hs)).mul_const (E k)
  rw [sectorForm_isSectorial h G E k z h0 hk]
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_arg_mem (h.mem k).2 h0 hk] with w hw
    exact sectorForm_isSectorial h G E k w hw.1 hw.2
  · rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]

omit [Fintype m] [DecidableEq m] in
theorem IsSectorAngles.mem_slitPlane (h : IsSectorAngles θ) {D : JumpData m (Fin (n + 1))}
    (hD : ∀ k, D.ray k = Ray.ofAngle (θ k)) {z : ℂ} (hz : z ∈ D.contourᶜ) : z ∈ slitPlane := by
  obtain ⟨h0, h1⟩ := (h.mem_contour_compl hD).1 hz
  exact mem_slitPlane_iff_arg.2 ⟨fun e ↦ h1 (Fin.last n) (e.trans h.last.symm), h0⟩

/-- A solution with a local form given by powers has determinant one, and it is unique. -/
theorem ModelRHP.Admissible.of_sectorForm (h : IsSectorAngles θ) {R : ModelRHP m (Fin (n + 1))}
    (hD : ∀ k, R.ray k = Ray.ofAngle (θ k)) {G : ℂ → Matrix m m ℂ}
    {E : Fin (n + 1) → Matrix m m ℂ} (hG : ∀ ℓ, (G ℓ).det = 1) (hE : ∀ k, (E k).det = 1)
    (hJ : ∀ k z, (R.jump k z).det = 1) (hL : ∀ z, R.leftFactor z = 1)
    (hR : ∀ᶠ z in R.atInfinity, (R.rightFactor z).det = 1) (hE' : ∀ z, R.expansion z = 1)
    (hdec : 0 < R.decay)
    (hloc : ∀ Ψ, R.localBehavior Ψ → HasLocalForm (sectorForm θ G E) Ψ R.contour 0) :
    R.Admissible := by
  refine .of_localForm (F := sectorForm θ G E) ?_ (basePoints_of_angles hD) hJ hL hR hE' hdec hloc
    (.of_forall (det_sectorForm hG hE))
  simpa only [hD] using h.disjoint

end Sector

/-! ### Powers and logarithms -/

variable {ν c : ℂ}

/-- `z ^ (ν σ₃) [[1, c log z], [0, 1]]` in terms of `ℓ = log z`. -/
noncomputable def logPow (ν c ℓ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (ν * ℓ), exp (ν * ℓ) * (c * ℓ); 0, exp (-(ν * ℓ))]

theorem det_logPow (ℓ : ℂ) : (logPow ν c ℓ).det = 1 := by
  simp [logPow, Matrix.det_fin_two, ← exp_add]

theorem hasDerivAt_logPow (ℓ : ℂ) : HasDerivAt (logPow ν c)
    (!![ν, c * exp (2 * ν * ℓ); 0, -ν] * logPow ν c ℓ) ℓ := by
  have h1 : HasDerivAt (fun ℓ ↦ ν * ℓ) ν ℓ := by simpa using (hasDerivAt_id ℓ).const_mul ν
  have h2 : HasDerivAt (fun ℓ ↦ c * ℓ) c ℓ := by simpa using (hasDerivAt_id ℓ).const_mul c
  have e : exp (2 * ν * ℓ) * exp (-(ν * ℓ)) = exp (ν * ℓ) := by
    rw [← exp_add]; congr 1; ring
  refine hasDerivAt_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 => exact h1.cexp.congr_deriv (by simp [logPow]; ring)
  | 0, 1 =>
    refine (h1.cexp.mul h2).congr_deriv ?_
    simp only [logPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (-c) * e
  | 1, 0 => exact (hasDerivAt_const ℓ (0 : ℂ)).congr_deriv (by simp [logPow])
  | 1, 1 => exact h1.neg.cexp.congr_deriv (by simp [logPow]; ring)

theorem continuous_logPow : Continuous (logPow ν c) :=
  continuous_iff_continuousAt.2 fun ℓ ↦ (hasDerivAt_logPow ℓ).continuousAt

/-- The inverse of the monodromy of `z ^ (ν σ₃) [[1, c log z], [0, 1]]`. -/
noncomputable def logMonodromy (ν c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-(2 * π * I * ν)), -(2 * π * I * c) * exp (-(2 * π * I * ν)); 0, exp (2 * π * I * ν)]

theorem logMonodromy_zero (ν : ℂ) :
    logMonodromy ν 0 = !![exp (-(2 * π * I * ν)), 0; 0, exp (2 * π * I * ν)] := by
  simp [logMonodromy]

/-- Going once around the origin. A logarithm is only allowed if `2ν` is an integer. -/
theorem logPow_sub (h : c = 0 ∨ ∃ k : ℤ, 2 * ν = k) (ℓ : ℂ) :
    logPow ν c (ℓ - 2 * π * I) = logPow ν c ℓ * logMonodromy ν c := by
  have e1 : exp (ν * (ℓ - 2 * π * I)) = exp (ν * ℓ) * exp (-(2 * π * I * ν)) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-(ν * (ℓ - 2 * π * I))) = exp (-(ν * ℓ)) * exp (2 * π * I * ν) := by
    rw [← exp_add]; congr 1; ring
  have e3 : c * exp (-(2 * π * I * ν)) = c * exp (2 * π * I * ν) := by
    rcases h with rfl | ⟨k, hk⟩
    · simp
    · congr 1
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨-k, by push_cast; rw [← hk]; ring⟩
  rw [logPow, e1, e2, logPow, logMonodromy, Matrix.mul_fin_two]
  ext i j
  match i, j with
  | 0, 0 => simp
  | 0, 1 =>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination exp (ν * ℓ) * ℓ * e3
  | 1, 0 => simp
  | 1, 1 => simp

/-- **Consistency of the local form** `z ^ (ν σ₃) [[1, c log z], [0, 1]] E k`. -/
theorem logForm_hasJump {n : ℕ} {θ : Fin (n + 2) → ℝ} (h : IsSectorAngles θ)
    {D : JumpData (Fin 2) (Fin (n + 2))} (hD : ∀ k, D.ray k = Ray.ofAngle (θ k))
    {J : Fin (n + 2) → Matrix (Fin 2) (Fin 2) ℂ} (hJ : ∀ k z, D.jump k z = J k)
    {E : Fin (n + 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hE : ∀ j : Fin (n + 1), E j.succ = E j.castSucc * J j.castSucc)
    (hν : c = 0 ∨ ∃ k : ℤ, 2 * ν = k)
    (hcut : logMonodromy ν c * E 0 = E (Fin.last _) * J (Fin.last _)) :
    D.HasJump (sectorForm θ (logPow ν c) E) :=
  sectorForm_hasJump h hD hJ continuous_logPow hE fun ℓ ↦ by
    rw [logPow_sub hν, Matrix.mul_assoc, hcut, Matrix.mul_assoc]


/-- **Existence of the connection matrix.** A matrix with determinant one and trace `2 cos (2πν)` is
conjugate to `logMonodromy ν c`, where `c = 0` unless `2ν` is an integer. -/
theorem exists_connection {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1)
    (ht : M.trace = 2 * Complex.cos (2 * π * ν)) :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ), C.det = 1 ∧
      (c = 0 ∨ c = 1 ∧ ∃ k : ℤ, 2 * ν = k) ∧ logMonodromy ν c * C = C * M := by
  set t := exp (-(2 * π * I * ν)) with htdef
  set t' := exp (2 * π * I * ν) with htdef'
  have htt : t * t' = 1 := by rw [htdef, htdef', ← exp_add]; simp
  have ht0 : t ≠ 0 := exp_ne_zero _
  have htr : M 0 0 + M 1 1 = t + t' := by
    rw [← Matrix.trace_fin_two, ht, Complex.two_cos, htdef, htdef', add_comm]
    congr 2 <;> ring
  rw [Matrix.det_fin_two] at hM
  have hL0 : logMonodromy ν 0 = !![t, 0; 0, t'] := logMonodromy_zero ν
  by_cases h : t = t'
  · have ht2 : t * t = 1 := by rwa [← h] at htt
    have hk : ∃ k : ℤ, 2 * ν = k := by
      rw [htdef, htdef', exp_eq_exp_iff_exists_int] at h
      obtain ⟨k, hk⟩ := h
      refine ⟨-k, mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
      push_cast
      linear_combination -hk
    rw [← h] at htr hL0
    have hN : (M 0 0 - t) ^ 2 + M 0 1 * M 1 0 = 0 := by
      linear_combination M 0 0 * htr - hM + ht2
    have hπ : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
    have hL1 : logMonodromy ν 1 = !![t, -(2 * π * I) * t; 0, t] := by
      rw [logMonodromy, ← htdef, ← htdef', ← h, mul_one]
    -- a cyclic vector `(x, y)` of the nilpotent part
    have key : ∀ x y : ℂ,
        x * (x * M 0 1 + y * (M 1 1 - t)) - y * (x * (M 0 0 - t) + y * M 1 0) ≠ 0 →
        ∃ C : Matrix (Fin 2) (Fin 2) ℂ, C.det = 1 ∧ logMonodromy ν 1 * C = C * M := by
      intro x y hxy
      set γ := -(2 * π * I) * t with hγ
      have hγ0 : γ ≠ 0 := mul_ne_zero (neg_ne_zero.2 hπ) ht0
      obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, μ ^ 2 =
          γ / (x * (x * M 0 1 + y * (M 1 1 - t)) - y * (x * (M 0 0 - t) + y * M 1 0)) :=
        ⟨_, Complex.sqrt_sq _⟩
      refine ⟨!![μ * x, μ * y; μ * γ⁻¹ * (x * (M 0 0 - t) + y * M 1 0),
        μ * γ⁻¹ * (x * M 0 1 + y * (M 1 1 - t))], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]
        rw [eq_div_iff hxy] at hμ
        have := inv_mul_cancel₀ hγ0
        linear_combination γ⁻¹ * hμ + this
      · rw [hL1, ← Matrix.ext_iff]
        have := mul_inv_cancel₀ hγ0
        simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · linear_combination μ * (x * (M 0 0 - t) + y * M 1 0) * this
        · linear_combination μ * (x * M 0 1 + y * (M 1 1 - t)) * this
        · linear_combination (-μ * γ⁻¹ * x) * hN - (μ * γ⁻¹ * y * M 1 0) * htr
        · linear_combination (-μ * γ⁻¹ * y) * hN -
            (μ * γ⁻¹ * (x * M 0 1 + y * (M 1 1 - M 0 0))) * htr
    by_cases h1 : M 0 1 = 0
    · by_cases h2 : M 1 0 = 0
      · have h3 : M 0 0 = t := by
          rw [h1, zero_mul, add_zero] at hN
          exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hN)
        refine ⟨1, 0, Matrix.det_one, Or.inl rfl, ?_⟩
        rw [Matrix.mul_one, Matrix.one_mul, hL0, Matrix.eta_fin_two M, h1, h2, h3,
          show M 1 1 = t by linear_combination htr - h3]
      · obtain ⟨C, h3, h4⟩ := key 0 1 (by simpa using h2)
        exact ⟨C, 1, h3, Or.inr ⟨rfl, hk⟩, h4⟩
    · obtain ⟨C, h3, h4⟩ := key 1 0 (by simpa using h1)
      exact ⟨C, 1, h3, Or.inr ⟨rfl, hk⟩, h4⟩
  · have ev : ∀ r : ℂ, r * r - (t + t') * r + 1 = 0 →
        ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ v 0 * M 0 0 + v 1 * M 1 0 = r * v 0 ∧
          v 0 * M 0 1 + v 1 * M 1 1 = r * v 1 := by
      intro r hr
      obtain ⟨v, hv, hv'⟩ := Matrix.exists_vecMul_eq_zero_iff.2
        (show (M - r • 1).det = 0 by
          simp [Matrix.det_fin_two]; linear_combination hM - r * htr + hr)
      have h1 : v 0 * (M - r • 1) 0 0 + v 1 * (M - r • 1) 1 0 = 0 := by
        simpa [Matrix.vecMul, dotProduct] using congrFun hv' 0
      have h2 : v 0 * (M - r • 1) 0 1 + v 1 * (M - r • 1) 1 1 = 0 := by
        simpa [Matrix.vecMul, dotProduct] using congrFun hv' 1
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero] at h1 h2
      exact ⟨v, hv, by linear_combination h1, by linear_combination h2⟩
    obtain ⟨v, hv, hv0, hv1⟩ := ev t (by linear_combination -htt)
    obtain ⟨w, hw, hw0, hw1⟩ := ev t' (by linear_combination -htt)
    have hδ : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
      intro hδ
      have hs : t - t' ≠ 0 := sub_ne_zero.2 h
      have key : ∀ i j, w i * v j = 0 := by
        intro i j
        refine (mul_eq_zero.1 (?_ : (t - t') * (w i * v j) = 0)).resolve_left hs
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
        · linear_combination v 0 * hw0 - w 0 * hv0 - M 1 0 * hδ
        · linear_combination v 0 * hw1 - w 0 * hv1 + (-M 1 1 + t') * hδ
        · linear_combination v 1 * hw0 - w 1 * hv0 + (M 0 0 - t') * hδ
        · linear_combination v 1 * hw1 - w 1 * hv1 + M 0 1 * hδ
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
      exact mul_ne_zero hi hj (key i j)
    refine ⟨!![(v 0 * w 1 - v 1 * w 0)⁻¹ * v 0, (v 0 * w 1 - v 1 * w 0)⁻¹ * v 1; w 0, w 1], 0, ?_,
      Or.inl rfl, ?_⟩
    · rw [Matrix.det_fin_two_of]
      linear_combination inv_mul_cancel₀ hδ
    · rw [hL0, ← Matrix.ext_iff]
      simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · linear_combination -(v 0 * w 1 - v 1 * w 0)⁻¹ * hv0
      · linear_combination -(v 0 * w 1 - v 1 * w 0)⁻¹ * hv1
      · linear_combination -hw0
      · linear_combination -hw1

/-- The trace condition is necessary. -/
theorem trace_logMonodromy (ν c : ℂ) :
    (logMonodromy ν c).trace = 2 * Complex.cos (2 * π * ν) := by
  rw [logMonodromy, Matrix.trace_fin_two_of, Complex.two_cos, add_comm]
  congr 2 <;> ring

/-! ### The residue -/

/-- The logarithmic derivative of `z ^ (ν σ₃) [[1, c log z], [0, 1]]` is `ν σ₃ / z + O(1)`, if there
is no logarithm, or `re ν ≥ 1/2`. -/
theorem logPow_pole_diag {S : Set ℂ} (hS : S ⊆ slitPlane) (h : c = 0 ∨ 1 ≤ 2 * ν.re) :
    ∃ Λ : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ z ∈ S, z⁻¹ • !![ν, c * exp (2 * ν * log z); 0, -ν] = z⁻¹ • !![ν, 0; 0, -ν] + Λ z) ∧
      Λ =O[𝓝[S] 0] fun _ ↦ (1 : ℝ) := by
  rcases h with rfl | h3
  · exact ⟨0, fun z _ ↦ by simp, isBigO_zero _ _⟩
  · refine ⟨fun z ↦ !![0, c * z ^ (2 * ν - 1); 0, 0], fun z hz ↦ ?_, ?_⟩
    · have h0 := slitPlane_ne_zero (hS hz)
      have e : z ^ (2 * ν - 1) = z⁻¹ * exp (2 * ν * log z) := by
        rw [cpow_sub _ _ h0, cpow_one, cpow_def_of_ne_zero h0, mul_comm (log z)]; field_simp
      beta_reduce
      rw [e]
      ext i j
      fin_cases i <;> fin_cases j <;> simp; ring
    · refine isBigO_matrix fun i j ↦ ?_
      have key : (fun z : ℂ ↦ c * z ^ (2 * ν - 1)) =O[𝓝[S] 0] fun _ ↦ (1 : ℝ) := by
        refine IsBigO.const_mul_left (IsBigO.of_bound (Real.exp (π * |2 * ν.im|)) ?_) c
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)]
          with z hz hz1
        have h0 := slitPlane_ne_zero (hS hz)
        rw [norm_cpow_of_ne_zero h0, norm_one, mul_one, div_eq_mul_inv, ← Real.exp_neg]
        have h4 : ‖z‖ ^ (2 * ν - 1).re ≤ 1 := Real.rpow_le_one (norm_nonneg _)
          (mem_ball_zero_iff.1 hz1).le (by simpa using h3)
        have h5 : -(arg z * (2 * ν - 1).im) ≤ π * |2 * ν.im| := by
          rw [show (2 * ν - 1).im = 2 * ν.im by simp, ← neg_mul]
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_neg]
          gcongr
          exact abs_arg_le_pi z
        calc _ ≤ 1 * Real.exp (π * |2 * ν.im|) := by gcongr
          _ = _ := one_mul _
      match i, j with
      | 0, 0 => exact isBigO_zero _ _
      | 0, 1 => exact key
      | 1, 0 => exact isBigO_zero _ _
      | 1, 1 => exact isBigO_zero _ _

/-- The logarithmic derivative of `z ^ (ν σ₃) [[1, c log z], [0, 1]]` is `K / z + O(1)`, if there is
no logarithm, or `ν = 0`, or `re ν ≥ 1/2`. -/
theorem logPow_pole {S : Set ℂ} (hS : S ⊆ slitPlane) (h : c = 0 ∨ ν = 0 ∨ 1 ≤ 2 * ν.re) :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℂ) (Λ : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      K 1 1 = -K 0 0 ∧ K.det = -ν ^ 2 ∧
      (∀ z ∈ S, z⁻¹ • !![ν, c * exp (2 * ν * log z); 0, -ν] = z⁻¹ • K + Λ z) ∧
      Λ =O[𝓝[S] 0] fun _ ↦ (1 : ℝ) := by
  by_cases h' : c = 0 ∨ ν = 0
  · refine ⟨!![ν, c; 0, -ν], 0, by simp, by simp [Matrix.det_fin_two]; ring, fun z _ ↦ ?_,
      isBigO_zero _ _⟩
    have : c * exp (2 * ν * log z) = c := by rcases h' with rfl | rfl <;> simp
    rw [this, Pi.zero_apply, add_zero]
  · obtain ⟨h1, h2⟩ := not_or.1 h'
    obtain ⟨Λ, h3, h4⟩ := logPow_pole_diag hS (.inr ((h.resolve_left h1).resolve_left h2))
    exact ⟨!![ν, 0; 0, -ν], Λ, by simp, by simp [Matrix.det_fin_two]; ring, h3, h4⟩

/-- If `Ψ` has the local form `(z - b) ^ (ν σ₃) [[1, c log (z - b)], [0, 1]] E k` at a point `b` of
the contour `Γ`, then `Ψ' Ψ⁻¹` has a simple pole there, whose residue has trace zero and determinant
`-ν²`. The rays from `b` with the angles `θ k` belong to `Γ`. -/
theorem exists_logResidue_at {n : ℕ} {θ : Fin (n + 1) → ℝ} (h : IsSectorAngles θ)
    {D : JumpData (Fin 2) (Fin (n + 1))} (hD : ∀ k, D.ray k = Ray.ofAngle (θ k))
    {E : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ} (hE : ∀ k, (E k).det = 1)
    (hc : c = 0 ∨ ν = 0 ∨ 1 ≤ 2 * ν.re) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {Γ : Set ℂ} {b : ℂ}
    (hΓo : IsOpen Γᶜ) (hΓ : Dense Γᶜ) (hb : b ∈ Γ) (hbΓ : ∀ z ∈ Γᶜ, z - b ∈ D.contourᶜ)
    (hΨ : HasLocalForm (fun z ↦ sectorForm θ (logPow ν c) E (z - b)) Ψ Γ b)
    (hdet : ∀ z ∈ Γᶜ, (Ψ z).det = 1) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X 1 1 = -X 0 0 ∧ X.det = -ν ^ 2 ∧
      (fun z ↦ deriv Ψ z * (Ψ z)⁻¹ - (z - b)⁻¹ • X) =O[𝓝[Γᶜ] b] fun _ ↦ (1 : ℝ) := by
  obtain ⟨K, Λ, h1, h2, h3, h4⟩ := logPow_pole (S := D.contourᶜ) (ν := ν) (c := c)
    (fun z hz ↦ h.mem_slitPlane hD hz) hc
  have ht : Tendsto (fun z ↦ z - b) (𝓝[Γᶜ] b) (𝓝[D.contourᶜ] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun z ↦ z - b) (𝓝 b) (𝓝 (b - b)) :=
        (continuous_id.sub continuous_const).tendsto b
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using hbΓ z hz
  obtain ⟨T, hT, h5⟩ := HasLocalForm.exists_residue (K := K) (Λ := fun z ↦ Λ (z - b)) hΨ hΓo hb hΓ
    (.of_forall fun z ↦ det_sectorForm det_logPow hE (z - b))
    (by filter_upwards [self_mem_nhdsWithin] with z hz using hdet z hz)
    (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [← h3 _ (hbΓ z hz)]
      have h6 := hasDerivAt_sectorForm h hD (hasDerivAt_logPow (ν := ν) (c := c)) E (hbΓ z hz)
      exact HasDerivAt.comp_sub_const (f := sectorForm θ (logPow ν c) E) z b h6)
    (h4.comp_tendsto ht)
  have hu : IsUnit T.det := by rw [hT]; exact isUnit_one
  refine ⟨T * K * T⁻¹, ?_, ?_, h5⟩
  · have e : (T * K * T⁻¹).trace = K.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, h1] at e
    linear_combination e
  · rw [Matrix.det_mul, Matrix.det_mul, hT, Matrix.det_nonsing_inv, hT, Ring.inverse_one, h2]
    ring

/-- The case of the origin, if the rays start there. -/
theorem exists_logResidue {n : ℕ} {θ : Fin (n + 1) → ℝ} (h : IsSectorAngles θ)
    {D : JumpData (Fin 2) (Fin (n + 1))} (hD : ∀ k, D.ray k = Ray.ofAngle (θ k))
    {E : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ} (hE : ∀ k, (E k).det = 1)
    (hc : c = 0 ∨ ν = 0 ∨ 1 ≤ 2 * ν.re) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : HasLocalForm (sectorForm θ (logPow ν c) E) Ψ D.contour 0)
    (hdet : ∀ z ∈ D.contourᶜ, (Ψ z).det = 1) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X 1 1 = -X 0 0 ∧ X.det = -ν ^ 2 ∧
      (fun z ↦ deriv Ψ z * (Ψ z)⁻¹ - z⁻¹ • X) =O[𝓝[D.contourᶜ] 0] fun _ ↦ (1 : ℝ) := by
  have hpl := D.isPiecewiseLinear (by simpa only [hD] using h.disjoint)
  have h1 := exists_logResidue_at (ν := ν) (c := c) (Γ := D.contour) (b := 0) (Ψ := Ψ) h hD hE hc
    hpl.isClosed.isOpen_compl hpl.dense_compl (hpl.subset (by rw [basePoints_of_angles hD]; rfl))
    (fun z hz ↦ by rwa [sub_zero]) (by simp only [sub_zero]; exact hΨ) hdet
  simp only [sub_zero] at h1
  exact h1

end RiemannHilbert
