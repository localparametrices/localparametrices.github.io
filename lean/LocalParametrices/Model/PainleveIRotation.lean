module

public import LocalParametrices.Model.PainleveISymmetry

/-!
# The five-fold rotation of the Painlevé I model problem

Let `ρ = exp (iπ/10)` and `ω = ρ ^ 4 = exp (2πi/5)`. If `Ψ` solves the problem with the coordinates
`c k` at the point `ω² s`, then the problem with the coordinates `c (k + 1)` at the point `s` has a
solution, which is `σ₃ ω ^ (σ₃/4) Ψ (ω ζ)` times a constant matrix in the sectors.

* `pi_rotation`: the solution of the rotated problem.
* `pi_rotation_coeff`: the coefficients at infinity.
* `pi_rotation_y`: `H` becomes `ω² H (ω² s)` and `y` becomes `ω⁻¹ y (ω² s)`.
* `tritronquee_rotation`: the five tritronquée solutions are rotations of each other.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-- `ρ = exp (iπ/10)`, a fourth root of `ω = exp (2πi/5)`. -/
noncomputable def piRho : ℂ := exp ((π / 10 : ℝ) * I)

/-- `ω = exp (2πi/5)`. -/
noncomputable def piOmega : ℂ := exp ((2 * π / 5 : ℝ) * I)

theorem piRho_pow_four : piRho ^ 4 = piOmega := by
  rw [piRho, ← exp_natCast_mul, piOmega]; congr 1; push_cast; ring

theorem piRho_pow_ten : piRho ^ 10 = -1 := by
  rw [piRho, ← exp_natCast_mul, ← exp_pi_mul_I]; congr 1; push_cast; ring

theorem piRho_ne_zero : piRho ≠ 0 := exp_ne_zero _

theorem piOmega_ne_zero : piOmega ≠ 0 := exp_ne_zero _

theorem norm_piOmega : ‖piOmega‖ = 1 := norm_exp_ofReal_mul_I _

/-- `σ₃ ω ^ (σ₃/4)`. -/
noncomputable def piRotL : Matrix (Fin 2) (Fin 2) ℂ := !![piRho, 0; 0, -piRho⁻¹]

/-- The inverse of `σ₃ ω ^ (σ₃/4)`. -/
noncomputable def piRotL' : Matrix (Fin 2) (Fin 2) ℂ := !![piRho⁻¹, 0; 0, -piRho]

/-- The matrix `K = -σ₂`. -/
noncomputable def piK : Matrix (Fin 2) (Fin 2) ℂ := !![0, I; -I, 0]

theorem piRotL_mul : piRotL * piRotL' = 1 := by
  have := piRho_ne_zero
  rw [piRotL, piRotL', Matrix.mul_fin_two, Matrix.one_fin_two]
  simp [this]

/-- The right factor under a rotation by `ω`. -/
theorem sqrtG_piRho (s : ℂ) (x : ℂ) :
    sqrtG piPoly (piOmega ^ 2 * s) (piRho * x) * piK = piRotL' * sqrtG piPoly s x := by
  have e : (piRho * x) ^ 2 * piPoly (piOmega ^ 2 * s) ((piRho * x) ^ 4) =
      -(x ^ 2 * piPoly s (x ^ 4)) := by
    rw [← piRho_pow_four, piPoly, piPoly]
    linear_combination (x ^ 2 * (4 / 5 * x ^ 8 + s)) * piRho_pow_ten
  rw [sqrtG, sqrtG, e, neg_neg, piK, piRotL', mul_inv, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set a := exp (x ^ 2 * piPoly s (x ^ 4))
  set b := exp (-(x ^ 2 * piPoly s (x ^ 4)))
  refine ⟨⟨?_, by ring⟩, by ring, ?_⟩
  · linear_combination (-(Real.sqrt 2 : ℂ)⁻¹ * piRho⁻¹ * x⁻¹ * b) * I_sq
  · linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * piRho * x * a) * I_sq

theorem arg_piOmega_mul {z : ℂ} (h0 : z ≠ 0) (h : arg z ≤ 3 * π / 5) :
    arg (piOmega * z) = arg z + 2 * π / 5 ∧ (piOmega * z) ^ (1 / 4 : ℂ) =
      piRho * z ^ (1 / 4 : ℂ) := by
  have h1 : arg z + 2 * π / 5 ∈ Ioc (-π) π :=
    ⟨by linarith [neg_pi_lt_arg z, Real.pi_pos], by linarith⟩
  refine ⟨arg_exp_mul h0 h1, (exp_mul_cpow h0 h1 _).trans ?_⟩
  rw [piRho]; congr 2; push_cast; ring

theorem arg_piOmega_mul' {z : ℂ} (h0 : z ≠ 0) (h : 3 * π / 5 < arg z) :
    arg (piOmega * z) = arg z - 8 * π / 5 ∧ (piOmega * z) ^ (1 / 4 : ℂ) =
      -I * (piRho * z ^ (1 / 4 : ℂ)) := by
  have e : piOmega = exp ((-(8 * π / 5) : ℝ) * I) := by
    rw [piOmega, ← exp_periodic ((-(8 * π / 5) : ℝ) * I)]; congr 1; push_cast; ring
  have h1 : arg z + -(8 * π / 5) ∈ Ioc (-π) π :=
    ⟨by linarith, by linarith [arg_le_pi z, Real.pi_pos]⟩
  rw [e]
  refine ⟨(arg_exp_mul h0 h1).trans (by ring), (exp_mul_cpow h0 h1 _).trans ?_⟩
  have e2 : -I = exp ((-(π / 2) : ℝ) * I) := by
    push_cast
    rw [neg_mul, exp_neg, show (π / 2 * I : ℂ) = π / 2 * I from rfl, exp_pi_div_two_mul_I, inv_I]
  rw [← mul_assoc, e2, piRho, ← exp_add]; congr 2; push_cast; ring

variable {c : Fin 5 → ℂ} {s : ℂ}

/-- The contour of the problem does not depend on the multipliers. -/
theorem piRHP_mem {q : PIStokes} {z : ℂ} : z ∈ (piRHP q s).contourᶜ ↔
    z ≠ 0 ∧ ∀ k, arg z ≠ piAngle k := piAngle_sector.mem_contour_compl fun _ ↦ rfl

private theorem piK_step (c : Fin 5 → ℂ) (k : Fin 4) :
    piK * piJump (PIStokes.ofKapaev fun k ↦ c (k + 1)) k.castSucc.castSucc =
      piJump (PIStokes.ofKapaev c) k.succ.castSucc * piK := by
  fin_cases k
  · change piK * !![1, -I * c 4; 0, 1] = !![1, 0; I * c 4, 1] * piK
    rw [piK, Matrix.mul_fin_two, Matrix.mul_fin_two]; simp [← mul_assoc]
    linear_combination (-c 4) * I_sq
  · change piK * !![1, 0; I * c 0, 1] = !![1, -I * c 0; 0, 1] * piK
    rw [piK, Matrix.mul_fin_two, Matrix.mul_fin_two]; simp [← mul_assoc]
    linear_combination (-c 0) * I_sq
  · change piK * !![1, -I * c 1; 0, 1] = !![1, 0; I * c 1, 1] * piK
    rw [piK, Matrix.mul_fin_two, Matrix.mul_fin_two]; simp [← mul_assoc]
    linear_combination (-c 1) * I_sq
  · change piK * !![1, 0; I * c 2, 1] = !![1, -I * c 2; 0, 1] * piK
    rw [piK, Matrix.mul_fin_two, Matrix.mul_fin_two]; simp [← mul_assoc]
    linear_combination (-c 2) * I_sq

/-- The connection matrices of the two problems, before the cut. -/
private theorem piConn_low (c : Fin 5 → ℂ) (k : Fin 5) :
    piJump (PIStokes.ofKapaev c) 0 * piK *
      partialProd (piJump (PIStokes.ofKapaev fun k ↦ c (k + 1))) k.castSucc =
      partialProd (piJump (PIStokes.ofKapaev c)) k.succ * piK := by
  induction k using Fin.induction with
  | zero =>
    change _ * 1 = 1 * piJump (PIStokes.ofKapaev c) 0 * piK
    rw [Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    change piJump (PIStokes.ofKapaev c) 0 * piK * (partialProd _ k.castSucc.castSucc * _) =
      partialProd _ k.castSucc.succ * _ * piK
    rw [← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    exact piK_step c k

/-- The connection matrices of the two problems, across the cut. -/
private theorem piConn_cut (hc : IsKapaev c) :
    piJump (PIStokes.ofKapaev c) 0 * piK *
      partialProd (piJump (PIStokes.ofKapaev fun k ↦ c (k + 1))) 4 = -I • 1 := by
  have h1 := piConn_low c 4
  have h2 := (isCyclic_ofKapaev.2 hc).partialProd
  have h3 : partialProd (piJump (PIStokes.ofKapaev c)) (Fin.last 5) = !![0, 1; -1, 0] := by
    have h4 : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] = 1 := by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
    rw [← Matrix.mul_one (partialProd _ _), ← h4, ← Matrix.mul_assoc]
    change partialProd _ (Fin.last 5) * piJump (PIStokes.ofKapaev c) (Fin.last 5) * _ = _
    rw [h2, Matrix.one_mul]
  refine h1.trans ?_
  change partialProd _ (Fin.last 5) * piK = _
  rw [h3, piK, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem piConn_last (hc : IsKapaev c) :
    piJump (PIStokes.ofKapaev c) 0 * piK *
      partialProd (piJump (PIStokes.ofKapaev fun k ↦ c (k + 1))) 5 =
      partialProd (piJump (PIStokes.ofKapaev c)) 1 * (-I • 1) := by
  change _ * (partialProd _ 4 * piJump (PIStokes.ofKapaev fun k ↦ c (k + 1)) 4) =
    1 * piJump (PIStokes.ofKapaev c) 0 * _
  rw [← Matrix.mul_assoc, piConn_cut hc, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.one_mul]
  rfl

/-- **The five-fold rotation.** The solution of the rotated problem, off the contour and off the
ray `arg ζ = 3π/5`, where `ω ζ` crosses the cut. -/
theorem pi_rotation (hc : IsKapaev c) {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (piRHP (PIStokes.ofKapaev c) (piOmega ^ 2 * s)).IsSolution Ψ) :
    ∃ Φ, (piRHP (PIStokes.ofKapaev fun k ↦ c (k + 1)) s).IsSolution Φ ∧
      ∀ z, z ≠ 0 → (∀ k, arg z ≠ piAngle k) → arg z ≠ 3 * π / 5 →
        piOmega * z ∈ (piRHP (PIStokes.ofKapaev c) (piOmega ^ 2 * s)).contourᶜ ∧
        Φ z = piRotL * Ψ (piOmega * z) * (if arg z < 3 * π / 5 then piK else -I • 1) ∧
        Φ z * (sqrtGauge piPoly s z)⁻¹ = piRotL * (Ψ (piOmega * z) *
          (sqrtGauge piPoly (piOmega ^ 2 * s) (piOmega * z))⁻¹) * piRotL' := by
  have hπ := Real.pi_pos
  have hcy := isCyclic_ofKapaev.2 hc
  have hcy' := isCyclic_ofKapaev.2 hc.shift
  have hD := pi_isSqrtData hcy
  have hD' := pi_isSqrtData hcy'
  obtain ⟨F, hF, hF'⟩ := exists_entire_of_bounded hD.sector (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    hD.det_jump hD.cyclic hΨ.differentiableOn hΨ.hasJump hΨ.localBehavior
  set M := piJump (PIStokes.ofKapaev c) 0 * piK with hM
  set G := fun z ↦ piRotL * F (piOmega * z) * M with hG
  have hGd : Differentiable ℂ G :=
    ((hF.comp (differentiable_id.const_mul piOmega)).const_mul piRotL).mul_const M
  set q' := PIStokes.ofKapaev fun k ↦ c (k + 1) with hq'
  obtain ⟨g1, g2, g3⟩ := entire_mul_sectorForm (D := rayJumpData piAngle (piJump q')) hD'.sector
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hD'.cyclic hGd
  set Φ := fun z ↦ G z * sectorForm piAngle (fun _ ↦ 1) (partialProd (piJump q')) z with hΦ
  -- the values in the sectors
  have hval : ∀ {z : ℂ} {k j : Fin 6} {N : Matrix (Fin 2) (Fin 2) ℂ}, z ≠ 0 →
      arg z ∈ Ioo (sectorLo piAngle k) (piAngle k) →
      arg (piOmega * z) ∈ Ioo (sectorLo piAngle j) (piAngle j) →
      M * partialProd (piJump q') k = partialProd (piJump (PIStokes.ofKapaev c)) j * N →
      piOmega * z ∈ (piRHP (PIStokes.ofKapaev c) (piOmega ^ 2 * s)).contourᶜ ∧
        Φ z = piRotL * Ψ (piOmega * z) * N := by
    intro z k j N h0 hk hj hN
    have h0' : piOmega * z ≠ 0 := mul_ne_zero piOmega_ne_zero h0
    have hmem : piOmega * z ∈ (piRHP (PIStokes.ofKapaev c) (piOmega ^ 2 * s)).contourᶜ := by
      refine piRHP_mem.2 ⟨h0', fun i hi ↦ ?_⟩
      rw [hi] at hj
      rcases lt_or_ge i j with h | h
      · exact (piAngle_sector.le_sectorLo h).not_gt hj.1
      · exact (piAngle_sector.strictMono.monotone h).not_gt hj.2
    refine ⟨hmem, ?_⟩
    rw [hF' _ hmem, sectorForm_isSectorial piAngle_sector _ _ j _ h0' hj]
    change G z * sectorForm piAngle (fun _ ↦ 1) (partialProd (piJump q')) z = _
    rw [sectorForm_isSectorial piAngle_sector _ _ k _ h0 hk]
    beta_reduce
    rw [Matrix.one_mul, Matrix.one_mul, hG]
    beta_reduce
    rw [Matrix.mul_assoc _ M, hN]
    simp only [Matrix.mul_assoc]
  have key : ∀ z, z ≠ 0 → (∀ k, arg z ≠ piAngle k) → arg z ≠ 3 * π / 5 →
      piOmega * z ∈ (piRHP (PIStokes.ofKapaev c) (piOmega ^ 2 * s)).contourᶜ ∧
        Φ z = piRotL * Ψ (piOmega * z) * (if arg z < 3 * π / 5 then piK else -I • 1) := by
    intro z h0 hz h3
    obtain ⟨-, k, hk⟩ := piAngle_sector.exists_sector
      (D := rayJumpData piAngle (piJump q')) (fun _ ↦ rfl)
      ((piAngle_sector.mem_contour_compl fun _ ↦ rfl).2 ⟨h0, hz⟩)
    by_cases h4 : arg z < 3 * π / 5
    · rw [ite_eq_left h4]
      have h5 := (arg_piOmega_mul h0 h4.le).1
      match k with
      | 0 =>
        have h6 : -π < arg z := hk.1
        have h7 : arg z < -(4 * π / 5) := hk.2
        refine hval h0 hk (j := 1) ?_ (piConn_low c 0)
        rw [h5]; exact ⟨show -(4 * π / 5) < _ by linarith, show _ < -(2 * π / 5) by linarith⟩
      | 1 =>
        have h6 : -(4 * π / 5) < arg z := hk.1
        have h7 : arg z < -(2 * π / 5) := hk.2
        refine hval h0 hk (j := 2) ?_ (piConn_low c 1)
        rw [h5]; exact ⟨show -(2 * π / 5) < _ by linarith, show _ < (0 : ℝ) by linarith⟩
      | 2 =>
        have h6 : -(2 * π / 5) < arg z := hk.1
        have h7 : arg z < 0 := hk.2
        refine hval h0 hk (j := 3) ?_ (piConn_low c 2)
        rw [h5]; exact ⟨show (0 : ℝ) < _ by linarith, show _ < 2 * π / 5 by linarith⟩
      | 3 =>
        have h6 : 0 < arg z := hk.1
        have h7 : arg z < 2 * π / 5 := hk.2
        refine hval h0 hk (j := 4) ?_ (piConn_low c 3)
        rw [h5]; exact ⟨show 2 * π / 5 < _ by linarith, show _ < 4 * π / 5 by linarith⟩
      | 4 =>
        have h6 : 2 * π / 5 < arg z := hk.1
        refine hval h0 hk (j := 5) ?_ (piConn_low c 4)
        rw [h5]; exact ⟨show 4 * π / 5 < _ by linarith, show _ < π by linarith⟩
      | 5 =>
        have h6 : 4 * π / 5 < arg z := hk.1
        linarith
    · rw [ite_eq_right h4]
      have h4' : 3 * π / 5 < arg z := lt_of_le_of_ne (not_lt.1 h4) h3.symm
      have h5 := (arg_piOmega_mul' h0 h4').1
      have h8 : k = 4 ∨ k = 5 := by
        by_contra! h9
        have h10 : k ≤ 3 := by
          have := k.isLt
          have h11 : (k : ℕ) ≠ 4 := fun h ↦ h9.1 (Fin.ext h)
          have h12 : (k : ℕ) ≠ 5 := fun h ↦ h9.2 (Fin.ext h)
          exact Fin.le_def.2 (show (k : ℕ) ≤ 3 by omega)
        have h11 : arg z < 2 * π / 5 :=
          hk.2.trans_le (piAngle_sector.strictMono.monotone h10)
        linarith
      rcases h8 with rfl | rfl
      · have h7 : arg z < 4 * π / 5 := hk.2
        refine hval h0 hk (j := 0) ?_ ((piConn_cut hc).trans (Matrix.one_mul _).symm)
        rw [h5]; exact ⟨show -π < _ by linarith, show _ < -(4 * π / 5) by linarith⟩
      · have h6 : 4 * π / 5 < arg z := hk.1
        have h7 : arg z < π := hk.2
        refine hval h0 hk (j := 1) ?_ (piConn_last hc)
        rw [h5]; exact ⟨show -(4 * π / 5) < _ by linarith, show _ < -(2 * π / 5) by linarith⟩
  -- the right factors
  have hgauge : ∀ z, z ≠ 0 → arg z ≠ 3 * π / 5 →
      sqrtGauge piPoly (piOmega ^ 2 * s) (piOmega * z) *
        (if arg z < 3 * π / 5 then piK else -I • 1) = piRotL' * sqrtGauge piPoly s z := by
    intro z h0 h3
    rw [sqrtGauge_eq, sqrtGauge_eq]
    by_cases h4 : arg z < 3 * π / 5
    · rw [ite_eq_left h4, (arg_piOmega_mul h0 h4.le).2, sqrtG_piRho]
    · have h4' : 3 * π / 5 < arg z := lt_of_le_of_ne (not_lt.1 h4) h3.symm
      rw [ite_eq_right h4, (arg_piOmega_mul' h0 h4').2, sqrtG_rotate, ← sqrtG_piRho,
        Matrix.mul_assoc]
      congr 1
      rw [piK]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  have hfull : ∀ z, z ≠ 0 → (∀ k, arg z ≠ piAngle k) → arg z ≠ 3 * π / 5 →
      Φ z * (sqrtGauge piPoly s z)⁻¹ = piRotL * (Ψ (piOmega * z) *
          (sqrtGauge piPoly (piOmega ^ 2 * s) (piOmega * z))⁻¹) * piRotL' := by
    intro z h0 hz h3
    have h0' : piOmega * z ≠ 0 := mul_ne_zero piOmega_ne_zero h0
    have d1 : IsUnit (sqrtGauge piPoly s z).det := by rw [det_sqrtGauge h0]; exact isUnit_one
    have d2 : IsUnit (sqrtGauge piPoly (piOmega ^ 2 * s) (piOmega * z)).det := by
      rw [det_sqrtGauge h0']; exact isUnit_one
    have e : (if arg z < 3 * π / 5 then piK else -I • 1) * (sqrtGauge piPoly s z)⁻¹ =
        (sqrtGauge piPoly (piOmega ^ 2 * s) (piOmega * z))⁻¹ * piRotL' := by
      have h6 := hgauge z h0 h3
      calc _ = (sqrtGauge piPoly (piOmega ^ 2 * s) (piOmega * z))⁻¹ *
            (sqrtGauge piPoly (piOmega ^ 2 * s) (piOmega * z) *
              (if arg z < 3 * π / 5 then piK else -I • 1)) * (sqrtGauge piPoly s z)⁻¹ := by
              rw [← Matrix.mul_assoc _ (sqrtGauge _ _ _), Matrix.nonsing_inv_mul _ d2,
                Matrix.one_mul]
        _ = _ := by
              rw [h6, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ d1,
                Matrix.mul_one]
    rw [(key z h0 hz h3).2, Matrix.mul_assoc _ _ (sqrtGauge _ _ _)⁻¹, e]
    simp only [Matrix.mul_assoc]
  refine ⟨Φ, ⟨g1, g2, g3, ?_⟩, fun z h0 hz h3 ↦
    ⟨(key z h0 hz h3).1, (key z h0 hz h3).2, hfull z h0 hz h3⟩⟩
  -- the behaviour at infinity
  set S := (rayJumpData piAngle (piJump q')).contourᶜ with hS
  have hSo : IsOpen S := hD'.isPiecewiseLinear.isClosed.isOpen_compl
  have hmem : ∀ {z}, z ∈ S ↔ z ≠ 0 ∧ ∀ k, arg z ≠ piAngle k :=
    piAngle_sector.mem_contour_compl fun _ ↦ rfl
  have hsl : ∀ {z}, z ∈ S → z ∈ slitPlane := fun hz ↦ hD'.mem_slitPlane hz
  have hinf : (fun z ↦ Φ z * (sqrtGauge piPoly s z)⁻¹ - 1) =O[cobounded ℂ ⊓ 𝓟 S]
      fun z ↦ ‖z‖ ^ (-1 : ℝ) := by
    refine isBigO_of_dense (S' := S ∩ {z | arg z ≠ 3 * π / 5}) inter_subset_left ?_ ?_ ?_
    · intro z hz
      by_cases h3 : arg z = 3 * π / 5
      · have h0 := (hmem.1 hz).1
        have ht : Tendsto (fun t : ℝ ↦ exp (t * I) * z) (𝓝[≠] 0) (𝓝 z) := by
          have h1 : Continuous fun t : ℝ ↦ exp (t * I) * z := by fun_prop
          have h2 := h1.tendsto 0
          simp only [ofReal_zero, zero_mul, exp_zero, one_mul] at h2
          exact h2.mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto ht ?_
        have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ Ioo (-(π / 5)) (π / 5) :=
          nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
        filter_upwards [ht.eventually (hSo.mem_nhds hz), h1, self_mem_nhdsWithin] with t ht1 ht2 ht3
        refine ⟨ht1, ?_⟩
        change arg _ ≠ _
        rw [arg_exp_mul h0 (by rw [h3]; exact ⟨by linarith [ht2.1], by linarith [ht2.2]⟩), h3]
        intro h
        exact ht3 (by simpa using h)
      · exact subset_closure ⟨hz, h3⟩
    · refine ContinuousOn.sub (g1.continuousOn.mul fun z hz ↦ ?_) continuousOn_const
      refine (DifferentiableAt.matrix_inv_of_ne (hasDerivAt_sqrtGauge hD'.hasDerivAt
        (hsl hz)).differentiableAt ?_).continuousAt.continuousWithinAt
      rw [det_sqrtGauge (slitPlane_ne_zero (hsl hz))]; exact one_ne_zero
    · have ht : Tendsto (fun z ↦ piOmega * z) (cobounded ℂ ⊓ 𝓟 (S ∩ {z | arg z ≠ 3 * π / 5}))
          (piRHP (PIStokes.ofKapaev c) (piOmega ^ 2 * s)).atInfinity := by
        refine Tendsto.inf ?_ (tendsto_principal_principal.2 fun z hz ↦
          (key z (hmem.1 hz.1).1 (hmem.1 hz.1).2 hz.2).1)
        rw [← tendsto_norm_atTop_iff_cobounded]
        simp only [norm_mul, norm_piOmega, one_mul]
        exact tendsto_norm_cobounded_atTop
      have h1 := hΨ.isBigO.comp_tendsto ht
      have h2 : (fun z ↦ piRotL * (Ψ (piOmega * z) *
          (sqrtGauge piPoly (piOmega ^ 2 * s) (piOmega * z))⁻¹ - 1) * piRotL')
          =O[cobounded ℂ ⊓ 𝓟 (S ∩ {z | arg z ≠ 3 * π / 5})] fun z ↦ ‖z‖ ^ (-1 : ℝ) := by
        have h3 := ((isBigO_const_const piRotL (one_ne_zero (α := ℝ)) _).mul
          (h1.congr_left (f₂ := fun z ↦ Ψ (piOmega * z) *
            (sqrtGauge piPoly (piOmega ^ 2 * s) (piOmega * z))⁻¹ - 1) fun z ↦ by
              change (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * _ * _ - 1 = _
              rw [inv_one, Matrix.one_mul]; rfl)).mul
          (isBigO_const_const piRotL' (one_ne_zero (α := ℝ)) _)
        refine h3.congr_right fun z ↦ ?_
        simp only [Function.comp_apply, norm_mul, norm_piOmega, one_mul, mul_one]
        rfl
      refine h2.congr' ?_ .rfl
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      rw [hfull z (hmem.1 hz.1).1 (hmem.1 hz.1).2 hz.2, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, piRotL_mul]
  refine hinf.congr_left fun z ↦ ?_
  change _ = (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * _ * _ - 1
  rw [inv_one, Matrix.one_mul]; rfl

/-! ### The coefficients and the Painlevé function -/

section Family

variable {U V : Set ℂ} {Ψ Ψ' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {C C' : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The coefficients at infinity of the rotated solution. -/
theorem pi_rotation_coeff (hc : IsKapaev c) (h : IsPIFamily (PIStokes.ofKapaev c) V Ψ C)
    (h' : IsPIFamily (PIStokes.ofKapaev fun k ↦ c (k + 1)) U Ψ' C') (hs : s ∈ U)
    (hsV : piOmega ^ 2 * s ∈ V) {k : ℕ} (hk : k < 3) :
    C' k s = (piOmega ^ k)⁻¹ • (piRotL * C k (piOmega ^ 2 * s) * piRotL') := by
  have hπ := Real.pi_pos
  obtain ⟨Φ, hΦ, hΦ'⟩ := pi_rotation hc (h.isSolution _ hsV)
  set l := cobounded ℂ ⊓ 𝓟 {z : ℂ | z ≠ 0 ∧ arg z = π / 5} with hl
  have hang : ∀ k, π / 5 ≠ piAngle k := by
    intro k
    fin_cases k <;> simp only [piAngle, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> intro h <;> linarith
  have h3 : π / 5 ≠ 3 * π / 5 := by intro h; linarith
  have : l.NeBot := by
    have ht : Tendsto (fun r : ℝ ↦ (r : ℂ) * exp ((π / 5 : ℝ) * I)) atTop l := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · rw [← tendsto_norm_atTop_iff_cobounded]
        simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real]
        exact tendsto_norm_atTop_atTop
      · filter_upwards [eventually_gt_atTop 0] with r hr
        refine ⟨mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _), ?_⟩
        rw [arg_ofReal_mul hr, arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨by linarith, by linarith⟩
    exact ht.neBot
  have hle : ∀ q : PIStokes, l ≤ cobounded ℂ ⊓ 𝓟 (rayJumpData piAngle (piJump q)).contourᶜ :=
    fun q ↦ inf_le_inf_left _ (principal_mono.2 fun z hz ↦
      (piAngle_sector.mem_contour_compl fun _ ↦ rfl).2 ⟨hz.1, fun k ↦ hz.2 ▸ hang k⟩)
  have hrot : Tendsto (fun z ↦ piOmega * z) l
      (cobounded ℂ ⊓ 𝓟 (rayJumpData piAngle (piJump (PIStokes.ofKapaev c))).contourᶜ) := by
    refine Tendsto.inf ?_ (tendsto_principal_principal.2 fun z hz ↦
      (hΦ' z hz.1 (fun k ↦ hz.2 ▸ hang k) (hz.2 ▸ h3)).1)
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_mul, norm_piOmega, one_mul]
    exact tendsto_norm_cobounded_atTop
  have e1 : HasExpansion l 3 (fun k ↦ (piOmega ^ k)⁻¹ • C k (piOmega ^ 2 * s))
      fun z ↦ Ψ (piOmega ^ 2 * s) (piOmega * z) *
        (sqrtGauge piPoly (piOmega ^ 2 * s) (piOmega * z))⁻¹ := by
    refine ((h.expansion _ hsV).hasExpansion.comp_tendsto hrot).congr (fun z ↦ ?_) fun z ↦ ?_
    · simp only [Function.comp_apply, mul_pow, mul_inv, smul_smul]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
    · simp only [Function.comp_apply, norm_mul, norm_piOmega, one_mul]
  have e2 := (h'.expansion s hs).hasExpansion.mono (N' := 3) le_rfl inf_le_left
  have e3 : HasExpansion l 3 (fun k ↦ C' k s) fun z ↦ Ψ' s z * (sqrtGauge piPoly s z)⁻¹ :=
    IsBigO.mono e2 (hle _)
  refine (e3.unique inf_le_left (((e1.const_mul piRotL).mul_const piRotL').congr ?_
    fun _ _ ↦ rfl) k hk).trans ?_
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    have hz' := hΦ' z hz.1 (fun k ↦ hz.2 ▸ hang k) (hz.2 ▸ h3)
    rw [← hz'.2.2, pi_unique (isCyclic_ofKapaev.2 hc.shift) hΦ (h'.isSolution s hs) z
      (piRHP_mem.2 ⟨hz.1, fun k ↦ hz.2 ▸ hang k⟩)]
  · rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **The rotation of the Painlevé function**: `H` becomes `ω² H (ω² s)` and `y` becomes
`ω⁻¹ y (ω² s)`. -/
theorem pi_rotation_y (hc : IsKapaev c) (h : IsPIFamily (PIStokes.ofKapaev c) V Ψ C)
    (h' : IsPIFamily (PIStokes.ofKapaev fun k ↦ c (k + 1)) U Ψ' C') (hU : IsOpen U)
    (hV : IsOpen V) (hs : s ∈ U) (hsV : piOmega ^ 2 * s ∈ V) :
    sqrtH C' s = piOmega ^ 2 * sqrtH C (piOmega ^ 2 * s) ∧
      piY C' s = piOmega⁻¹ * piY C (piOmega ^ 2 * s) := by
  have h0 := piRho_ne_zero
  have h1 := piOmega_ne_zero
  have key : ∀ t ∈ U, piOmega ^ 2 * t ∈ V →
      sqrtH C' t = piOmega ^ 2 * sqrtH C (piOmega ^ 2 * t) := by
    intro t ht htV
    rw [sqrtH, pi_rotation_coeff hc h h' ht htV (by norm_num), sqrtH]
    simp only [piRotL, piRotL', Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, pow_one, zero_mul, mul_zero, add_zero, zero_add]
    rw [inv_mul_eq_div, mul_div_assoc', div_eq_iff h1, ← piRho_pow_four]
    linear_combination (-I * C 1 ((piRho ^ 4) ^ 2 * t) 0 1 * piRho ^ 2) * piRho_pow_ten
  refine ⟨key s hs hsV, ?_⟩
  have h2 := (hasDerivAt_piH (isCyclic_ofKapaev.2 hc) h hV hsV)
  have h3 : HasDerivAt (fun t ↦ piOmega ^ 2 * t) (piOmega ^ 2) s := by
    simpa using (hasDerivAt_id s).const_mul (piOmega ^ 2)
  have h4 := (h2.comp s h3).const_mul (piOmega ^ 2)
  have h5 : HasDerivAt (sqrtH C') (piOmega ^ 2 * (-piY C (piOmega ^ 2 * s) * piOmega ^ 2)) s := by
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hs, h3.continuousAt.eventually (hV.mem_nhds hsV)] with t ht htV
    exact key t ht htV
  have h6 := h5.unique (hasDerivAt_piH (isCyclic_ofKapaev.2 hc.shift) h' hU hs)
  have h7 : piOmega ^ 5 = 1 := by
    rw [← piRho_pow_four, ← pow_mul, show 4 * 5 = 10 * 2 by norm_num, pow_mul, piRho_pow_ten]
    norm_num
  rw [eq_inv_mul_iff_mul_eq₀ h1]
  linear_combination piOmega * h6 + piY C (piOmega ^ 2 * s) * h7

/-- **The five tritronquée solutions** are rotations of each other:
`y_{r+1}(s) = ω⁻¹ y_r (ω² s)`. -/
theorem tritronquee_rotation (r : Fin 5)
    (h : IsPIFamily (PIStokes.ofKapaev (tritronquee r)) V Ψ C)
    (h' : IsPIFamily (PIStokes.ofKapaev (tritronquee (r + 1))) U Ψ' C') (hU : IsOpen U)
    (hV : IsOpen V) (hs : s ∈ U) (hsV : piOmega ^ 2 * s ∈ V) :
    piY C' s = piOmega⁻¹ * piY C (piOmega ^ 2 * s) := by
  rw [← tritronquee_shift] at h'
  exact (pi_rotation_y (tritronquee_isKapaev r) h h' hU hV hs hsV).2

end Family

end RiemannHilbert
