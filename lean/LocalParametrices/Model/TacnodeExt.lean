module

public import LocalParametrices.Model.HardEdgePainleve
public import LocalParametrices.Model.HardEdgeSchwarz
public import LocalParametrices.RiemannHilbert.Gauge

/-!
# Extensions for the tacnode and hard-edge tacnode model problems

1. **Third zero-curvature equation for the hard-edge tacnode** (Chapter 10, §10.2):
   `htac_zero_curvature_VW_algebra` and `IsHtacFamily.zero_curvature_VW` prove
   `∂_τ V(ζ) - ∂_s W(ζ) + [V(ζ), W(ζ)] = 0` for the explicit matrices `V(ζ)` and `W(ζ)` of
   (10.2.4).
2. **Reality of the residue entries from Schwarz reflection** (Chapters 10 & 20):
   `tac_coeff_schwarz`, `htac_coeff_schwarz`, and `htac_entries_real` deduce from `tac_schwarz`
   and `htac_schwarz` that `S conj(M_k) S = M_k` and hence `a, b, c, d, e, f, g, h` are all real.
3. **Six-ray collapse** (Remark 20.2 & Remark 10.3):
   `tacJump_comm_quad`, `htacJump_comm_quad`, `tacJump6`, `htacJump6`, `tacJump6_cyclic`,
   `htacJump6_mono_eq`, `tacRHP6_admissible`, `htacRHP6_admissible`, and the full analytic
   collapses `tac_collapse_6ray` and `htac_collapse_6ray`.
4. **Dilation symmetry** (Remark 20.3 & Remark 10.3, via `Gauge.lean`'s `comp_affine`):
   `tac_isSolution_dilation`, `tac_dilation`, `tacShift_isSolution_dilation`, `tacShift_dilation`,
   `htac_isSolution_dilation`, and `htac_dilation`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real Matrix

namespace RiemannHilbert

/-- `ring`, using `I² = -1`. -/
local macro "ring_I" : tactic => `(tactic| first
  | ring1
  | (ring_nf; simp only [I_sq, I_pow_three, I_pow_four]; ring1))

/-! ### 1. Hard-edge tacnode: third zero-curvature equation `∂_τ V - ∂_s W + [V, W] = 0` -/

section HardEdgeThirdZeroCurvature

/-- The full `s`-Lax matrix `V(ζ) = ζ P_s + V₀` of (10.2.4). -/
noncomputable def htacVFull (s τ c d ζ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ζ • tacPL 1 1 0 + htacVmat s τ c d

/-- The full `τ`-Lax matrix `W(ζ) = ζ P_τ + W₀` of (10.2.4). -/
noncomputable def htacWFull (b d f h ζ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ζ • tacPL 0 0 1 + htacWmat b d f h

/-- The `τ`-derivative matrix `∂_τ V(ζ)` in terms of `c_τ, d_τ`. -/
noncomputable def htacVdτ (τ c d cτ dτ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 : ℂ) • !![cτ, dτ, 0, 0; dτ, cτ, 0, 0;
    I * (-2 * c * cτ + 2 * d * dτ), 2 * I * (d + τ * dτ), -cτ, -dτ;
    -(2 * I * (d + τ * dτ)), -(I * (-2 * c * cτ + 2 * d * dτ)), -dτ, -cτ]

/-- The `s`-derivative matrix `∂_s W(ζ)` in terms of `b_s, d_s, f_s, h_s`. -/
noncomputable def htacWds (bs ds fs hs : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -(2 * bs), 0, -(2 * I * ds); -(2 * bs), 0, 2 * I * ds, 0;
    0, -(2 * I * fs), 0, -(2 * hs); 2 * I * fs, 0, -(2 * hs), 0]

set_option linter.flexible false in
/-- **Algebraic third zero-curvature equation**:
under the Painlevé II relations (10.2.2) and the first-order `(s, τ)` derivative formulas from
`hasDerivAt_entries`, `∂_τ V(ζ) - ∂_s W(ζ) + [V(ζ), W(ζ)] = 0` holds identically for all `ζ`. -/
theorem htac_zero_curvature_VW_algebra (ν s τ b c d ζ : ℂ) :
    let X := (c + τ) * d - b
    let h := b - 2 * τ * d
    let f := -2 * b * c + c ^ 2 * d + 2 * τ * c * d + 2 * τ ^ 2 * d - d ^ 3 - 2 * s * d + ν
    let dτ := -(4 * τ * X)
    let cτ := -(4 * τ * d ^ 2)
    let ds := 4 * X
    let cs := 4 * d ^ 2 + 2 * s
    let bs := cs * d + c * ds - 4 * ((2 * s - τ ^ 2) * d + 2 * d ^ 3 - ν / 2) + τ * ds
    let hs := bs - 2 * τ * ds
    let fs := -2 * (bs * c + b * cs) + 2 * c * cs * d + c ^ 2 * ds +
      2 * τ * (cs * d + c * ds) + 2 * τ ^ 2 * ds - 3 * d ^ 2 * ds - 2 * (d + s * ds)
    htacVdτ τ c d cτ dτ - htacWds bs ds fs hs +
      (htacVFull s τ c d ζ * htacWFull b d f h ζ -
        htacWFull b d f h ζ * htacVFull s τ c d ζ) = 0 := by
  intro X h f dτ cτ ds cs bs hs fs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [htacVdτ, htacWds, htacVFull, htacWFull, htacVmat, htacWmat, tacPL,
      X, h, f, dτ, cτ, ds, cs, bs, hs, fs] <;>
    ring_I

/-- **Third zero-curvature equation along `(s, τ)` families of hard-edge tacnode solutions**:
given an `s`-curve family `(s ↦ (s, τ₀))` and a `τ`-curve family `(τ ↦ (s₀, τ))` meeting at
`(s₀, τ₀)`, the Lax matrices `V(ζ)` and `W(ζ)` of (10.2.4) satisfy
`∂_τ V(ζ) - ∂_s W(ζ) + [V(ζ), W(ζ)] = 0` for every `ζ : ℂ`. -/
theorem IsHtacFamily.zero_curvature_VW {φ₁ φ₂ : ℝ} {ν c₀ : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ}
    {Us Uτ : Set ℂ} {Ns Nτ : ℕ} {s₀ τ₀ : ℂ}
    {Ψs Ψτ : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ} {Cs Cτ : ℕ → ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hφ : IsTacAngles φ₁ φ₂) (hUs : IsOpen Us) (hUτ : IsOpen Uτ)
    (hs₀ : s₀ ∈ Us) (hτ₀ : τ₀ ∈ Uτ) (hA : IsHtacConn ν c₀ A) (hν : c₀ = 0 ∨ 1 ≤ 2 * ν.re)
    (hFs : IsHtacFamily φ₁ φ₂ 1 1 ν c₀ A id id (fun _ ↦ τ₀) Us (Ns + 3) Ψs Cs)
    (hFτ : IsHtacFamily φ₁ φ₂ 1 1 ν c₀ A (fun _ ↦ s₀) (fun _ ↦ s₀) id Uτ (Nτ + 3) Ψτ Cτ)
    (ζ : ℂ) :
    ∃ dV dW : Matrix (Fin 4) (Fin 4) ℂ,
      HasDerivAt (fun τ ↦ htacVFull s₀ τ (tacc Cτ τ) (tacd Cτ τ) ζ) dV τ₀ ∧
      HasDerivAt (fun s ↦ htacWFull (Cs 1 s 0 1) (tacd Cs s) (-I * Cs 1 s 2 1)
        (Cs 1 s 0 1 - 2 * τ₀ * tacd Cs s) ζ) dW s₀ ∧
      dV - dW +
        (htacVFull s₀ τ₀ (tacc Cs s₀) (tacd Cs s₀) ζ *
          htacWFull (Cs 1 s₀ 0 1) (tacd Cs s₀) (-I * Cs 1 s₀ 2 1)
            (Cs 1 s₀ 0 1 - 2 * τ₀ * tacd Cs s₀) ζ -
          htacWFull (Cs 1 s₀ 0 1) (tacd Cs s₀) (-I * Cs 1 s₀ 2 1)
            (Cs 1 s₀ 0 1 - 2 * τ₀ * tacd Cs s₀) ζ *
          htacVFull s₀ τ₀ (tacc Cs s₀) (tacd Cs s₀) ζ) = 0 := by
  have hDs : IsTacCurve φ₁ φ₂ 1 1 id id (fun _ ↦ τ₀) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) Us :=
    ⟨hφ, one_pos, one_pos, hUs, fun t ↦ hasDerivAt_id t, fun t ↦ hasDerivAt_id t,
      fun t ↦ hasDerivAt_const t τ₀⟩
  have hDτ : IsTacCurve φ₁ φ₂ 1 1 (fun _ ↦ s₀) (fun _ ↦ s₀) id (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 1) Uτ :=
    ⟨hφ, one_pos, one_pos, hUτ, fun t ↦ hasDerivAt_const t s₀, fun t ↦ hasDerivAt_const t s₀,
      fun t ↦ hasDerivAt_id t⟩
  -- Uniqueness at `(s₀, τ₀)` identifies the expansions `Cs 1 s₀ = Cτ 1 τ₀`.
  have hC1_eq : Cτ 1 τ₀ = Cs 1 s₀ := by
    have := ((htacData φ₁ φ₂ ν).isPiecewiseLinear hφ.sector.disjoint).neBot_infinity
    have hsol_s := hFs.isSolution s₀ hs₀
    have hsol_τ := hFτ.isSolution τ₀ hτ₀
    have hexp_s := (hFs.expansion s₀ hs₀).hasExpansion.mono (N' := 2) (by omega) inf_le_left
    have hexp_τ := (hFτ.expansion τ₀ hτ₀).hasExpansion.mono (N' := 2) (by omega) inf_le_left
    have hsame : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (htacData φ₁ φ₂ ν).contourᶜ,
        Ψτ τ₀ z * ((htacRHP φ₁ φ₂ 1 1 ν c₀ A s₀ s₀ ((1 ^ 2 + 1 ^ 2) / 2 * τ₀)).rightFactor z)⁻¹ =
        Ψs s₀ z *
          ((htacRHP φ₁ φ₂ 1 1 ν c₀ A s₀ s₀ ((1 ^ 2 + 1 ^ 2) / 2 * τ₀)).rightFactor z)⁻¹ := by
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      rw [htac_unique hφ hA.det hsol_τ hsol_s hz]
    exact (hexp_τ.congr hsame fun _ _ ↦ rfl).unique inf_le_left hexp_s 1 (by omega)
  have hc_eq : tacc Cτ τ₀ = tacc Cs s₀ := by simp [tacc, hC1_eq]
  have hd_eq : tacd Cτ τ₀ = tacd Cs s₀ := by simp [tacd, hC1_eq]
  have hb_eq : Cτ 1 τ₀ 0 1 = Cs 1 s₀ 0 1 := by rw [hC1_eq]
  -- Extract the `(s, τ)` derivatives from `hasDerivAt_entries`.
  obtain ⟨hds, hcs, hbmts⟩ := hFs.hasDerivAt_entries hDs hA hν hs₀ rfl
  obtain ⟨hdτ, hcτ, -⟩ := hFτ.hasDerivAt_entries hDτ hA hν hτ₀ rfl
  set b := Cs 1 s₀ 0 1
  set c := tacc Cs s₀
  set d := tacd Cs s₀
  set X := (c + τ₀) * d - b
  set dτ_v := -(4 * τ₀ * X)
  set cτ_v := -(4 * τ₀ * d ^ 2)
  set ds_v := 4 * X
  set cs_v := 4 * d ^ 2 + 2 * s₀
  set bs_v := cs_v * d + c * ds_v - 4 * ((2 * s₀ - τ₀ ^ 2) * d + 2 * d ^ 3 - ν / 2) + τ₀ * ds_v
  set hs_v := bs_v - 2 * τ₀ * ds_v
  set fs_v := -2 * (bs_v * c + b * cs_v) + 2 * c * cs_v * d + c ^ 2 * ds_v +
    2 * τ₀ * (cs_v * d + c * ds_v) + 2 * τ₀ ^ 2 * ds_v - 3 * d ^ 2 * ds_v - 2 * (d + s₀ * ds_v)
  have hdτ' : HasDerivAt (tacd Cτ) dτ_v τ₀ := by
    refine hdτ.congr_deriv ?_
    simp only [dτ_v, X, hc_eq, hd_eq, hb_eq, id_eq]; ring
  have hcτ' : HasDerivAt (tacc Cτ) cτ_v τ₀ := by
    refine hcτ.congr_deriv ?_
    simp only [cτ_v, hd_eq, id_eq]; ring
  have hds' : HasDerivAt (tacd Cs) ds_v s₀ := by
    refine hds.congr_deriv ?_
    simp only [ds_v, X, b, c, d]; ring
  have hcs' : HasDerivAt (tacc Cs) cs_v s₀ := by
    refine hcs.congr_deriv ?_
    simp only [cs_v, d, id_eq]; ring
  have hbs' : HasDerivAt (fun s ↦ Cs 1 s 0 1) bs_v s₀ := by
    have h1 := hbmts.add (hds'.const_mul τ₀)
    refine (h1.congr_of_eventuallyEq (.of_forall fun s ↦ by simp)).congr_deriv ?_
    simp only [bs_v, cs_v, ds_v, X, b, c, d, id_eq]; ring
  have hhs' : HasDerivAt (fun s ↦ Cs 1 s 0 1 - 2 * τ₀ * tacd Cs s) hs_v s₀ := by
    refine (hbs'.sub (hds'.const_mul (2 * τ₀))).congr_deriv ?_
    simp only [hs_v]
  have hf_ev : (fun s ↦ -I * Cs 1 s 2 1) =ᶠ[𝓝 s₀] fun s ↦
      -2 * Cs 1 s 0 1 * tacc Cs s + tacc Cs s ^ 2 * tacd Cs s +
        2 * τ₀ * tacc Cs s * tacd Cs s + 2 * τ₀ ^ 2 * tacd Cs s -
        tacd Cs s ^ 3 - 2 * s * tacd Cs s + ν := by
    filter_upwards [hUs.mem_nhds hs₀] with s hs
    obtain ⟨a, e, f, h', g', h1, -, -, h4⟩ := hFs.coeff_one_eq hDs hA hν hs
    have h5 : -I * Cs 1 s 2 1 = f := by rw [h1]; simp [htacMmat, ← mul_assoc]
    rw [h5, h4]
    rfl
  have hf_val : -I * Cs 1 s₀ 2 1 =
      -2 * b * c + c ^ 2 * d + 2 * τ₀ * c * d + 2 * τ₀ ^ 2 * d - d ^ 3 - 2 * s₀ * d + ν :=
    hf_ev.self_of_nhds
  have hfs' : HasDerivAt (fun s ↦ -I * Cs 1 s 2 1) fs_v s₀ := by
    have hpoly : HasDerivAt (fun s ↦
        -2 * Cs 1 s 0 1 * tacc Cs s + tacc Cs s ^ 2 * tacd Cs s +
          2 * τ₀ * tacc Cs s * tacd Cs s + 2 * τ₀ ^ 2 * tacd Cs s -
          tacd Cs s ^ 3 - 2 * s * tacd Cs s + ν) fs_v s₀ := by
      have t1 := (hbs'.const_mul (-2 : ℂ)).mul hcs'
      have t2 := (hcs'.pow 2).mul hds'
      have t3 := (hcs'.const_mul (2 * τ₀)).mul hds'
      have t4 := hds'.const_mul (2 * τ₀ ^ 2)
      have t5 := hds'.pow 3
      have t6 := ((hasDerivAt_id' s₀).const_mul (2 : ℂ)).mul hds'
      refine ((((((t1.add t2).add t3).add t4).sub t5).sub t6).add_const ν).congr_deriv ?_
      simp only [fs_v, b, c, d, Pi.pow_apply]; ring
    exact hpoly.congr_of_eventuallyEq hf_ev
  refine ⟨htacVdτ τ₀ c d cτ_v dτ_v, htacWds bs_v ds_v fs_v hs_v, ?_, ?_, ?_⟩
  · -- `HasDerivAt` of `htacVFull` in `τ`
    refine hasDerivAt_matrix fun i j ↦ ?_
    have hquad : HasDerivAt (fun τ ↦ -(tacc Cτ τ ^ 2) + tacd Cτ τ ^ 2 + s₀)
        (-2 * c * cτ_v + 2 * d * dτ_v) τ₀ := by
      refine (((hcτ'.pow 2).neg.add (hdτ'.pow 2)).add_const s₀).congr_deriv ?_
      simp only [hc_eq, hd_eq, c, d]; ring
    have hτd : HasDerivAt (fun τ ↦ τ * tacd Cτ τ) (d + τ₀ * dτ_v) τ₀ := by
      refine ((hasDerivAt_id' τ₀).mul hdτ').congr_deriv ?_
      simp only [hd_eq, d, one_mul]
    fin_cases i <;> fin_cases j <;>
      simp [htacVFull, htacVmat, htacVdτ, tacPL,
        -hasDerivAt_const_add_iff, -hasDerivAt_add_const_iff]
    · exact hcτ'.const_mul 2
    · exact hdτ'.const_mul 2
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hdτ'.const_mul 2
    · exact hcτ'.const_mul 2
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · refine (((hquad.const_mul I).const_mul 2).const_add (ζ * -(2 * I))).congr_of_eventuallyEq
        (.of_forall fun τ ↦ by ring) |>.congr_deriv (by ring)
    · refine ((hτd.const_mul (2 * I)).const_mul 2).congr_of_eventuallyEq
        (.of_forall fun τ ↦ by ring) |>.congr_deriv (by ring)
    · exact ((hcτ'.neg.const_mul 2).congr_of_eventuallyEq
        (.of_forall fun τ ↦ by simp only [Pi.neg_apply]; ring)).congr_deriv (by ring)
    · exact ((hdτ'.neg.const_mul 2).congr_of_eventuallyEq
        (.of_forall fun τ ↦ by simp only [Pi.neg_apply]; ring)).congr_deriv (by ring)
    · refine ((hτd.const_mul (2 * I)).neg.const_mul 2).congr_of_eventuallyEq
        (.of_forall fun τ ↦ by simp only [Pi.neg_apply]; ring) |>.congr_deriv (by ring)
    · refine (((hquad.const_mul I).neg.const_mul 2).const_add
        (ζ * -(2 * I))).congr_of_eventuallyEq
        (.of_forall fun τ ↦ by simp only [Pi.neg_apply]; ring) |>.congr_deriv (by ring)
    · exact ((hdτ'.neg.const_mul 2).congr_of_eventuallyEq
        (.of_forall fun τ ↦ by simp only [Pi.neg_apply]; ring)).congr_deriv (by ring)
    · exact ((hcτ'.neg.const_mul 2).congr_of_eventuallyEq
        (.of_forall fun τ ↦ by simp only [Pi.neg_apply]; ring)).congr_deriv (by ring)
  · -- `HasDerivAt` of `htacWFull` in `s`
    refine hasDerivAt_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [htacWFull, htacWmat, htacWds, tacPL,
        -hasDerivAt_const_add_iff, -hasDerivAt_add_const_iff, -I_mul_I]
    · exact hasDerivAt_const _ _
    · exact ((hbs'.const_mul 2).neg.congr_of_eventuallyEq
        (.of_forall fun s ↦ by simp only [Pi.neg_apply])).congr_deriv (by ring)
    · exact hasDerivAt_const _ _
    · exact ((hds'.const_mul (2 * I)).neg).congr_of_eventuallyEq
        (.of_forall fun s ↦ by simp only [Pi.neg_apply]) |>.congr_deriv (by ring)
    · exact ((hbs'.const_mul 2).neg.congr_of_eventuallyEq
        (.of_forall fun s ↦ by simp only [Pi.neg_apply])).congr_deriv (by ring)
    · exact hasDerivAt_const _ _
    · exact (hds'.const_mul (2 * I)).congr_of_eventuallyEq
        (.of_forall fun s ↦ by ring) |>.congr_deriv (by ring)
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact ((hfs'.const_mul (2 * I)).neg).congr_of_eventuallyEq
        (.of_forall fun s ↦ by simp only [Pi.neg_apply]; ring) |>.congr_deriv (by ring)
    · exact hasDerivAt_const _ _
    · exact ((hhs'.const_mul 2).neg.congr_of_eventuallyEq
        (.of_forall fun s ↦ by simp only [Pi.neg_apply])).congr_deriv (by ring)
    · exact (hfs'.const_mul (2 * I)).congr_of_eventuallyEq
        (.of_forall fun s ↦ by ring) |>.congr_deriv (by ring)
    · exact hasDerivAt_const _ _
    · exact ((hhs'.const_mul 2).neg.congr_of_eventuallyEq
        (.of_forall fun s ↦ by simp only [Pi.neg_apply])).congr_deriv (by ring)
    · exact hasDerivAt_const _ _
  · -- Pure algebraic cancellation
    rw [hf_val]
    exact htac_zero_curvature_VW_algebra ν s₀ τ₀ b c d ζ

end HardEdgeThirdZeroCurvature

/-! ### 2. Reality of the residue entries from Schwarz reflection -/

section SchwarzReality

private theorem tacSC_inv : tacSC⁻¹ = tacSC := Matrix.inv_eq_right_inv tacSC_mul_self

private theorem tacSC_conj_mul (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    tacSC * (X * Y).map conj * tacSC =
      (tacSC * X.map conj * tacSC) * (tacSC * Y.map conj * tacSC) := by
  rw [map_conj_mul]
  calc _ = tacSC * X.map conj * 1 * Y.map conj * tacSC := by
        simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← tacSC_mul_self]; simp only [Matrix.mul_assoc]

private theorem tacSC_conj_inv (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (tacSC * X.map conj * tacSC)⁻¹ = tacSC * (X⁻¹).map conj * tacSC := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, tacSC_inv, map_conj_inv, Matrix.mul_assoc]

/-- **Schwarz symmetry of the asymptotic coefficients for the soft-edge tacnode**:
for real parameters `r₁, r₂, s₁, s₂, l`, every expansion coefficient satisfies
`S conj(M_k) S = M_k` with `S = diag(1, 1, -1, -1)`. -/
theorem tac_coeff_schwarz {φ₁ φ₂ r₁ r₂ s₁ s₂ l : ℝ} (hφ : IsTacAngles φ₁ φ₂)
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ} {N : ℕ} {C : ℕ → Matrix (Fin 4) (Fin 4) ℂ}
    (hΨ : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution Ψ)
    (hC : HasExpansion (cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ) N C
      fun z ↦ Ψ z * ((tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).rightFactor z)⁻¹) :
    ∀ k < N, tacSC * (C k).map conj * tacSC = C k := by
  have := ((tacData φ₁ φ₂).isPiecewiseLinear hφ.sector.disjoint).neBot_infinity
  have hl : Tendsto (fun z : ℂ ↦ conj z) (cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ)
      (cobounded ℂ ⊓ 𝓟 (tacData φ₁ φ₂).contourᶜ) :=
    tendsto_conj_cobounded.inf (tendsto_principal_principal.2 fun _ hz ↦ tac_conj_mem hφ hz)
  have h1 := ((hC.comp_conj hl).const_mul tacSC).mul_const tacSC
  refine h1.congr ?_ (fun _ _ ↦ rfl) |>.unique inf_le_left hC
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  obtain ⟨h2, h3⟩ := tac_mem_slitPlane hφ hz
  rw [tacSC_conj_mul, tac_schwarz hφ hΨ hz, ← tacSC_conj_inv]
  congr 2
  exact tacGauge_conj r₁ r₂ s₁ s₂ l h2 h3

/-- **Schwarz symmetry of the asymptotic coefficients for the hard-edge tacnode**:
for real parameters `r₁, r₂, ν, s₁, s₂, l` with `ν > -1/2`, every expansion coefficient satisfies
`S conj(M_k) S = M_k` with `S = diag(1, 1, -1, -1)`. -/
theorem htac_coeff_schwarz {φ₁ φ₂ r₁ r₂ ν s₁ s₂ l : ℝ} {c : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hφ : IsTacAngles φ₁ φ₂) (hA : IsHtacConn ν c A) (hν : -(1 / 2) < ν)
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ} {N : ℕ} {C : ℕ → Matrix (Fin 4) (Fin 4) ℂ}
    (hΨ : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution Ψ)
    (hC : HasExpansion (cobounded ℂ ⊓ 𝓟 (htacData φ₁ φ₂ ν).contourᶜ) N C
      fun z ↦ Ψ z * ((htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).rightFactor z)⁻¹) :
    ∀ k < N, tacSC * (C k).map conj * tacSC = C k := by
  have := ((htacData φ₁ φ₂ ν).isPiecewiseLinear hφ.sector.disjoint).neBot_infinity
  have hl : Tendsto (fun z : ℂ ↦ conj z) (cobounded ℂ ⊓ 𝓟 (htacData φ₁ φ₂ ν).contourᶜ)
      (cobounded ℂ ⊓ 𝓟 (htacData φ₁ φ₂ ν).contourᶜ) :=
    tendsto_conj_cobounded.inf (tendsto_principal_principal.2 fun _ hz ↦ htac_conj_mem hφ hz)
  have h1 := ((hC.comp_conj hl).const_mul tacSC).mul_const tacSC
  refine h1.congr ?_ (fun _ _ ↦ rfl) |>.unique inf_le_left hC
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  obtain ⟨h2, h3⟩ := htac_mem_slitPlane hφ hz
  rw [tacSC_conj_mul, htac_schwarz hφ hA hν hΨ hz, ← tacSC_conj_inv]
  congr 2
  exact tacGauge_conj r₁ r₂ s₁ s₂ l h2 h3

/-- If `htacMmat a b c d e f g h` obeys the Schwarz reflection symmetry `S conj(M) S = M`, then
all eight entries `a, b, c, d, e, f, g, h` are real. -/
theorem htacMmat_real_of_schwarz {a b c d e f g h : ℂ}
    (hS : tacSC * (htacMmat a b c d e f g h).map conj * tacSC = htacMmat a b c d e f g h) :
    conj a = a ∧ conj b = b ∧ conj c = c ∧ conj d = d ∧
      conj e = e ∧ conj f = f ∧ conj g = g ∧ conj h = h := by
  have H : ∀ i j, tacCj (htacMmat a b c d e f g h) i j = htacMmat a b c d e f g h i j :=
    fun i j ↦ congr_fun (congr_fun hS i) j
  have h00 := H 0 0; have h01 := H 0 1; have h02 := H 0 2; have h03 := H 0 3
  have h20 := H 2 0; have h21 := H 2 1; have h33 := H 3 3; have h23 := H 2 3
  simp [tacCj_apply, htacMmat] at h00 h01 h02 h03 h20 h21 h33 h23
  exact ⟨h00, h01, h02, h03, h20, h21, h33, h23⟩

/-- **Reality of all eight entries `a, b, c, d, e, f, g, h` of `M₁` for the hard-edge tacnode**:
for real symmetric parameters `r, ν, s, l` with `ν > -1/2`, the residue matrix
`M₁ = htacMmat a b c d e f g h` has real entries `a, b, c, d, e, f, g, h`. -/
theorem htac_entries_real {φ₁ φ₂ r ν s l : ℝ} {c₀ : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hφ : IsTacAngles φ₁ φ₂) (hA : IsHtacConn ν c₀ A) (hν : -(1 / 2) < ν)
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ} {N : ℕ} {C : ℕ → Matrix (Fin 4) (Fin 4) ℂ}
    (hΨ : (htacRHP φ₁ φ₂ r r ν c₀ A s s l).IsSolution Ψ)
    (hC : HasExpansion (cobounded ℂ ⊓ 𝓟 (htacData φ₁ φ₂ ν).contourᶜ) (N + 2) C
      fun z ↦ Ψ z * ((htacRHP φ₁ φ₂ r r ν c₀ A s s l).rightFactor z)⁻¹) :
    let a := C 1 0 0
    let b := C 1 0 1
    let c := -I * C 1 0 2
    let d := -I * C 1 0 3
    let e := -I * C 1 2 0
    let f := -I * C 1 2 1
    let g := C 1 3 3
    let h := C 1 2 3
    C 1 = htacMmat a b c d e f g h ∧
      (conj a = a ∧ conj b = b ∧ conj c = c ∧ conj d = d ∧
        conj e = e ∧ conj f = f ∧ conj g = g ∧ conj h = h) ∧
      (a.im = 0 ∧ b.im = 0 ∧ c.im = 0 ∧ d.im = 0 ∧
        e.im = 0 ∧ f.im = 0 ∧ g.im = 0 ∧ h.im = 0) := by
  have hodd := eq_htacMmat (htac_coeff_neg hφ hA hΨ hC 1 (by omega))
  have hS := htac_coeff_schwarz hφ hA hν hΨ hC 1 (by omega)
  rw [hodd] at hS
  have hreal := htacMmat_real_of_schwarz hS
  have him : ∀ z : ℂ, conj z = z → z.im = 0 := fun z hz ↦ Complex.conj_eq_iff_im.1 hz
  exact ⟨hodd, hreal, him _ hreal.1, him _ hreal.2.1, him _ hreal.2.2.1, him _ hreal.2.2.2.1,
    him _ hreal.2.2.2.2.1, him _ hreal.2.2.2.2.2.1, him _ hreal.2.2.2.2.2.2.1,
    him _ hreal.2.2.2.2.2.2.2⟩

end SchwarzReality

/-! ### 3. Six-ray collapse for tacnode (Remark 20.2) and hard-edge tacnode (Remark 10.3) -/

section SixRayCollapse

/-- The six angles `e^{i k π / 3}` in increasing order on `(-π, π]`:
`-2π/3, -π/3, 0, π/3, 2π/3, π`. -/
noncomputable def tacAngle6 : Fin 6 → ℝ :=
  ![-(2 * π / 3), -(π / 3), 0, π / 3, 2 * π / 3, π]

theorem tacAngle6_sector : IsSectorAngles tacAngle6 := by
  have hπ := Real.pi_pos
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_, by simp [tacAngle6]; linarith, rfl⟩
  fin_cases i <;> simp [tacAngle6] <;> linarith

/-- **Quadrant-pair commutation for the soft-edge tacnode**:
`[J₆, J₇] = [J₈, J₉] = [J₁, J₂] = [J₃, J₄] = 0`. -/
theorem tacJump_comm_quad :
    tacJump 0 * tacJump 1 = tacJump 1 * tacJump 0 ∧
    tacJump 2 * tacJump 3 = tacJump 3 * tacJump 2 ∧
    tacJump 5 * tacJump 6 = tacJump 6 * tacJump 5 ∧
    tacJump 7 * tacJump 8 = tacJump 8 * tacJump 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [tacJump, Matrix.mul_apply, Fin.sum_univ_four])

/-- **Quadrant-pair commutation for the hard-edge tacnode** (valid for every `ν : ℂ`):
`[J₆, J₇] = [J₈, J₉] = [J₁, J₂] = [J₃, J₄] = 0`. -/
theorem htacJump_comm_quad (ν : ℂ) :
    htacJump ν 0 * htacJump ν 1 = htacJump ν 1 * htacJump ν 0 ∧
    htacJump ν 2 * htacJump ν 3 = htacJump ν 3 * htacJump ν 2 ∧
    htacJump ν 5 * htacJump ν 6 = htacJump ν 6 * htacJump ν 5 ∧
    htacJump ν 7 * htacJump ν 8 = htacJump ν 8 * htacJump ν 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [htacJump, htacJumpAux, Matrix.mul_apply, Fin.sum_univ_four])

/-- The six-ray collapsed jump matrices of the soft-edge tacnode (Remark 20.2(i)),
ordered by increasing angle `-2π/3, -π/3, 0, π/3, 2π/3, π`. -/
def tacJump6 : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![1, -1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, 1, 1],
    !![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, -1; 0, 0, 0, 1],
    !![0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; -1, 1, 0, 0; 1, 0, 1, 1; 0, 0, 0, 1],
    !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, -1, 1],
    !![1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0]]

/-- The six-ray collapsed jump matrices of the hard-edge tacnode (Remark 10.3(ii)),
in terms of `w = exp (π i ν)` and `v = exp (-π i ν)`. -/
def htacJump6Aux (w v : ℂ) : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![1, -w, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, w, 1],
    !![1, 0, 0, 0; v, 1, 0, 0; 1, 0, 1, -v; 0, 0, 0, 1],
    !![0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; -w, 1, 0, 0; 1, 0, 1, w; 0, 0, 0, 1],
    !![1, v, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, -v, 1],
    !![1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0]]

/-- The six-ray collapsed jump matrices of the hard-edge tacnode. -/
noncomputable def htacJump6 (ν : ℂ) : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ :=
  htacJump6Aux (exp (π * ν * I)) (exp (-(π * ν * I)))

/-- Exact matrix products for the 6-ray collapse of the soft-edge tacnode (Remark 20.2(i)). -/
theorem tacJump6_eq_prod :
    tacJump6 0 = tacJump 0 * tacJump 1 ∧
    tacJump6 1 = tacJump 2 * tacJump 3 ∧
    tacJump6 2 = tacJump 4 ∧
    tacJump6 3 = tacJump 5 * tacJump 6 ∧
    tacJump6 4 = tacJump 7 * tacJump 8 ∧
    tacJump6 5 = tacJump 9 := by
  refine ⟨?_, ?_, rfl, ?_, ?_, rfl⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [tacJump6, tacJump, Matrix.mul_apply, Fin.sum_univ_four])

/-- Exact matrix products for the 6-ray collapse of the hard-edge tacnode (Remark 10.3(ii)). -/
theorem htacJump6_eq_prod (ν : ℂ) :
    htacJump6 ν 0 = htacJump ν 0 * htacJump ν 1 ∧
    htacJump6 ν 1 = htacJump ν 2 * htacJump ν 3 ∧
    htacJump6 ν 2 = htacJump ν 4 ∧
    htacJump6 ν 3 = htacJump ν 5 * htacJump ν 6 ∧
    htacJump6 ν 4 = htacJump ν 7 * htacJump ν 8 ∧
    htacJump6 ν 5 = htacJump ν 9 := by
  refine ⟨?_, ?_, rfl, ?_, ?_, rfl⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [htacJump6, htacJump6Aux, htacJump, htacJumpAux, Matrix.mul_apply, Fin.sum_univ_four])

theorem htacJump6_zero (k : Fin 6) : htacJump6 0 k = tacJump6 k := by
  fin_cases k <;> simp [htacJump6, htacJump6Aux, tacJump6]

theorem det_tacJump6 (k : Fin 6) : (tacJump6 k).det = 1 := by
  fin_cases k <;> simp [tacJump6, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem det_htacJump6 (ν : ℂ) (k : Fin 6) : (htacJump6 ν k).det = 1 := by
  fin_cases k <;>
    simp [htacJump6, htacJump6Aux, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- **Cyclic compatibility of the 6-ray tacnode jumps**:
`J₄⁽⁶⁾ J₅⁽⁶⁾ J₀⁽⁶⁾ J₁⁽⁶⁾ J₂⁽⁶⁾ J₃⁽⁶⁾ = I`. -/
theorem tacJump6_cyclic : partialProd tacJump6 (Fin.last _) * tacJump6 (Fin.last _) = 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tacJump6_eq_prod
  have hc := tacJump_cyclic
  change ((((((((1 * tacJump 0) * tacJump 1) * tacJump 2) * tacJump 3) * tacJump 4) *
    tacJump 5) * tacJump 6) * tacJump 7) * tacJump 8 * tacJump 9 = 1 at hc
  change ((((1 * tacJump6 0) * tacJump6 1) * tacJump6 2) * tacJump6 3) *
      tacJump6 4 * tacJump6 5 = 1
  rw [h0, h1, h2, h3, h4, h5]
  simpa only [Matrix.mul_assoc, Matrix.one_mul] using hc

/-- **Preservation of half-monodromy under 6-ray collapse** for the hard-edge tacnode. -/
theorem htacJump6_half_eq (ν : ℂ) :
    htacJump6 ν 0 * htacJump6 ν 1 * htacJump6 ν 2 * tacSJ =
      htacHAux (exp (π * ν * I)) (exp (-(π * ν * I))) := by
  obtain ⟨h0, h1, h2, -, -, -⟩ := htacJump6_eq_prod ν
  rw [h0, h1, h2]
  simpa only [htacJump, Matrix.mul_assoc] using htacHAux_eq (exp_mul_exp_neg (π * ν * I))

/-- **Preservation of full cyclic monodromy under 6-ray collapse** for the hard-edge tacnode:
the product of the 6 collapsed jumps equals the product of the 10 original jumps identically. -/
theorem htacJump6_mono_eq (ν : ℂ) :
    partialProd (htacJump6 ν) (Fin.last _) * htacJump6 ν (Fin.last _) =
      partialProd (htacJump ν) (Fin.last _) * htacJump ν (Fin.last _) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := htacJump6_eq_prod ν
  change ((((1 * htacJump6 ν 0) * htacJump6 ν 1) * htacJump6 ν 2) * htacJump6 ν 3) *
      htacJump6 ν 4 * htacJump6 ν 5 =
    ((((((((1 * htacJump ν 0) * htacJump ν 1) * htacJump ν 2) * htacJump ν 3) *
      htacJump ν 4) * htacJump ν 5) * htacJump ν 6) * htacJump ν 7) * htacJump ν 8 *
      htacJump ν 9
  rw [h0, h1, h2, h3, h4, h5]
  simp only [Matrix.mul_assoc, Matrix.one_mul]

/-- The 6-ray jump data of the soft-edge tacnode. -/
noncomputable def tacData6 : JumpData (Fin 4) (Fin 6) where
  ray k := Ray.ofAngle (tacAngle6 k)
  jump k _ := tacJump6 k

/-- The 6-ray model RHP of the soft-edge tacnode (Kuijlaars 2014 / Remark 20.2(i)). -/
noncomputable def tacRHP6 (r₁ r₂ : ℝ) (s₁ s₂ l : ℂ) : ModelRHP (Fin 4) (Fin 6) where
  toJumpData := tacData6
  localBehavior Ψ := Ψ =O[𝓝[tacData6.contourᶜ] 0] fun _ ↦ (1 : ℝ)
  leftFactor _ := 1
  rightFactor := tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0
  expansion _ := 1
  decay := 1

/-- The 6-ray jump data of the hard-edge tacnode. -/
noncomputable def htacData6 (ν : ℂ) : JumpData (Fin 4) (Fin 6) where
  ray k := Ray.ofAngle (tacAngle6 k)
  jump k _ := htacJump6 ν k

theorem htacData6_contour (ν : ℂ) : (htacData6 ν).contour = tacData6.contour := by
  simp only [JumpData.contour, htacData6, tacData6]

/-- The 6-ray local form at the origin for the hard-edge tacnode. -/
noncomputable def htacLocal6 (ν c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) (z : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  sectorForm tacAngle6 (htacPow ν c) (fun k ↦ A * partialProd (htacJump6 ν) k) z

/-- The 6-ray model RHP of the hard-edge tacnode (Remark 10.3(ii)). -/
noncomputable def htacRHP6 (r₁ r₂ : ℝ) (ν c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (s₁ s₂ l : ℂ) : ModelRHP (Fin 4) (Fin 6) where
  toJumpData := htacData6 ν
  localBehavior Ψ := HasLocalForm (htacLocal6 ν c A) Ψ (htacData6 ν).contour 0
  leftFactor _ := 1
  rightFactor := tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0
  expansion _ := 1
  decay := 1

theorem tac6_mem_slitPlane {z : ℂ} (hz : z ∈ tacData6.contourᶜ) :
    z ∈ slitPlane ∧ -z ∈ slitPlane := by
  obtain ⟨h0, h1⟩ := (tacAngle6_sector.mem_contour_compl (D := tacData6) fun _ ↦ rfl).1 hz
  refine ⟨mem_slitPlane_iff_arg.2 ⟨tacAngle6_sector.last ▸ h1 (Fin.last 5), h0⟩, ?_⟩
  have h2 : arg z ≠ 0 := by simpa only [show tacAngle6 2 = 0 from rfl] using h1 2
  rw [mem_slitPlane_iff, neg_re, neg_im, neg_pos, neg_ne_zero]
  by_contra! h3
  exact h2 (arg_eq_zero_iff.2 h3)

/-- Determinant one and uniqueness for the 6-ray soft-edge tacnode RHP. -/
theorem tacRHP6_admissible (r₁ r₂ : ℝ) (s₁ s₂ l : ℂ) :
    (tacRHP6 r₁ r₂ s₁ s₂ l).Admissible := by
  refine .of_isBigO_one (F := fun _ ↦ 1) tacAngle6_sector.disjoint
    (basePoints_of_angles (θ := tacAngle6) fun _ ↦ rfl) (fun k _ ↦ det_tacJump6 k)
    (fun _ ↦ rfl) ?_ (fun _ ↦ rfl) one_pos (fun Ψ hΨ ↦ ?_) (.of_forall fun _ ↦ Matrix.det_one)
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    simp only [tacRHP6]
    exact det_tacGauge (slitPlane_ne_zero (tac6_mem_slitPlane hz).1)
  · simp only [inv_one, Matrix.mul_one]
    exact hΨ

/-- The 6-ray hard-edge local form has the exact 6-ray jumps `htacJump6 ν`. -/
theorem htacLocal6_hasJump {ν c : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : IsHtacConn ν c A) :
    (htacData6 ν).HasJump (htacLocal6 ν c A) := by
  refine sectorForm_hasJump tacAngle6_sector (fun _ ↦ rfl) (J := htacJump6 ν) (fun _ _ ↦ rfl)
    continuous_htacPow (fun j ↦ by rw [partialProd_succ, Matrix.mul_assoc]) fun ℓ ↦ ?_
  have hcut := htacLocal_cut hA ℓ
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := htacJump6_eq_prod ν
  have hlast : partialProd (htacJump6 ν) (Fin.last 5) = partialProd (htacJump ν) (Fin.last 9) := by
    change ((((1 * htacJump6 ν 0) * htacJump6 ν 1) * htacJump6 ν 2) * htacJump6 ν 3) *
        htacJump6 ν 4 =
      ((((((((1 * htacJump ν 0) * htacJump ν 1) * htacJump ν 2) * htacJump ν 3) *
        htacJump ν 4) * htacJump ν 5) * htacJump ν 6) * htacJump ν 7) * htacJump ν 8
    rw [h0, h1, h2, h3, h4]
    simp only [Matrix.mul_assoc, Matrix.one_mul]
  have hfirst : partialProd (htacJump6 ν) 0 = partialProd (htacJump ν) 0 := rfl
  rw [hfirst, hlast, show htacJump6 ν (Fin.last 5) = htacJump ν (Fin.last 9) from h5]
  exact hcut

/-- Determinant one and uniqueness for the 6-ray hard-edge tacnode RHP. -/
theorem htacRHP6_admissible {ν c : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.det = 1)
    (r₁ r₂ : ℝ) (s₁ s₂ l : ℂ) : (htacRHP6 r₁ r₂ ν c A s₁ s₂ l).Admissible := by
  refine .of_localForm tacAngle6_sector.disjoint
    (basePoints_of_angles (θ := tacAngle6) fun _ ↦ rfl) (fun k _ ↦ det_htacJump6 ν k)
    (fun _ ↦ rfl) ?_ (fun _ ↦ rfl) one_pos (fun Ψ hΨ ↦ hΨ) (.of_forall fun z ↦
      det_sectorForm det_htacPow (fun k ↦ by
        rw [Matrix.det_mul, hA, det_partialProd (det_htacJump6 ν), one_mul]) z)
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  simp only [htacRHP6]
  exact det_tacGauge (slitPlane_ne_zero (tac6_mem_slitPlane (htacData6_contour ν ▸ hz)).1)

/-! #### Analytic 6-ray collapse (piecewise-constant right multiplication) -/

/-- Piecewise-constant sector matrix collapsing the 10 rays of `tacAngle φ₁ φ₂` onto the 6 rays
of `tacAngle6` for any jump family `J : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ`. -/
noncomputable def collapseH (J : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ) (φ₁ φ₂ : ℝ) (z : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  if arg z ∈ Ioo (-π + φ₁) (-π + φ₂) then (J 0)⁻¹
  else if arg z ∈ Ioo (-π + φ₂) (-(2 * π / 3)) then (J 0 * J 1)⁻¹
  else if arg z ∈ Ioo (-(π / 3)) (-φ₂) then J 2 * J 3
  else if arg z ∈ Ioo (-φ₂) (-φ₁) then J 3
  else if arg z ∈ Ioo φ₁ φ₂ then (J 5)⁻¹
  else if arg z ∈ Ioo φ₂ (π / 3) then (J 5 * J 6)⁻¹
  else if arg z ∈ Ioo (2 * π / 3) (π - φ₂) then J 7 * J 8
  else if arg z ∈ Ioo (π - φ₂) (π - φ₁) then J 8
  else 1

/-- The collapsed function obtained from a 10-ray solution `Ψ` by multiplying on the right by
`collapseH` and extending analytically across the eight erased rays. -/
noncomputable def collapsePsi (J : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ) (φ₁ φ₂ : ℝ)
    (Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ) : ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
  extendFrom (tacData φ₁ φ₂).contourᶜ fun z ↦ Ψ z * collapseH J φ₁ φ₂ z

/-- The 14-ray refinement contour `tacData φ₁ φ₂ ∪ tacData6` has dense open complement. -/
private theorem isOpen_tac10_compl {φ₁ φ₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂) :
    IsOpen (tacData φ₁ φ₂).contourᶜ :=
  ((tacData φ₁ φ₂).isPiecewiseLinear hφ.sector.disjoint).isClosed.isOpen_compl

private theorem isOpen_tac6_compl : IsOpen tacData6.contourᶜ :=
  (tacData6.isPiecewiseLinear tacAngle6_sector.disjoint).isClosed.isOpen_compl

private theorem collapseH_eq_on_sub {J : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ} {φ₁ φ₂ : ℝ}
    (hφ : IsTacAngles φ₁ φ₂) {z : ℂ} :
    (arg z ∈ Ioo (-π) (-π + φ₁) → collapseH J φ₁ φ₂ z = 1) ∧
    (arg z ∈ Ioo (-π + φ₁) (-π + φ₂) → collapseH J φ₁ φ₂ z = (J 0)⁻¹) ∧
    (arg z ∈ Ioo (-π + φ₂) (-(2 * π / 3)) → collapseH J φ₁ φ₂ z = (J 0 * J 1)⁻¹) ∧
    (arg z ∈ Ioo (-(2 * π / 3)) (-(π / 3)) → collapseH J φ₁ φ₂ z = 1) ∧
    (arg z ∈ Ioo (-(π / 3)) (-φ₂) → collapseH J φ₁ φ₂ z = J 2 * J 3) ∧
    (arg z ∈ Ioo (-φ₂) (-φ₁) → collapseH J φ₁ φ₂ z = J 3) ∧
    (arg z ∈ Ioo (-φ₁) 0 → collapseH J φ₁ φ₂ z = 1) ∧
    (arg z ∈ Ioo 0 φ₁ → collapseH J φ₁ φ₂ z = 1) ∧
    (arg z ∈ Ioo φ₁ φ₂ → collapseH J φ₁ φ₂ z = (J 5)⁻¹) ∧
    (arg z ∈ Ioo φ₂ (π / 3) → collapseH J φ₁ φ₂ z = (J 5 * J 6)⁻¹) ∧
    (arg z ∈ Ioo (π / 3) (2 * π / 3) → collapseH J φ₁ φ₂ z = 1) ∧
    (arg z ∈ Ioo (2 * π / 3) (π - φ₂) → collapseH J φ₁ φ₂ z = J 7 * J 8) ∧
    (arg z ∈ Ioo (π - φ₂) (π - φ₁) → collapseH J φ₁ φ₂ z = J 8) ∧
    (arg z ∈ Ioo (π - φ₁) π → collapseH J φ₁ φ₂ z = 1) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hπ := Real.pi_pos
  have no : ∀ {a b : ℝ}, (arg z ≤ a ∨ b ≤ arg z) → ¬(arg z ∈ Ioo a b) := fun h hm ↦ by
    rcases h with h | h <;> linarith [hm.1, hm.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hz
  · rw [collapseH, ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2])))]
  · rw [collapseH, ite_eq_left hz]
  · rw [collapseH, ite_eq_right (no (Or.inr (by linarith [hz.1]))), ite_eq_left hz]
  · rw [collapseH, ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2])))]
  · rw [collapseH, ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))), ite_eq_left hz]
  · rw [collapseH, ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))), ite_eq_left hz]
  · rw [collapseH, ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2])))]
  · rw [collapseH, ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2])))]
  · rw [collapseH, ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))), ite_eq_left hz]
  · rw [collapseH, ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))), ite_eq_left hz]
  · rw [collapseH, ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2]))),
      ite_eq_right (no (Or.inl (by linarith [hz.2])))]
  · rw [collapseH, ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))), ite_eq_left hz]
  · rw [collapseH, ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))), ite_eq_left hz]
  · rw [collapseH, ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1]))),
      ite_eq_right (no (Or.inr (by linarith [hz.1])))]

/-- On the intersection of the 10-ray and 6-ray complements, `collapsePsi` equals `Ψ * collapseH`
and is holomorphic. -/
private theorem collapsePsi_eq_and_diff_inter {φ₁ φ₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂)
    {J : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ} {D : JumpData (Fin 4) (Fin 10)}
    (hDray : ∀ k, D.ray k = Ray.ofAngle (tacAngle φ₁ φ₂ k))
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hdiff : DifferentiableOn ℂ Ψ D.contourᶜ)
    {z : ℂ} (hz10 : z ∈ (tacData φ₁ φ₂).contourᶜ) (hz6 : z ∈ tacData6.contourᶜ) :
    collapsePsi J φ₁ φ₂ Ψ z = Ψ z * collapseH J φ₁ φ₂ z ∧
      DifferentiableAt ℂ (collapsePsi J φ₁ φ₂ Ψ) z := by
  have hDcon : D.contour = (tacData φ₁ φ₂).contour := by
    simp only [JumpData.contour, hDray, tacData]
  have h10_open : IsOpen (tacData φ₁ φ₂).contourᶜ := isOpen_tac10_compl hφ
  have h6_open : IsOpen tacData6.contourᶜ := isOpen_tac6_compl
  obtain ⟨h0, h10⟩ := (hφ.sector.mem_contour_compl (D := tacData φ₁ φ₂) fun _ ↦ rfl).1 hz10
  obtain ⟨-, h6⟩ := (tacAngle6_sector.mem_contour_compl (D := tacData6) fun _ ↦ rfl).1 hz6
  have hconst : ∀ᶠ w in 𝓝 z, collapseH J φ₁ φ₂ w = collapseH J φ₁ φ₂ z := by
    have hlt_pi : arg z < π := lt_of_le_of_ne (arg_le_pi z) (h6 5)
    have hgt_npi : -π < arg z := neg_pi_lt_arg z
    have h1 := hφ.pos; have h2 := hφ.lt; have h3 := hφ.lt_pi; have hπ := Real.pi_pos
    -- Split into the 14 open sub-sectors determined by the 14 ray angles
    have hne0 := h10 0; have hne1 := h10 1; have hne2 := h10 2; have hne3 := h10 3
    have hne4 := h10 4; have hne5 := h10 5; have hne6 := h10 6; have hne7 := h10 7
    have hne8 := h10 8; have hne60 := h6 0; have hne61 := h6 1
    have hne63 := h6 3; have hne64 := h6 4
    simp [tacAngle, -ne_eq] at hne0 hne1 hne2 hne3 hne4 hne5 hne6 hne7 hne8
    simp [tacAngle6, -ne_eq] at hne60 hne61 hne63 hne64
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ :=
      collapseH_eq_on_sub (J := J) hφ (z := z)
    by_cases a0 : arg z < -π + φ₁
    · exact (eventually_arg_mem (by linarith) h0 ⟨hgt_npi, a0⟩).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).1 hw.2, c0 ⟨hgt_npi, a0⟩]
    by_cases a1 : arg z < -π + φ₂
    · have hm : arg z ∈ Ioo (-π + φ₁) (-π + φ₂) := ⟨lt_of_le_of_ne (not_lt.1 a0) hne0.symm, a1⟩
      exact (eventually_arg_mem (by linarith) h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.1 hw.2, c1 hm]
    by_cases a2 : arg z < -(2 * π / 3)
    · have hm : arg z ∈ Ioo (-π + φ₂) (-(2 * π / 3)) :=
        ⟨lt_of_le_of_ne (not_lt.1 a1) hne1.symm, a2⟩
      exact (eventually_arg_mem (by linarith) h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.2.1 hw.2, c2 hm]
    by_cases a3 : arg z < -(π / 3)
    · have hm : arg z ∈ Ioo (-(2 * π / 3)) (-(π / 3)) :=
        ⟨lt_of_le_of_ne (not_lt.1 a2) hne60.symm, a3⟩
      exact (eventually_arg_mem (by linarith) h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.2.2.1 hw.2, c3 hm]
    by_cases a4 : arg z < -φ₂
    · have hm : arg z ∈ Ioo (-(π / 3)) (-φ₂) := ⟨lt_of_le_of_ne (not_lt.1 a3) hne61.symm, a4⟩
      exact (eventually_arg_mem (by linarith) h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.2.2.2.1 hw.2, c4 hm]
    by_cases a5 : arg z < -φ₁
    · have hm : arg z ∈ Ioo (-φ₂) (-φ₁) := ⟨lt_of_le_of_ne (not_lt.1 a4) hne2.symm, a5⟩
      exact (eventually_arg_mem (by linarith) h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.1 hw.2, c5 hm]
    by_cases a6 : arg z < 0
    · have hm : arg z ∈ Ioo (-φ₁) 0 := ⟨lt_of_le_of_ne (not_lt.1 a5) hne3.symm, a6⟩
      exact (eventually_arg_mem (by linarith) h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.1 hw.2, c6 hm]
    by_cases a7 : arg z < φ₁
    · have hm : arg z ∈ Ioo 0 φ₁ := ⟨lt_of_le_of_ne (not_lt.1 a6) hne4.symm, a7⟩
      exact (eventually_arg_mem (by linarith) h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.1 hw.2, c7 hm]
    by_cases a8 : arg z < φ₂
    · have hm : arg z ∈ Ioo φ₁ φ₂ := ⟨lt_of_le_of_ne (not_lt.1 a7) hne5.symm, a8⟩
      exact (eventually_arg_mem (by linarith) h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.1 hw.2, c8 hm]
    by_cases a9 : arg z < π / 3
    · have hm : arg z ∈ Ioo φ₂ (π / 3) := ⟨lt_of_le_of_ne (not_lt.1 a8) hne6.symm, a9⟩
      exact (eventually_arg_mem (by linarith) h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.1 hw.2, c9 hm]
    by_cases a10 : arg z < 2 * π / 3
    · have hm : arg z ∈ Ioo (π / 3) (2 * π / 3) := ⟨lt_of_le_of_ne (not_lt.1 a9) hne63.symm, a10⟩
      exact (eventually_arg_mem (by linarith) h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.1 hw.2, c10 hm]
    by_cases a11 : arg z < π - φ₂
    · have hm : arg z ∈ Ioo (2 * π / 3) (π - φ₂) :=
        ⟨lt_of_le_of_ne (not_lt.1 a10) hne64.symm, a11⟩
      exact (eventually_arg_mem (by linarith) h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.2.1 hw.2, c11 hm]
    by_cases a12 : arg z < π - φ₁
    · have hm : arg z ∈ Ioo (π - φ₂) (π - φ₁) := ⟨lt_of_le_of_ne (not_lt.1 a11) hne7.symm, a12⟩
      exact (eventually_arg_mem (by linarith) h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.2.2.1 hw.2, c12 hm]
    · have hm : arg z ∈ Ioo (π - φ₁) π := ⟨lt_of_le_of_ne (not_lt.1 a12) hne8.symm, hlt_pi⟩
      exact (eventually_arg_mem le_rfl h0 hm).mono fun w hw ↦ by
        rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.2.2.2 hw.2, c13 hm]
  have hΨ_diff : DifferentiableAt ℂ Ψ z :=
    hdiff.differentiableAt (hDcon ▸ h10_open.mem_nhds hz10)
  have hf_diff : DifferentiableAt ℂ (fun w ↦ Ψ w * collapseH J φ₁ φ₂ w) z :=
    (hΨ_diff.mul_const (collapseH J φ₁ φ₂ z)).congr_of_eventuallyEq
      (hconst.mono fun w hw ↦ by dsimp only; rw [hw])
  have heq : ∀ᶠ w in 𝓝 z, collapsePsi J φ₁ φ₂ Ψ w = Ψ w * collapseH J φ₁ φ₂ w := by
    obtain ⟨V, hVsub, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hconst
    filter_upwards [h10_open.mem_nhds hz10, h6_open.mem_nhds hz6, hVo.mem_nhds hzV]
      with w hw10 _ hwV
    have hw_diff : DifferentiableAt ℂ (fun u ↦ Ψ u * collapseH J φ₁ φ₂ u) w := by
      have hΨw : DifferentiableAt ℂ Ψ w :=
        hdiff.differentiableAt (hDcon ▸ h10_open.mem_nhds hw10)
      have hcw' : ∀ᶠ u in 𝓝 w, collapseH J φ₁ φ₂ u = collapseH J φ₁ φ₂ w :=
        Filter.eventually_of_mem (hVo.mem_nhds hwV) fun u hu ↦ (hVsub hu).trans (hVsub hwV).symm
      exact (hΨw.mul_const (collapseH J φ₁ φ₂ w)).congr_of_eventuallyEq
        (hcw'.mono fun u hu ↦ by dsimp only; rw [hu])
    exact extendFrom_eq (subset_closure hw10)
      (hw_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact ⟨heq.self_of_nhds, hf_diff.congr_of_eventuallyEq heq⟩

/-- Across each of the 8 erased rays (`k ≠ 4, 9`), `collapsePsi` extends holomorphically. -/
private theorem collapsePsi_diff_erased {φ₁ φ₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂)
    {J : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ} (hJdet : ∀ k, (J k).det = 1)
    {D : JumpData (Fin 4) (Fin 10)} (hDray : ∀ k, D.ray k = Ray.ofAngle (tacAngle φ₁ φ₂ k))
    (hDjump : ∀ k z, D.jump k z = J k)
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hdiff : DifferentiableOn ℂ Ψ D.contourᶜ) (hjump : D.HasJump Ψ)
    {k : Fin 10} (h4 : k ≠ 4) (h9 : k ≠ 9) {z : ℂ}
    (hz : z ∈ (Ray.ofAngle (tacAngle φ₁ φ₂ k)).carrier) :
    DifferentiableAt ℂ (collapsePsi J φ₁ φ₂ Ψ) z := by
  have hDcon : D.contour = (tacData φ₁ φ₂).contour := by
    simp only [JumpData.contour, hDray, tacData]
  have hθ := tacAngle_off hφ h4 h9
  obtain ⟨h0, harg⟩ := (Ray.mem_carrier_ofAngle (hφ.sector.mem k)).1 hz
  have h1 := hφ.pos; have h2 := hφ.lt; have h3 := hφ.lt_pi; have hπ := Real.pi_pos
  -- Choose a small angular margin `ε > 0` isolating `tacAngle φ₁ φ₂ k` from all other 13 rays.
  set ε : ℝ := min (min φ₁ (φ₂ - φ₁)) (min (π / 3 - φ₂) (π / 6)) / 2
  have hε : 0 < ε := by
    have : 0 < min (min φ₁ (φ₂ - φ₁)) (min (π / 3 - φ₂) (π / 6)) :=
      lt_min (lt_min h1 (sub_pos.2 h2)) (lt_min (sub_pos.2 h3) (by positivity))
    dsimp only [ε]; linarith
  have hε1 : ε < φ₁ := by
    have ha := min_le_left (min φ₁ (φ₂ - φ₁)) (min (π / 3 - φ₂) (π / 6))
    have hb := min_le_left φ₁ (φ₂ - φ₁)
    dsimp only [ε]; linarith
  have hε2 : ε < φ₂ - φ₁ := by
    have ha := min_le_left (min φ₁ (φ₂ - φ₁)) (min (π / 3 - φ₂) (π / 6))
    have hb := min_le_right φ₁ (φ₂ - φ₁)
    dsimp only [ε]; linarith
  have hε3 : ε < π / 3 - φ₂ := by
    have ha := min_le_right (min φ₁ (φ₂ - φ₁)) (min (π / 3 - φ₂) (π / 6))
    have hb := min_le_left (π / 3 - φ₂) (π / 6)
    dsimp only [ε]; linarith
  have hε4 : ε < π / 6 := by
    have ha := min_le_right (min φ₁ (φ₂ - φ₁)) (min (π / 3 - φ₂) (π / 6))
    have hb := min_le_right (π / 3 - φ₂) (π / 6)
    dsimp only [ε]; linarith
  -- Open neighborhood `B` around `z` on which `arg w ∈ (θ_k - ε, θ_k + ε)` and `w ≠ 0`.
  have hsub_open : ∃ B : Set ℂ, IsOpen B ∧ z ∈ B ∧
      (∀ w ∈ B, w ≠ 0 ∧ arg w ∈ Ioo (tacAngle φ₁ φ₂ k - ε) (tacAngle φ₁ φ₂ k + ε)) ∧
      B ⊆ (D.ray k).left ∪ (D.ray k).right ∪ (D.ray k).carrier ∧
      B ∩ D.contour ⊆ (D.ray k).carrier ∧
      ∀ w ∈ B, w ∉ D.basePoints := by
    have hθ_hi : tacAngle φ₁ φ₂ k + ε ≤ π := by
      fin_cases k <;> first
        | exact absurd rfl h4
        | exact absurd rfl h9
        | (simp [tacAngle]; linarith)
    have hnb1 := eventually_arg_mem hθ_hi h0
      (show arg z ∈ Ioo (tacAngle φ₁ φ₂ k - ε) (tacAngle φ₁ φ₂ k + ε) by
        rw [harg]; exact ⟨by linarith, by linarith⟩)
    have hnb2 : ∀ᶠ w in 𝓝 z, w ∈ (D.ray k).left ∪ (D.ray k).right ∪ (D.ray k).carrier := by
      rw [hDray k]
      have hpos : 0 < ((z - (Ray.ofAngle (tacAngle φ₁ φ₂ k)).base) *
          conj (Ray.ofAngle (tacAngle φ₁ φ₂ k)).dir).re := ((Ray.ofAngle _).mem_carrier_iff.1 hz).1
      have hcont : Continuous fun w : ℂ ↦ ((w - (Ray.ofAngle (tacAngle φ₁ φ₂ k)).base) *
          conj (Ray.ofAngle (tacAngle φ₁ φ₂ k)).dir).re := by fun_prop
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hpos] with w hw
      rcases lt_trichotomy ((w - (Ray.ofAngle (tacAngle φ₁ φ₂ k)).base) *
          conj (Ray.ofAngle (tacAngle φ₁ φ₂ k)).dir).im 0 with hlt | heq | hgt
      · exact Or.inl (Or.inr hlt)
      · exact Or.inr ((Ray.ofAngle _).mem_carrier_iff.2 ⟨hw, heq⟩)
      · exact Or.inl (Or.inl hgt)
    have hnb3 : ∀ᶠ w in 𝓝 z, w ∈ D.contour → w ∈ (D.ray k).carrier := by
      exact D.eventually_mem_carrier (by simpa only [hDray] using hφ.sector.disjoint)
        (hDray k ▸ hz) (by
          rw [basePoints_of_angles hDray]; exact h0)
    obtain ⟨B, hB_sub, hBo, hzB⟩ := _root_.mem_nhds_iff.1 (hnb1.and (hnb2.and hnb3))
    refine ⟨B, hBo, hzB, fun w hw ↦ (hB_sub hw).1, fun w hw ↦ (hB_sub hw).2.1,
      fun w hw ↦ (hB_sub hw.1).2.2 hw.2, fun w hw ↦ ?_⟩
    rw [basePoints_of_angles hDray]
    exact (hB_sub hw).1.1
  obtain ⟨B, hBo, hzB, hBarg, hBside, hBcon, hBb⟩ := hsub_open
  obtain ⟨G, hGd, hGR, hGL⟩ :=
    D.exists_extension (k := k) (J := J k) (fun _ _ ↦ hDjump k _) (hJdet k) hdiff hjump hBo hBb
      hBside hBcon
  -- Find the constant matrix `R_k` such that `Ψ w * collapseH w = G w * R_k` on `B ∩ contourᶜ`.
  have hmatch : ∃ R : Matrix (Fin 4) (Fin 4) ℂ,
      ∀ w ∈ B ∩ (tacData φ₁ φ₂).contourᶜ, Ψ w * collapseH J φ₁ φ₂ w = G w * R := by
    have hside_arg : ∀ w ∈ B,
        (w ∈ (D.ray k).right → arg w < tacAngle φ₁ φ₂ k) ∧
        (w ∈ (D.ray k).left → tacAngle φ₁ φ₂ k < arg w) := by
      intro w hw
      obtain ⟨hw0, hwa⟩ := hBarg w hw
      have harg_w : ((w - (D.ray k).base) * conj (D.ray k).dir).im =
          ‖w‖ * Real.sin (arg w - tacAngle φ₁ φ₂ k) := by
        rw [hDray k, Ray.base_ofAngle, sub_zero, Ray.dir_ofAngle, ← exp_conj,
          map_mul, conj_ofReal, conj_I, mul_neg]
        conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
        rw [mul_assoc, ← exp_add, im_ofReal_mul]
        congr 1
        rw [show (arg w : ℂ) * I + -((tacAngle φ₁ φ₂ k : ℂ) * I) =
          ((arg w - tacAngle φ₁ φ₂ k : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im]
      have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have hdiff_lo : -π < arg w - tacAngle φ₁ φ₂ k := by linarith [hwa.1, hε1]
      have hdiff_hi : arg w - tacAngle φ₁ φ₂ k < π := by linarith [hwa.2, hε1]
      constructor
      · intro hr
        have hsin : Real.sin (arg w - tacAngle φ₁ φ₂ k) < 0 := by
          have : ‖w‖ * Real.sin (arg w - tacAngle φ₁ φ₂ k) < 0 := by rw [← harg_w]; exact hr
          nlinarith
        by_contra! hge
        have hnn : 0 ≤ Real.sin (arg w - tacAngle φ₁ φ₂ k) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      · intro hl
        have hsin : 0 < Real.sin (arg w - tacAngle φ₁ φ₂ k) := by
          have : 0 < ‖w‖ * Real.sin (arg w - tacAngle φ₁ φ₂ k) := by rw [← harg_w]; exact hl
          nlinarith
        by_contra! hle
        have hnp : Real.sin (arg w - tacAngle φ₁ φ₂ k) ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(arg w - tacAngle φ₁ φ₂ k))
            (by linarith) (by linarith)
          rw [Real.sin_neg] at this; linarith
        linarith
    have hinv_cancel : ∀ m : Fin 10, J m * (J m)⁻¹ = 1 := fun m ↦
      Matrix.mul_nonsing_inv _ (by rw [hJdet m]; exact isUnit_one)
    have hinv_prod : ∀ m₁ m₂ : Fin 10, J m₂ * (J m₁ * J m₂)⁻¹ = (J m₁)⁻¹ := fun m₁ m₂ ↦ by
      rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, hinv_cancel m₂, Matrix.one_mul]
    have hside_disj : ∀ w ∈ B ∩ (tacData φ₁ φ₂).contourᶜ,
        w ∈ (D.ray k).left ∨ w ∈ (D.ray k).right := by
      intro w hw
      rcases hBside hw.1 with (hl | hr) | hc
      · exact Or.inl hl
      · exact Or.inr hr
      · exfalso
        exact hw.2 (hDcon ▸ mem_iUnion.2 ⟨k, (Ray.closedCarrier_eq _).symm ▸ Or.inr hc⟩)
    fin_cases k <;> dsimp only at hGL hGR hBarg hside_arg hside_disj
    · -- k = 0: `-π + φ₁`
      refine ⟨1, fun w hw ↦ ?_⟩
      obtain ⟨-, hwa⟩ := hBarg w hw.1
      simp [tacAngle] at hwa
      rcases hside_disj w hw with hl | hr
      · have hlt := (hside_arg w hw.1).2 hl
        simp [tacAngle] at hlt
        rw [hGL w ⟨hw.1, hl⟩, (collapseH_eq_on_sub hφ).2.1 ⟨by linarith, by linarith⟩,
          Matrix.mul_assoc]
        erw [hinv_cancel 0]
      · have hgt := (hside_arg w hw.1).1 hr
        simp [tacAngle] at hgt
        rw [hGR w ⟨hw.1, hr⟩, (collapseH_eq_on_sub hφ).1 ⟨by linarith, by linarith⟩]
    · -- k = 1: `-π + φ₂`
      refine ⟨(J 0)⁻¹, fun w hw ↦ ?_⟩
      obtain ⟨-, hwa⟩ := hBarg w hw.1
      simp [tacAngle] at hwa
      rcases hside_disj w hw with hl | hr
      · have hlt := (hside_arg w hw.1).2 hl
        simp [tacAngle] at hlt
        rw [hGL w ⟨hw.1, hl⟩, (collapseH_eq_on_sub hφ).2.2.1 ⟨by linarith, by linarith⟩,
          Matrix.mul_assoc]
        erw [hinv_prod 0 1]
      · have hgt := (hside_arg w hw.1).1 hr
        simp [tacAngle] at hgt
        rw [hGR w ⟨hw.1, hr⟩, (collapseH_eq_on_sub hφ).2.1 ⟨by linarith, by linarith⟩]
    · -- k = 2: `-φ₂`
      refine ⟨J 2 * J 3, fun w hw ↦ ?_⟩
      obtain ⟨-, hwa⟩ := hBarg w hw.1
      simp [tacAngle] at hwa
      rcases hside_disj w hw with hl | hr
      · have hlt := (hside_arg w hw.1).2 hl
        simp [tacAngle] at hlt
        rw [hGL w ⟨hw.1, hl⟩, (collapseH_eq_on_sub hφ).2.2.2.2.2.1 ⟨by linarith, by linarith⟩,
          Matrix.mul_assoc]; rfl
      · have hgt := (hside_arg w hw.1).1 hr
        simp [tacAngle] at hgt
        rw [hGR w ⟨hw.1, hr⟩, (collapseH_eq_on_sub hφ).2.2.2.2.1 ⟨by linarith, by linarith⟩]
    · -- k = 3: `-φ₁`
      refine ⟨J 3, fun w hw ↦ ?_⟩
      obtain ⟨-, hwa⟩ := hBarg w hw.1
      simp [tacAngle] at hwa
      rcases hside_disj w hw with hl | hr
      · have hlt := (hside_arg w hw.1).2 hl
        simp [tacAngle] at hlt
        rw [hGL w ⟨hw.1, hl⟩, (collapseH_eq_on_sub hφ).2.2.2.2.2.2.1 ⟨by linarith, by linarith⟩,
          Matrix.mul_one]; rfl
      · have hgt := (hside_arg w hw.1).1 hr
        simp [tacAngle] at hgt
        rw [hGR w ⟨hw.1, hr⟩, (collapseH_eq_on_sub hφ).2.2.2.2.2.1 ⟨by linarith, by linarith⟩]
    · exact absurd rfl h4
    · -- k = 5: `φ₁`
      refine ⟨1, fun w hw ↦ ?_⟩
      obtain ⟨-, hwa⟩ := hBarg w hw.1
      simp [tacAngle] at hwa
      rcases hside_disj w hw with hl | hr
      · have hlt := (hside_arg w hw.1).2 hl
        simp [tacAngle] at hlt
        rw [hGL w ⟨hw.1, hl⟩, (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.1
          ⟨by linarith, by linarith⟩, Matrix.mul_assoc]
        erw [hinv_cancel 5]
      · have hgt := (hside_arg w hw.1).1 hr
        simp [tacAngle] at hgt
        rw [hGR w ⟨hw.1, hr⟩, (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.1
          ⟨by linarith, by linarith⟩]
    · -- k = 6: `φ₂`
      refine ⟨(J 5)⁻¹, fun w hw ↦ ?_⟩
      obtain ⟨-, hwa⟩ := hBarg w hw.1
      simp [tacAngle] at hwa
      rcases hside_disj w hw with hl | hr
      · have hlt := (hside_arg w hw.1).2 hl
        simp [tacAngle] at hlt
        rw [hGL w ⟨hw.1, hl⟩, (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.1
          ⟨by linarith, by linarith⟩, Matrix.mul_assoc]
        erw [hinv_prod 5 6]
      · have hgt := (hside_arg w hw.1).1 hr
        simp [tacAngle] at hgt
        rw [hGR w ⟨hw.1, hr⟩, (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.1
          ⟨by linarith, by linarith⟩]
    · -- k = 7: `π - φ₂`
      refine ⟨J 7 * J 8, fun w hw ↦ ?_⟩
      obtain ⟨-, hwa⟩ := hBarg w hw.1
      simp [tacAngle] at hwa
      rcases hside_disj w hw with hl | hr
      · have hlt := (hside_arg w hw.1).2 hl
        simp [tacAngle] at hlt
        rw [hGL w ⟨hw.1, hl⟩, (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.2.2.1
          ⟨by linarith, by linarith⟩, Matrix.mul_assoc]; rfl
      · have hgt := (hside_arg w hw.1).1 hr
        simp [tacAngle] at hgt
        rw [hGR w ⟨hw.1, hr⟩, (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.2.1
          ⟨by linarith, by linarith⟩]
    · -- k = 8: `π - φ₁`
      refine ⟨J 8, fun w hw ↦ ?_⟩
      obtain ⟨-, hwa⟩ := hBarg w hw.1
      simp [tacAngle] at hwa
      rcases hside_disj w hw with hl | hr
      · have hlt := (hside_arg w hw.1).2 hl
        simp [tacAngle] at hlt
        rw [hGL w ⟨hw.1, hl⟩, (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.2.2.2
          ⟨by linarith, by linarith⟩, Matrix.mul_one]; rfl
      · have hgt := (hside_arg w hw.1).1 hr
        simp [tacAngle] at hgt
        rw [hGR w ⟨hw.1, hr⟩, (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.2.2.1
          ⟨by linarith, by linarith⟩]
    · exact absurd rfl h9
  obtain ⟨R, hR⟩ := hmatch
  have hdense : Dense (tacData φ₁ φ₂).contourᶜ :=
    ((tacData φ₁ φ₂).isPiecewiseLinear hφ.sector.disjoint).dense_compl
  have heq : ∀ w ∈ B, collapsePsi J φ₁ φ₂ Ψ w = G w * R := by
    intro w hw
    have hcont : ContinuousAt (fun u ↦ G u * R) w :=
      ((hGd.differentiableAt (hBo.mem_nhds hw)).mul_const R).continuousAt
    refine extendFrom_eq (hdense w) ?_
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hBo.mem_nhds hw), self_mem_nhdsWithin] with u huB huc
    exact (hR u ⟨huB, huc⟩).symm
  exact ((hGd.differentiableAt (hBo.mem_nhds hzB)).mul_const R).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hBo.mem_nhds hzB) heq)

/-- `collapsePsi` is holomorphic on the entire 6-ray complement `tacData6.contourᶜ`. -/
private theorem collapsePsi_differentiableOn {φ₁ φ₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂)
    {J : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ} (hJdet : ∀ k, (J k).det = 1)
    {D : JumpData (Fin 4) (Fin 10)} (hDray : ∀ k, D.ray k = Ray.ofAngle (tacAngle φ₁ φ₂ k))
    (hDjump : ∀ k z, D.jump k z = J k)
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hdiff : DifferentiableOn ℂ Ψ D.contourᶜ) (hjump : D.HasJump Ψ) :
    DifferentiableOn ℂ (collapsePsi J φ₁ φ₂ Ψ) tacData6.contourᶜ := by
  intro z hz6
  by_cases hz10 : z ∈ (tacData φ₁ φ₂).contourᶜ
  · exact (collapsePsi_eq_and_diff_inter hφ hDray hdiff hz10 hz6).2.differentiableWithinAt
  · obtain ⟨h0, h6⟩ := (tacAngle6_sector.mem_contour_compl (D := tacData6) fun _ ↦ rfl).1 hz6
    rw [notMem_compl_iff] at hz10
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz10
    have hkc : z ∈ (Ray.ofAngle (tacAngle φ₁ φ₂ k)).carrier := by
      rcases (Ray.mem_closedCarrier_ofAngle (hφ.sector.mem k)).1 hk with rfl | ha
      · exact absurd rfl h0
      · exact (Ray.mem_carrier_ofAngle (hφ.sector.mem k)).2 ⟨h0, ha⟩
    have harg := ((Ray.mem_carrier_ofAngle (hφ.sector.mem k)).1 hkc).2
    have h4 : k ≠ 4 := fun h ↦ h6 2 (by rw [harg, h]; rfl)
    have h9 : k ≠ 9 := fun h ↦ h6 5 (by rw [harg, h]; rfl)
    exact (collapsePsi_diff_erased hφ hJdet hDray hDjump hdiff hjump h4 h9
      hkc).differentiableWithinAt

/-- `collapsePsi` satisfies the 6-ray jump conditions on `tacData6`. -/
private theorem collapsePsi_hasJump {φ₁ φ₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂)
    {J : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ} (hJdet : ∀ k, (J k).det = 1)
    {J₆ : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ}
    (hJ₆ : J₆ 0 = J 0 * J 1 ∧ J₆ 1 = J 2 * J 3 ∧ J₆ 2 = J 4 ∧
      J₆ 3 = J 5 * J 6 ∧ J₆ 4 = J 7 * J 8 ∧ J₆ 5 = J 9)
    {D : JumpData (Fin 4) (Fin 10)} (hDray : ∀ k, D.ray k = Ray.ofAngle (tacAngle φ₁ φ₂ k))
    (hDjump : ∀ k z, D.jump k z = J k)
    {D₆ : JumpData (Fin 4) (Fin 6)} (hD₆ray : ∀ k, D₆.ray k = Ray.ofAngle (tacAngle6 k))
    (hD₆jump : ∀ k z, D₆.jump k z = J₆ k)
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hdiff : DifferentiableOn ℂ Ψ D.contourᶜ) (hjump : D.HasJump Ψ) :
    D₆.HasJump (collapsePsi J φ₁ φ₂ Ψ) := by
  have hDcon : D.contour = (tacData φ₁ φ₂).contour := by
    simp only [JumpData.contour, hDray, tacData]
  have h1 := hφ.pos; have h2 := hφ.lt; have h3 := hφ.lt_pi; have hπ := Real.pi_pos
  have hinv : ∀ m : Fin 10, IsUnit (J m).det := fun m ↦ by rw [hJdet m]; exact isUnit_one
  have hinv_prod : ∀ m₁ m₂ : Fin 10, (J m₁ * J m₂)⁻¹ * (J m₁ * J m₂) = 1 := fun m₁ m₂ ↦
    Matrix.nonsing_inv_mul _ (by rw [Matrix.det_mul, hJdet m₁, hJdet m₂, mul_one]; exact isUnit_one)
  intro k z hz _
  rw [hD₆ray k] at hz ⊢
  rw [hD₆jump k z]
  obtain ⟨h0, harg⟩ := (Ray.mem_carrier_ofAngle (tacAngle6_sector.mem k)).1 hz
  -- Helper: on the real axis (`k = 2` or `k = 5`), `collapseH = 1` on both sides near `z`.
  have hreal_ray : ∀ (m : Fin 10), tacAngle φ₁ φ₂ m = tacAngle6 k → J m = J₆ k →
      (∀ᶠ w in 𝓝[(Ray.ofAngle (tacAngle6 k)).right] z,
        collapsePsi J φ₁ φ₂ Ψ w = Ψ w) →
      (∀ᶠ w in 𝓝[(Ray.ofAngle (tacAngle6 k)).left] z,
        collapsePsi J φ₁ φ₂ Ψ w = Ψ w) →
      ∃ A : Matrix (Fin 4) (Fin 4) ℂ,
        HasBoundaryValue (collapsePsi J φ₁ φ₂ Ψ) (Ray.ofAngle (tacAngle6 k)).right z A ∧
        HasBoundaryValue (collapsePsi J φ₁ φ₂ Ψ) (Ray.ofAngle (tacAngle6 k)).left z (A * J₆ k) := by
    intro m hm hJm hR hL
    have hzm : z ∈ (D.ray m).carrier := by rw [hDray m, hm]; exact hz
    have hzb : z ∉ D.basePoints := by rw [basePoints_of_angles hDray]; exact h0
    obtain ⟨A, hA, hA'⟩ := hjump m z hzm hzb
    rw [hDray m, hm] at hA hA'
    rw [hDjump m z, hJm] at hA'
    exact ⟨A, hA.congr' (hR.mono fun _ h ↦ h.symm), hA'.congr' (hL.mono fun _ h ↦ h.symm)⟩
  -- Helper: on the 4 non-real rays (`k = 0, 1, 3, 4`), `Ψ` is continuous at `z`.
  have hcont_ray : ∀ (Hr Hl : Matrix (Fin 4) (Fin 4) ℂ),
      z ∈ (tacData φ₁ φ₂).contourᶜ → Hr * J₆ k = Hl →
      (∀ᶠ w in 𝓝[(Ray.ofAngle (tacAngle6 k)).right] z,
        collapsePsi J φ₁ φ₂ Ψ w = Ψ w * Hr) →
      (∀ᶠ w in 𝓝[(Ray.ofAngle (tacAngle6 k)).left] z,
        collapsePsi J φ₁ φ₂ Ψ w = Ψ w * Hl) →
      ∃ A : Matrix (Fin 4) (Fin 4) ℂ,
        HasBoundaryValue (collapsePsi J φ₁ φ₂ Ψ) (Ray.ofAngle (tacAngle6 k)).right z A ∧
        HasBoundaryValue (collapsePsi J φ₁ φ₂ Ψ) (Ray.ofAngle (tacAngle6 k)).left z (A * J₆ k) := by
    intro Hr Hl hz10 hHJ hR hL
    have hΨc : ContinuousAt Ψ z :=
      (hdiff.differentiableAt (hDcon ▸ (isOpen_tac10_compl hφ).mem_nhds hz10)).continuousAt
    refine ⟨Ψ z * Hr, ?_, ?_⟩
    · exact ((hΨc.tendsto.mono_left nhdsWithin_le_nhds).mul_const Hr).congr'
        (hR.mono fun _ h ↦ h.symm)
    · rw [Matrix.mul_assoc, hHJ]
      exact ((hΨc.tendsto.mono_left nhdsWithin_le_nhds).mul_const Hl).congr'
        (hL.mono fun _ h ↦ h.symm)
  have hmem_compl : ∀ w : ℂ, w ≠ 0 →
      (∀ j : Fin 10, arg w ≠ tacAngle φ₁ φ₂ j) →
      (∀ j : Fin 6, arg w ≠ tacAngle6 j) →
      collapsePsi J φ₁ φ₂ Ψ w = Ψ w * collapseH J φ₁ φ₂ w := fun w hw0 h10 h6 ↦
    (collapsePsi_eq_and_diff_inter hφ hDray hdiff
      ((hφ.sector.mem_contour_compl (D := tacData φ₁ φ₂) fun _ ↦ rfl).2 ⟨hw0, h10⟩)
      ((tacAngle6_sector.mem_contour_compl (D := tacData6) fun _ ↦ rfl).2 ⟨hw0, h6⟩)).1
  fin_cases k
  · -- k = 0 (`-2π/3`): `Hr = (J 0 * J 1)⁻¹`, `Hl = 1`, `J₆ 0 = J 0 * J 1`
    have hz10 : z ∈ (tacData φ₁ φ₂).contourᶜ :=
      (hφ.sector.mem_contour_compl (D := tacData φ₁ φ₂) fun _ ↦ rfl).2 ⟨h0, fun j ↦ by
        rw [harg]; fin_cases j <;> simp [tacAngle, tacAngle6] <;> linarith⟩
    refine hcont_ray (J 0 * J 1)⁻¹ 1 hz10
      (by change (J 0 * J 1)⁻¹ * J₆ 0 = 1; rw [hJ₆.1, hinv_prod 0 1]) ?_ ?_
    · filter_upwards [Ray.eventually_right_ofAngle (show -(2 * π / 3) ∈ Ioo (-π) π by
        exact ⟨by linarith, by linarith⟩) (show 0 < -(2 * π / 3) - (-π + φ₂) by linarith) hz]
        with w hw
      have hwa : arg w ∈ Ioo (-π + φ₂) (-(2 * π / 3)) := ⟨by linarith [hw.2.1], hw.2.2⟩
      rw [hmem_compl w hw.1 (fun j ↦ by fin_cases j <;> simp [tacAngle] <;> linarith [hwa.1, hwa.2])
        (fun j ↦ by fin_cases j <;> simp [tacAngle6] <;> linarith [hwa.1, hwa.2]),
        (collapseH_eq_on_sub hφ).2.2.1 hwa]
    · filter_upwards [Ray.eventually_left_ofAngle (show -(2 * π / 3) ∈ Ioo (-π) π by
        exact ⟨by linarith, by linarith⟩) (show 0 < -(π / 3) - -(2 * π / 3) by linarith) hz]
        with w hw
      have hwa : arg w ∈ Ioo (-(2 * π / 3)) (-(π / 3)) := ⟨hw.2.1, by linarith [hw.2.2]⟩
      rw [hmem_compl w hw.1 (fun j ↦ by fin_cases j <;> simp [tacAngle] <;> linarith [hwa.1, hwa.2])
        (fun j ↦ by fin_cases j <;> simp [tacAngle6] <;> linarith [hwa.1, hwa.2]),
        (collapseH_eq_on_sub hφ).2.2.2.1 hwa]
  · -- k = 1 (`-π/3`): `Hr = 1`, `Hl = J 2 * J 3`, `J₆ 1 = J 2 * J 3`
    have hz10 : z ∈ (tacData φ₁ φ₂).contourᶜ :=
      (hφ.sector.mem_contour_compl (D := tacData φ₁ φ₂) fun _ ↦ rfl).2 ⟨h0, fun j ↦ by
        rw [harg]; fin_cases j <;> simp [tacAngle, tacAngle6] <;> linarith⟩
    refine hcont_ray 1 (J 2 * J 3) hz10
      (by change 1 * J₆ 1 = J 2 * J 3; rw [Matrix.one_mul, hJ₆.2.1]) ?_ ?_
    · filter_upwards [Ray.eventually_right_ofAngle (show -(π / 3) ∈ Ioo (-π) π by
        exact ⟨by linarith, by linarith⟩) (show 0 < -(π / 3) - -(2 * π / 3) by linarith) hz]
        with w hw
      have hwa : arg w ∈ Ioo (-(2 * π / 3)) (-(π / 3)) := ⟨by linarith [hw.2.1], hw.2.2⟩
      rw [hmem_compl w hw.1 (fun j ↦ by fin_cases j <;> simp [tacAngle] <;> linarith [hwa.1, hwa.2])
        (fun j ↦ by fin_cases j <;> simp [tacAngle6] <;> linarith [hwa.1, hwa.2]),
        (collapseH_eq_on_sub hφ).2.2.2.1 hwa]
    · filter_upwards [Ray.eventually_left_ofAngle (show -(π / 3) ∈ Ioo (-π) π by
        exact ⟨by linarith, by linarith⟩) (show 0 < -φ₂ - -(π / 3) by linarith) hz]
        with w hw
      have hwa : arg w ∈ Ioo (-(π / 3)) (-φ₂) := ⟨hw.2.1, by linarith [hw.2.2]⟩
      rw [hmem_compl w hw.1 (fun j ↦ by fin_cases j <;> simp [tacAngle] <;> linarith [hwa.1, hwa.2])
        (fun j ↦ by fin_cases j <;> simp [tacAngle6] <;> linarith [hwa.1, hwa.2]),
        (collapseH_eq_on_sub hφ).2.2.2.2.1 hwa]
  · -- k = 2 (`0`): matches ray 4 of 10-ray contour
    refine hreal_ray 4 rfl hJ₆.2.2.1.symm ?_ ?_
    · filter_upwards [Ray.eventually_right_ofAngle (show (0 : ℝ) ∈ Ioo (-π) π by
        exact ⟨by linarith, by linarith⟩) h1 hz] with w hw
      have hwa : arg w ∈ Ioo (-φ₁) 0 := ⟨by linarith [hw.2.1], hw.2.2⟩
      rw [hmem_compl w hw.1 (fun j ↦ by fin_cases j <;> simp [tacAngle] <;> linarith [hwa.1, hwa.2])
        (fun j ↦ by fin_cases j <;> simp [tacAngle6] <;> linarith [hwa.1, hwa.2]),
        (collapseH_eq_on_sub hφ).2.2.2.2.2.2.1 hwa, Matrix.mul_one]
    · filter_upwards [Ray.eventually_left_ofAngle (show (0 : ℝ) ∈ Ioo (-π) π by
        exact ⟨by linarith, by linarith⟩) h1 hz] with w hw
      have hwa : arg w ∈ Ioo 0 φ₁ := ⟨hw.2.1, by linarith [hw.2.2]⟩
      rw [hmem_compl w hw.1 (fun j ↦ by fin_cases j <;> simp [tacAngle] <;> linarith [hwa.1, hwa.2])
        (fun j ↦ by fin_cases j <;> simp [tacAngle6] <;> linarith [hwa.1, hwa.2]),
        (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.1 hwa, Matrix.mul_one]
  · -- k = 3 (`π/3`): `Hr = (J 5 * J 6)⁻¹`, `Hl = 1`, `J₆ 3 = J 5 * J 6`
    have hz10 : z ∈ (tacData φ₁ φ₂).contourᶜ :=
      (hφ.sector.mem_contour_compl (D := tacData φ₁ φ₂) fun _ ↦ rfl).2 ⟨h0, fun j ↦ by
        rw [harg]; fin_cases j <;> simp [tacAngle, tacAngle6] <;> linarith⟩
    refine hcont_ray (J 5 * J 6)⁻¹ 1 hz10
      (by change (J 5 * J 6)⁻¹ * J₆ 3 = 1; rw [hJ₆.2.2.2.1, hinv_prod 5 6]) ?_ ?_
    · filter_upwards [Ray.eventually_right_ofAngle (show π / 3 ∈ Ioo (-π) π by
        exact ⟨by linarith, by linarith⟩) (sub_pos.2 h3) hz] with w hw
      have hwa : arg w ∈ Ioo φ₂ (π / 3) := ⟨by linarith [hw.2.1], hw.2.2⟩
      rw [hmem_compl w hw.1 (fun j ↦ by fin_cases j <;> simp [tacAngle] <;> linarith [hwa.1, hwa.2])
        (fun j ↦ by fin_cases j <;> simp [tacAngle6] <;> linarith [hwa.1, hwa.2]),
        (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.1 hwa]
    · filter_upwards [Ray.eventually_left_ofAngle (show π / 3 ∈ Ioo (-π) π by
        exact ⟨by linarith, by linarith⟩) (show 0 < 2 * π / 3 - π / 3 by linarith) hz] with w hw
      have hwa : arg w ∈ Ioo (π / 3) (2 * π / 3) := ⟨hw.2.1, by linarith [hw.2.2]⟩
      rw [hmem_compl w hw.1 (fun j ↦ by fin_cases j <;> simp [tacAngle] <;> linarith [hwa.1, hwa.2])
        (fun j ↦ by fin_cases j <;> simp [tacAngle6] <;> linarith [hwa.1, hwa.2]),
        (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.1 hwa]
  · -- k = 4 (`2π/3`): `Hr = 1`, `Hl = J 7 * J 8`, `J₆ 4 = J 7 * J 8`
    have hz10 : z ∈ (tacData φ₁ φ₂).contourᶜ :=
      (hφ.sector.mem_contour_compl (D := tacData φ₁ φ₂) fun _ ↦ rfl).2 ⟨h0, fun j ↦ by
        rw [harg]; fin_cases j <;> simp [tacAngle, tacAngle6] <;> linarith⟩
    refine hcont_ray 1 (J 7 * J 8) hz10
      (by change 1 * J₆ 4 = J 7 * J 8; rw [Matrix.one_mul, hJ₆.2.2.2.2.1]) ?_ ?_
    · filter_upwards [Ray.eventually_right_ofAngle (show 2 * π / 3 ∈ Ioo (-π) π by
        exact ⟨by linarith, by linarith⟩) (show 0 < 2 * π / 3 - π / 3 by linarith) hz] with w hw
      have hwa : arg w ∈ Ioo (π / 3) (2 * π / 3) := ⟨by linarith [hw.2.1], hw.2.2⟩
      rw [hmem_compl w hw.1 (fun j ↦ by fin_cases j <;> simp [tacAngle] <;> linarith [hwa.1, hwa.2])
        (fun j ↦ by fin_cases j <;> simp [tacAngle6] <;> linarith [hwa.1, hwa.2]),
        (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.1 hwa]
    · filter_upwards [Ray.eventually_left_ofAngle (show 2 * π / 3 ∈ Ioo (-π) π by
        exact ⟨by linarith, by linarith⟩) (show 0 < (π - φ₂) - 2 * π / 3 by linarith) hz] with w hw
      have hwa : arg w ∈ Ioo (2 * π / 3) (π - φ₂) := ⟨hw.2.1, by linarith [hw.2.2]⟩
      rw [hmem_compl w hw.1 (fun j ↦ by fin_cases j <;> simp [tacAngle] <;> linarith [hwa.1, hwa.2])
        (fun j ↦ by fin_cases j <;> simp [tacAngle6] <;> linarith [hwa.1, hwa.2]),
        (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.2.1 hwa]
  · -- k = 5 (`π`): matches ray 9 of 10-ray contour
    refine hreal_ray 9 rfl hJ₆.2.2.2.2.2.symm ?_ ?_
    · filter_upwards [Ray.eventually_right_pi h1 hz] with w hw
      have hwa : arg w ∈ Ioo (π - φ₁) π := hw.2
      rw [hmem_compl w hw.1 (fun j ↦ by fin_cases j <;> simp [tacAngle] <;> linarith [hwa.1, hwa.2])
        (fun j ↦ by fin_cases j <;> simp [tacAngle6] <;> linarith [hwa.1, hwa.2]),
        (collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.2.2.2 hwa, Matrix.mul_one]
    · filter_upwards [Ray.eventually_left_pi h1 hz] with w hw
      have hwa : arg w ∈ Ioo (-π) (-π + φ₁) := ⟨hw.2.1, by linarith [hw.2.2]⟩
      rw [hmem_compl w hw.1 (fun j ↦ by fin_cases j <;> simp [tacAngle] <;> linarith [hwa.1, hwa.2])
        (fun j ↦ by fin_cases j <;> simp [tacAngle6] <;> linarith [hwa.1, hwa.2]),
        (collapseH_eq_on_sub hφ).1 hwa, Matrix.mul_one]

/-- Standalone support & entry-norm bound for `collapseH (htacJump ν) φ₁ φ₂ w - 1`. -/
private theorem collapseH_entry_support {φ₁ φ₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂) (ν : ℂ)
    (w : ℂ) (i j : Fin 4) :
    let Cmat : ℝ := max 1 (max ‖exp (π * ν * I)‖ ‖exp (-(π * ν * I))‖)
    (collapseH (htacJump ν) φ₁ φ₂ w - 1) i j = 0 ∨
    (‖(collapseH (htacJump ν) φ₁ φ₂ w - 1) i j‖ ≤ Cmat ∧
      ((|arg w| ∈ Icc φ₁ (π / 3) ∧ ((i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 3))) ∨
       (π - |arg w| ∈ Icc φ₁ (π / 3) ∧
         ((i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2))))) := by
  intro Cmat
  have h1 := hφ.pos; have h2 := hφ.lt; have h3 := hφ.lt_pi; have hπ := Real.pi_pos
  have hC1 : (1 : ℝ) ≤ Cmat := le_max_left _ _
  have hCw : ‖exp (π * ν * I)‖ ≤ Cmat := (le_max_left _ _).trans (le_max_right _ _)
  have hCv : ‖exp (-(π * ν * I))‖ ≤ Cmat := (le_max_right _ _).trans (le_max_right _ _)
  have hinv0 : (htacJump ν 0)⁻¹ =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 1, 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [htacJump, htacJumpAux, Matrix.mul_apply, Fin.sum_univ_four]
  have hinv01 : (htacJump ν 0 * htacJump ν 1)⁻¹ =
      !![1, exp (π * ν * I), 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 1, -exp (π * ν * I), 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← (htacJump6_eq_prod ν).1]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [htacJump6, htacJump6Aux, Matrix.mul_apply, Fin.sum_univ_four]
  have hinv5 : (htacJump ν 5)⁻¹ =
      !![1, 0, 0, 0; 0, 1, 0, 0; -1, 0, 1, 0; 0, 0, 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [htacJump, htacJumpAux, Matrix.mul_apply, Fin.sum_univ_four]
  have hinv56 : (htacJump ν 5 * htacJump ν 6)⁻¹ =
      !![1, 0, 0, 0; exp (π * ν * I), 1, 0, 0; -1, 0, 1, -exp (π * ν * I); 0, 0, 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← (htacJump6_eq_prod ν).2.2.2.1]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [htacJump6, htacJump6Aux, Matrix.mul_apply, Fin.sum_univ_four]
  unfold collapseH
  by_cases g1 : arg w ∈ Ioo (-π + φ₁) (-π + φ₂)
  · rw [ite_eq_left g1, hinv0]
    have hmem : π - |arg w| ∈ Icc φ₁ (π / 3) := by
      rw [abs_of_neg (by linarith [g1.2])]; exact ⟨by linarith [g1.1], by linarith [g1.2]⟩
    fin_cases i <;> fin_cases j <;> simp [hC1, hmem]
  rw [ite_eq_right g1]
  by_cases g2 : arg w ∈ Ioo (-π + φ₂) (-(2 * π / 3))
  · rw [ite_eq_left g2, hinv01]
    have hmem : π - |arg w| ∈ Icc φ₁ (π / 3) := by
      rw [abs_of_neg (by linarith [g2.2])]; exact ⟨by linarith [g2.1], by linarith [g2.2]⟩
    fin_cases i <;> fin_cases j <;> simp [hC1, hCw, hmem]
  rw [ite_eq_right g2]
  by_cases g3 : arg w ∈ Ioo (-(π / 3)) (-φ₂)
  · rw [ite_eq_left g3, ← (htacJump6_eq_prod ν).2.1]
    have hmem : |arg w| ∈ Icc φ₁ (π / 3) := by
      rw [abs_of_neg (by linarith [g3.2])]; exact ⟨by linarith [g3.2], by linarith [g3.1]⟩
    fin_cases i <;> fin_cases j <;> simp [htacJump6, htacJump6Aux, hC1, hCv, hmem]
  rw [ite_eq_right g3]
  by_cases g4 : arg w ∈ Ioo (-φ₂) (-φ₁)
  · rw [ite_eq_left g4]
    have hmem : |arg w| ∈ Icc φ₁ (π / 3) := by
      rw [abs_of_neg (by linarith [g4.2])]; exact ⟨by linarith [g4.2], by linarith [g4.1]⟩
    fin_cases i <;> fin_cases j <;> simp [htacJump, htacJumpAux, hC1, hmem]
  rw [ite_eq_right g4]
  by_cases g5 : arg w ∈ Ioo φ₁ φ₂
  · rw [ite_eq_left g5, hinv5]
    have hmem : |arg w| ∈ Icc φ₁ (π / 3) := by
      rw [abs_of_pos (by linarith [g5.1])]; exact ⟨by linarith [g5.1], by linarith [g5.2]⟩
    fin_cases i <;> fin_cases j <;> simp [hC1, hmem]
  rw [ite_eq_right g5]
  by_cases g6 : arg w ∈ Ioo φ₂ (π / 3)
  · rw [ite_eq_left g6, hinv56]
    have hmem : |arg w| ∈ Icc φ₁ (π / 3) := by
      rw [abs_of_pos (by linarith [g6.1])]; exact ⟨by linarith [g6.1], by linarith [g6.2]⟩
    fin_cases i <;> fin_cases j <;> simp [hC1, hCw, hmem]
  rw [ite_eq_right g6]
  by_cases g7 : arg w ∈ Ioo (2 * π / 3) (π - φ₂)
  · rw [ite_eq_left g7, ← (htacJump6_eq_prod ν).2.2.2.2.1]
    have hmem : π - |arg w| ∈ Icc φ₁ (π / 3) := by
      rw [abs_of_pos (by linarith [g7.1])]; exact ⟨by linarith [g7.2], by linarith [g7.1]⟩
    fin_cases i <;> fin_cases j <;> simp [htacJump6, htacJump6Aux, hC1, hCv, hmem]
  rw [ite_eq_right g7]
  by_cases g8 : arg w ∈ Ioo (π - φ₂) (π - φ₁)
  · rw [ite_eq_left g8]
    have hmem : π - |arg w| ∈ Icc φ₁ (π / 3) := by
      rw [abs_of_pos (by linarith [g8.1])]; exact ⟨by linarith [g8.2], by linarith [g8.1]⟩
    fin_cases i <;> fin_cases j <;> simp [htacJump, htacJumpAux, hC1, hmem]
  rw [ite_eq_right g8]
  left; simp

/-- Uniform exponential damping on a closed angular wedge `[φ₁, π/3]` (or its mirror):
if `R(z) H R(z)⁻¹ - 1` is conjugated by `tacGauge`, it decays faster than `‖z‖⁻¹`. -/
private theorem collapse_wedge_isBigO {φ₁ φ₂ r₁ r₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (s₁ s₂ l : ℂ) (ν : ℂ) :
    (fun z ↦ tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 z *
      collapseH (htacJump ν) φ₁ φ₂ z *
      (tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 z)⁻¹ - 1)
      =O[cobounded ℂ ⊓ 𝓟 ((tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ)]
      fun z ↦ ‖z‖ ^ (-1 : ℝ) := by
  set R := tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0
  set F := cobounded ℂ ⊓ 𝓟 ((tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ)
  -- First, `tacLeft` and `tacLeft⁻¹` are `O(‖z‖^(1/4))` on `F`.
  obtain ⟨hL1, hL2⟩ := isBigO_tacLeft (F := F) inf_le_left
  -- For `w ≠ 0` with `arg w = φ ∈ (-π, π) \ {0}`, compute
  -- `Re(a * sqrtPhase₁(-w) + b * sqrtPhase₂(w) + m * w)`.
  have hre_exact : ∀ (w : ℂ) (a b : ℝ) (m : ℂ), w ≠ 0 → arg w ≠ 0 → arg w ≠ π →
      (a * sqrtPhase (tacP r₁ fun _ ↦ s₁) 0 (-w) +
        b * sqrtPhase (tacP r₂ fun _ ↦ s₂) 0 w + m * w).re ≤
      (2 / 3 * (b * r₂ * Real.cos (3 / 2 * |arg w|) -
          a * r₁ * Real.sin (3 / 2 * |arg w|))) * ‖w‖ ^ (3 / 2 : ℝ) +
        (2 * (|a| * ‖s₁‖ + |b| * ‖s₂‖)) * ‖w‖ ^ (1 / 2 : ℝ) + ‖m‖ * ‖w‖ := by
    intro w a b m hw0 harg0 hargpi
    have hlt_pi : arg w < π := lt_of_le_of_ne (arg_le_pi w) hargpi
    have hgt_npi : -π < arg w := neg_pi_lt_arg w
    set φ := arg w
    have hpow_w : w ^ (1 / 2 : ℂ) = ((‖w‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * exp ((φ / 2 : ℝ) * I) := by
      rw [cpow_def_of_ne_zero hw0, log, add_mul, exp_add]
      congr 1
      · rw [Real.rpow_def_of_pos (norm_pos_iff.2 hw0), ofReal_exp]
        congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have hw_polar : w = (‖w‖ : ℂ) * exp ((φ : ℝ) * I) := (norm_mul_exp_arg_mul_I w).symm
    have hpow_32 : w ^ (1 / 2 : ℂ) * w =
        ((‖w‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * exp ((3 / 2 * φ : ℝ) * I) := by
      have hnr : ‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ = ‖w‖ ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add_one (norm_pos_iff.2 hw0).ne']; norm_num
      calc w ^ (1 / 2 : ℂ) * w
          = ((‖w‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * exp ((φ / 2 : ℝ) * I) *
              ((‖w‖ : ℂ) * exp ((φ : ℝ) * I)) := by
            conv_lhs => rw [hpow_w]; arg 2; rw [hw_polar]
        _ = ((‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ : ℝ) : ℂ) * (exp ((φ / 2 : ℝ) * I) * exp ((φ : ℝ) * I)) := by
            push_cast; ring
        _ = _ := by rw [hnr, ← exp_add]; congr 2; push_cast; ring
    have him_ne : w.im ≠ 0 := by
      intro him0
      rcases le_or_gt 0 w.re with hre | hre
      · exact harg0 (arg_eq_zero_iff.2 ⟨hre, him0⟩)
      · exact hargpi (arg_eq_pi_iff.2 ⟨hre, him0⟩)
    set ε : ℂ := if 0 < w.im then -I else I
    have hneg_half : (-w) ^ (1 / 2 : ℂ) = ε * w ^ (1 / 2 : ℂ) := neg_cpow_half him_ne
    have hnorm_ε : ‖ε‖ = 1 := by simp only [ε]; split_ifs <;> simp
    have hnorm_half : ‖w ^ (1 / 2 : ℂ)‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
      have := norm_cpow_real w (1 / 2); push_cast at this; exact this
    have hsplit : a * sqrtPhase (tacP r₁ fun _ ↦ s₁) 0 (-w) +
        b * sqrtPhase (tacP r₂ fun _ ↦ s₂) 0 w + m * w =
        (2 / 3 * (-(ε * a * r₁) + b * r₂)) * (w ^ (1 / 2 : ℂ) * w) +
        (2 * (ε * a * s₁ + b * s₂) * w ^ (1 / 2 : ℂ) + m * w) := by
      simp only [sqrtPhase, tacP, hneg_half]; ring
    have hlead : ((2 / 3 * (-(ε * a * r₁) + b * r₂)) * (w ^ (1 / 2 : ℂ) * w)).re =
        (2 / 3 * (b * r₂ * Real.cos (3 / 2 * |φ|) -
          a * r₁ * Real.sin (3 / 2 * |φ|))) * ‖w‖ ^ (3 / 2 : ℝ) := by
      rw [hpow_32, show (2 / 3 * (-(ε * a * r₁) + b * r₂)) *
          (((‖w‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * exp ((3 / 2 * φ : ℝ) * I)) =
        ((‖w‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          ((2 / 3 * (-(ε * a * r₁) + b * r₂)) * exp ((3 / 2 * φ : ℝ) * I)) by ring,
        re_ofReal_mul]
      rw [mul_comm]
      congr 1
      rcases lt_or_gt_of_ne harg0 with hφn | hφp
      · have himn : w.im < 0 := arg_neg_iff.1 hφn
        have hε : ε = I := ite_eq_right himn.not_gt
        rw [hε, abs_of_neg hφn, mul_neg, Real.cos_neg, Real.sin_neg]
        rw [show (2 / 3 * (-(I * a * r₁) + b * r₂) : ℂ) =
          ((2 / 3 * (b * r₂) : ℝ) : ℂ) + ((-(2 / 3 * (a * r₁)) : ℝ) : ℂ) * I by push_cast; ring,
          mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
        simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im]
        ring
      · have himp : 0 < w.im :=
          lt_of_le_of_ne (not_lt.1 fun hlt ↦ hφp.not_gt (arg_neg_iff.2 hlt)) him_ne.symm
        have hε : ε = -I := ite_eq_left himp
        rw [hε, abs_of_pos hφp]
        rw [show (2 / 3 * (-(-I * a * r₁) + b * r₂) : ℂ) =
          ((2 / 3 * (b * r₂) : ℝ) : ℂ) + ((2 / 3 * (a * r₁) : ℝ) : ℂ) * I by push_cast; ring,
          mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
        simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im]
        ring
    have hrem : (2 * (ε * a * s₁ + b * s₂) * w ^ (1 / 2 : ℂ) + m * w).re ≤
        (2 * (|a| * ‖s₁‖ + |b| * ‖s₂‖)) * ‖w‖ ^ (1 / 2 : ℝ) + ‖m‖ * ‖w‖ := by
      calc (2 * (ε * a * s₁ + b * s₂) * w ^ (1 / 2 : ℂ) + m * w).re
          ≤ ‖2 * (ε * a * s₁ + b * s₂) * w ^ (1 / 2 : ℂ) + m * w‖ := Complex.re_le_norm _
        _ ≤ ‖2 * (ε * a * s₁ + b * s₂) * w ^ (1 / 2 : ℂ)‖ + ‖m * w‖ := norm_add_le _ _
        _ = 2 * ‖ε * a * s₁ + b * s₂‖ * ‖w‖ ^ (1 / 2 : ℝ) + ‖m‖ * ‖w‖ := by
            simp only [norm_mul, Complex.norm_ofNat, hnorm_half]
        _ ≤ 2 * (|a| * ‖s₁‖ + |b| * ‖s₂‖) * ‖w‖ ^ (1 / 2 : ℝ) + ‖m‖ * ‖w‖ := by
            gcongr
            calc ‖ε * a * s₁ + b * s₂‖ ≤ ‖ε * a * s₁‖ + ‖b * s₂‖ := norm_add_le _ _
              _ = |a| * ‖s₁‖ + |b| * ‖s₂‖ := by
                  simp only [norm_mul, hnorm_ε, one_mul, norm_real, Real.norm_eq_abs]
    rw [hsplit, add_re, hlead]
    linarith
  -- Uniform negative bound on `[φ₁, π/3]`: `sin(3/2 x) ≥ sin(3/2 φ₁) > 0` and `cos(3/2 x) ≥ 0`.
  have h1 := hφ.pos; have h2 := hφ.lt; have h3 := hφ.lt_pi; have hπ := Real.pi_pos
  have hsin_pos : 0 < Real.sin (3 / 2 * φ₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_ge : ∀ x ∈ Icc φ₁ (π / 3), Real.sin (3 / 2 * φ₁) ≤ Real.sin (3 / 2 * x) := by
    intro x hx
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) (by linarith [hx.2])
      (by linarith [hx.1])
  have hcos_nn : ∀ x ∈ Icc φ₁ (π / 3), 0 ≤ Real.cos (3 / 2 * x) := fun x hx ↦
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcos_pi : ∀ x : ℝ, Real.cos (3 / 2 * (π - x)) = -Real.sin (3 / 2 * x) := fun x ↦ by
    rw [show 3 / 2 * (π - x) = π - 3 / 2 * x + π / 2 by ring, Real.cos_add_pi_div_two,
      Real.sin_pi_sub]
  have hsin_pi : ∀ x : ℝ, Real.sin (3 / 2 * (π - x)) = -Real.cos (3 / 2 * x) := fun x ↦ by
    rw [show 3 / 2 * (π - x) = π - 3 / 2 * x + π / 2 by ring, Real.sin_add_pi_div_two,
      Real.cos_pi_sub]
  set δ : ℝ := 2 / 3 * min r₁ r₂ * Real.sin (3 / 2 * φ₁)
  have hδ : 0 < δ := by positivity
  -- Helper: bound `exp(-δ ‖w‖^(3/2) + A ‖w‖^(1/2) + B ‖w‖)` by `‖w‖^(-3/2)` for large `‖w‖`.
  have hexp_decay : ∀ (A B : ℝ), ∃ M : ℝ, ∀ w : ℂ, M ≤ ‖w‖ →
      Real.exp (-δ * ‖w‖ ^ (3 / 2 : ℝ) + A * ‖w‖ ^ (1 / 2 : ℝ) + B * ‖w‖) ≤
        ‖w‖ ^ (-(3 / 2 : ℝ)) := by
    intro A B
    have h1' : Tendsto (fun r : ℝ ↦ Real.exp (-δ / 2 * r) * r ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
      have h2' := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      refine squeeze_zero_norm' (a := fun r : ℝ ↦ (2 / δ) ^ 2 * (r * (δ / 2)) ^ 2 *
        Real.exp (-(r * (δ / 2)))) ?_ ?_
      · filter_upwards [eventually_ge_atTop (max 1 (2 / δ))] with r hr
        have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
        have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
        rw [Real.norm_of_nonneg (by positivity)]
        have hpow : r ^ (3 / 2 : ℝ) ≤ r ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
        have he : -δ / 2 * r = -(r * (δ / 2)) := by ring
        rw [he]
        have hcancel : (2 / δ) ^ 2 * (r * (δ / 2)) ^ 2 = r ^ 2 := by field_simp [hδ.ne']
        rw [hcancel]
        nlinarith [Real.exp_pos (-(r * (δ / 2)))]
      · have hcomp := h2'.comp (tendsto_id.atTop_mul_const (by positivity : 0 < δ / 2))
        simpa [mul_assoc] using hcomp.const_mul ((2 / δ) ^ 2)
    have h3' : ∀ᶠ r : ℝ in atTop, Real.exp (-δ / 2 * r) * r ^ (3 / 2 : ℝ) ≤ 1 :=
      h1'.eventually (Iic_mem_nhds one_pos)
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 h3'
    set M := max (max 1 M₀) (((|A| + |B|) / (δ / 2)) ^ 2)
    refine ⟨M, fun w hw ↦ ?_⟩
    have hw1 : 1 ≤ ‖w‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hw
    have hwM₀ : M₀ ≤ ‖w‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hw
    have hw0 : 0 < ‖w‖ := lt_of_lt_of_le one_pos hw1
    have hsqrt : (|A| + |B|) / (δ / 2) ≤ ‖w‖ ^ (1 / 2 : ℝ) := by
      have hsq : ((|A| + |B|) / (δ / 2)) ^ 2 ≤ ‖w‖ := (le_max_right _ _).trans hw
      have hnn : 0 ≤ (|A| + |B|) / (δ / 2) := by positivity
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt hnn hw0.le).2 hsq
    have hAB : |A| + |B| ≤ (δ / 2) * ‖w‖ ^ (1 / 2 : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < δ / 2)).1 hsqrt
      linarith
    have hhalf_le : ‖w‖ ^ (1 / 2 : ℝ) ≤ ‖w‖ := by
      conv_rhs => rw [← Real.rpow_one ‖w‖]
      exact Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num)
    have h32_eq : ‖w‖ ^ (3 / 2 : ℝ) = ‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ := by
      rw [← Real.rpow_add_one hw0.ne']; norm_num
    have hexp_le : -δ * ‖w‖ ^ (3 / 2 : ℝ) + A * ‖w‖ ^ (1 / 2 : ℝ) + B * ‖w‖ ≤
        -δ / 2 * ‖w‖ := by
      have h1_le : ‖w‖ ≤ ‖w‖ ^ (3 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one ‖w‖]
        exact Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num)
      have hA : A * ‖w‖ ^ (1 / 2 : ℝ) ≤ |A| * ‖w‖ := by
        calc A * ‖w‖ ^ (1 / 2 : ℝ) ≤ |A| * ‖w‖ ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
          _ ≤ |A| * ‖w‖ := mul_le_mul_of_nonneg_left hhalf_le (abs_nonneg A)
      have hB : B * ‖w‖ ≤ |B| * ‖w‖ := mul_le_mul_of_nonneg_right (le_abs_self B) hw0.le
      nlinarith [h32_eq, hAB, h1_le]
    have hstep := hM₀ ‖w‖ hwM₀
    have hpos : 0 < ‖w‖ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hw0 _
    rw [Real.rpow_neg hw0.le]
    calc Real.exp (-δ * ‖w‖ ^ (3 / 2 : ℝ) + A * ‖w‖ ^ (1 / 2 : ℝ) + B * ‖w‖)
        ≤ Real.exp (-δ / 2 * ‖w‖) := Real.exp_le_exp.2 hexp_le
      _ ≤ (‖w‖ ^ (3 / 2 : ℝ))⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ hpos]
          exact hstep
  -- Now bound `E(w) (collapseH w - 1) E(w)⁻¹` by `O(‖w‖^(-3/2))` on `F`,
  -- then multiply on left by `tacLeft` (`O(‖w‖^(1/4))`) and right by `tacLeft⁻¹` (`O(‖w‖^(1/4))`)
  -- to get `O(‖w‖^(-1))`!
  set E : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun w ↦
    Matrix.diagonal fun i ↦
      exp (tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) i 0 w)
  have hE_bound : (fun w ↦ E w * (collapseH (htacJump ν) φ₁ φ₂ w - 1) * (E w)⁻¹) =O[F]
      fun w ↦ ‖w‖ ^ (-(3 / 2 : ℝ)) := by
    have hEinv : ∀ w, (E w)⁻¹ = Matrix.diagonal fun i ↦
        exp (-tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) i 0 w) := fun w ↦ by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases h : i = j
      · subst h; simp [← exp_add]
      · simp [h]
    have hM_entry : ∀ (a b : ℝ) (m : ℂ), ∃ M : ℝ, ∀ w : ℂ, M ≤ ‖w‖ →
        Real.exp (-δ * ‖w‖ ^ (3 / 2 : ℝ) + (2 * (|a| * ‖s₁‖ + |b| * ‖s₂‖)) * ‖w‖ ^ (1 / 2 : ℝ) +
          ‖m‖ * ‖w‖) ≤ ‖w‖ ^ (-(3 / 2 : ℝ)) := fun a b m ↦ hexp_decay _ _
    obtain ⟨M1, hM1⟩ := hM_entry 2 0 0
    obtain ⟨M2, hM2⟩ := hM_entry 1 (-1) (-2 * l)
    obtain ⟨M3, hM3⟩ := hM_entry 1 (-1) (2 * l)
    obtain ⟨M4, hM4⟩ := hM_entry (-1) 1 (2 * l)
    obtain ⟨M5, hM5⟩ := hM_entry (-1) 1 (-2 * l)
    obtain ⟨M6, hM6⟩ := hM_entry 0 2 0
    set M := max (max M1 M2) (max (max M3 M4) (max M5 M6))
    set Cmat : ℝ := max 1 (max ‖exp (π * ν * I)‖ ‖exp (-(π * ν * I))‖)
    refine isBigO_matrix fun i j ↦ IsBigO.of_bound Cmat ?_
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop (max 1 M)).filter_mono
        inf_le_left, mem_inf_of_right (mem_principal_self _)] with w hw_norm hw_mem
    have hw10 := hw_mem.1; have hw6 := hw_mem.2
    obtain ⟨hw0, harg10⟩ := (hφ.sector.mem_contour_compl (D := tacData φ₁ φ₂) fun _ ↦ rfl).1 hw10
    obtain ⟨-, harg6⟩ := (tacAngle6_sector.mem_contour_compl (D := tacData6) fun _ ↦ rfl).1 hw6
    have harg0 : arg w ≠ 0 := harg6 2
    have hargpi : arg w ≠ π := harg6 5
    have hM_le : M ≤ ‖w‖ := (le_max_right _ _).trans hw_norm
    have hM1w : M1 ≤ ‖w‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hM_le
    have hM2w : M2 ≤ ‖w‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hM_le
    have hM3w : M3 ≤ ‖w‖ := (((le_max_left _ _).trans (le_max_left _ _)).trans
      (le_max_right _ _)).trans hM_le
    have hM4w : M4 ≤ ‖w‖ := (((le_max_right _ _).trans (le_max_left _ _)).trans
      (le_max_right _ _)).trans hM_le
    have hM5w : M5 ≤ ‖w‖ := (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hM_le
    have hM6w : M6 ≤ ‖w‖ := (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hM_le
    have hent : (E w * (collapseH (htacJump ν) φ₁ φ₂ w - 1) * (E w)⁻¹) i j =
        (collapseH (htacJump ν) φ₁ φ₂ w - 1) i j *
          exp (tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) i 0 w -
            tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) j 0 w) := by
      rw [hEinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [sub_eq_add_neg (tacPhase _ _ _ i 0 w), exp_add]
      ring
    rw [hent, norm_mul, Complex.norm_exp, Real.norm_of_nonneg (by positivity)]
    -- Helper to bound `exp(Re(phase_i - phase_j))` in each of the 6 off-diagonal cases
    have hbd_20 : |arg w| ∈ Icc φ₁ (π / 3) →
        Real.exp (tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 2 0 w -
          tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 0 w).re ≤
        ‖w‖ ^ (-(3 / 2 : ℝ)) := by
      intro hmem
      have hre := hre_exact w 2 0 0 hw0 harg0 hargpi
      have heq : tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 2 0 w -
          tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 0 w =
          (2 : ℝ) * sqrtPhase (tacP r₁ fun _ ↦ s₁) 0 (-w) +
            (0 : ℝ) * sqrtPhase (tacP r₂ fun _ ↦ s₂) 0 w + 0 * w := by
        simp [tacPhase]; ring
      rw [heq]
      refine (Real.exp_le_exp.2 (hre.trans ?_)).trans (hM1 w hM1w)
      have hs := hsin_ge |arg w| hmem
      have hr : min r₁ r₂ ≤ r₁ := min_le_left _ _
      have hlead : 2 / 3 * (0 * r₂ * Real.cos (3 / 2 * |arg w|) -
          2 * r₁ * Real.sin (3 / 2 * |arg w|)) ≤ -δ := by
        dsimp only [δ]; nlinarith [hsin_pos]
      nlinarith [Real.rpow_nonneg (norm_nonneg w) (3 / 2 : ℝ)]
    have hbd_10 : |arg w| ∈ Icc φ₁ (π / 3) →
        Real.exp (tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 1 0 w -
          tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 0 w).re ≤
        ‖w‖ ^ (-(3 / 2 : ℝ)) := by
      intro hmem
      have hre := hre_exact w 1 (-1) (-2 * l) hw0 harg0 hargpi
      have heq : tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 1 0 w -
          tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 0 w =
          (1 : ℝ) * sqrtPhase (tacP r₁ fun _ ↦ s₁) 0 (-w) +
            (-1 : ℝ) * sqrtPhase (tacP r₂ fun _ ↦ s₂) 0 w + (-2 * l) * w := by
        simp [tacPhase]; ring
      rw [heq]
      refine (Real.exp_le_exp.2 (hre.trans ?_)).trans (hM2 w hM2w)
      have hs := hsin_ge |arg w| hmem; have hc := hcos_nn |arg w| hmem
      have hr : min r₁ r₂ ≤ r₁ := min_le_left _ _
      have hlead : 2 / 3 * (-1 * r₂ * Real.cos (3 / 2 * |arg w|) -
          1 * r₁ * Real.sin (3 / 2 * |arg w|)) ≤ -δ := by
        dsimp only [δ]; nlinarith [hsin_pos, mul_nonneg hr₂.le hc]
      nlinarith [Real.rpow_nonneg (norm_nonneg w) (3 / 2 : ℝ)]
    have hbd_23 : |arg w| ∈ Icc φ₁ (π / 3) →
        Real.exp (tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 2 0 w -
          tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 3 0 w).re ≤
        ‖w‖ ^ (-(3 / 2 : ℝ)) := by
      intro hmem
      have hre := hre_exact w 1 (-1) (2 * l) hw0 harg0 hargpi
      have heq : tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 2 0 w -
          tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 3 0 w =
          (1 : ℝ) * sqrtPhase (tacP r₁ fun _ ↦ s₁) 0 (-w) +
            (-1 : ℝ) * sqrtPhase (tacP r₂ fun _ ↦ s₂) 0 w + (2 * l) * w := by
        simp [tacPhase]; ring
      rw [heq]
      refine (Real.exp_le_exp.2 (hre.trans ?_)).trans (hM3 w hM3w)
      have hs := hsin_ge |arg w| hmem; have hc := hcos_nn |arg w| hmem
      have hr : min r₁ r₂ ≤ r₁ := min_le_left _ _
      have hlead : 2 / 3 * (-1 * r₂ * Real.cos (3 / 2 * |arg w|) -
          1 * r₁ * Real.sin (3 / 2 * |arg w|)) ≤ -δ := by
        dsimp only [δ]; nlinarith [hsin_pos, mul_nonneg hr₂.le hc]
      nlinarith [Real.rpow_nonneg (norm_nonneg w) (3 / 2 : ℝ)]
    have hbd_01 : π - |arg w| ∈ Icc φ₁ (π / 3) →
        Real.exp (tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 0 w -
          tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 1 0 w).re ≤
        ‖w‖ ^ (-(3 / 2 : ℝ)) := by
      intro hmem
      have hre := hre_exact w (-1) 1 (2 * l) hw0 harg0 hargpi
      have heq : tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0 0 w -
          tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 1 0 w =
          (-1 : ℝ) * sqrtPhase (tacP r₁ fun _ ↦ s₁) 0 (-w) +
            (1 : ℝ) * sqrtPhase (tacP r₂ fun _ ↦ s₂) 0 w + (2 * l) * w := by
        simp [tacPhase]; ring
      rw [heq]
      refine (Real.exp_le_exp.2 (hre.trans ?_)).trans (hM4 w hM4w)
      set x := π - |arg w|
      have hs := hsin_ge x hmem; have hc := hcos_nn x hmem
      have hr : min r₁ r₂ ≤ r₂ := min_le_right _ _
      have harg_eq : |arg w| = π - x := by dsimp only [x]; ring
      have hlead : 2 / 3 * (1 * r₂ * Real.cos (3 / 2 * |arg w|) -
          (-1) * r₁ * Real.sin (3 / 2 * |arg w|)) ≤ -δ := by
        rw [harg_eq, hcos_pi x, hsin_pi x]
        have hm := mul_le_mul hr hs hsin_pos.le hr₂.le
        have hc' := mul_nonneg hr₁.le hc
        calc 2 / 3 * (1 * r₂ * -Real.sin (3 / 2 * x) - (-1) * r₁ * -Real.cos (3 / 2 * x))
            = -(2 / 3) * (r₂ * Real.sin (3 / 2 * x)) - 2 / 3 * (r₁ * Real.cos (3 / 2 * x)) := by
              ring
          _ ≤ -(2 / 3) * (min r₁ r₂ * Real.sin (3 / 2 * φ₁)) - 0 := by linarith
          _ = -δ := by dsimp only [δ]; ring
      nlinarith [Real.rpow_nonneg (norm_nonneg w) (3 / 2 : ℝ)]
    have hbd_32 : π - |arg w| ∈ Icc φ₁ (π / 3) →
        Real.exp (tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 3 0 w -
          tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 2 0 w).re ≤
        ‖w‖ ^ (-(3 / 2 : ℝ)) := by
      intro hmem
      have hre := hre_exact w (-1) 1 (-2 * l) hw0 harg0 hargpi
      have heq : tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 3 0 w -
          tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 2 0 w =
          (-1 : ℝ) * sqrtPhase (tacP r₁ fun _ ↦ s₁) 0 (-w) +
            (1 : ℝ) * sqrtPhase (tacP r₂ fun _ ↦ s₂) 0 w + (-2 * l) * w := by
        simp [tacPhase]; ring
      rw [heq]
      refine (Real.exp_le_exp.2 (hre.trans ?_)).trans (hM5 w hM5w)
      set x := π - |arg w|
      have hs := hsin_ge x hmem; have hc := hcos_nn x hmem
      have hr : min r₁ r₂ ≤ r₂ := min_le_right _ _
      have harg_eq : |arg w| = π - x := by dsimp only [x]; ring
      have hlead : 2 / 3 * (1 * r₂ * Real.cos (3 / 2 * |arg w|) -
          (-1) * r₁ * Real.sin (3 / 2 * |arg w|)) ≤ -δ := by
        rw [harg_eq, hcos_pi x, hsin_pi x]
        have hm := mul_le_mul hr hs hsin_pos.le hr₂.le
        have hc' := mul_nonneg hr₁.le hc
        calc 2 / 3 * (1 * r₂ * -Real.sin (3 / 2 * x) - (-1) * r₁ * -Real.cos (3 / 2 * x))
            = -(2 / 3) * (r₂ * Real.sin (3 / 2 * x)) - 2 / 3 * (r₁ * Real.cos (3 / 2 * x)) := by
              ring
          _ ≤ -(2 / 3) * (min r₁ r₂ * Real.sin (3 / 2 * φ₁)) - 0 := by linarith
          _ = -δ := by dsimp only [δ]; ring
      nlinarith [Real.rpow_nonneg (norm_nonneg w) (3 / 2 : ℝ)]
    have hbd_31 : π - |arg w| ∈ Icc φ₁ (π / 3) →
        Real.exp (tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 3 0 w -
          tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 1 0 w).re ≤
        ‖w‖ ^ (-(3 / 2 : ℝ)) := by
      intro hmem
      have hre := hre_exact w 0 2 0 hw0 harg0 hargpi
      have heq : tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 3 0 w -
          tacPhase (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 1 0 w =
          (0 : ℝ) * sqrtPhase (tacP r₁ fun _ ↦ s₁) 0 (-w) +
            (2 : ℝ) * sqrtPhase (tacP r₂ fun _ ↦ s₂) 0 w + 0 * w := by
        simp [tacPhase]; ring
      rw [heq]
      refine (Real.exp_le_exp.2 (hre.trans ?_)).trans (hM6 w hM6w)
      set x := π - |arg w|
      have hs := hsin_ge x hmem
      have hr : min r₁ r₂ ≤ r₂ := min_le_right _ _
      have harg_eq : |arg w| = π - x := by dsimp only [x]; ring
      have hlead : 2 / 3 * (2 * r₂ * Real.cos (3 / 2 * |arg w|) -
          0 * r₁ * Real.sin (3 / 2 * |arg w|)) ≤ -δ := by
        rw [harg_eq, hcos_pi]
        dsimp only [δ]; nlinarith [hsin_pos]
      nlinarith [Real.rpow_nonneg (norm_nonneg w) (3 / 2 : ℝ)]
    have hC0 : 0 ≤ Cmat := zero_le_one.trans (le_max_left _ _)
    rcases collapseH_entry_support hφ ν w i j with hzero | ⟨hnorm_le, hcase⟩
    · rw [hzero, norm_zero, zero_mul]; positivity
    · refine mul_le_mul hnorm_le ?_ (Real.exp_nonneg _) hC0
      rcases hcase with ⟨hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hbd_10 hmem
      · exact hbd_20 hmem
      · exact hbd_23 hmem
      · exact hbd_01 hmem
      · exact hbd_31 hmem
      · exact hbd_32 hmem
  -- Multiply by `tacLeft` on left and `tacLeft⁻¹` on right!
  have hmul := (hL1.mul hE_bound).mul hL2
  refine hmul.congr' ?_ ?_
  · filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with w hw
    have huL : IsUnit (tacLeft w).det := by rw [det_tacLeft hw]; exact isUnit_one
    have huE : IsUnit (E w).det := by
      have h1 := det_tacGauge (p₁ := tacP r₁ fun _ ↦ s₁) (p₂ := tacP r₂ fun _ ↦ s₂)
        (l := fun _ ↦ l) (s := 0) hw
      rw [tacGauge_diag, Matrix.det_mul, det_tacLeft hw, one_mul] at h1
      rw [h1]; exact isUnit_one
    have hRdef : R w = tacLeft w * E w := tacGauge_diag 0 w
    rw [hRdef, Matrix.mul_inv_rev, Matrix.mul_sub (E w), Matrix.mul_one, Matrix.sub_mul,
      Matrix.mul_nonsing_inv _ huE, Matrix.mul_sub (tacLeft w), Matrix.mul_one, Matrix.sub_mul,
      Matrix.mul_nonsing_inv _ huL]
    simp only [Matrix.mul_assoc]
  · filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono inf_le_left]
      with w hw
    rw [← Real.rpow_add hw, ← Real.rpow_add hw]
    norm_num

/-- **Analytic 6-ray collapse for the soft-edge tacnode (Remark 20.2(i))**:
if `Ψ` solves the 10-ray model RHP `tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l` (with `0 < φ₁ < φ₂ < π/3` and
`r₁, r₂ > 0`), then `collapsePsi tacJump φ₁ φ₂ Ψ` solves the 6-ray model RHP
`tacRHP6 r₁ r₂ s₁ s₂ l`. -/
theorem tac_collapse_6ray {φ₁ φ₂ r₁ r₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {s₁ s₂ l : ℂ} {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hΨ : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution Ψ) :
    (tacRHP6 r₁ r₂ s₁ s₂ l).IsSolution (collapsePsi tacJump φ₁ φ₂ Ψ) := by
  have hdiff6 := collapsePsi_differentiableOn hφ det_tacJump (D := tacData φ₁ φ₂) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) hΨ.differentiableOn hΨ.hasJump
  have hjump6 := collapsePsi_hasJump hφ det_tacJump tacJump6_eq_prod (D := tacData φ₁ φ₂)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (D₆ := tacData6) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    hΨ.differentiableOn hΨ.hasJump
  have hdense : Dense (tacData φ₁ φ₂).contourᶜ :=
    ((tacData φ₁ φ₂).isPiecewiseLinear hφ.sector.disjoint).dense_compl
  have hcont6 : ContinuousOn (collapsePsi tacJump φ₁ φ₂ Ψ) tacData6.contourᶜ :=
    hdiff6.continuousOn
  refine ⟨hdiff6, hjump6, ?_, ?_⟩
  · -- Local boundedness at `0`
    obtain ⟨C, hC⟩ := hΨ.localBehavior.bound
    set C_H : ℝ := ∑ m : Fin 10, (‖tacJump m‖ + ‖(tacJump m)⁻¹‖) +
      ‖(tacJump 0 * tacJump 1)⁻¹‖ + ‖tacJump 2 * tacJump 3‖ +
      ‖(tacJump 5 * tacJump 6)⁻¹‖ + ‖tacJump 7 * tacJump 8‖ + 1
    have hH_le : ∀ w, ‖collapseH tacJump φ₁ φ₂ w‖ ≤ C_H := by
      intro w
      have hterm : ∀ m : Fin 10, ‖tacJump m‖ + ‖(tacJump m)⁻¹‖ ≤
          ∑ k : Fin 10, (‖tacJump k‖ + ‖(tacJump k)⁻¹‖) := fun m ↦
        Finset.single_le_sum (f := fun k : Fin 10 ↦ ‖tacJump k‖ + ‖(tacJump k)⁻¹‖)
          (fun k _ ↦ by positivity) (Finset.mem_univ m)
      have hnn : 0 ≤ ∑ k : Fin 10, (‖tacJump k‖ + ‖(tacJump k)⁻¹‖) :=
        Finset.sum_nonneg fun k _ ↦ by positivity
      unfold collapseH
      split_ifs
      · linarith [hterm 0, norm_nonneg (tacJump 0), norm_nonneg (tacJump 0 * tacJump 1)⁻¹,
          norm_nonneg (tacJump 2 * tacJump 3), norm_nonneg (tacJump 5 * tacJump 6)⁻¹,
          norm_nonneg (tacJump 7 * tacJump 8)]
      · linarith [norm_nonneg (tacJump 2 * tacJump 3), norm_nonneg (tacJump 5 * tacJump 6)⁻¹,
          norm_nonneg (tacJump 7 * tacJump 8)]
      · linarith [norm_nonneg (tacJump 0 * tacJump 1)⁻¹, norm_nonneg (tacJump 5 * tacJump 6)⁻¹,
          norm_nonneg (tacJump 7 * tacJump 8)]
      · linarith [hterm 3, norm_nonneg (tacJump 3)⁻¹, norm_nonneg (tacJump 0 * tacJump 1)⁻¹,
          norm_nonneg (tacJump 2 * tacJump 3), norm_nonneg (tacJump 5 * tacJump 6)⁻¹,
          norm_nonneg (tacJump 7 * tacJump 8)]
      · linarith [hterm 5, norm_nonneg (tacJump 5), norm_nonneg (tacJump 0 * tacJump 1)⁻¹,
          norm_nonneg (tacJump 2 * tacJump 3), norm_nonneg (tacJump 5 * tacJump 6)⁻¹,
          norm_nonneg (tacJump 7 * tacJump 8)]
      · linarith [norm_nonneg (tacJump 0 * tacJump 1)⁻¹, norm_nonneg (tacJump 2 * tacJump 3),
          norm_nonneg (tacJump 7 * tacJump 8)]
      · linarith [norm_nonneg (tacJump 0 * tacJump 1)⁻¹, norm_nonneg (tacJump 2 * tacJump 3),
          norm_nonneg (tacJump 5 * tacJump 6)⁻¹]
      · linarith [hterm 8, norm_nonneg (tacJump 8)⁻¹, norm_nonneg (tacJump 0 * tacJump 1)⁻¹,
          norm_nonneg (tacJump 2 * tacJump 3), norm_nonneg (tacJump 5 * tacJump 6)⁻¹,
          norm_nonneg (tacJump 7 * tacJump 8)]
      · rw [norm_one]; linarith [norm_nonneg (tacJump 0 * tacJump 1)⁻¹,
          norm_nonneg (tacJump 2 * tacJump 3), norm_nonneg (tacJump 5 * tacJump 6)⁻¹,
          norm_nonneg (tacJump 7 * tacJump 8)]
    obtain ⟨B, hBU, hBo, h0B⟩ := _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hC)
    refine IsBigO.of_bound (C * C_H) ?_
    filter_upwards [nhdsWithin_le_nhds (hBo.mem_nhds h0B), self_mem_nhdsWithin] with z hzB hz6
    rw [norm_one, mul_one]
    have hcont_z : ContinuousAt (fun w ↦ ‖collapsePsi tacJump φ₁ φ₂ Ψ w‖) z :=
      (hdiff6.differentiableAt (isOpen_tac6_compl.mem_nhds hz6)).continuousAt.norm
    have hne : (𝓝[(tacData φ₁ φ₂).contourᶜ] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hdense z)
    refine le_of_tendsto (hcont_z.tendsto.mono_left
      (nhdsWithin_le_nhds (s := (tacData φ₁ φ₂).contourᶜ))) ?_
    filter_upwards [nhdsWithin_le_nhds (hBo.mem_nhds hzB),
      nhdsWithin_le_nhds (isOpen_tac6_compl.mem_nhds hz6), self_mem_nhdsWithin]
      with w hwB hw6 hw10
    rw [(collapsePsi_eq_and_diff_inter hφ (D := tacData φ₁ φ₂) (fun _ ↦ rfl)
      hΨ.differentiableOn hw10 hw6).1]
    have h1 := hBU hwB hw10
    rw [norm_one, mul_one] at h1
    exact (norm_mul_le _ _).trans (mul_le_mul h1 (hH_le w) (norm_nonneg _)
      ((norm_nonneg _).trans h1))
  · -- Asymptotics at `∞`
    set R := tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0
    have h1 : (fun w ↦ Ψ w * (R w)⁻¹ - 1) =O[cobounded ℂ ⊓
        𝓟 ((tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ)] fun w ↦ ‖w‖ ^ (-1 : ℝ) := by
      refine (hΨ.isBigO.mono (inf_le_inf_left _ (principal_mono.2 inter_subset_left))).congr_left
        fun w ↦ ?_
      simp [tacRHP, R]
    have h2 : (fun w ↦ Ψ w * (R w)⁻¹) =O[cobounded ℂ ⊓
        𝓟 ((tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ)] fun _ ↦ (1 : ℝ) := by
      have h1' : (fun w ↦ Ψ w * (R w)⁻¹ - 1) =O[cobounded ℂ ⊓
          𝓟 ((tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ)] fun _ ↦ (1 : ℝ) :=
        h1.trans (IsBigO.of_bound 1 (by
          filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono
            inf_le_left] with w hw
          rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity), Real.rpow_neg (by linarith),
            Real.rpow_one]
          exact inv_le_one_of_one_le₀ hw))
      exact (h1'.add (isBigO_const_const (1 : Matrix (Fin 4) (Fin 4) ℂ)
        (one_ne_zero (α := ℝ)) _)).congr_left fun w ↦ by abel
    have h3 : (fun w ↦ R w * collapseH tacJump φ₁ φ₂ w * (R w)⁻¹ - 1) =O[cobounded ℂ ⊓
        𝓟 ((tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ)] fun w ↦ ‖w‖ ^ (-1 : ℝ) := by
      have h0 := collapse_wedge_isBigO hφ hr₁ hr₂ s₁ s₂ l 0
      simpa only [show htacJump 0 = tacJump from funext htacJump_zero] using h0
    have h4 : (fun w ↦ collapsePsi tacJump φ₁ φ₂ Ψ w * (R w)⁻¹ - 1) =O[cobounded ℂ ⊓
        𝓟 ((tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ)] fun w ↦ ‖w‖ ^ (-1 : ℝ) := by
      refine (((h2.mul h3).congr_right fun _ ↦ one_mul _).add h1).congr' ?_
        (.of_forall fun _ ↦ rfl)
      filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left,
        mem_inf_of_right (mem_principal_self _)] with w hw0 ⟨hw10, hw6⟩
      have huR : IsUnit (R w).det := by rw [det_tacGauge hw0]; exact isUnit_one
      rw [(collapsePsi_eq_and_diff_inter hφ (D := tacData φ₁ φ₂) (fun _ ↦ rfl)
        hΨ.differentiableOn hw10 hw6).1]
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (Ψ w * (R w)⁻¹),
        Matrix.mul_assoc (Ψ w), ← Matrix.mul_assoc (R w)⁻¹ (R w), Matrix.nonsing_inv_mul _ huR,
        Matrix.one_mul]
      simp only [Matrix.mul_assoc]
      abel
    -- Extend the uniform `O(‖w‖⁻¹)` bound by continuity across the erased rays!
    obtain ⟨C, hC⟩ := h4.bound
    rw [eventually_inf_principal] at hC
    obtain ⟨M, -, hM⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 hC
    refine IsBigO.of_bound C ?_
    rw [ModelRHP.atInfinity, eventually_inf_principal]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max 0 M)] with z hz hz6
    have hz_gt : M < ‖z‖ := (le_max_right _ _).trans_lt hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((le_max_left _ _).trans_lt hz)
    have hRcont : ContinuousAt (fun w ↦ (R w)⁻¹) z := by
      obtain ⟨hs1, hs2⟩ := tac6_mem_slitPlane hz6
      have hRd := hasDerivAt_tacGauge (l := fun _ ↦ l) (s := 0) (hasDerivAt_tacP r₁ fun _ ↦ s₁)
        (hasDerivAt_tacP r₂ fun _ ↦ s₂) hs1 hs2
      exact (hRd.differentiableAt.matrix_inv_of_ne (by rw [det_tacGauge hz0]; exact one_ne_zero)
        ).continuousAt
    have hcont_l : ContinuousAt (fun w ↦ ‖collapsePsi tacJump φ₁ φ₂ Ψ w * (R w)⁻¹ - 1‖) z :=
      (((hdiff6.differentiableAt (isOpen_tac6_compl.mem_nhds hz6)).continuousAt.mul hRcont).sub
        continuousAt_const).norm
    have hcont_r : ContinuousAt (fun w : ℂ ↦ C * ‖‖w‖ ^ (-1 : ℝ)‖) z := by
      have : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ (-1 : ℝ)) z :=
        (Real.continuousAt_rpow_const _ _ (Or.inl (norm_ne_zero_iff.2 hz0))).comp
          continuous_norm.continuousAt
      exact (this.norm).const_mul C
    have hne : (𝓝[(tacData φ₁ φ₂).contourᶜ] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hdense z)
    simp only [tacRHP6, inv_one, Matrix.one_mul]
    refine le_of_tendsto_of_tendsto
      (hcont_l.tendsto.mono_left (nhdsWithin_le_nhds (s := (tacData φ₁ φ₂).contourᶜ)))
      (hcont_r.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hz_gt),
      nhdsWithin_le_nhds (isOpen_tac6_compl.mem_nhds hz6), self_mem_nhdsWithin]
      with w hwM hw6 hw10
    exact hM (by simpa [mem_closedBall, dist_zero_right] using hwM) ⟨hw10, hw6⟩

/-- **Analytic 6-ray collapse for the hard-edge tacnode (Remark 10.3(ii))**:
if `Ψ` solves the 10-ray model RHP `htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l` (with `0 < φ₁ < φ₂ < π/3`
and `r₁, r₂ > 0`), then `collapsePsi (htacJump ν) φ₁ φ₂ Ψ` solves the 6-ray model RHP
`htacRHP6 r₁ r₂ ν c A s₁ s₂ l`. -/
theorem htac_collapse_6ray {φ₁ φ₂ r₁ r₂ : ℝ} (hφ : IsTacAngles φ₁ φ₂) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) {ν c s₁ s₂ l : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ}
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hΨ : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution Ψ) :
    (htacRHP6 r₁ r₂ ν c A s₁ s₂ l).IsSolution (collapsePsi (htacJump ν) φ₁ φ₂ Ψ) := by
  have hdiff6 := collapsePsi_differentiableOn hφ (det_htacJump ν) (D := htacData φ₁ φ₂ ν)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hΨ.differentiableOn hΨ.hasJump
  have hjump6 := collapsePsi_hasJump hφ (det_htacJump ν) (htacJump6_eq_prod ν)
    (D := htacData φ₁ φ₂ ν) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (D₆ := htacData6 ν)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hΨ.differentiableOn hΨ.hasJump
  have hdense : Dense (tacData φ₁ φ₂).contourᶜ :=
    ((tacData φ₁ φ₂).isPiecewiseLinear hφ.sector.disjoint).dense_compl
  refine ⟨by change DifferentiableOn ℂ _ (htacData6 ν).contourᶜ
             rw [htacData6_contour]; exact hdiff6,
    hjump6, ?_, ?_⟩
  · -- Local form at `0`: `htacLocal z * collapseH z = htacLocal6 z` with the SAME `H`!
    obtain ⟨H, hH, hloc⟩ := hΨ.localBehavior
    refine ⟨H, hH, ?_⟩
    rw [htacData6_contour]
    obtain ⟨B, hBU, hBo, h0B⟩ := _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hloc)
    obtain ⟨B', hB'H, hB'o, h0B'⟩ := _root_.mem_nhds_iff.1 hH
    filter_upwards [nhdsWithin_le_nhds ((hBo.inter hB'o).mem_nhds ⟨h0B, h0B'⟩),
      self_mem_nhdsWithin] with z ⟨hzB, hzB'⟩ hz6
    have hinv_cancel : ∀ m : Fin 10, htacJump ν m * (htacJump ν m)⁻¹ = 1 := fun m ↦
      Matrix.mul_nonsing_inv _ (by rw [det_htacJump ν m]; exact isUnit_one)
    have hinv_prod : ∀ m₁ m₂ : Fin 10,
        htacJump ν m₁ * htacJump ν m₂ * (htacJump ν m₁ * htacJump ν m₂)⁻¹ = 1 := fun m₁ m₂ ↦
      Matrix.mul_nonsing_inv _
        (by rw [Matrix.det_mul, det_htacJump, det_htacJump, mul_one]; exact isUnit_one)
    have hloc_match : ∀ w ∈ (tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ,
        htacLocal φ₁ φ₂ ν c A w * collapseH (htacJump ν) φ₁ φ₂ w = htacLocal6 ν c A w := by
      intro w ⟨hw10, hw6⟩
      obtain ⟨hw0, k10, hk10⟩ := hφ.sector.exists_sector (D := tacData φ₁ φ₂) (fun _ ↦ rfl) hw10
      obtain ⟨-, k6, hk6⟩ := tacAngle6_sector.exists_sector (D := tacData6) (fun _ ↦ rfl) hw6
      rw [htacLocal, htacLocal6, sectorForm_isSectorial hφ.sector _ _ k10 w hw0 hk10,
        sectorForm_isSectorial tacAngle6_sector _ _ k6 w hw0 hk6]
      simp only [Matrix.mul_assoc]
      congr 2
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := htacJump6_eq_prod ν
      have h1_ := hφ.pos; have h2_ := hφ.lt; have h3_ := hφ.lt_pi; have hπ := Real.pi_pos
      have hlo10 : ∀ k : Fin 10, sectorLo (tacAngle φ₁ φ₂) k =
          ![-π, -π + φ₁, -π + φ₂, -φ₂, -φ₁, 0, φ₁, φ₂, π - φ₂, π - φ₁] k := fun k ↦ by
        fin_cases k <;> rfl
      have hlo6 : ∀ k : Fin 6, sectorLo tacAngle6 k =
          ![-π, -(2 * π / 3), -(π / 3), 0, π / 3, 2 * π / 3] k := fun k ↦ by
        fin_cases k <;> rfl
      rw [hlo10] at hk10; rw [hlo6] at hk6
      obtain ⟨a, ha⟩ : ∃ a : ℝ, arg w = a := ⟨arg w, rfl⟩
      rw [ha] at hk10 hk6
      fin_cases k10 <;> fin_cases k6 <;>
        (simp [tacAngle, tacAngle6] at hk10 hk6;
          try linarith [hk10.1, hk10.2, hk6.1, hk6.2])
      · rw [(collapseH_eq_on_sub hφ).1 ⟨by linarith, by linarith⟩]; simp [partialProd]
      · rw [(collapseH_eq_on_sub hφ).2.1 ⟨by linarith, by linarith⟩]
        change 1 * htacJump ν 0 * (htacJump ν 0)⁻¹ = 1
        rw [Matrix.one_mul, hinv_cancel 0]
      · rw [(collapseH_eq_on_sub hφ).2.2.1 ⟨by linarith, by linarith⟩]
        change 1 * htacJump ν 0 * htacJump ν 1 * (htacJump ν 0 * htacJump ν 1)⁻¹ = 1
        rw [Matrix.one_mul, hinv_prod 0 1]
      · rw [(collapseH_eq_on_sub hφ).2.2.2.1 ⟨by linarith, by linarith⟩, Matrix.mul_one]
        change 1 * htacJump ν 0 * htacJump ν 1 = 1 * htacJump6 ν 0
        rw [h0, Matrix.one_mul, Matrix.one_mul]
      · rw [(collapseH_eq_on_sub hφ).2.2.2.2.1 ⟨by linarith, by linarith⟩]
        change 1 * htacJump ν 0 * htacJump ν 1 * (htacJump ν 2 * htacJump ν 3) =
          1 * htacJump6 ν 0 * htacJump6 ν 1
        rw [h0, h1]; simp only [Matrix.mul_assoc, Matrix.one_mul]
      · rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.1 ⟨by linarith, by linarith⟩]
        change 1 * htacJump ν 0 * htacJump ν 1 * htacJump ν 2 * htacJump ν 3 =
          1 * htacJump6 ν 0 * htacJump6 ν 1
        rw [h0, h1]; simp only [Matrix.mul_assoc, Matrix.one_mul]
      · rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.1 ⟨by linarith, by linarith⟩, Matrix.mul_one]
        change 1 * htacJump ν 0 * htacJump ν 1 * htacJump ν 2 * htacJump ν 3 =
          1 * htacJump6 ν 0 * htacJump6 ν 1
        rw [h0, h1]; simp only [Matrix.mul_assoc, Matrix.one_mul]
      · rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.1 ⟨by linarith, by linarith⟩, Matrix.mul_one]
        change 1 * htacJump ν 0 * htacJump ν 1 * htacJump ν 2 * htacJump ν 3 * htacJump ν 4 =
          1 * htacJump6 ν 0 * htacJump6 ν 1 * htacJump6 ν 2
        rw [h0, h1, h2]; simp only [Matrix.mul_assoc, Matrix.one_mul]
      · rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.1 ⟨by linarith, by linarith⟩]
        change 1 * htacJump ν 0 * htacJump ν 1 * htacJump ν 2 * htacJump ν 3 * htacJump ν 4 *
            htacJump ν 5 * (htacJump ν 5)⁻¹ =
          1 * htacJump6 ν 0 * htacJump6 ν 1 * htacJump6 ν 2
        rw [h0, h1, h2, Matrix.mul_assoc _ (htacJump ν 5), hinv_cancel 5, Matrix.mul_one]
        simp only [Matrix.mul_assoc, Matrix.one_mul]
      · rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.1 ⟨by linarith, by linarith⟩]
        change 1 * htacJump ν 0 * htacJump ν 1 * htacJump ν 2 * htacJump ν 3 * htacJump ν 4 *
            htacJump ν 5 * htacJump ν 6 * (htacJump ν 5 * htacJump ν 6)⁻¹ =
          1 * htacJump6 ν 0 * htacJump6 ν 1 * htacJump6 ν 2
        have hstep : 1 * htacJump ν 0 * htacJump ν 1 * htacJump ν 2 * htacJump ν 3 *
            htacJump ν 4 * htacJump ν 5 * htacJump ν 6 * (htacJump ν 5 * htacJump ν 6)⁻¹ =
            (1 * htacJump ν 0 * htacJump ν 1 * htacJump ν 2 * htacJump ν 3 * htacJump ν 4) *
            ((htacJump ν 5 * htacJump ν 6) * (htacJump ν 5 * htacJump ν 6)⁻¹) := by
          simp only [Matrix.mul_assoc]
        rw [hstep, hinv_prod 5 6, Matrix.mul_one, h0, h1, h2]
        simp only [Matrix.mul_assoc, Matrix.one_mul]
      · rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.1 ⟨by linarith, by linarith⟩,
          Matrix.mul_one]
        change 1 * htacJump ν 0 * htacJump ν 1 * htacJump ν 2 * htacJump ν 3 * htacJump ν 4 *
            htacJump ν 5 * htacJump ν 6 =
          1 * htacJump6 ν 0 * htacJump6 ν 1 * htacJump6 ν 2 * htacJump6 ν 3
        rw [h0, h1, h2, h3]; simp only [Matrix.mul_assoc, Matrix.one_mul]
      · rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.2.1 ⟨by linarith, by linarith⟩]
        change 1 * htacJump ν 0 * htacJump ν 1 * htacJump ν 2 * htacJump ν 3 * htacJump ν 4 *
            htacJump ν 5 * htacJump ν 6 * (htacJump ν 7 * htacJump ν 8) =
          1 * htacJump6 ν 0 * htacJump6 ν 1 * htacJump6 ν 2 * htacJump6 ν 3 * htacJump6 ν 4
        rw [h0, h1, h2, h3, h4]; simp only [Matrix.mul_assoc, Matrix.one_mul]
      · rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨by linarith, by linarith⟩]
        change 1 * htacJump ν 0 * htacJump ν 1 * htacJump ν 2 * htacJump ν 3 * htacJump ν 4 *
            htacJump ν 5 * htacJump ν 6 * htacJump ν 7 * htacJump ν 8 =
          1 * htacJump6 ν 0 * htacJump6 ν 1 * htacJump6 ν 2 * htacJump6 ν 3 * htacJump6 ν 4
        rw [h0, h1, h2, h3, h4]; simp only [Matrix.mul_assoc, Matrix.one_mul]
      · rw [(collapseH_eq_on_sub hφ).2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨by linarith, by linarith⟩,
          Matrix.mul_one]
        change 1 * htacJump ν 0 * htacJump ν 1 * htacJump ν 2 * htacJump ν 3 * htacJump ν 4 *
            htacJump ν 5 * htacJump ν 6 * htacJump ν 7 * htacJump ν 8 =
          1 * htacJump6 ν 0 * htacJump6 ν 1 * htacJump6 ν 2 * htacJump6 ν 3 * htacJump6 ν 4
        rw [h0, h1, h2, h3, h4]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    have hcont_l : ContinuousAt (collapsePsi (htacJump ν) φ₁ φ₂ Ψ) z :=
      (hdiff6.differentiableAt (isOpen_tac6_compl.mem_nhds hz6)).continuousAt
    have hcont_r : ContinuousAt (fun w ↦ H w * htacLocal6 ν c A w) z := by
      have hHd : ContinuousAt H z := (hB'H hzB').continuousAt
      have hloc_d : DifferentiableAt ℂ (htacLocal6 ν c A) z :=
        (hasDerivAt_sectorForm tacAngle6_sector (D := htacData6 ν) (fun _ ↦ rfl)
          (hasDerivAt_htacPow (ν := ν) (c := c)) (fun k ↦ A * partialProd (htacJump6 ν) k)
          (by rw [htacData6_contour]; exact hz6)).differentiableAt
      exact hHd.mul hloc_d.continuousAt
    have hne : (𝓝[(tacData φ₁ φ₂).contourᶜ] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hdense z)
    refine tendsto_nhds_unique
      (hcont_l.tendsto.mono_left (nhdsWithin_le_nhds (s := (tacData φ₁ φ₂).contourᶜ)))
      ((hcont_r.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (hBo.mem_nhds hzB),
      nhdsWithin_le_nhds (isOpen_tac6_compl.mem_nhds hz6), self_mem_nhdsWithin]
      with w hwB hw6 hw10
    have hw_eq := (collapsePsi_eq_and_diff_inter hφ (J := htacJump ν) (D := htacData φ₁ φ₂ ν)
      (fun _ ↦ rfl) hΨ.differentiableOn hw10 hw6).1
    have hloc_w := hBU hwB (by rw [htacData_contour]; exact hw10)
    rw [hw_eq, hloc_w, Matrix.mul_assoc, hloc_match w ⟨hw10, hw6⟩]
  · -- Asymptotics at `∞` (identical continuity extension argument)
    set R := tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0
    have h1 : (fun w ↦ Ψ w * (R w)⁻¹ - 1) =O[cobounded ℂ ⊓
        𝓟 ((tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ)] fun w ↦ ‖w‖ ^ (-1 : ℝ) := by
      have hsub : (tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ ⊆ (htacData φ₁ φ₂ ν).contourᶜ := by
        rw [htacData_contour]; exact inter_subset_left
      refine (hΨ.isBigO.mono (inf_le_inf_left _ (principal_mono.2 hsub))).congr_left fun w ↦ ?_
      simp [htacRHP, R]
    have h2 : (fun w ↦ Ψ w * (R w)⁻¹) =O[cobounded ℂ ⊓
        𝓟 ((tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ)] fun _ ↦ (1 : ℝ) := by
      have h1' : (fun w ↦ Ψ w * (R w)⁻¹ - 1) =O[cobounded ℂ ⊓
          𝓟 ((tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ)] fun _ ↦ (1 : ℝ) :=
        h1.trans (IsBigO.of_bound 1 (by
          filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono
            inf_le_left] with w hw
          rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity), Real.rpow_neg (by linarith),
            Real.rpow_one]
          exact inv_le_one_of_one_le₀ hw))
      exact (h1'.add (isBigO_const_const (1 : Matrix (Fin 4) (Fin 4) ℂ)
        (one_ne_zero (α := ℝ)) _)).congr_left fun w ↦ by abel
    have h3 := collapse_wedge_isBigO hφ hr₁ hr₂ s₁ s₂ l ν
    have h4 : (fun w ↦ collapsePsi (htacJump ν) φ₁ φ₂ Ψ w * (R w)⁻¹ - 1) =O[cobounded ℂ ⊓
        𝓟 ((tacData φ₁ φ₂).contourᶜ ∩ tacData6.contourᶜ)] fun w ↦ ‖w‖ ^ (-1 : ℝ) := by
      refine (((h2.mul h3).congr_right fun _ ↦ one_mul _).add h1).congr' ?_
        (.of_forall fun _ ↦ rfl)
      filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left,
        mem_inf_of_right (mem_principal_self _)] with w hw0 ⟨hw10, hw6⟩
      have huR : IsUnit (R w).det := by rw [det_tacGauge hw0]; exact isUnit_one
      rw [(collapsePsi_eq_and_diff_inter hφ (D := htacData φ₁ φ₂ ν) (fun _ ↦ rfl)
        hΨ.differentiableOn hw10 hw6).1]
      change Ψ w * (R w)⁻¹ * (R w * collapseH (htacJump ν) φ₁ φ₂ w * (R w)⁻¹ - 1) +
          (Ψ w * (R w)⁻¹ - 1) = Ψ w * collapseH (htacJump ν) φ₁ φ₂ w * (R w)⁻¹ - 1
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (Ψ w * (R w)⁻¹),
        Matrix.mul_assoc (Ψ w), ← Matrix.mul_assoc (R w)⁻¹ (R w), Matrix.nonsing_inv_mul _ huR,
        Matrix.one_mul]
      simp only [Matrix.mul_assoc]
      abel
    obtain ⟨C, hC⟩ := h4.bound
    rw [eventually_inf_principal] at hC
    obtain ⟨M, -, hM⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 hC
    refine IsBigO.of_bound C ?_
    rw [ModelRHP.atInfinity]
    change ∀ᶠ x in cobounded ℂ ⊓ 𝓟 (htacData6 ν).contourᶜ, _
    rw [htacData6_contour, eventually_inf_principal]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max 0 M)] with z hz hz6
    have hz_gt : M < ‖z‖ := (le_max_right _ _).trans_lt hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((le_max_left _ _).trans_lt hz)
    have hRcont : ContinuousAt (fun w ↦ (R w)⁻¹) z := by
      obtain ⟨hs1, hs2⟩ := tac6_mem_slitPlane hz6
      have hRd := hasDerivAt_tacGauge (l := fun _ ↦ l) (s := 0) (hasDerivAt_tacP r₁ fun _ ↦ s₁)
        (hasDerivAt_tacP r₂ fun _ ↦ s₂) hs1 hs2
      exact (hRd.differentiableAt.matrix_inv_of_ne (by rw [det_tacGauge hz0]; exact one_ne_zero)
        ).continuousAt
    have hcont_l : ContinuousAt (fun w ↦ ‖collapsePsi (htacJump ν) φ₁ φ₂ Ψ w * (R w)⁻¹ - 1‖) z :=
      (((hdiff6.differentiableAt (isOpen_tac6_compl.mem_nhds hz6)).continuousAt.mul hRcont).sub
        continuousAt_const).norm
    have hcont_r : ContinuousAt (fun w : ℂ ↦ C * ‖‖w‖ ^ (-1 : ℝ)‖) z := by
      have : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ (-1 : ℝ)) z :=
        (Real.continuousAt_rpow_const _ _ (Or.inl (norm_ne_zero_iff.2 hz0))).comp
          continuous_norm.continuousAt
      exact (this.norm).const_mul C
    have hne : (𝓝[(tacData φ₁ φ₂).contourᶜ] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hdense z)
    simp only [htacRHP6, inv_one, Matrix.one_mul]
    refine le_of_tendsto_of_tendsto
      (hcont_l.tendsto.mono_left (nhdsWithin_le_nhds (s := (tacData φ₁ φ₂).contourᶜ)))
      (hcont_r.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hz_gt),
      nhdsWithin_le_nhds (isOpen_tac6_compl.mem_nhds hz6), self_mem_nhdsWithin]
      with w hwM hw6 hw10
    exact hM (by simpa [mem_closedBall, dist_zero_right] using hwM) ⟨hw10, hw6⟩

end SixRayCollapse

/-! ### 4. Dilation symmetry via `Gauge.lean` (`comp_affine`) -/

section DilationSymmetry

/-- The diagonal dilation matrix `diag(γ^{1/2}, γ^{1/2}, γ^{-1/2}, γ^{-1/2})` for `γ > 0`. -/
noncomputable def tacDil (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![(√γ : ℝ), (√γ : ℝ), ((√γ)⁻¹ : ℝ), ((√γ)⁻¹ : ℝ)]

theorem tacDil_mul_inv {γ : ℝ} (hγ : 0 < γ) : tacDil γ * tacDil γ⁻¹ = 1 := by
  have hsq : (√γ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hγ).ne'
  have hinv : Real.sqrt γ⁻¹ = (Real.sqrt γ)⁻¹ := Real.sqrt_inv γ
  rw [tacDil, tacDil, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    fin_cases i <;> simp [hinv, hsq]
  · simp [h]

theorem tacDil_inv_mul {γ : ℝ} (hγ : 0 < γ) : tacDil γ⁻¹ * tacDil γ = 1 := by
  have h1 := tacDil_mul_inv (inv_pos.2 hγ)
  rwa [inv_inv] at h1

/-- Positive real scaling preserves the complement of the 10-ray contour. -/
theorem tac_scale_mem {φ₁ φ₂ : ℝ} {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ (tacData φ₁ φ₂).contourᶜ) : (c : ℂ) * z ∈ (tacData φ₁ φ₂).contourᶜ := by
  intro h
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  refine hz (mem_iUnion.2 ⟨k, ?_⟩)
  change 0 ≤ ((z - (Ray.ofAngle (tacAngle φ₁ φ₂ k)).base) *
      conj (Ray.ofAngle (tacAngle φ₁ φ₂ k)).dir).re ∧
    ((z - (Ray.ofAngle (tacAngle φ₁ φ₂ k)).base) *
      conj (Ray.ofAngle (tacAngle φ₁ φ₂ k)).dir).im = 0
  have h1 : ((c : ℂ) * z - (Ray.ofAngle (tacAngle φ₁ φ₂ k)).base) *
      conj (Ray.ofAngle (tacAngle φ₁ φ₂ k)).dir =
      (c : ℂ) * ((z - (Ray.ofAngle (tacAngle φ₁ φ₂ k)).base) *
        conj (Ray.ofAngle (tacAngle φ₁ φ₂ k)).dir) := by
    simp only [Ray.base_ofAngle, sub_zero, mul_assoc]
  have h2 : 0 ≤ (((c : ℂ) * z - (Ray.ofAngle (tacAngle φ₁ φ₂ k)).base) *
      conj (Ray.ofAngle (tacAngle φ₁ φ₂ k)).dir).re ∧
    (((c : ℂ) * z - (Ray.ofAngle (tacAngle φ₁ φ₂ k)).base) *
      conj (Ray.ofAngle (tacAngle φ₁ φ₂ k)).dir).im = 0 := hk
  rw [h1, re_ofReal_mul, im_ofReal_mul] at h2
  exact ⟨nonneg_of_mul_nonneg_right h2.1 hc, (mul_eq_zero.1 h2.2).resolve_left hc.ne'⟩

/-- Left multiplication of `tacLeft (γ² z)` by `tacDil γ` recovers `tacLeft z`. -/
theorem tacDil_mul_tacLeft {γ : ℝ} (hγ : 0 < γ) (z : ℂ) :
    tacDil γ * tacLeft (((γ ^ 2 : ℝ) : ℂ) * z) = tacLeft z := by
  have hsq : ((γ ^ 2 : ℝ) : ℂ) ^ (1 / 4 : ℂ) = (√γ : ℝ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity), ← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ.le,
      Real.sqrt_eq_rpow]
    congr 2; norm_num
  have hsq_neg : ((γ ^ 2 : ℝ) : ℂ) ^ (-1 / 4 : ℂ) = ((√γ)⁻¹ : ℝ) := by
    rw [show (-1 / 4 : ℂ) = -(1 / 4 : ℂ) by ring, cpow_neg, hsq]; push_cast; rfl
  have hcpow_pos : ((γ : ℂ) ^ 2 * z) ^ (1 / 4 : ℂ) = (√γ : ℂ) * z ^ (1 / 4 : ℂ) := by
    rw [show (γ : ℂ) ^ 2 = ((γ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_mul_cpow (sq_nonneg γ), hsq]
  have hcpow_neg1 : ((γ : ℂ) ^ 2 * z) ^ (-1 / 4 : ℂ) = (√γ : ℂ)⁻¹ * z ^ (-1 / 4 : ℂ) := by
    rw [show (γ : ℂ) ^ 2 = ((γ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_mul_cpow (sq_nonneg γ), hsq_neg]; push_cast; rfl
  have hcpow_mpos : (-((γ : ℂ) ^ 2 * z)) ^ (1 / 4 : ℂ) = (√γ : ℂ) * (-z) ^ (1 / 4 : ℂ) := by
    rw [show -((γ : ℂ) ^ 2 * z) = ((γ ^ 2 : ℝ) : ℂ) * (-z) by push_cast; ring,
      Complex.ofReal_mul_cpow (sq_nonneg γ), hsq]
  have hcpow_mneg : (-((γ : ℂ) ^ 2 * z)) ^ (-1 / 4 : ℂ) = (√γ : ℂ)⁻¹ * (-z) ^ (-1 / 4 : ℂ) := by
    rw [show -((γ : ℂ) ^ 2 * z) = ((γ ^ 2 : ℝ) : ℂ) * (-z) by push_cast; ring,
      Complex.ofReal_mul_cpow (sq_nonneg γ), hsq_neg]; push_cast; rfl
  have hne : (√γ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hγ).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tacDil, tacLeft, tacBlock, pauli₃, airyLeft_eq, hcpow_neg1, hcpow_mneg] <;>
    field_simp [hne] <;>
    first | exact hcpow_pos | exact hcpow_mpos

/-- Dilation transformation of the tacnode right factor `tacGauge`. -/
theorem tacDil_mul_tacGauge {γ : ℝ} (hγ : 0 < γ) (r₁ r₂ : ℝ) (s₁ s₂ l z : ℂ) :
    tacDil γ * tacGauge (tacP r₁ fun _ ↦ s₁) (tacP r₂ fun _ ↦ s₂) (fun _ ↦ l) 0
      (((γ ^ 2 : ℝ) : ℂ) * z) =
    tacGauge (tacP (γ ^ 3 * r₁) fun _ ↦ (γ : ℂ) * s₁)
      (tacP (γ ^ 3 * r₂) fun _ ↦ (γ : ℂ) * s₂) (fun _ ↦ (γ : ℂ) ^ 2 * l) 0 z := by
  have hhalf : ((γ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (γ : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity), ← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ.le]
    norm_num
  have hsp : ∀ (r : ℝ) (s w : ℂ),
      sqrtPhase (tacP r fun _ ↦ s) 0 (((γ ^ 2 : ℝ) : ℂ) * w) =
      sqrtPhase (tacP (γ ^ 3 * r) fun _ ↦ (γ : ℂ) * s) 0 w := fun r s w ↦ by
    rw [sqrtPhase, sqrtPhase, Complex.ofReal_mul_cpow (sq_nonneg γ), hhalf, tacP, tacP]
    push_cast; ring
  have hneg : -(((γ ^ 2 : ℝ) : ℂ) * z) = ((γ ^ 2 : ℝ) : ℂ) * (-z) := by ring
  rw [tacGauge_diag, tacGauge_diag, ← Matrix.mul_assoc, tacDil_mul_tacLeft hγ z]
  congr 2
  ext i
  fin_cases i <;>
    simp only [tacPhase, hneg, hsp] <;>
    (congr 1; push_cast; ring)

/-- Helper combining `Gauge.lean`'s `comp_affine` and `isBigO_const_mul_right` when a left
constant matrix `L` is absorbed into `rightFactor` (with `leftFactor = 1`, `expansion = 1`). -/
private theorem isSolution_comp_dilation {ι : Type*} [Fintype ι]
    {M M' : ModelRHP (Fin 4) ι} {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (h : M.IsSolution Ψ) {γ : ℝ} (hγ : 0 < γ)
    (hray : ∀ k, M.ray k = M'.ray k)
    (hb : ∀ k, (M'.ray k).base = 0)
    (hΓ : ∀ z ∈ M'.contourᶜ, ((γ ^ 2 : ℝ) : ℂ) * z ∈ M.contourᶜ)
    (hJ : ∀ k z, M'.jump k z = M.jump k (((γ ^ 2 : ℝ) : ℂ) * z))
    (hL : ∀ z, M.leftFactor z = 1) (hL' : ∀ z, M'.leftFactor z = 1)
    (hR : ∀ z, M'.rightFactor z = tacDil γ * M.rightFactor (((γ ^ 2 : ℝ) : ℂ) * z))
    (hE : ∀ z, M.expansion z = 1) (hE' : ∀ z, M'.expansion z = 1)
    (hdec : M'.decay = M.decay)
    (hloc : M'.localBehavior fun z ↦ tacDil γ * Ψ (((γ ^ 2 : ℝ) : ℂ) * z)) :
    M'.IsSolution fun z ↦ tacDil γ * Ψ (((γ ^ 2 : ℝ) : ℂ) * z) := by
  set c : ℂ := ((γ ^ 2 : ℝ) : ℂ)
  have hc0 : c ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hc_norm : (‖c‖ : ℂ) = c := by
    simp only [c, norm_real, Real.norm_of_nonneg (sq_nonneg γ)]
  have hc_div : c / ‖c‖ = 1 := by rw [hc_norm, div_self hc0]
  -- Apply `ModelRHP.IsSolution.comp_affine` to the intermediate RHP with `leftFactor = tacDil γ`.
  let Mmid : ModelRHP (Fin 4) ι :=
    { M' with
      leftFactor := fun _ ↦ tacDil γ
      rightFactor := fun z ↦ M.rightFactor (c * z)
      expansion := fun _ ↦ 1 }
  have hmid : Mmid.IsSolution fun z ↦ tacDil γ * Ψ (c * z + 0) * 1 :=
    h.comp_affine (M' := Mmid) (c := c) (d := 0) hc0 id Function.surjective_id
      (fun k ↦ by simp [Mmid, hray k, hb k])
      (fun k ↦ by simp [Mmid, hray k, hc_div])
      (fun z hz ↦ by simpa using hΓ z hz)
      (tacDil γ) (tacDil γ⁻¹) 1 1 (tacDil_inv_mul hγ) (tacDil_mul_inv hγ) (Matrix.mul_one 1)
      (fun k z ↦ by simpa [Mmid] using hJ k z)
      (fun z ↦ by simp [Mmid, hL])
      (fun z ↦ by simp [Mmid])
      (fun z ↦ by simp [Mmid, hE])
      hdec
      (by simpa [Mmid] using hloc)
  have hfun : (fun z ↦ tacDil γ * Ψ (c * z + 0) * 1) = fun z ↦ tacDil γ * Ψ (c * z) := by
    ext z i j; simp
  rw [hfun] at hmid
  refine ⟨hmid.differentiableOn, hmid.hasJump, hloc, ?_⟩
  have hinvL : (tacDil γ)⁻¹ = tacDil γ⁻¹ := Matrix.inv_eq_right_inv (tacDil_mul_inv hγ)
  refine (isBigO_const_mul_right (L := tacDil γ) (R := tacDil γ⁻¹) hmid.isBigO).congr_left
    fun z ↦ ?_
  simp only [Mmid, hL', hE', hR, inv_one, Matrix.one_mul, Matrix.mul_inv_rev, hinvL,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, tacDil_mul_inv hγ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tacDil γ) (tacDil γ⁻¹), tacDil_mul_inv hγ, Matrix.one_mul]

/-- **Dilation symmetry for the soft-edge tacnode (`tacRHP`)**:
for `γ > 0`, `diag(γ^{1/2}, γ^{1/2}, γ^{-1/2}, γ^{-1/2}) Ψ(γ² ζ; r₁, r₂, s₁, s₂, l)` solves
`tacRHP` with parameters `(γ³ r₁, γ³ r₂, γ s₁, γ s₂, γ² l)`. -/
theorem tac_isSolution_dilation {φ₁ φ₂ r₁ r₂ γ : ℝ} (hγ : 0 < γ) {s₁ s₂ l : ℂ}
    {Ψ : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hΨ : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution Ψ) :
    (tacRHP φ₁ φ₂ (γ ^ 3 * r₁) (γ ^ 3 * r₂) ((γ : ℂ) * s₁) ((γ : ℂ) * s₂)
      ((γ : ℂ) ^ 2 * l)).IsSolution fun ζ ↦ tacDil γ * Ψ (((γ ^ 2 : ℝ) : ℂ) * ζ) := by
  refine isSolution_comp_dilation hΨ hγ (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun z hz ↦ tac_scale_mem (sq_pos_of_pos hγ) hz) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun z ↦ (tacDil_mul_tacGauge hγ r₁ r₂ s₁ s₂ l z).symm) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl ?_
  have ht : Tendsto (fun z : ℂ ↦ ((γ ^ 2 : ℝ) : ℂ) * z) (𝓝[(tacData φ₁ φ₂).contourᶜ] 0)
      (𝓝[(tacData φ₁ φ₂).contourᶜ] 0) := by
    refine Tendsto.inf ?_
      (tendsto_principal_principal.2 fun z hz ↦ tac_scale_mem (sq_pos_of_pos hγ) hz)
    simpa only [mul_zero] using (continuous_const_mul (((γ ^ 2 : ℝ) : ℂ))).tendsto (0 : ℂ)
  have h1 : Ψ =O[𝓝[(tacData φ₁ φ₂).contourᶜ] 0] fun _ ↦ (1 : ℝ) := hΨ.localBehavior
  exact (isBigO_const_mul_right (L := tacDil γ) (R := 1) (h1.comp_tendsto ht)).congr_left
    fun z ↦ by simp

/-- **Dilation identity for `tacRHP`**. -/
theorem tac_dilation {φ₁ φ₂ r₁ r₂ γ : ℝ} (hφ : IsTacAngles φ₁ φ₂) (hγ : 0 < γ) {s₁ s₂ l : ℂ}
    {Ψ Ψ' : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hΨ : (tacRHP φ₁ φ₂ r₁ r₂ s₁ s₂ l).IsSolution Ψ)
    (hΨ' : (tacRHP φ₁ φ₂ (γ ^ 3 * r₁) (γ ^ 3 * r₂) ((γ : ℂ) * s₁) ((γ : ℂ) * s₂)
      ((γ : ℂ) ^ 2 * l)).IsSolution Ψ')
    {ζ : ℂ} (hζ : ζ ∈ (tacData φ₁ φ₂).contourᶜ) :
    tacDil γ * Ψ (((γ ^ 2 : ℝ) : ℂ) * ζ) = Ψ' ζ :=
  (tac_admissible hφ _ _ _ _ _).unique (tac_isSolution_dilation hγ hΨ) hΨ' ζ hζ

/-- **Dilation symmetry for the literature soft-edge tacnode (`tacShiftRHP`, eq. (2.13))**:
`diag(γ^{1/2}, γ^{1/2}, γ^{-1/2}, γ^{-1/2}) M(γ² ζ; r₁, r₂, s₁, s₂, τ)` solves
`tacShiftRHP` with parameters `(γ³ r₁, γ³ r₂, γ s₁, γ s₂, γ⁻⁴ τ)`. -/
theorem tacShift_isSolution_dilation {φ₁ φ₂ r₁ r₂ γ : ℝ} (hγ : 0 < γ) {s₁ s₂ τ : ℂ}
    {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hM : (tacShiftRHP φ₁ φ₂ r₁ r₂ s₁ s₂ τ).IsSolution M) :
    (tacShiftRHP φ₁ φ₂ (γ ^ 3 * r₁) (γ ^ 3 * r₂) ((γ : ℂ) * s₁) ((γ : ℂ) * s₂)
      (((γ : ℂ) ^ 4)⁻¹ * τ)).IsSolution fun ζ ↦ tacDil γ * M (((γ ^ 2 : ℝ) : ℂ) * ζ) := by
  have hγc : (γ : ℂ) ≠ 0 := ofReal_ne_zero.2 hγ.ne'
  have hΨ := tac_isSolution_dilation hγ (tacShift_isSolution hM)
  have hl : (γ : ℂ) ^ 2 * ((r₁ ^ 2 + r₂ ^ 2) * τ / 2) =
      (((γ ^ 3 * r₁ : ℝ) : ℂ) ^ 2 + ((γ ^ 3 * r₂ : ℝ) : ℂ) ^ 2) *
        (((γ : ℂ) ^ 4)⁻¹ * τ) / 2 := by
    push_cast; field_simp [hγc]
  rw [hl] at hΨ
  have hM' := tacShift_isSolution_iff.2 hΨ
  have hsc : ∀ ζ, tacScalar (γ ^ 3 * r₁) (γ ^ 3 * r₂) (((γ : ℂ) ^ 4)⁻¹ * τ) ζ =
      tacScalar r₁ r₂ τ (((γ ^ 2 : ℝ) : ℂ) * ζ) := fun ζ ↦ by
    simp only [tacScalar]; congr 1; push_cast; field_simp [hγc]
  have heq : (fun ζ ↦ tacScalar (γ ^ 3 * r₁) (γ ^ 3 * r₂) (((γ : ℂ) ^ 4)⁻¹ * τ) ζ •
      (tacDil γ * ((tacScalar r₁ r₂ τ (((γ ^ 2 : ℝ) : ℂ) * ζ))⁻¹ •
        M (((γ ^ 2 : ℝ) : ℂ) * ζ)))) =
      fun ζ ↦ tacDil γ * M (((γ ^ 2 : ℝ) : ℂ) * ζ) := by
    ext ζ i j
    rw [hsc ζ, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (tacScalar_ne_zero _ _ _ _), one_smul]
  rwa [heq] at hM'

/-- **Dilation identity for `tacShiftRHP` (eq. (2.13))**. -/
theorem tacShift_dilation {φ₁ φ₂ r₁ r₂ γ : ℝ} (hφ : IsTacAngles φ₁ φ₂) (hγ : 0 < γ) {s₁ s₂ τ : ℂ}
    {M M' : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : (tacShiftRHP φ₁ φ₂ r₁ r₂ s₁ s₂ τ).IsSolution M)
    (hM' : (tacShiftRHP φ₁ φ₂ (γ ^ 3 * r₁) (γ ^ 3 * r₂) ((γ : ℂ) * s₁) ((γ : ℂ) * s₂)
      (((γ : ℂ) ^ 4)⁻¹ * τ)).IsSolution M')
    {ζ : ℂ} (hζ : ζ ∈ (tacData φ₁ φ₂).contourᶜ) :
    tacDil γ * M (((γ ^ 2 : ℝ) : ℂ) * ζ) = M' ζ :=
  tacShift_unique hφ (tacShift_isSolution_dilation hγ hM) hM' hζ

/-- Scaling `log z ↦ log(γ² z) = log z + log(γ²)` in `htacPow` produces an entire left factor
whenever `c = 0` or `exp (2 π i ν) = -1` with `Re ν > -1/2`. -/
private theorem htacPow_scale_factor {ν c : ℂ} (hlog : c = 0 ∨ exp (2 * π * ν * I) = -1)
    (hν : -(1 / 2) < ν.re) {γ : ℝ} (hγ : 0 < γ) :
    ∃ E : ℂ → Matrix (Fin 4) (Fin 4) ℂ, Differentiable ℂ E ∧
      ∀ z : ℂ, z ≠ 0 →
        htacPow ν c (Complex.log (((γ ^ 2 : ℝ) : ℂ) * z)) =
          E z * htacPow ν c (Complex.log z) := by
  set a : ℂ := ((Real.log (γ ^ 2) : ℝ) : ℂ)
  have hlog_mul : ∀ z : ℂ, z ≠ 0 →
      Complex.log (((γ ^ 2 : ℝ) : ℂ) * z) = Complex.log z + a := fun z hz ↦ by
    have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
    rw [Complex.log, Complex.log, norm_mul, norm_real, Real.norm_of_nonneg hγ2.le,
      Real.log_mul hγ2.ne' (norm_ne_zero_iff.2 hz),
      Complex.arg_ofReal_mul hγ2 z]
    simp only [a]; push_cast; ring
  have hkey : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ z : ℂ, z ≠ 0 → c * a * exp (ν * a) * (exp (ν * Complex.log z) ^ 2) = f z := by
    rcases hlog with rfl | h
    · exact ⟨fun _ ↦ 0, differentiable_const 0, fun _ _ ↦ by simp⟩
    · obtain ⟨n, hn⟩ := exists_exp_sq_eq_pow h hν
      exact ⟨fun z ↦ c * a * exp (ν * a) * z ^ n, (differentiable_pow n).const_mul _,
        fun z hz ↦ by rw [hn z hz]⟩
  obtain ⟨f, hf, hf_eq⟩ := hkey
  let B : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
    !![exp (ν * a), f z; 0, exp (-(ν * a))]
  have hBdiff : ∀ z, HasDerivAt B !![0, deriv f z; 0, 0] z := fun z ↦
    hasDerivAt_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [B]
      · exact hasDerivAt_const z _
      · exact hf z
      · exact hasDerivAt_const z _
      · exact hasDerivAt_const z _
  refine ⟨fun z ↦ tacBlock (B z) (B z), fun z ↦
    (hasDerivAt_tacBlock (hBdiff z) (hBdiff z)).differentiableAt, fun z hz ↦ ?_⟩
  rw [hlog_mul z hz, htacPow, htacPow, tacBlock_mul]
  have h2x2 : logPow ν c (Complex.log z + a) = B z * logPow ν c (Complex.log z) := by
    have e1 : exp (ν * Complex.log z) * exp (-(ν * Complex.log z)) = 1 :=
      exp_mul_exp_neg (ν * Complex.log z)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [logPow, B, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [mul_add, exp_add]; ring
    · rw [← hf_eq z hz, mul_add, exp_add]
      linear_combination -(c * a * exp (ν * a) * exp (ν * Complex.log z)) * e1
    · rw [mul_add, neg_add, exp_add]; ring
  rw [h2x2]

/-- **Dilation symmetry for the hard-edge tacnode (eq. (2.14) / Remark 10.3)**:
for `γ > 0` and `Re ν > -1/2`,
`diag(γ^{1/2}, γ^{1/2}, γ^{-1/2}, γ^{-1/2}) M(γ² ζ; r₁, r₂, s₁, s₂, l, ν)`
solves `htacRHP` with parameters `(γ³ r₁, γ³ r₂, γ s₁, γ s₂, γ² l, ν)`. -/
theorem htac_isSolution_dilation {φ₁ φ₂ r₁ r₂ γ : ℝ} (hφ : IsTacAngles φ₁ φ₂) (hγ : 0 < γ)
    {ν c s₁ s₂ l : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : IsHtacConn ν c A)
    (hν : -(1 / 2) < ν.re) {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution M) :
    (htacRHP φ₁ φ₂ (γ ^ 3 * r₁) (γ ^ 3 * r₂) ν c A ((γ : ℂ) * s₁) ((γ : ℂ) * s₂)
      ((γ : ℂ) ^ 2 * l)).IsSolution fun ζ ↦ tacDil γ * M (((γ ^ 2 : ℝ) : ℂ) * ζ) := by
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hsc : ∀ z ∈ (htacData φ₁ φ₂ ν).contourᶜ,
      ((γ ^ 2 : ℝ) : ℂ) * z ∈ (htacData φ₁ φ₂ ν).contourᶜ := fun z hz ↦ by
    rw [htacData_contour] at hz ⊢
    exact tac_scale_mem hγ2 hz
  refine isSolution_comp_dilation hM hγ (fun _ ↦ rfl) (fun _ ↦ rfl) hsc (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun z ↦ (tacDil_mul_tacGauge hγ r₁ r₂ s₁ s₂ l z).symm) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl ?_
  obtain ⟨H, hH, hloc⟩ := hM.localBehavior
  obtain ⟨E, hEdiff, hEeq⟩ := htacPow_scale_factor hA.log hν hγ
  have ht0 : Tendsto (fun z : ℂ ↦ ((γ ^ 2 : ℝ) : ℂ) * z) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (continuous_const_mul (((γ ^ 2 : ℝ) : ℂ))).tendsto (0 : ℂ)
  have ht : Tendsto (fun z : ℂ ↦ ((γ ^ 2 : ℝ) : ℂ) * z) (𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0)
      (𝓝[(htacData φ₁ φ₂ ν).contourᶜ] 0) :=
    ht0.inf (tendsto_principal_principal.2 hsc)
  refine ⟨fun z ↦ tacDil γ * H (((γ ^ 2 : ℝ) : ℂ) * z) * E z, ?_, ?_⟩
  · filter_upwards [ht0.eventually hH] with z hz
    have hcomp : DifferentiableAt ℂ (fun w ↦ H (((γ ^ 2 : ℝ) : ℂ) * w)) z :=
      hz.comp z (differentiableAt_id.const_mul _)
    exact ((differentiableAt_const _).mul hcomp).mul (hEdiff z)
  · filter_upwards [ht.eventually hloc, self_mem_nhdsWithin] with z hz hz'
    have harg_eq : arg (((γ ^ 2 : ℝ) : ℂ) * z) = arg z := Complex.arg_ofReal_mul hγ2 z
    obtain ⟨hz0, k, hk⟩ := hφ.sector.exists_sector (D := htacData φ₁ φ₂ ν) (fun _ ↦ rfl) hz'
    have hgz0 : ((γ ^ 2 : ℝ) : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hγ2.ne') hz0
    have hloc_scale : htacLocal φ₁ φ₂ ν c A (((γ ^ 2 : ℝ) : ℂ) * z) =
        E z * htacLocal φ₁ φ₂ ν c A z := by
      rw [htacLocal, htacLocal,
        sectorForm_isSectorial hφ.sector _ _ k _ hgz0 (by rwa [harg_eq]),
        sectorForm_isSectorial hφ.sector _ _ k z hz0 hk]
      beta_reduce
      rw [hEeq z hz0, Matrix.mul_assoc]
    rw [hz, hloc_scale]
    simp only [Matrix.mul_assoc]

/-- **Dilation identity for the hard-edge tacnode (eq. (2.14) / Remark 10.3)**:
`diag(γ^{1/2}, γ^{1/2}, γ^{-1/2}, γ^{-1/2}) M(γ² ζ; r₁, r₂, s₁, s₂, l, ν)`
equals `M'(ζ; γ³ r₁, γ³ r₂, γ s₁, γ s₂, γ² l, ν)`. -/
theorem htac_dilation {φ₁ φ₂ r₁ r₂ γ : ℝ} (hφ : IsTacAngles φ₁ φ₂) (hγ : 0 < γ)
    {ν c s₁ s₂ l : ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : IsHtacConn ν c A)
    (hν : -(1 / 2) < ν.re) {M M' : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : (htacRHP φ₁ φ₂ r₁ r₂ ν c A s₁ s₂ l).IsSolution M)
    (hM' : (htacRHP φ₁ φ₂ (γ ^ 3 * r₁) (γ ^ 3 * r₂) ν c A ((γ : ℂ) * s₁) ((γ : ℂ) * s₂)
      ((γ : ℂ) ^ 2 * l)).IsSolution M')
    {ζ : ℂ} (hζ : ζ ∈ (htacData φ₁ φ₂ ν).contourᶜ) :
    tacDil γ * M (((γ ^ 2 : ℝ) : ℂ) * ζ) = M' ζ :=
  htac_unique hφ hA.det (htac_isSolution_dilation hφ hγ hA hν hM) hM' hζ

end DilationSymmetry

end RiemannHilbert
