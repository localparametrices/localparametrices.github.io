module

public import LocalParametrices.RiemannHilbert.Symmetry

/-!
# Gauge and affine coordinate transformations of model problems

General invertible transformations complementing `Symmetry.lean`:

* `Ray.reverse`: reversing a ray swaps its `+` (left) and `-` (right) sides.
* `JumpData.HasJump.const_gauge` / `ModelRHP.IsSolution.const_gauge`: left/right multiplication by
  constant matrices `L * Ψ z * R` (with `R` invertible).
* `JumpData.HasJump.comp_affine` / `ModelRHP.IsSolution.comp_affine`: conformal affine change of
  variable `z ↦ L * Ψ (c * z + d) * R` with `c ≠ 0`.
* `JumpData.HasJump.mul_right_holo`: right multiplication by a piecewise holomorphic matrix `H`
  with one-sided boundary values `H₋, H₊` (for 4-ray/6-ray collapses, branch-cut moves, and
  sectorwise conjugations).
* `JumpData.HasJump.inv_transpose`: adjoint transformation `z ↦ L * (Ψ z)⁻¹ᵀ * R` (mapping
  jumps `J ↦ R⁻¹ * J⁻¹ᵀ * R`).
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics
open scoped Matrix.Norms.Operator ComplexConjugate Matrix

namespace RiemannHilbert

variable {n ι ι' : Type*} [Fintype n] [DecidableEq n]

/-! ### Ray reversal -/

/-- Reversing the orientation of a ray keeps the same base point and negates the direction. -/
def Ray.reverse (γ : Ray) : Ray where
  base := γ.base
  dir := -γ.dir
  norm_dir := by simpa using γ.norm_dir

theorem Ray.reverse_left (γ : Ray) : γ.reverse.left = γ.right := by
  ext z
  simp only [Ray.left, Ray.right, Ray.reverse, map_neg, mul_neg, neg_im, Left.neg_pos_iff]

theorem Ray.reverse_right (γ : Ray) : γ.reverse.right = γ.left := by
  ext z
  simp only [Ray.left, Ray.right, Ray.reverse, map_neg, mul_neg, neg_im, Left.neg_neg_iff]

/-- Reversing a single ray inverts its jump matrix: if `Ψ₊ = Ψ₋ J` on `γ`, then on `γ.reverse`
the sides swap and `Ψ₊ = Ψ₋ J⁻¹` (assuming `J * J' = 1`). -/
theorem exists_boundaryValues_reverse {γ : Ray} {Ψ : ℂ → Matrix n n ℂ} {z : ℂ}
    {J J' : Matrix n n ℂ} (hJJ' : J * J' = 1)
    (h : ∃ A : Matrix n n ℂ, HasBoundaryValue Ψ γ.right z A ∧
      HasBoundaryValue Ψ γ.left z (A * J)) :
    ∃ B : Matrix n n ℂ, HasBoundaryValue Ψ γ.reverse.right z B ∧
      HasBoundaryValue Ψ γ.reverse.left z (B * J') := by
  obtain ⟨A, hR, hL⟩ := h
  refine ⟨A * J, by rwa [Ray.reverse_right], ?_⟩
  rw [Ray.reverse_left, Matrix.mul_assoc, hJJ', Matrix.mul_one]
  exact hR

/-! ### Constant left/right gauge transformations -/

theorem isBigO_const_mul_right {L R : Matrix n n ℂ} {f : ℂ → Matrix n n ℂ} {g : ℂ → ℝ}
    {l : Filter ℂ} (h : f =O[l] g) : (fun z ↦ L * f z * R) =O[l] g := by
  refine IsBigO.trans (IsBigO.of_bound (‖L‖ * ‖R‖) (.of_forall fun z ↦ ?_)) h
  calc _ ≤ ‖L‖ * ‖f z‖ * ‖R‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ = _ := by ring

/-- Left/right constant gauge on jumps: if `Ψ` has jumps `J` and `R' * R = 1`, then `L * Ψ * R`
has jumps `R' * J * R`. -/
theorem JumpData.HasJump.const_gauge {D D' : JumpData n ι} {Ψ : ℂ → Matrix n n ℂ}
    (h : D.HasJump Ψ) (hray : D'.ray = D.ray) (L R R' : Matrix n n ℂ) (hRR' : R * R' = 1)
    (hJ : ∀ k z, D'.jump k z = R' * D.jump k z * R) :
    D'.HasJump fun z ↦ L * Ψ z * R := by
  intro k z hz hzb
  rw [JumpData.basePoints, hray] at hzb
  rw [hray] at hz ⊢
  obtain ⟨A, hA, hA'⟩ := h k z hz hzb
  refine ⟨L * A * R, (hA.const_mul L).mul_const R, ?_⟩
  rw [hJ]
  have e : L * A * R * (R' * D.jump k z * R) = L * (A * D.jump k z) * R := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R R', hRR', Matrix.one_mul]
  rw [e]
  exact (hA'.const_mul L).mul_const R

/-- Left/right constant gauge on a model RHP: `z ↦ L * Ψ z * R` solves `R'` when `L` is absorbed
into `leftFactor` (or conjugated) and `R` into `rightFactor`. -/
theorem ModelRHP.IsSolution.const_gauge {M M' : ModelRHP n ι} {Ψ : ℂ → Matrix n n ℂ}
    (h : M.IsSolution Ψ) (hray : M'.ray = M.ray)
    (L L' R R' : Matrix n n ℂ) (hLL' : L' * L = 1) (hLL'' : L * L' = 1)
    (hRR' : R * R' = 1)
    (hJ : ∀ k z, M'.jump k z = R' * M.jump k z * R)
    (hL : ∀ z, M'.leftFactor z = L * M.leftFactor z)
    (hR : ∀ z, M'.rightFactor z = M.rightFactor z * R)
    (hE : ∀ z, M'.expansion z = M.expansion z)
    (hdec : M'.decay = M.decay)
    (hloc : M'.localBehavior fun z ↦ L * Ψ z * R) :
    M'.IsSolution fun z ↦ L * Ψ z * R := by
  have hc : M'.contour = M.contour := by simp only [JumpData.contour, hray]
  have hLinv : L⁻¹ = L' := Matrix.inv_eq_right_inv hLL''
  have hRinv : R⁻¹ = R' := Matrix.inv_eq_right_inv hRR'
  refine ⟨?_, h.hasJump.const_gauge hray L R R' hRR' hJ, hloc, ?_⟩
  · rw [hc]; exact (h.differentiableOn.const_mul L).mul_const R
  · have e : M'.atInfinity = M.atInfinity := by simp only [ModelRHP.atInfinity, hc]
    rw [e, hdec]
    refine h.isBigO.congr_left fun z ↦ ?_
    rw [hL, hR, hE, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hLinv, hRinv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc L' L, hLL', Matrix.one_mul, ← Matrix.mul_assoc R R', hRR',
      Matrix.one_mul]

/-- Constant conjugation gauge on a model RHP: `z ↦ G * Ψ z * G'` (with `G * G' = G' * G = 1`)
conjugates jumps, left/right factors, and expansion by `G · G'`. -/
theorem ModelRHP.IsSolution.const_conj {M M' : ModelRHP n ι} {Ψ : ℂ → Matrix n n ℂ}
    (h : M.IsSolution Ψ) (hray : M'.ray = M.ray)
    (G G' : Matrix n n ℂ) (hGG' : G * G' = 1) (hG'G : G' * G = 1)
    (hJ : ∀ k z, M'.jump k z = G * M.jump k z * G')
    (hL : ∀ z, M'.leftFactor z = G * M.leftFactor z * G')
    (hR : ∀ z, M'.rightFactor z = G * M.rightFactor z * G')
    (hE : ∀ z, M'.expansion z = G * M.expansion z * G')
    (hdec : M'.decay = M.decay)
    (hloc : M'.localBehavior fun z ↦ G * Ψ z * G') :
    M'.IsSolution fun z ↦ G * Ψ z * G' := by
  have hc : M'.contour = M.contour := by simp only [JumpData.contour, hray]
  have hGinv : G⁻¹ = G' := Matrix.inv_eq_right_inv hGG'
  have hG'inv : G'⁻¹ = G := Matrix.inv_eq_right_inv hG'G
  refine ⟨?_, h.hasJump.const_gauge hray G G' G hG'G (fun k z ↦ hJ k z), hloc, ?_⟩
  · rw [hc]; exact (h.differentiableOn.const_mul G).mul_const G'
  · have e : M'.atInfinity = M.atInfinity := by simp only [ModelRHP.atInfinity, hc]
    rw [e, hdec]
    refine (isBigO_const_mul_right (L := G) (R := G') h.isBigO).congr_left fun z ↦ ?_
    rw [hL, hR, hE, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      hGinv, hG'inv]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G' G, hG'G, Matrix.one_mul, ← Matrix.mul_assoc G' G, hG'G,
      Matrix.one_mul]

/-! ### Affine coordinate change `z ↦ c * z + d` (c ≠ 0) -/

theorem tendsto_affine_cobounded {c d : ℂ} (hc : c ≠ 0) :
    Tendsto (fun z : ℂ ↦ c * z + d) (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun z : ℂ ↦ ‖c‖ * ‖z‖ - ‖d‖) (cobounded ℂ) atTop :=
    (tendsto_norm_cobounded_atTop.const_mul_atTop (norm_pos_iff.2 hc)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun z ↦ ?_) h1
  have := norm_sub_norm_le (c * z) (-d)
  simpa [norm_mul, sub_neg_eq_add] using this

/-- The jump relation under an orientation-preserving affine change of variable `w = c * z + d`
(`c ≠ 0`) combined with constant gauge `L * Ψ(c * z + d) * R`. -/
theorem JumpData.HasJump.comp_affine {D : JumpData n ι} {D' : JumpData n ι'}
    {Ψ : ℂ → Matrix n n ℂ} (h : D.HasJump Ψ) {c d : ℂ} (hc : c ≠ 0)
    (e : ι' → ι) (he : Function.Surjective e)
    (hb : ∀ k, (D.ray (e k)).base = c * (D'.ray k).base + d)
    (hdir : ∀ k, (D.ray (e k)).dir = (c / ‖c‖) * (D'.ray k).dir)
    (L R R' : Matrix n n ℂ) (hRR' : R * R' = 1)
    (hJ : ∀ k z, D'.jump k z = R' * D.jump (e k) (c * z + d) * R) :
    D'.HasJump fun z ↦ L * Ψ (c * z + d) * R := by
  have hc_pos : (0 : ℝ) < ‖c‖ := norm_pos_iff.2 hc
  have hsub : ∀ k (w : ℂ), (c * w + d - (D.ray (e k)).base) * conj (D.ray (e k)).dir =
      (‖c‖ : ℂ) * ((w - (D'.ray k).base) * conj (D'.ray k).dir) := by
    intro k w
    rw [hb, hdir, map_mul, map_div₀, Complex.conj_ofReal]
    have hcc : c * conj c = (‖c‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have hcn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc_pos.ne'
    field_simp [hcn]
    linear_combination (w - (D'.ray k).base) * conj (D'.ray k).dir * hcc
  intro k z hz hzb
  have hz' : c * z + d ∈ (D.ray (e k)).carrier := by
    rw [Ray.mem_carrier_iff, hsub, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have hz1 := (D'.ray k).mem_carrier_iff.1 hz
    exact ⟨mul_pos hc_pos hz1.1, by rw [hz1.2, mul_zero]⟩
  obtain ⟨A, hA, hA'⟩ := h (e k) (c * z + d) hz' (by
    rintro ⟨j, hj⟩
    obtain ⟨l, rfl⟩ := he j
    refine hzb ⟨l, ?_⟩
    have := (hb l).symm.trans hj
    exact mul_left_cancel₀ hc (add_right_cancel this))
  have haff : Tendsto (fun w : ℂ ↦ c * w + d) (𝓝 z) (𝓝 (c * z + d)) :=
    ((continuous_const.mul continuous_id).add continuous_const).tendsto z
  have hr : Tendsto (fun w : ℂ ↦ c * w + d) (𝓝[(D'.ray k).right] z)
      (𝓝[(D.ray (e k)).right] (c * z + d)) :=
    tendsto_nhdsWithin_iff.2 ⟨haff.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w hw
      change ((c * w + d - _) * _).im < 0
      rw [hsub, Complex.im_ofReal_mul]
      exact mul_neg_of_pos_of_neg hc_pos hw⟩
  have hl : Tendsto (fun w : ℂ ↦ c * w + d) (𝓝[(D'.ray k).left] z)
      (𝓝[(D.ray (e k)).left] (c * z + d)) :=
    tendsto_nhdsWithin_iff.2 ⟨haff.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w hw
      change 0 < ((c * w + d - _) * _).im
      rw [hsub, Complex.im_ofReal_mul]
      exact mul_pos hc_pos hw⟩
  refine ⟨L * A * R, ((hA.comp hr).const_mul L).mul_const R, ?_⟩
  rw [hJ]
  have e1 : L * A * R * (R' * D.jump (e k) (c * z + d) * R) =
      L * (A * D.jump (e k) (c * z + d)) * R := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R R', hRR', Matrix.one_mul]
  rw [e1]
  exact ((hA'.comp hl).const_mul L).mul_const R

/-- Full model-RHP solution pullback under `z ↦ L * Ψ (c * z + d) * R` (`c ≠ 0`). -/
theorem ModelRHP.IsSolution.comp_affine {M : ModelRHP n ι} {M' : ModelRHP n ι'}
    {Ψ : ℂ → Matrix n n ℂ} (h : M.IsSolution Ψ) {c d : ℂ} (hc : c ≠ 0)
    (e : ι' → ι) (he : Function.Surjective e)
    (hb : ∀ k, (M.ray (e k)).base = c * (M'.ray k).base + d)
    (hdir : ∀ k, (M.ray (e k)).dir = (c / ‖c‖) * (M'.ray k).dir)
    (hΓ : ∀ z ∈ M'.contourᶜ, c * z + d ∈ M.contourᶜ)
    (L L' R R' : Matrix n n ℂ) (hLL' : L' * L = 1) (hLL'' : L * L' = 1)
    (hRR' : R * R' = 1)
    (hJ : ∀ k z, M'.jump k z = R' * M.jump (e k) (c * z + d) * R)
    (hL : ∀ z, M'.leftFactor z = L * M.leftFactor (c * z + d))
    (hR : ∀ z, M'.rightFactor z = M.rightFactor (c * z + d) * R)
    (hE : ∀ z, M'.expansion z = M.expansion (c * z + d))
    (hdec : M'.decay = M.decay)
    (hloc : M'.localBehavior fun z ↦ L * Ψ (c * z + d) * R) :
    M'.IsSolution fun z ↦ L * Ψ (c * z + d) * R := by
  have hLinv : L⁻¹ = L' := Matrix.inv_eq_right_inv hLL''
  have hRinv : R⁻¹ = R' := Matrix.inv_eq_right_inv hRR'
  refine ⟨?_, h.hasJump.comp_affine hc e he hb hdir L R R' hRR' hJ, hloc, ?_⟩
  · have haff : Differentiable ℂ fun z : ℂ ↦ c * z + d :=
      (differentiable_id.const_mul c).add (differentiable_const d)
    exact ((h.differentiableOn.comp haff.differentiableOn hΓ).const_mul L).mul_const R
  · have ht : Tendsto (fun z : ℂ ↦ c * z + d) M'.atInfinity M.atInfinity :=
      (tendsto_affine_cobounded hc).inf (tendsto_principal_principal.2 hΓ)
    have h0 := h.isBigO.comp_tendsto ht
    have hnorm : (fun z : ℂ ↦ ‖c * z + d‖ ^ (-M.decay)) =O[M'.atInfinity]
        fun z ↦ ‖z‖ ^ (-M.decay) := by
      have hc_pos : (0 : ℝ) < ‖c‖ := norm_pos_iff.2 hc
      have hdiv : Tendsto (fun z : ℂ ↦ c + d / z) M'.atInfinity (𝓝 c) := by
        have hd : Tendsto (fun z : ℂ ↦ d / z) M'.atInfinity (𝓝 0) :=
          (tendsto_const_nhds.div_atTop tendsto_norm_cobounded_atTop).mono_left inf_le_left
            |>.congr' (by
              filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono
                inf_le_left] with z hz
              rw [norm_div])
            |> (tendsto_zero_iff_norm_tendsto_zero.2 ·)
        simpa using tendsto_const_nhds.add hd
      have hratio : Tendsto (fun z : ℂ ↦ (‖c * z + d‖ / ‖z‖) ^ (-M.decay)) M'.atInfinity
          (𝓝 (‖c‖ ^ (-M.decay))) := by
        have h1 : Tendsto (fun z : ℂ ↦ ‖c + d / z‖) M'.atInfinity (𝓝 ‖c‖) := hdiv.norm
        have h2 : Tendsto (fun z : ℂ ↦ ‖c * z + d‖ / ‖z‖) M'.atInfinity (𝓝 ‖c‖) := by
          refine h1.congr' ?_
          filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono
            inf_le_left] with z hz
          have hz0 : z ≠ 0 := norm_pos_iff.1 hz
          rw [← norm_div, add_div, mul_div_cancel_right₀ c hz0]
        exact (Real.continuousAt_rpow_const _ _ (Or.inl hc_pos.ne')).tendsto.comp h2
      have hbo := hratio.isBigO_one ℝ
      refine (hbo.mul (isBigO_refl (fun z : ℂ ↦ ‖z‖ ^ (-M.decay)) M'.atInfinity)).congr' ?_
        (.of_forall fun z ↦ by ring)
      filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono inf_le_left]
        with z hz
      rw [Real.div_rpow (norm_nonneg _) hz.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hz _).ne']
    rw [hdec]
    refine (h0.trans hnorm).congr_left fun z ↦ ?_
    rw [hL, hR, hE, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hLinv, hRinv, Function.comp_apply]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc L' L, hLL', Matrix.one_mul, ← Matrix.mul_assoc R R', hRR',
      Matrix.one_mul]

/-! ### Right multiplication by a piecewise holomorphic matrix -/

/-- Multiplying on the right by a matrix function `H` with one-sided boundary values `H_r, H_l`
transforms jumps `J ↦ H_r' * J * H_l` (where `H_r * H_r' = 1`). -/
theorem JumpData.HasJump.mul_right_holo {D D' : JumpData n ι} {Ψ H : ℂ → Matrix n n ℂ}
    (h : D.HasJump Ψ) (hray : D'.ray = D.ray)
    (hH : ∀ k, ∀ z ∈ (D.ray k).carrier, z ∉ D.basePoints →
      ∃ Hr Hr' Hl : Matrix n n ℂ, Hr * Hr' = 1 ∧
        HasBoundaryValue H (D.ray k).right z Hr ∧
        HasBoundaryValue H (D.ray k).left z Hl ∧
        D'.jump k z = Hr' * D.jump k z * Hl) :
    D'.HasJump fun z ↦ Ψ z * H z := by
  intro k z hz hzb
  rw [JumpData.basePoints, hray] at hzb
  rw [hray] at hz ⊢
  obtain ⟨A, hA, hA'⟩ := h k z hz hzb
  obtain ⟨Hr, Hr', Hl, hrr', hHr, hHl, hJ⟩ := hH k z hz hzb
  refine ⟨A * Hr, hA.mul hHr, ?_⟩
  rw [hJ]
  have e : A * Hr * (Hr' * D.jump k z * Hl) = A * D.jump k z * Hl := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Hr Hr', hrr', Matrix.one_mul]
  rw [e]
  exact hA'.mul hHl

/-! ### Adjoint (inverse-transpose) transformation -/

/-- If `Ψ` has determinant `1` off the contour and jump `J` (`det J = 1`), then
`z ↦ L * (Ψ z)⁻¹ᵀ * R` has jump `R' * J⁻¹ᵀ * R` (for `R * R' = 1`). -/
theorem JumpData.HasJump.inv_transpose [Finite ι] {D D' : JumpData n ι} {Ψ : ℂ → Matrix n n ℂ}
    (h : D.HasJump Ψ) (hD : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (hray : D'.ray = D.ray)
    (hdet : ∀ z ∈ D.contourᶜ, (Ψ z).det = 1)
    (hdetJ : ∀ k, ∀ z ∈ (D.ray k).carrier, z ∉ D.basePoints → (D.jump k z).det = 1)
    (L R R' : Matrix n n ℂ) (hRR' : R * R' = 1)
    (hJ : ∀ k z, D'.jump k z = R' * (D.jump k z)⁻¹ᵀ * R) :
    D'.HasJump fun z ↦ L * (Ψ z)⁻¹ᵀ * R := by
  have hcont : Continuous fun A : Matrix n n ℂ ↦ A.adjugateᵀ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp
        ((continuous_apply j).comp ModelRHP.differentiable_adjugate.continuous)
  intro k z hz hzb
  rw [JumpData.basePoints, hray] at hzb
  rw [hray] at hz ⊢
  obtain ⟨A, hA, hA'⟩ := h k z hz hzb
  have hmem := D.eventually_mem_carrier hD hz hzb
  have hAdjR : ∀ᶠ w in 𝓝[(D.ray k).right] z, (Ψ w)⁻¹ᵀ = (Ψ w).adjugateᵀ := by
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with w hw hwr
    have hwc : w ∈ D.contourᶜ := fun hc ↦ by
      have hwk := ((D.ray k).mem_carrier_iff.1 (hw hc)).2
      exact absurd hwk (ne_of_lt hwr)
    simp [Matrix.inv_def, hdet w hwc]
  have hAdjL : ∀ᶠ w in 𝓝[(D.ray k).left] z, (Ψ w)⁻¹ᵀ = (Ψ w).adjugateᵀ := by
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with w hw hwl
    have hwc : w ∈ D.contourᶜ := fun hc ↦ by
      have hwk := ((D.ray k).mem_carrier_iff.1 (hw hc)).2
      exact absurd hwk (ne_of_gt hwl)
    simp [Matrix.inv_def, hdet w hwc]
  have hRlim : HasBoundaryValue (fun w ↦ L * (Ψ w)⁻¹ᵀ * R) (D.ray k).right z
      (L * A.adjugateᵀ * R) :=
    (((hcont.tendsto A).comp hA).congr' (hAdjR.mono fun _ h ↦ h.symm) |>.const_mul L).mul_const R
  have hLlim : HasBoundaryValue (fun w ↦ L * (Ψ w)⁻¹ᵀ * R) (D.ray k).left z
      (L * (A * D.jump k z).adjugateᵀ * R) :=
    (((hcont.tendsto _).comp hA').congr' (hAdjL.mono fun _ h ↦ h.symm) |>.const_mul L).mul_const R
  refine ⟨L * A.adjugateᵀ * R, hRlim, ?_⟩
  rw [hJ]
  have hJinv : (D.jump k z)⁻¹ = (D.jump k z).adjugate := by
    simp [Matrix.inv_def, hdetJ k z hz hzb]
  have e : L * A.adjugateᵀ * R * (R' * (D.jump k z)⁻¹ᵀ * R) =
      L * (A * D.jump k z).adjugateᵀ * R := by
    rw [hJinv, Matrix.adjugate_mul_distrib, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R R', hRR', Matrix.one_mul]
  rwa [e]

end RiemannHilbert
