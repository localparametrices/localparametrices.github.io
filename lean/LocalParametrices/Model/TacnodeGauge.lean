module

public import LocalParametrices.Model.SqrtGauge
public import LocalParametrices.Model.PainleveIISymmetry
public import LocalParametrices.RiemannHilbert.ExpGauge

/-!
# Right factors for four by four problems made of two square root singularities

In the tacnode problems the behaviour at infinity is block diagonal for the index pairs `{1, 3}` and
`{2, 4}`. One block has a square root singularity at infinity with the cut on the negative axis,
and the other one with the cut on the positive axis.

* `tacBlock X Y`: the four by four matrix with the blocks `X` on `{1, 3}` and `Y` on `{2, 4}`.
* `RayGauge.comp_neg`, `RayGauge.tacBlock`: gauge conditions for `σ₃ R (-z) σ₃` and for blocks.
* `tacGauge p₁ p₂ l s z`: the right factor with the blocks
  `exp (l z) σ₃ G₁ (-z) σ₃` and `exp (-l z) G₂ (z)`, where `Gⱼ = sqrtGauge pⱼ`.
* `hasDerivAt_tacGauge`, `hasDerivAt_tacGauge_param`: its linear equations.
* `rayGauge_tacGauge_zero`, `rayGauge_tacGauge_pi`, `rayGauge_tacGauge`: its gauge conditions on the
  positive axis, on the negative axis, and on the other rays.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real ComplexConjugate

namespace RiemannHilbert

/-! ### Blocks -/

/-- The matrix with the blocks `X` on the indices `{1, 3}` and `Y` on the indices `{2, 4}`. -/
def tacBlock (X Y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![X 0 0, 0, X 0 1, 0; 0, Y 0 0, 0, Y 0 1; X 1 0, 0, X 1 1, 0; 0, Y 1 0, 0, Y 1 1]

variable {X Y X' Y' : Matrix (Fin 2) (Fin 2) ℂ}

theorem tacBlock_mul : tacBlock X Y * tacBlock X' Y' = tacBlock (X * X') (Y * Y') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tacBlock, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

theorem tacBlock_one : tacBlock 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tacBlock]

theorem tacBlock_sub : tacBlock X Y - tacBlock X' Y' = tacBlock (X - X') (Y - Y') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tacBlock]

theorem det_tacBlock : (tacBlock X Y).det = X.det * Y.det := by
  simp [tacBlock, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem tacBlock_inv (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    (tacBlock X Y)⁻¹ = tacBlock X⁻¹ Y⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [tacBlock_mul, Matrix.mul_nonsing_inv _ hX.isUnit, Matrix.mul_nonsing_inv _ hY.isUnit,
    tacBlock_one]

theorem isBigO_tacBlock {l : Filter ℂ} {F G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {g : ℂ → ℝ}
    (hF : F =O[l] g) (hG : G =O[l] g) : (fun z ↦ tacBlock (F z) (G z)) =O[l] g := by
  refine isBigO_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> first
    | exact isBigO_entry hF _ _
    | exact isBigO_entry hG _ _
    | exact isBigO_zero _ _

theorem hasDerivAt_tacBlock {F G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ} (hF : HasDerivAt F X z)
    (hG : HasDerivAt G Y z) : HasDerivAt (fun z ↦ tacBlock (F z) (G z)) (tacBlock X Y) z := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> first
    | exact hasDerivAt_entry hF _ _
    | exact hasDerivAt_entry hG _ _
    | exact hasDerivAt_const _ _

theorem continuousAt_tacBlock {T : Type*} [TopologicalSpace T]
    {F G : T → Matrix (Fin 2) (Fin 2) ℂ} {z : T} (hF : ContinuousAt F z) (hG : ContinuousAt G z) :
    ContinuousAt (fun z ↦ tacBlock (F z) (G z)) z := by
  have h1 : ∀ i j, ContinuousAt (fun z ↦ F z i j) z := fun i j ↦
    (continuous_id.matrix_elem i j).continuousAt.comp hF
  have h2 : ∀ i j, ContinuousAt (fun z ↦ G z i j) z := fun i j ↦
    (continuous_id.matrix_elem i j).continuousAt.comp hG
  refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> first
    | exact h1 _ _
    | exact h2 _ _
    | exact continuousAt_const

/-! ### Gauge conditions -/

theorem pauli₃_mul_self : pauli₃ * pauli₃ = 1 := by
  rw [pauli₃, Matrix.mul_fin_two, Matrix.one_fin_two]; simp

theorem tendsto_neg_strip {γ γ' : Ray} (hb : γ.base = -γ'.base) (hd : γ.dir = -γ'.dir) (ρ : ℝ)
    {S S' : Set ℂ} (hS : ∀ w ∈ S', -w ∈ S) :
    Tendsto (fun w : ℂ ↦ -w) (cobounded ℂ ⊓ 𝓟 (thickening ρ γ'.carrier ∩ S'))
      (cobounded ℂ ⊓ 𝓟 (thickening ρ γ.carrier ∩ S)) := by
  refine tendsto_inf.2 ⟨tendsto_neg_cobounded.mono_left inf_le_left, tendsto_principal.2 ?_⟩
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨x, ⟨r, hr, rfl⟩, hx⟩ := mem_thickening_iff.1 h1
  refine ⟨mem_thickening_iff.2 ⟨-(γ'.base + r * γ'.dir), ⟨r, hr, ?_⟩, by rwa [dist_neg_neg]⟩,
    hS w h2⟩
  rw [hb, hd]; ring

/-- The gauge condition for `S R (-z) S`, where `S² = 1`. -/
theorem RayGauge.comp_neg {n : Type*} [Fintype n] [DecidableEq n] {γ γ' : Ray}
    {R Rr Rl : ℂ → Matrix n n ℂ} {J S : Matrix n n ℂ} {ρ m : ℝ} (h : RayGauge γ R J ρ m Rr Rl)
    (hb : γ.base = -γ'.base) (hd : γ.dir = -γ'.dir) (hS : S * S = 1) :
    RayGauge γ' (fun z ↦ S * R (-z) * S) (S * J * S) ρ m (fun z ↦ S * Rr (-z) * S)
      fun z ↦ S * Rl (-z) * S := by
  have hside : ∀ w : ℂ, (-w - γ.base) * conj γ.dir = (w - γ'.base) * conj γ'.dir := fun w ↦ by
    rw [hb, hd, map_neg]; ring
  have hr : ∀ w, w ∈ γ'.right → -w ∈ γ.right := fun w hw ↦ by
    change ((-w - γ.base) * conj γ.dir).im < 0; rw [hside]; exact hw
  have hl : ∀ w, w ∈ γ'.left → -w ∈ γ.left := fun w hw ↦ by
    change 0 < ((-w - γ.base) * conj γ.dir).im; rw [hside]; exact hw
  have ht : Tendsto (fun w : ℂ ↦ -w) (cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ'.carrier))
      (cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)) := by
    simpa using tendsto_neg_strip hb hd (2 * ρ) (S := univ) (S' := univ) fun _ _ ↦ mem_univ _
  have hdet : S.det * S.det = 1 := by rw [← Matrix.det_mul, hS, Matrix.det_one]
  have hSi : S⁻¹ = S := Matrix.inv_eq_right_inv hS
  have hdiff : ∀ {F : ℂ → Matrix n n ℂ} {w : ℂ}, DifferentiableAt ℂ F (-w) ∧ (F (-w)).det = 1 →
      DifferentiableAt ℂ (fun z ↦ S * F (-z) * S) w ∧ (S * F (-w) * S).det = 1 := by
    rintro F w ⟨h1, h2⟩
    have h3 : DifferentiableAt ℂ (fun z ↦ F (-z)) w := h1.comp w (hasDerivAt_neg w).differentiableAt
    refine ⟨((differentiableAt_const S).mul h3).mul (differentiableAt_const S), ?_⟩
    rw [Matrix.det_mul, Matrix.det_mul, h2, mul_one, hdet]
  have hsand : ∀ {f : ℂ → Matrix n n ℂ} {f' : ℂ → Matrix n n ℂ} {l : Filter ℂ},
      (∀ w, f' w = S * f (-w) * S) → (fun w ↦ f (-w)) =O[l] (fun w ↦ ‖w‖ ^ (-m)) →
      f' =O[l] fun w ↦ ‖w‖ ^ (-m) := by
    intro f f' l he hf
    refine IsBigO.trans (IsBigO.of_bound (‖S‖ * ‖S‖) (.of_forall fun z ↦ ?_)) hf
    rw [he]
    calc _ ≤ ‖S‖ * ‖f (-z)‖ * ‖S‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ = _ := by ring
  have halg : ∀ A B K : Matrix n n ℂ, S * A * S * (S * K * S) * (S * B * S)⁻¹ - 1 =
      S * (A * K * B⁻¹ - 1) * S := fun A B K ↦ by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hSi, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hS]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S S (K * _), hS, Matrix.one_mul, ← Matrix.mul_assoc S S (B⁻¹ * S), hS,
      Matrix.one_mul]
  have hJ : (S * J * S)⁻¹ = S * J⁻¹ * S := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hSi, Matrix.mul_assoc]
  constructor
  · filter_upwards [ht.eventually h.right_diff] with w hw using hdiff hw
  · filter_upwards [ht.eventually h.left_diff] with w hw using hdiff hw
  · filter_upwards [ht.eventually h.right_eq] with w hw hw'
    rw [hw (hr w hw')]
  · filter_upwards [ht.eventually h.left_eq] with w hw hw'
    rw [hw (hl w hw')]
  · refine hsand (f := fun w ↦ R w * J⁻¹ * (Rr w)⁻¹ - 1) (fun w ↦ by rw [hJ, halg]) ?_
    simpa only [Function.comp_def, norm_neg] using
      h.right_jump.comp_tendsto (tendsto_neg_strip hb hd (2 * ρ) hl)
  · refine hsand (f := fun w ↦ R w * J * (Rl w)⁻¹ - 1) (fun w ↦ by rw [halg]) ?_
    simpa only [Function.comp_def, norm_neg] using
      h.left_jump.comp_tendsto (tendsto_neg_strip hb hd (2 * ρ) hr)

private theorem block_conj {e : ℂ} (he : e ≠ 0) {A₁ A₂ K₁ K₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : B₁.det = 1) (h₂ : B₂.det = 1) :
    tacBlock (e • A₁) (e⁻¹ • A₂) * tacBlock K₁ K₂ * (tacBlock (e • B₁) (e⁻¹ • B₂))⁻¹ - 1 =
      tacBlock (A₁ * K₁ * B₁⁻¹ - 1) (A₂ * K₂ * B₂⁻¹ - 1) := by
  have hu₁ : IsUnit B₁.det := by rw [h₁]; exact isUnit_one
  have hu₂ : IsUnit B₂.det := by rw [h₂]; exact isUnit_one
  have h3 : (tacBlock (e • B₁) (e⁻¹ • B₂))⁻¹ = tacBlock (e⁻¹ • B₁⁻¹) (e • B₂⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [tacBlock_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_inv_cancel₀ he, inv_mul_cancel₀ he, one_smul, one_smul,
      Matrix.mul_nonsing_inv _ hu₁, Matrix.mul_nonsing_inv _ hu₂, tacBlock_one]
  rw [h3, tacBlock_mul, tacBlock_mul, ← tacBlock_one, tacBlock_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ he, inv_mul_cancel₀ he,
    one_smul]

/-- The gauge condition for two blocks, with a scalar factor `e` and its inverse. -/
theorem RayGauge.tacBlock {γ : Ray} {R₁ R₂ Rr₁ Rr₂ Rl₁ Rl₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {J₁ J₂ : Matrix (Fin 2) (Fin 2) ℂ} {ρ m : ℝ} (h₁ : RayGauge γ R₁ J₁ ρ m Rr₁ Rl₁)
    (h₂ : RayGauge γ R₂ J₂ ρ m Rr₂ Rl₂) (hJ₁ : J₁.det ≠ 0) (hJ₂ : J₂.det ≠ 0) {e : ℂ → ℂ}
    (he : Differentiable ℂ e) (he0 : ∀ z, e z ≠ 0) :
    RayGauge γ (fun z ↦ RiemannHilbert.tacBlock (e z • R₁ z) ((e z)⁻¹ • R₂ z))
      (RiemannHilbert.tacBlock J₁ J₂) ρ m
      (fun z ↦ RiemannHilbert.tacBlock (e z • Rr₁ z) ((e z)⁻¹ • Rr₂ z))
      fun z ↦ RiemannHilbert.tacBlock (e z • Rl₁ z) ((e z)⁻¹ • Rl₂ z) := by
  have hdiff : ∀ {F G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {w : ℂ},
      DifferentiableAt ℂ F w ∧ (F w).det = 1 → DifferentiableAt ℂ G w ∧ (G w).det = 1 →
      DifferentiableAt ℂ (fun z ↦ RiemannHilbert.tacBlock (e z • F z) ((e z)⁻¹ • G z)) w ∧
        (RiemannHilbert.tacBlock (e w • F w) ((e w)⁻¹ • G w)).det = 1 := by
    rintro F G w ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨(hasDerivAt_tacBlock ((he w).smul h1).hasDerivAt
      (((he w).inv (he0 w)).smul h3).hasDerivAt).differentiableAt, ?_⟩
    rw [det_tacBlock, Matrix.det_smul, Matrix.det_smul, h2, h4]
    have := he0 w
    simp only [Fintype.card_fin]
    field_simp
  constructor
  · filter_upwards [h₁.right_diff, h₂.right_diff] with w h3 h4 using hdiff h3 h4
  · filter_upwards [h₁.left_diff, h₂.left_diff] with w h3 h4 using hdiff h3 h4
  · filter_upwards [h₁.right_eq, h₂.right_eq] with w h3 h4 hw
    rw [h3 hw, h4 hw]
  · filter_upwards [h₁.left_eq, h₂.left_eq] with w h3 h4 hw
    rw [h3 hw, h4 hw]
  · refine (isBigO_tacBlock h₁.right_jump h₂.right_jump).congr' ?_ .rfl
    have hle : cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier ∩ γ.left) ≤
        cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier) :=
      inf_le_inf_left _ (principal_mono.2 inter_subset_left)
    filter_upwards [hle h₁.right_diff, hle h₂.right_diff] with w h3 h4
    rw [tacBlock_inv hJ₁ hJ₂]
    exact (block_conj (he0 w) h3.2 h4.2).symm
  · refine (isBigO_tacBlock h₁.left_jump h₂.left_jump).congr' ?_ .rfl
    have hle : cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier ∩ γ.right) ≤
        cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier) :=
      inf_le_inf_left _ (principal_mono.2 inter_subset_left)
    filter_upwards [hle h₁.left_diff, hle h₂.left_diff] with w h3 h4
    exact (block_conj (he0 w) h3.2 h4.2).symm

/-! ### The right factor -/

variable {p₁ p₂ pz₁ pz₂ ps₁ ps₂ : ℂ → ℂ → ℂ} {l l' : ℂ → ℂ} {s z : ℂ}

/-- The right factor with the blocks `exp (l z) σ₃ G₁ (-z) σ₃` and `exp (-l z) G₂ (z)`. -/
noncomputable def tacGauge (p₁ p₂ : ℂ → ℂ → ℂ) (l : ℂ → ℂ) (s z : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  tacBlock (exp (l s * z) • (pauli₃ * sqrtGauge p₁ s (-z) * pauli₃))
    ((exp (l s * z))⁻¹ • sqrtGauge p₂ s z)

private theorem det_pauli (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauli₃ * X * pauli₃).det = X.det := by
  rw [Matrix.det_mul, Matrix.det_mul]; simp [pauli₃]

theorem det_tacGauge (h : z ≠ 0) : (tacGauge p₁ p₂ l s z).det = 1 := by
  rw [tacGauge, det_tacBlock, Matrix.det_smul, Matrix.det_smul, det_pauli,
    det_sqrtGauge (neg_ne_zero.2 h), det_sqrtGauge h]
  have := exp_ne_zero (l s * z)
  simp only [Fintype.card_fin]
  field_simp

/-- The matrix of `∂_z R = Q R`. -/
noncomputable def tacQ (p₁ p₂ pz₁ pz₂ : ℂ → ℂ → ℂ) (l : ℂ → ℂ) (s z : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  tacBlock (l s • 1 - pauli₃ * sqrtQ (p₁ s (-z)) (pz₁ s (-z)) (-z) * pauli₃)
    (-l s • 1 + sqrtQ (p₂ s z) (pz₂ s z) z)

/-- The matrix of `∂_s R = Q R`. -/
noncomputable def tacQs (ps₁ ps₂ : ℂ → ℂ → ℂ) (l' : ℂ → ℂ) (s z : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  tacBlock ((l' s * z) • 1 + pauli₃ * sqrtQs (ps₁ s (-z)) (-z) * pauli₃)
    (-(l' s * z) • 1 + sqrtQs (ps₂ s z) z)

private theorem sandwich_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    pauli₃ * A * pauli₃ * (pauli₃ * B * pauli₃) = pauli₃ * (A * B) * pauli₃ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc pauli₃ pauli₃, pauli₃_mul_self, Matrix.one_mul]

theorem hasDerivAt_tacGauge (h₁ : ∀ s z, HasDerivAt (p₁ s) (pz₁ s z) z)
    (h₂ : ∀ s z, HasDerivAt (p₂ s) (pz₂ s z) z) (hz : z ∈ slitPlane) (hz' : -z ∈ slitPlane) :
    HasDerivAt (tacGauge p₁ p₂ l s) (tacQ p₁ p₂ pz₁ pz₂ l s z * tacGauge p₁ p₂ l s z) z := by
  have he : HasDerivAt (fun z ↦ exp (l s * z)) (exp (l s * z) * l s) z := by
    simpa using ((hasDerivAt_id' z).const_mul (l s)).cexp
  have h3 := (hasDerivAt_sqrtGauge (s := s) h₁ hz').scomp z (hasDerivAt_neg z)
  have h4 := ((hasDerivAt_const z pauli₃).mul h3).mul (hasDerivAt_const z pauli₃)
  have h5 := hasDerivAt_tacBlock (he.smul h4)
    ((he.inv (exp_ne_zero _)).smul (hasDerivAt_sqrtGauge (s := s) h₂ hz))
  refine h5.congr_deriv ?_
  rw [tacQ, tacGauge, tacBlock_mul]
  have := exp_ne_zero (l s * z)
  congr 1
  · simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, sandwich_mul,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, neg_smul, one_smul, Matrix.mul_neg,
      Matrix.neg_mul, smul_neg, Pi.mul_apply, Function.comp_apply]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.inv_apply]
    field_simp
    ring

theorem hasDerivAt_tacGauge_param (h₁ : ∀ s z, HasDerivAt (fun s ↦ p₁ s z) (ps₁ s z) s)
    (h₂ : ∀ s z, HasDerivAt (fun s ↦ p₂ s z) (ps₂ s z) s) (hl : ∀ s, HasDerivAt l (l' s) s)
    (hz : z ≠ 0) (s : ℂ) :
    HasDerivAt (fun s ↦ tacGauge p₁ p₂ l s z) (tacQs ps₁ ps₂ l' s z * tacGauge p₁ p₂ l s z) s := by
  have he : HasDerivAt (fun s ↦ exp (l s * z)) (exp (l s * z) * (l' s * z)) s :=
    ((hl s).mul_const z).cexp
  have h3 := hasDerivAt_sqrtGauge_param h₁ (neg_ne_zero.2 hz) s
  have h4 := ((hasDerivAt_const s pauli₃).mul h3).mul (hasDerivAt_const s pauli₃)
  have h5 := hasDerivAt_tacBlock (he.smul h4)
    ((he.inv (exp_ne_zero _)).smul (hasDerivAt_sqrtGauge_param h₂ hz s))
  refine h5.congr_deriv ?_
  rw [tacQs, tacGauge, tacBlock_mul]
  have := exp_ne_zero (l s * z)
  congr 1
  · simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, sandwich_mul,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Pi.mul_apply]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.inv_apply]
    field_simp
    ring

theorem continuousAt_tacGauge (h₁ : Continuous fun q : ℂ × ℂ ↦ p₁ q.1 q.2)
    (h₂ : Continuous fun q : ℂ × ℂ ↦ p₂ q.1 q.2) (hl : Continuous l) (hz : z ∈ slitPlane)
    (hz' : -z ∈ slitPlane) :
    ContinuousAt (fun q : ℂ × ℂ ↦ tacGauge p₁ p₂ l q.1 q.2) (s, z) := by
  have he : Continuous fun q : ℂ × ℂ ↦ exp (l q.1 * q.2) := by fun_prop
  have h3 : ContinuousAt (fun q : ℂ × ℂ ↦ sqrtGauge p₁ q.1 (-q.2)) (s, z) :=
    ContinuousAt.comp (f := fun q : ℂ × ℂ ↦ (q.1, -q.2)) (g := fun q ↦ sqrtGauge p₁ q.1 q.2)
      (continuousAt_sqrtGauge h₁ s hz') (by fun_prop)
  exact continuousAt_tacBlock (he.continuousAt.smul
    ((continuousAt_const.mul h3).mul continuousAt_const))
    ((he.continuousAt.inv₀ (exp_ne_zero _)).smul (continuousAt_sqrtGauge h₂ s hz))

/-- The algebraic part of the right factor. -/
noncomputable def tacLeft (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  tacBlock (pauli₃ * airyLeft (-z) * pauli₃) (airyLeft z)

/-- The exponents of the right factor. -/
noncomputable def tacPhase (p₁ p₂ : ℂ → ℂ → ℂ) (l : ℂ → ℂ) (i : Fin 4) (s z : ℂ) : ℂ :=
  ![l s * z - sqrtPhase p₁ s (-z), -(l s * z) - sqrtPhase p₂ s z,
    l s * z + sqrtPhase p₁ s (-z), -(l s * z) + sqrtPhase p₂ s z] i

theorem tacGauge_diag (s z : ℂ) : tacGauge p₁ p₂ l s z =
    tacLeft z * Matrix.diagonal fun i ↦ exp (tacPhase p₁ p₂ l i s z) := by
  have h1 : (Matrix.diagonal fun i ↦ exp (tacPhase p₁ p₂ l i s z)) =
      tacBlock (exp (l s * z) • !![exp (-sqrtPhase p₁ s (-z)), 0; 0, exp (sqrtPhase p₁ s (-z))])
        ((exp (l s * z))⁻¹ • !![exp (-sqrtPhase p₂ s z), 0; 0, exp (sqrtPhase p₂ s z)]) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tacBlock, tacPhase, Matrix.diagonal, ← exp_neg, ← exp_add, sub_eq_add_neg]
  have h2 : pauli₃ * !![exp (-sqrtPhase p₁ s (-z)), 0; 0, exp (sqrtPhase p₁ s (-z))] =
      !![exp (-sqrtPhase p₁ s (-z)), 0; 0, exp (sqrtPhase p₁ s (-z))] * pauli₃ := by
    rw [pauli₃, Matrix.mul_fin_two, Matrix.mul_fin_two]; simp
  rw [h1, tacLeft, tacBlock_mul, tacGauge, Matrix.mul_smul, Matrix.mul_smul, sqrtGauge, sqrtGauge,
    Matrix.mul_assoc _ pauli₃, h2]
  simp only [Matrix.mul_assoc]

theorem det_tacLeft (h : z ≠ 0) : (tacLeft z).det = 1 := by
  rw [tacLeft, det_tacBlock, det_pauli, det_airyLeft (neg_ne_zero.2 h), det_airyLeft h, one_mul]

theorem isBigO_tacLeft {F : Filter ℂ} (hF : F ≤ cobounded ℂ) :
    tacLeft =O[F] (fun z ↦ ‖z‖ ^ (1 / 4 : ℝ)) ∧
      (fun z ↦ (tacLeft z)⁻¹) =O[F] fun z ↦ ‖z‖ ^ (1 / 4 : ℝ) := by
  obtain ⟨h1, h2⟩ := isBigO_airyLeft hF
  obtain ⟨h3, h4⟩ := isBigO_airyLeft (l := map (fun z ↦ -z) F)
    ((map_mono hF).trans tendsto_neg_cobounded)
  have hs : ∀ {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ}, (fun z ↦ f (-z)) =O[F]
      (fun z ↦ ‖z‖ ^ (1 / 4 : ℝ)) → (fun z ↦ pauli₃ * f (-z) * pauli₃) =O[F]
      fun z ↦ ‖z‖ ^ (1 / 4 : ℝ) := by
    intro f hf
    refine IsBigO.trans (IsBigO.of_bound (‖pauli₃‖ * ‖pauli₃‖) (.of_forall fun z ↦ ?_)) hf
    calc _ ≤ ‖pauli₃‖ * ‖f (-z)‖ * ‖pauli₃‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ = _ := by ring
  have h3' : (fun z ↦ airyLeft (-z)) =O[F] fun z ↦ ‖z‖ ^ (1 / 4 : ℝ) := by
    simpa only [Function.comp_def, norm_neg] using isBigO_map.1 h3
  have h4' : (fun z ↦ (airyLeft (-z))⁻¹) =O[F] fun z ↦ ‖z‖ ^ (1 / 4 : ℝ) := by
    simpa only [Function.comp_def, norm_neg] using isBigO_map.1 h4
  refine ⟨isBigO_tacBlock (hs h3') h1, (isBigO_tacBlock (hs (f := fun z ↦ (airyLeft z)⁻¹) h4')
    h2).congr' ?_ .rfl⟩
  have h0 : ∀ᶠ z in F, z ≠ 0 := (eventually_ne_cobounded (0 : ℂ)).filter_mono hF
  filter_upwards [h0] with z hz
  have hi : pauli₃⁻¹ = pauli₃ := Matrix.inv_eq_right_inv pauli₃_mul_self
  rw [tacLeft, tacBlock_inv (by rw [det_pauli, det_airyLeft (neg_ne_zero.2 hz)]; exact one_ne_zero)
    (by rw [det_airyLeft hz]; exact one_ne_zero), Matrix.mul_inv_rev, Matrix.mul_inv_rev, hi,
    Matrix.mul_assoc]

/-! ### The gauge conditions of the right factor -/

private theorem one_cases {i j : Fin 2} {P : Prop}
    (h : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0 ∨
      ((1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ - 1) i j ≠ 0) : P := by
  simp at h

private theorem dir_zero : (Ray.ofAngle 0).dir = 1 := by rw [Ray.dir_ofAngle]; simp

/-- The positive axis. -/
theorem rayGauge_tacGauge_zero (h₁ : ∀ s z, HasDerivAt (p₁ s) (pz₁ s z) z)
    (h₂ : ∀ s z, HasDerivAt (p₂ s) (pz₂ s z) z) (N : ℝ) (s : ℂ) :
    ∃ Rr Rl, RayGauge (Ray.ofAngle 0) (tacGauge p₁ p₂ l s)
      (tacBlock !![0, 1; -1, 0] 1) 1 N Rr Rl := by
  obtain ⟨Rr, Rl, h3⟩ := rayGauge_sqrtGauge_pi h₁ N s
  have h4 := h3.comp_neg (γ' := Ray.ofAngle 0) (S := pauli₃) (by simp)
    (by rw [dir_zero, Ray.dir_ofAngle_pi]) pauli₃_mul_self
  rw [show pauli₃ * !![0, -1; 1, 0] * pauli₃ = !![0, 1; -1, 0] by simp [pauli₃]] at h4
  have h5 := rayGauge_sqrtGauge (p := p₂) (s := s) h₂ (γ := Ray.ofAngle 0) (Ray.base_ofAngle 0)
    (by rw [dir_zero]; exact one_mem_slitPlane) (J := 1) N fun i j hij ↦ one_cases hij
  exact ⟨_, _, h4.tacBlock h5 (by simp [Matrix.det_fin_two]) (by simp)
    (e := fun z ↦ exp (l s * z)) (by fun_prop) fun z ↦ exp_ne_zero _⟩

/-- The negative axis. -/
theorem rayGauge_tacGauge_pi (h₁ : ∀ s z, HasDerivAt (p₁ s) (pz₁ s z) z)
    (h₂ : ∀ s z, HasDerivAt (p₂ s) (pz₂ s z) z) (N : ℝ) (s : ℂ) :
    ∃ Rr Rl, RayGauge (Ray.ofAngle π) (tacGauge p₁ p₂ l s)
      (tacBlock 1 !![0, -1; 1, 0]) 1 N Rr Rl := by
  obtain ⟨Rr, Rl, h3⟩ := rayGauge_sqrtGauge_pi h₂ N s
  have h5 := rayGauge_sqrtGauge (p := p₁) (s := s) h₁ (γ := Ray.ofAngle 0) (Ray.base_ofAngle 0)
    (by rw [dir_zero]; exact one_mem_slitPlane) (J := 1) N fun i j hij ↦ one_cases hij
  have h4 := h5.comp_neg (γ' := Ray.ofAngle π) (S := pauli₃) (by simp)
    (by rw [dir_zero, Ray.dir_ofAngle_pi, neg_neg]) pauli₃_mul_self
  rw [Matrix.mul_one, pauli₃_mul_self] at h4
  exact ⟨_, _, h4.tacBlock h3 (by simp) (by simp [Matrix.det_fin_two])
    (e := fun z ↦ exp (l s * z)) (by fun_prop) fun z ↦ exp_ne_zero _⟩

/-- A ray off the real axis, on which the jump is damped. -/
theorem rayGauge_tacGauge (h₁ : ∀ s z, HasDerivAt (p₁ s) (pz₁ s z) z)
    (h₂ : ∀ s z, HasDerivAt (p₂ s) (pz₂ s z) z) {γ : Ray} (h0 : γ.base = 0)
    (hs : γ.dir.im ≠ 0) {J : Matrix (Fin 4) (Fin 4) ℂ} (N : ℝ)
    (h : ∀ i j, (J - 1) i j ≠ 0 ∨ (J⁻¹ - 1) i j ≠ 0 →
      ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier),
        (tacPhase p₁ p₂ l i s w - tacPhase p₁ p₂ l j s w).re ≤ -‖w‖) :
    RayGauge γ (tacGauge p₁ p₂ l s) J 1 N (tacGauge p₁ p₂ l s) (tacGauge p₁ p₂ l s) := by
  have hsl := Ray.eventually_slitPlane h0 1 (Or.inr hs)
  let γ' : Ray := ⟨0, -γ.dir, by rw [norm_neg, γ.norm_dir]⟩
  have hsl' : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier), -w ∈ slitPlane := by
    have h1 := Ray.eventually_slitPlane (γ := γ') rfl 1 (Or.inr (by simpa [γ'] using hs))
    have h2 := tendsto_neg_strip (γ := γ') (γ' := γ) (by simp [γ', h0]) rfl (2 * 1) (S := univ)
      (S' := univ) fun _ _ ↦ mem_univ _
    simp only [inter_univ] at h2
    exact h2.eventually h1
  obtain ⟨h1, h2⟩ := isBigO_tacLeft
    (F := cobounded ℂ ⊓ 𝓟 (thickening (2 * 1) γ.carrier)) inf_le_left
  refine .of_isBigO (P := tacLeft) (φ := fun i w ↦ tacPhase p₁ p₂ l i s w) (b := 1 / 4) N
    (tacGauge_diag s) ?_ h1 h2 ?_ fun i j hij ↦ isBigO_exp_of_re_le inf_le_left (h i j hij) _
  · filter_upwards [hsl, hsl'] with w hw hw'
    exact ⟨(hasDerivAt_tacGauge h₁ h₂ hw hw').differentiableAt,
      det_tacGauge (slitPlane_ne_zero hw)⟩
  · filter_upwards [hsl] with w hw using det_tacLeft (slitPlane_ne_zero hw)

/-- The exponents at two values of the parameter differ by a bounded amount on bounded sets. -/
theorem exists_tacPhase_bound (h₁ : Continuous fun q : ℂ × ℂ ↦ p₁ q.1 q.2)
    (h₂ : Continuous fun q : ℂ × ℂ ↦ p₂ q.1 q.2) (hl : Continuous l) (s₀ : ℂ) (r : ℝ) :
    ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ i, ∀ z, ‖z‖ ≤ r →
      ‖tacPhase p₁ p₂ l i s z - tacPhase p₁ p₂ l i s₀ z‖ ≤ C := by
  have hK : IsCompact (closedBall s₀ 1 ×ˢ closedBall (0 : ℂ) r) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hb : ∀ {f : ℂ → ℂ → ℂ}, (Continuous fun q : ℂ × ℂ ↦ f q.1 q.2) →
      ∃ C, ∀ q ∈ closedBall s₀ 1 ×ˢ closedBall (0 : ℂ) r, ‖f q.1 q.2 - f s₀ q.2‖ ≤ C := fun hf ↦
    hK.exists_bound_of_continuousOn
      (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).continuousOn
  have hsq : ∀ {p : ℂ → ℂ → ℂ} {C : ℝ} {s z : ℂ}, ‖z‖ ≤ r → ‖p s z - p s₀ z‖ ≤ C →
      ‖sqrtPhase p s z - sqrtPhase p s₀ z‖ ≤ |r| ^ (1 / 2 : ℝ) * |C| := by
    intro p C s z hz hC
    have e : sqrtPhase p s z - sqrtPhase p s₀ z =
        z ^ ((1 / 2 : ℝ) : ℂ) * (p s z - p s₀ z) := by
      rw [sqrtPhase, sqrtPhase]; push_cast; ring
    rw [e, norm_mul, norm_cpow_real]
    gcongr
    · exact hz.trans (le_abs_self r)
    · exact hC.trans (le_abs_self C)
  obtain ⟨C₁, hC₁⟩ := hb h₁
  obtain ⟨C₂, hC₂⟩ := hb h₂
  obtain ⟨C₃, hC₃⟩ := hb (f := fun s z ↦ l s * z) (by fun_prop)
  refine ⟨|C₃| + |r| ^ (1 / 2 : ℝ) * (|C₁| + |C₂|), ?_⟩
  filter_upwards [closedBall_mem_nhds s₀ one_pos] with s hs i z hz
  have hz' : ‖-z‖ ≤ r := by rwa [norm_neg]
  have k₁ := hsq hz' (hC₁ (s, -z) ⟨hs, by simpa using hz⟩)
  have k₂ := hsq hz (hC₂ (s, z) ⟨hs, by simpa using hz⟩)
  have k₃ := (hC₃ (s, z) ⟨hs, by simpa using hz⟩).trans (le_abs_self C₃)
  simp only at k₃
  have k₀ : 0 ≤ |r| ^ (1 / 2 : ℝ) := by positivity
  have k₄ := mul_nonneg k₀ (abs_nonneg C₁)
  have k₅ := mul_nonneg k₀ (abs_nonneg C₂)
  rw [mul_add]
  fin_cases i
  · change ‖l s * z - sqrtPhase p₁ s (-z) - (l s₀ * z - sqrtPhase p₁ s₀ (-z))‖ ≤ _
    rw [sub_sub_sub_comm]
    linarith [norm_sub_le (l s * z - l s₀ * z) (sqrtPhase p₁ s (-z) - sqrtPhase p₁ s₀ (-z))]
  · change ‖-(l s * z) - sqrtPhase p₂ s z - (-(l s₀ * z) - sqrtPhase p₂ s₀ z)‖ ≤ _
    rw [show -(l s * z) - sqrtPhase p₂ s z - (-(l s₀ * z) - sqrtPhase p₂ s₀ z) =
      -((l s * z - l s₀ * z) + (sqrtPhase p₂ s z - sqrtPhase p₂ s₀ z)) by ring, norm_neg]
    linarith [norm_add_le (l s * z - l s₀ * z) (sqrtPhase p₂ s z - sqrtPhase p₂ s₀ z)]
  · change ‖l s * z + sqrtPhase p₁ s (-z) - (l s₀ * z + sqrtPhase p₁ s₀ (-z))‖ ≤ _
    rw [add_sub_add_comm]
    linarith [norm_add_le (l s * z - l s₀ * z) (sqrtPhase p₁ s (-z) - sqrtPhase p₁ s₀ (-z))]
  · change ‖-(l s * z) + sqrtPhase p₂ s z - (-(l s₀ * z) + sqrtPhase p₂ s₀ z)‖ ≤ _
    rw [show -(l s * z) + sqrtPhase p₂ s z - (-(l s₀ * z) + sqrtPhase p₂ s₀ z) =
      (sqrtPhase p₂ s z - sqrtPhase p₂ s₀ z) - (l s * z - l s₀ * z) by ring]
    linarith [norm_sub_le (sqrtPhase p₂ s z - sqrtPhase p₂ s₀ z) (l s * z - l s₀ * z)]

end RiemannHilbert
