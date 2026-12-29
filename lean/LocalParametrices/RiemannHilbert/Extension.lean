module

public import LocalParametrices.RiemannHilbert.Sectors
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Solutions with constant jumps: extension across the rays and derivatives

Let `Ψ` have constant jump matrices of determinant one. Then `Ψ` continues analytically across every
ray, and this gives control of the derivative of `Ψ` up to the contour.

* `JumpData.exists_extension`: the continuation across a ray.
* `JumpData.Separated`, `JumpData.separated_of_base_zero`: far away, a disc of fixed
  radius meets at most one ray.
* `RayGauge`: the right factor `R` at infinity, continued across a ray from both sides.
* `isBigO_deriv_of_gauge`: an expansion of `Ψ R⁻¹` at infinity may be differentiated.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

namespace Ray

variable (γ : Ray)

theorem isOpen_left : IsOpen γ.left := isOpen_lt continuous_const (by fun_prop)

theorem isOpen_right : IsOpen γ.right := isOpen_lt (by fun_prop) continuous_const

theorem notMem_left_of_mem_right {γ : Ray} {z : ℂ} (h : z ∈ γ.right) : z ∉ γ.left :=
  fun h' ↦ lt_asymm (show ((z - γ.base) * conj γ.dir).im < 0 from h) h'

private theorem shift (z : ℂ) (t : ℝ) : ((z + t * (I * γ.dir) - γ.base) * conj γ.dir).im =
    ((z - γ.base) * conj γ.dir).im + t := by
  have : (z + t * (I * γ.dir) - γ.base) * conj γ.dir =
      (z - γ.base) * conj γ.dir + t * I * (γ.dir * conj γ.dir) := by ring
  rw [this, γ.dir_mul_conj]; simp

private theorem tendsto_shift (z : ℂ) :
    Tendsto (fun t : ℝ ↦ z + t * (I * γ.dir)) (𝓝 0) (𝓝 z) := by
  have : Continuous fun t : ℝ ↦ z + t * (I * γ.dir) := by fun_prop
  simpa using this.tendsto 0

theorem mem_closure_left {γ : Ray} {z : ℂ} (hz : z ∈ γ.carrier) : z ∈ closure γ.left := by
  refine mem_closure_of_tendsto ((γ.tendsto_shift z).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < _
  rw [γ.shift, (γ.mem_carrier_iff.1 hz).2, zero_add]; exact ht

theorem mem_closure_right {γ : Ray} {z : ℂ} (hz : z ∈ γ.carrier) : z ∈ closure γ.right := by
  refine mem_closure_of_tendsto ((γ.tendsto_shift z).mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change _ < 0
  rw [γ.shift, (γ.mem_carrier_iff.1 hz).2, zero_add]; exact ht

end Ray

variable {n ι : Type*} [Fintype n] [DecidableEq n]

theorem _root_.DifferentiableAt.matrix_inv_of_ne {F : ℂ → Matrix n n ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ F z) (h1 : (F z).det ≠ 0) : DifferentiableAt ℂ (fun w ↦ (F w)⁻¹) z := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact ((ModelRHP.differentiable_det _).comp z h |>.inv h1).smul
    ((ModelRHP.differentiable_adjugate _).comp z h)

theorem _root_.DifferentiableAt.matrix_inv {F : ℂ → Matrix n n ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ F z) (h1 : ∀ᶠ w in 𝓝 z, (F w).det = 1) :
    DifferentiableAt ℂ (fun w ↦ (F w)⁻¹) z := by
  refine ((ModelRHP.differentiable_adjugate _).comp z h).congr_of_eventuallyEq ?_
  filter_upwards [h1] with w hw
  simp [Matrix.inv_def, hw]

namespace JumpData

variable {D : JumpData n ι} {Ψ : ℂ → Matrix n n ℂ}

/-- The jump matrices are constant along each ray between two base points, with determinant one. Far
out on the ray `k`, the jump matrix is `J k`. For most model problems, `D.jump k z = J k` for all
`z`. -/
structure IsPiecewiseConst (D : JumpData n ι) (J : ι → Matrix n n ℂ) : Prop where
  eventually_eq : ∀ k, ∀ z ∈ (D.ray k).carrier, z ∉ D.basePoints →
    ∀ᶠ w in 𝓝 z, w ∈ (D.ray k).carrier → D.jump k w = D.jump k z
  infinity : ∀ k, ∀ᶠ w in cobounded ℂ, w ∈ (D.ray k).carrier → D.jump k w = J k
  det_jump : ∀ k z, (D.jump k z).det = 1
  det_infinity : ∀ k, (J k).det = 1

theorem IsPiecewiseConst.of_const {J : ι → Matrix n n ℂ} (hJ : ∀ k z, D.jump k z = J k)
    (hJ1 : ∀ k, (J k).det = 1) : D.IsPiecewiseConst J where
  eventually_eq k _ _ _ := .of_forall fun _ _ ↦ by rw [hJ, hJ]
  infinity k := .of_forall fun _ _ ↦ hJ k _
  det_jump k z := by rw [hJ, hJ1]
  det_infinity := hJ1

/-- **Continuation across a ray.** If the jump on the ray `k` is constant in `B`, then near the ray
`Ψ` is given by one holomorphic function `G` on the right and by `G J` on the left. -/
theorem exists_extension {k : ι} {J : Matrix n n ℂ} {B : Set ℂ}
    (hJ : ∀ z ∈ B ∩ (D.ray k).carrier, D.jump k z = J) (hJ1 : J.det = 1)
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ) (hBo : IsOpen B)
    (hBb : ∀ z ∈ B, z ∉ D.basePoints)
    (hB : B ⊆ (D.ray k).left ∪ (D.ray k).right ∪ (D.ray k).carrier)
    (hBΓ : B ∩ D.contour ⊆ (D.ray k).carrier) :
    ∃ G : ℂ → Matrix n n ℂ, DifferentiableOn ℂ G B ∧ (∀ w ∈ B ∩ (D.ray k).right, Ψ w = G w) ∧
      ∀ w ∈ B ∩ (D.ray k).left, Ψ w = G w * J := by
  classical
  set γ := D.ray k
  have hJu : IsUnit J.det := by rw [hJ1]; exact isUnit_one
  set s := γ.left ∪ γ.right
  have hso : IsOpen s := γ.isOpen_left.union γ.isOpen_right
  have hsc : ∀ w ∈ B ∩ s, w ∈ D.contourᶜ := by
    intro w hw hwΓ
    have h1 := (γ.mem_carrier_iff.1 (hBΓ ⟨hw.1, hwΓ⟩)).2
    rcases hw.2 with h | h
    · exact (show 0 < ((w - γ.base) * conj γ.dir).im from h).ne' h1
    · exact (show ((w - γ.base) * conj γ.dir).im < 0 from h).ne h1
  set G₀ : ℂ → Matrix n n ℂ := fun w ↦ if w ∈ γ.left then Ψ w * J⁻¹ else Ψ w with hG₀
  have hΓo : ∀ w ∈ B ∩ s, DifferentiableAt ℂ Ψ w := by
    intro w hw
    refine DifferentiableWithinAt.differentiableAt ((hd w (hsc w hw)).mono fun x hx ↦ hsc x hx)
      ((hBo.inter hso).mem_nhds hw)
  have hG₀d : ∀ w ∈ B ∩ s, DifferentiableAt ℂ G₀ w := by
    intro w hw
    rcases hw.2 with h | h
    · refine ((hΓo w hw).mul_const J⁻¹).congr_of_eventuallyEq ?_
      filter_upwards [γ.isOpen_left.mem_nhds h] with x hx
      exact ite_eq_left hx
    · refine (hΓo w hw).congr_of_eventuallyEq ?_
      filter_upwards [γ.isOpen_right.mem_nhds h] with x hx
      simp [hG₀, Ray.notMem_left_of_mem_right hx]
  have hBs : B ⊆ closure s := by
    intro w hw
    rcases hB hw with h | h
    · exact subset_closure h
    · exact closure_mono subset_union_left (Ray.mem_closure_left h)
  have hlim : ∀ w ∈ B, ∃ y, Tendsto G₀ (𝓝[s] w) (𝓝 y) := by
    intro w hw
    rcases hB hw with h | h
    · exact ⟨_, (hG₀d w ⟨hw, h⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    · obtain ⟨A, hA, hA'⟩ := hj k w h (hBb w hw)
      refine ⟨A, ?_⟩
      rw [nhdsWithin_union]
      refine Tendsto.sup ?_ ?_
      · have h1 := Tendsto.mul_const J⁻¹ hA'
        rw [hJ w ⟨hw, h⟩, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJu, Matrix.mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (ite_eq_left hx).symm
      · refine Tendsto.congr' ?_ hA
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [hG₀, Ray.notMem_left_of_mem_right hx]
  have hG : ∀ w ∈ B ∩ s, extendFrom s G₀ w = G₀ w := by
    intro w hw
    exact extendFrom_eq (hBs hw.1)
      ((hG₀d w hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨extendFrom s G₀, ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · refine differentiableOn_of_continuousOn_of_line hBo γ.dir_ne_zero (p := γ.base)
      (continuousOn_extendFrom hBs hlim) fun w hw hne ↦ ?_
    have hws : w ∈ B ∩ s := ⟨hw, (lt_or_gt_of_ne hne).symm⟩
    refine (hG₀d w hws).congr_of_eventuallyEq ?_
    filter_upwards [(hBo.inter hso).mem_nhds hws] with x hx using hG x hx
  · rw [hG w ⟨hw.1, Or.inr hw.2⟩]
    simp [hG₀, Ray.notMem_left_of_mem_right hw.2]
  · rw [hG w ⟨hw.1, Or.inl hw.2⟩]
    simp only [hG₀, hw.2, ite_true]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJu, Matrix.mul_one]

/-- Far away, a disc of radius `ρ` meets at most one ray, and then not the line behind it. -/
def Separated (D : JumpData n ι) (ρ : ℝ) : Prop :=
  ∀ᶠ z in cobounded ℂ, ball z ρ ⊆ D.contourᶜ ∨
    ∃ k, ball z ρ ∩ D.contour ⊆ (D.ray k).carrier ∧ (ball z ρ ∩ (D.ray k).carrier).Nonempty ∧
      ball z ρ ⊆ (D.ray k).left ∪ (D.ray k).right ∪ (D.ray k).carrier

omit [Fintype n] [DecidableEq n] in
/-- Disjoint rays which start at the origin are separated. -/
theorem separated_of_base_zero [Finite ι] (h0 : ∀ k, (D.ray k).base = 0)
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier) (ρ : ℝ) :
    D.Separated ρ := by
  -- the distance between the directions
  have hc : ∀ p : ι × ι, p.1 ≠ p.2 → ∃ c > 0, ∀ y ∈ (D.ray p.2).closedCarrier,
      c ≤ dist (D.ray p.1).dir y := by
    intro p hp
    have h1 : (D.ray p.1).dir ∉ (D.ray p.2).closedCarrier := by
      rw [Ray.closedCarrier_eq, mem_insert_iff, h0, not_or]
      refine ⟨(D.ray p.1).dir_ne_zero, fun h ↦ (hdisj hp).le_bot ⟨?_, h⟩⟩
      exact ⟨1, one_pos, by rw [h0]; simp⟩
    have hne : ((D.ray p.2).closedCarrier).Nonempty := ⟨0, by simp [Ray.closedCarrier, h0]⟩
    refine ⟨infDist (D.ray p.1).dir (D.ray p.2).closedCarrier,
      ((Ray.isClosed_closedCarrier _).notMem_iff_infDist_pos hne).1 h1, fun y hy ↦
      infDist_le_dist_of_mem hy⟩
  obtain ⟨c, hc0, hcall⟩ : ∃ c > 0, ∀ p : ι × ι, p.1 ≠ p.2 → ∀ y ∈ (D.ray p.2).closedCarrier,
      c ≤ dist (D.ray p.1).dir y := by
    have h1 : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ p : ι × ι, p.1 ≠ p.2 → ∀ y ∈ (D.ray p.2).closedCarrier,
        c ≤ dist (D.ray p.1).dir y := by
      refine eventually_all.2 fun p ↦ ?_
      by_cases hp : p.1 = p.2
      · exact .of_forall fun c h ↦ absurd hp h
      · obtain ⟨c, h2, h3⟩ := hc p hp
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h2)] with x hx _ y hy
        exact (le_of_lt hx).trans (h3 y hy)
    obtain ⟨c, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨c, h3, h2⟩
  have hsc : ∀ j k, j ≠ k → ∀ x ∈ (D.ray j).carrier, ∀ y ∈ (D.ray k).closedCarrier,
      c * ‖x‖ ≤ dist x y := by
    rintro j k hjk x ⟨r, hr, rfl⟩ y hy
    have h1 := hcall (j, k) hjk ((r : ℂ)⁻¹ * y) (by
      have e : ((r : ℂ)⁻¹ * y - (D.ray k).base) * conj (D.ray k).dir =
          ((r⁻¹ : ℝ) : ℂ) * ((y - (D.ray k).base) * conj (D.ray k).dir) := by
        rw [h0]; push_cast; ring
      constructor
      · rw [e, re_ofReal_mul]; exact mul_nonneg (by positivity) hy.1
      · rw [e, im_ofReal_mul, hy.2, mul_zero])
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h2 : dist ((D.ray j).base + r * (D.ray j).dir) y =
        r * dist (D.ray j).dir ((r : ℂ)⁻¹ * y) := by
      have e : (r : ℂ) * (D.ray j).dir - y = r * ((D.ray j).dir - (r : ℂ)⁻¹ * y) := by field_simp
      rw [h0, zero_add, dist_eq_norm, dist_eq_norm, e, norm_mul, norm_real,
        Real.norm_of_nonneg hr.le]
    rw [h2, h0, zero_add, norm_mul, (D.ray j).norm_dir, mul_one, norm_real,
      Real.norm_of_nonneg hr.le, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 hr.le
  have hbase : ∀ k, (D.ray k).base ∈ (D.ray k).closedCarrier := fun k ↦ by simp [Ray.closedCarrier]
  have h1 : ∀ᶠ z : ℂ in cobounded ℂ, 4 * ρ + 1 + (2 * ρ) / c ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually_ge_atTop _
  filter_upwards [h1] with z hz
  by_cases hρ : ρ ≤ 0
  · left; rw [ball_eq_empty.2 hρ]; exact empty_subset _
  push Not at hρ
  have h2 : 0 ≤ 2 * ρ / c := by positivity
  by_cases hB : ball z ρ ⊆ D.contourᶜ
  · exact Or.inl hB
  right
  obtain ⟨x, hx, hxΓ⟩ := not_subset.1 hB
  have hxn : ∀ w ∈ ball z ρ, ρ + 1 + 2 * ρ / c ≤ ‖w‖ := by
    intro w hw
    have h3 := norm_sub_norm_le z w
    rw [← dist_eq_norm, dist_comm] at h3
    linarith [mem_ball.1 hw]
  have hcar : ∀ w ∈ ball z ρ, w ∈ D.contour → ∃ k, w ∈ (D.ray k).carrier := by
    intro w hw hwΓ
    obtain ⟨k, hk⟩ := mem_iUnion.1 hwΓ
    rw [Ray.closedCarrier_eq, h0] at hk
    rcases hk with rfl | hk
    · have := hxn 0 hw
      rw [norm_zero] at this; linarith
    · exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hcar x hx (not_notMem.1 hxΓ)
  refine ⟨k, fun w hw ↦ ?_, ⟨x, hx, hk⟩, fun w hw ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hcar w hw.1 hw.2
    by_contra hne
    have hjk : j ≠ k := by rintro rfl; exact hne hj
    have h3 := hsc j k hjk w hj x (by rw [Ray.closedCarrier_eq]; exact mem_insert_of_mem _ hk)
    have h4 : dist w x < 2 * ρ := by
      have := dist_triangle_right w x z
      linarith [mem_ball.1 hw.1, mem_ball.1 hx]
    have h5 := mul_le_mul_of_nonneg_left (hxn w hw.1) hc0.le
    have h6 : c * (ρ + 1 + 2 * ρ / c) = c * (ρ + 1) + 2 * ρ := by field_simp
    nlinarith
  · by_contra hne
    simp only [mem_union, not_or] at hne
    obtain ⟨⟨h3, h4⟩, h5⟩ := hne
    have him : ((w - (D.ray k).base) * conj (D.ray k).dir).im = 0 :=
      le_antisymm (not_lt.1 h3) (not_lt.1 h4)
    have hre : ((w - (D.ray k).base) * conj (D.ray k).dir).re ≤ 0 := by
      by_contra h6; exact h5 ((Ray.mem_carrier_iff _).2 ⟨not_le.1 h6, him⟩)
    have hx1 := (Ray.mem_carrier_iff _).1 hk
    -- rotated coordinates
    have h7 : ‖x‖ ≤ dist x w := by
      have e1 : ‖x‖ = ((x - (D.ray k).base) * conj (D.ray k).dir).re := by
        have e2 : ‖(x - (D.ray k).base) * conj (D.ray k).dir‖ = ‖x‖ := by
          rw [norm_mul, norm_conj, (D.ray k).norm_dir, mul_one, h0, sub_zero]
        rw [← e2, ← abs_of_pos hx1.1, abs_re_eq_norm.2 hx1.2]
      have e3 : dist x w = ‖(x - (D.ray k).base) * conj (D.ray k).dir -
          (w - (D.ray k).base) * conj (D.ray k).dir‖ := by
        rw [← sub_mul, sub_sub_sub_cancel_right, norm_mul, norm_conj, (D.ray k).norm_dir, mul_one,
          dist_eq_norm]
      rw [e1, e3]
      refine le_trans ?_ (re_le_norm _)
      rw [sub_re]; linarith
    have h8 : dist x w < 2 * ρ := by
      have := dist_triangle_right x w z
      linarith [mem_ball.1 hw, mem_ball.1 hx]
    have h9 : ‖z‖ ≤ ‖x‖ + ρ := by
      have h3 := norm_sub_norm_le z x
      rw [← dist_eq_norm, dist_comm] at h3
      linarith [mem_ball.1 hx]
    linarith

omit [Fintype n] [DecidableEq n] in
/-- Rays with different directions are separated, wherever they start. -/
theorem separated_of_dir [Finite ι] (hdir : Function.Injective fun k ↦ (D.ray k).dir) (ρ : ℝ) :
    D.Separated ρ := by
  -- the same rays, moved to the origin
  let D₀ : JumpData n ι := ⟨fun k ↦ ⟨0, (D.ray k).dir, (D.ray k).norm_dir⟩, D.jump⟩
  have hdisj : Pairwise fun j k ↦ Disjoint (D₀.ray j).carrier (D₀.ray k).carrier := by
    intro j k hjk
    refine disjoint_left.2 ?_
    rintro _ ⟨r, hr, rfl⟩ ⟨t, ht, h⟩
    have h1 : (r : ℂ) * (D.ray j).dir = t * (D.ray k).dir := by simpa [D₀] using h
    have h2 : r = t := by
      have := congrArg norm h1
      rwa [norm_mul, norm_mul, (D.ray j).norm_dir, (D.ray k).norm_dir, mul_one, mul_one, norm_real,
        norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg ht.le] at this
    rw [h2] at h1
    exact hjk (hdir (mul_left_cancel₀ (by exact_mod_cast ht.ne') h1))
  obtain ⟨M, hM⟩ : ∃ M, ∀ k, ‖(D.ray k).base‖ ≤ M := by
    obtain ⟨M, hM⟩ := (finite_range fun k ↦ ‖(D.ray k).base‖).bddAbove
    exact ⟨M, fun k ↦ hM ⟨k, rfl⟩⟩
  have hball : ∀ {z w : ℂ} (k), w ∈ ball z ρ → w - (D.ray k).base ∈ ball z (ρ + M) := by
    intro z w k hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have := norm_sub_le (w - z) (D.ray k).base
    rw [show w - (D.ray k).base - z = w - z - (D.ray k).base by ring]
    linarith [hM k]
  have hcl : ∀ {w : ℂ} (k), w ∈ (D.ray k).closedCarrier →
      w - (D.ray k).base ∈ (D₀.ray k).closedCarrier := fun k hw ↦ by
    simpa [D₀, Ray.closedCarrier] using hw
  have hca : ∀ {w : ℂ} (k), w - (D.ray k).base ∈ (D₀.ray k).carrier → w ∈ (D.ray k).carrier :=
    fun k hw ↦ by rw [Ray.mem_carrier_iff] at hw ⊢; simpa [D₀] using hw
  filter_upwards [separated_of_base_zero (D := D₀) (fun _ ↦ rfl) hdisj (ρ + M)] with z hz
  rcases hz with hz | ⟨k, h1, -, h3⟩
  · refine Or.inl fun w hw hwΓ ↦ ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hwΓ
    exact hz (hball j hw) (mem_iUnion.2 ⟨j, hcl j hj⟩)
  · have key : ∀ w ∈ ball z ρ ∩ D.contour, w ∈ (D.ray k).carrier := by
      intro w hw
      obtain ⟨j, hj⟩ := mem_iUnion.1 hw.2
      have h4 := h1 ⟨hball j hw.1, mem_iUnion.2 ⟨j, hcl j hj⟩⟩
      have h5 := hcl j hj
      rw [Ray.closedCarrier_eq] at h5
      rcases h5 with h5 | h5
      · rw [h5] at h4; exact absurd h4 (D₀.ray k).base_notMem_carrier
      · by_cases hjk : j = k
        · subst hjk; exact hca j h5
        · exact absurd h4 (disjoint_left.1 (hdisj hjk) h5)
    by_cases hB : ball z ρ ⊆ D.contourᶜ
    · exact Or.inl hB
    obtain ⟨x, hx, hxΓ⟩ := not_subset.1 hB
    refine Or.inr ⟨k, key, ⟨x, hx, key x ⟨hx, not_notMem.1 hxΓ⟩⟩, fun w hw ↦ ?_⟩
    rcases h3 (hball k hw) with (h | h) | h
    · exact Or.inl (Or.inl (by simpa [D₀, Ray.left] using h))
    · exact Or.inl (Or.inr (by simpa [D₀, Ray.right] using h))
    · exact Or.inr (hca k h)

end JumpData

/-! ### Differentiating an expansion at infinity -/

/-- The right factor `R` of the behaviour at infinity near a ray `γ` with constant jump `J`. The
functions `Rr` and `Rl` continue `R` across the ray, from the right and from the left. On the other
side they agree with `R` and the jump up to an error `O(|w| ^ (-m))`. For a jump which is
exponentially close to one after conjugation, `Rr = Rl = R`; if `R₊ = R₋ J` holds exactly, then
`Rl = Rr J`. -/
structure RayGauge (γ : Ray) (R : ℂ → Matrix n n ℂ) (J : Matrix n n ℂ) (ρ m : ℝ)
    (Rr Rl : ℂ → Matrix n n ℂ) : Prop where
  right_diff : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier),
    DifferentiableAt ℂ Rr w ∧ (Rr w).det = 1
  left_diff : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier),
    DifferentiableAt ℂ Rl w ∧ (Rl w).det = 1
  right_eq : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier), w ∈ γ.right → Rr w = R w
  left_eq : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier), w ∈ γ.left → Rl w = R w
  right_jump : (fun w ↦ R w * J⁻¹ * (Rr w)⁻¹ - 1)
    =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier ∩ γ.left)] fun w ↦ ‖w‖ ^ (-m)
  left_jump : (fun w ↦ R w * J * (Rl w)⁻¹ - 1)
    =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier ∩ γ.right)] fun w ↦ ‖w‖ ^ (-m)

/-- If `R` is entire, its gauge condition says that the conjugated jumps are close to one. -/
theorem RayGauge.of_differentiable {γ : Ray} {R : ℂ → Matrix n n ℂ} {J : Matrix n n ℂ} {ρ m : ℝ}
    (hR : Differentiable ℂ R) (h1 : ∀ z, (R z).det = 1)
    (hr : (fun w ↦ R w * J⁻¹ * (R w)⁻¹ - 1)
      =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)] fun w ↦ ‖w‖ ^ (-m))
    (hl : (fun w ↦ R w * J * (R w)⁻¹ - 1)
      =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier)] fun w ↦ ‖w‖ ^ (-m)) :
    RayGauge γ R J ρ m R R where
  right_diff := .of_forall fun w ↦ ⟨hR w, h1 w⟩
  left_diff := .of_forall fun w ↦ ⟨hR w, h1 w⟩
  right_eq := .of_forall fun _ _ ↦ rfl
  left_eq := .of_forall fun _ _ ↦ rfl
  right_jump := hr.mono (inf_le_inf_left _ (principal_mono.2 inter_subset_left))
  left_jump := hl.mono (inf_le_inf_left _ (principal_mono.2 inter_subset_left))

/-- Far out in a strip around a ray from the origin, `w = q * dir` with large real part of `q` and
bounded imaginary part. -/
theorem Ray.eventually_strip {γ : Ray} (h0 : γ.base = 0) (ρ M : ℝ) :
    ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (thickening (2 * ρ) γ.carrier), M ≤ (w * conj γ.dir).re ∧
      |(w * conj γ.dir).im| ≤ 2 * ρ ∧ w = γ.dir * (w * conj γ.dir) := by
  refine eventually_inf_principal.2 ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (M + 4 * ρ)] with w hw hws
  obtain ⟨x, ⟨r, hr, hx⟩, hxw⟩ := mem_thickening_iff.1 hws
  rw [h0, zero_add] at hx
  have h1 : w * conj γ.dir - r = (w - x) * conj γ.dir := by
    rw [hx]; linear_combination (r : ℂ) * γ.dir_mul_conj
  have h2 : ‖w * conj γ.dir - r‖ < 2 * ρ := by
    rw [h1, norm_mul, norm_conj, γ.norm_dir, mul_one, ← dist_eq_norm]; exact hxw
  have h3 : ‖w‖ ≤ r + 2 * ρ := by
    have h4 : ‖x‖ = r := by rw [hx, norm_mul, γ.norm_dir, mul_one, norm_real,
      Real.norm_of_nonneg hr.le]
    have h5 := norm_sub_norm_le w x
    rw [← dist_eq_norm] at h5
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have := (abs_le.1 ((abs_re_le_norm _).trans h2.le)).1
    simp only [sub_re, ofReal_re] at this
    linarith
  · have := (abs_im_le_norm _).trans h2.le
    simpa using this
  · linear_combination (-w) * γ.dir_mul_conj

/-- Exponentials which decay are smaller than any power. -/
theorem isBigO_exp_of_re_le {f : ℂ → ℂ} {l : Filter ℂ} (hl : l ≤ cobounded ℂ)
    (h : ∀ᶠ w in l, (f w).re ≤ -‖w‖) (m : ℝ) : (fun w ↦ exp (f w)) =O[l] fun w ↦ ‖w‖ ^ m := by
  have h1 := ((isLittleO_exp_neg_mul_rpow_atTop one_pos m).comp_tendsto
    (tendsto_norm_cobounded_atTop.mono_left hl)).isBigO
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) h1
  filter_upwards [h] with w hw
  rw [norm_exp, one_mul, Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul,
    one_mul]
  exact Real.exp_le_exp.2 hw

/-- Cauchy's estimate in a disc, from a bound on a dense set. -/
private theorem norm_deriv_le_of_dense {N : ℂ → Matrix n n ℂ} {z : ℂ} {ρ c : ℝ} (hρ : 0 < ρ)
    {s : Set ℂ} (hs : Dense s) (hN : DifferentiableOn ℂ N (ball z ρ))
    (hb : ∀ w ∈ ball z ρ ∩ s, ‖N w‖ ≤ c) : ‖deriv N z‖ ≤ 2 * c / ρ := by
  have h1 : ∀ w ∈ ball z ρ, ‖N w‖ ≤ c := by
    intro w hw
    have h2 : w ∈ closure (ball z ρ ∩ s) := hs.open_subset_closure_inter isOpen_ball hw
    have hne : (𝓝[ball z ρ ∩ s] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
    have h3 := (hN.differentiableAt (isOpen_ball.mem_nhds hw)).continuousAt
    refine le_of_tendsto (x := 𝓝[ball z ρ ∩ s] w)
      (h3.tendsto.mono_left nhdsWithin_le_nhds).norm ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using hb x hx
  have hsub : closedBall z (ρ / 2) ⊆ ball z ρ := closedBall_subset_ball (by linarith)
  have h4 := norm_deriv_le_of_forall_mem_sphere_norm_le (R := ρ / 2) (C := c) (by positivity)
    (hN.diffContOnCl_ball hsub) fun w hw ↦ h1 w (hsub (sphere_subset_closedBall hw))
  refine h4.trans (le_of_eq ?_)
  field_simp

private theorem norm_other_side_le {F E K : Matrix n n ℂ} {a b c p : ℝ} (hF : ‖F‖ ≤ a * p)
    (hE : ‖E‖ ≤ b) (hK : ‖K‖ ≤ c * p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp1 : p ≤ 1) : ‖(F + E) * (1 + K) - E‖ ≤ (a + (a + b) * c) * p := by
  have h1 : (F + E) * (1 + K) - E = F + (F + E) * K := by
    rw [Matrix.mul_add, Matrix.mul_one]; abel
  rw [h1]
  have h2 : ‖F + E‖ ≤ a + b := (norm_add_le _ _).trans (by nlinarith)
  calc _ ≤ ‖F‖ + ‖F + E‖ * ‖K‖ := (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ a * p + (a + b) * (c * p) := by gcongr
    _ = _ := by ring

/-- **Differentiating an expansion.** Let `Ψ` have constant jumps. If `Ψ R⁻¹ = E + O(|z| ^ (-m))` at
infinity, uniformly off the contour, then `(Ψ R⁻¹)' = E' + O(|z| ^ (-m))` there. -/
theorem isBigO_deriv_of_gauge [Finite ι] {D : JumpData n ι} {Ψ R E : ℂ → Matrix n n ℂ}
    {J : ι → Matrix n n ℂ} {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 ≤ m)
    (hdisj : Pairwise fun j k ↦ Disjoint (D.ray j).carrier (D.ray k).carrier)
    (hJ : D.IsPiecewiseConst J)
    (hd : DifferentiableOn ℂ Ψ D.contourᶜ) (hj : D.HasJump Ψ) (hsep : D.Separated ρ)
    (hg : ∀ k, ∃ Rr Rl, RayGauge (D.ray k) R (J k) ρ m Rr Rl)
    (hR : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 D.contourᶜ, DifferentiableAt ℂ R z ∧ (R z).det = 1)
    (hE : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ E z) (hE1 : E =O[cobounded ℂ] fun _ ↦ (1 : ℝ))
    (hF : (fun z ↦ Ψ z * (R z)⁻¹ - E z) =O[cobounded ℂ ⊓ 𝓟 D.contourᶜ] fun z ↦ ‖z‖ ^ (-m)) :
    (fun z ↦ deriv (fun w ↦ Ψ w * (R w)⁻¹) z - deriv E z)
      =O[cobounded ℂ ⊓ 𝓟 D.contourᶜ] fun z ↦ ‖z‖ ^ (-m) := by
  have hJ1 := hJ.det_infinity
  have hdense : Dense D.contourᶜ := (D.isPiecewiseLinear hdisj).dense_compl
  have hΓo : IsOpen D.contourᶜ := (D.isPiecewiseLinear hdisj).isClosed.isOpen_compl
  choose Rr Rl hg using hg
  obtain ⟨a, ha, h1⟩ := hF.exists_nonneg
  obtain ⟨b, hb, h2⟩ := hE1.exists_nonneg
  have h3 := fun k ↦ (hg k).right_jump.exists_nonneg
  have h4 := fun k ↦ (hg k).left_jump.exists_nonneg
  choose c hc h3 using h3
  choose c' hc' h4 using h4
  have : Fintype ι := Fintype.ofFinite ι
  set K := ∑ k, (c k + c' k)
  have hcK : ∀ k, c k ≤ K ∧ c' k ≤ K := fun k ↦ by
    have := Finset.single_le_sum (f := fun k ↦ c k + c' k)
      (fun i _ ↦ add_nonneg (hc i) (hc' i)) (Finset.mem_univ k)
    constructor <;> linarith [hc k, hc' k]
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ ↦ add_nonneg (hc k) (hc' k)
  -- everything holds outside a large disc
  have hall : ∀ᶠ w : ℂ in cobounded ℂ, 1 ≤ ‖w‖ ∧ DifferentiableAt ℂ E w ∧ ‖E w‖ ≤ b ∧
      (w ∈ D.contourᶜ → DifferentiableAt ℂ R w ∧ (R w).det = 1 ∧
        ‖Ψ w * (R w)⁻¹ - E w‖ ≤ a * ‖w‖ ^ (-m)) ∧
      (∀ k, w ∈ (D.ray k).carrier → D.jump k w = J k) ∧ w ∉ D.basePoints ∧
      ∀ k, w ∈ thickening (2 * ρ) (D.ray k).carrier →
        (DifferentiableAt ℂ (Rr k) w ∧ (Rr k w).det = 1) ∧
        (DifferentiableAt ℂ (Rl k) w ∧ (Rl k w).det = 1) ∧
        (w ∈ (D.ray k).right → Rr k w = R w) ∧ (w ∈ (D.ray k).left → Rl k w = R w) ∧
        (w ∈ (D.ray k).left → ‖R w * (J k)⁻¹ * (Rr k w)⁻¹ - 1‖ ≤ K * ‖w‖ ^ (-m)) ∧
        (w ∈ (D.ray k).right → ‖R w * J k * (Rl k w)⁻¹ - 1‖ ≤ K * ‖w‖ ^ (-m)) := by
    have e1 := h1.bound
    have e2 := h2.bound
    have e3 := eventually_all.2 fun k ↦ eventually_inf_principal.1 (hg k).right_diff
    have e4 := eventually_all.2 fun k ↦ eventually_inf_principal.1 (hg k).left_diff
    have e5 := eventually_all.2 fun k ↦ eventually_inf_principal.1 (hg k).right_eq
    have e6 := eventually_all.2 fun k ↦ eventually_inf_principal.1 (hg k).left_eq
    have e7 := eventually_all.2 fun k ↦ eventually_inf_principal.1 (h3 k).bound
    have e8 := eventually_all.2 fun k ↦ eventually_inf_principal.1 (h4 k).bound
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1, hE, e2,
      eventually_inf_principal.1 e1, eventually_inf_principal.1 hR,
      eventually_all.2 hJ.infinity,
      (show ∀ᶠ w in cobounded ℂ, w ∉ D.basePoints from (finite_range _).isBounded),
      e3, e4, e5, e6, e7, e8]
      with w i1 i2 i3 i4 i5 i0 i0' i6 i7 i8 i9 i10 i11
    have hp : ‖‖w‖ ^ (-m)‖ = ‖w‖ ^ (-m) := Real.norm_of_nonneg (by positivity)
    simp only [hp] at i4 i10 i11
    refine ⟨i1, i2, by simpa using i3, fun hw ↦ ⟨(i5 hw).1, (i5 hw).2, i4 hw⟩, i0, i0', fun k hk ↦
      ⟨i6 k hk, i7 k hk, i8 k hk, i9 k hk, fun hl ↦ (i10 k ⟨hk, hl⟩).trans ?_,
        fun hr ↦ (i11 k ⟨hk, hr⟩).trans ?_⟩⟩
    · gcongr; exact (hcK k).1
    · gcongr; exact (hcK k).2
  obtain ⟨X, -, hX⟩ := (hasBasis_cobounded_norm).eventually_iff.1 hall
  refine IsBigO.of_bound (2 * ((a + (a + b) * K) * 2 ^ m) / ρ) (eventually_inf_principal.2 ?_)
  filter_upwards [hsep, tendsto_norm_cobounded_atTop.eventually_ge_atTop (|X| + 2 * ρ + 2)]
    with z hz hzX hzΓ
  have hXa := le_abs_self X
  have hXn := abs_nonneg X
  have hw1 : ∀ w ∈ ball z ρ, X ≤ ‖w‖ ∧ ‖z‖ / 2 ≤ ‖w‖ := by
    intro w hw
    have h5 := norm_sub_norm_le z w
    rw [← dist_eq_norm, dist_comm] at h5
    constructor <;> linarith [mem_ball.1 hw]
  have hw2 : ∀ w ∈ ball z ρ, ‖w‖ ^ (-m) ≤ 2 ^ m * ‖z‖ ^ (-m) := by
    intro w hw
    have hz0 : 0 < ‖z‖ := by linarith
    calc ‖w‖ ^ (-m) ≤ (‖z‖ / 2) ^ (-m) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (hw1 w hw).2 (by linarith)
      _ = _ := by
          rw [Real.div_rpow hz0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp
  -- the estimate from a holomorphic function on the disc
  have fin : ∀ N : ℂ → Matrix n n ℂ, DifferentiableOn ℂ N (ball z ρ) →
      (fun w ↦ Ψ w * (R w)⁻¹) =ᶠ[𝓝 z] N →
      (∀ w ∈ ball z ρ ∩ D.contourᶜ, ‖N w - E w‖ ≤ (a + (a + b) * K) * ‖w‖ ^ (-m)) →
      ‖deriv (fun w ↦ Ψ w * (R w)⁻¹) z - deriv E z‖ ≤
        2 * ((a + (a + b) * K) * 2 ^ m) / ρ * ‖‖z‖ ^ (-m)‖ := by
    intro N hN hNe hNb
    have hzb : z ∈ ball z ρ := mem_ball_self hρ
    have hEz := (hX (hw1 z hzb).1).2.1
    have hNd : deriv (fun w ↦ Ψ w * (R w)⁻¹) z = deriv N z := hNe.deriv_eq
    have hNE : deriv N z - deriv E z = deriv (fun w ↦ N w - E w) z :=
      (deriv_fun_sub (hN.differentiableAt (isOpen_ball.mem_nhds hzb)) hEz).symm
    rw [hNd, hNE]
    have h5 : 0 ≤ a + (a + b) * K := by positivity
    refine (norm_deriv_le_of_dense hρ hdense (c := (a + (a + b) * K) * (2 ^ m * ‖z‖ ^ (-m)))
      (hN.sub fun w hw ↦ (hX (hw1 w hw).1).2.1.differentiableWithinAt) fun w hw ↦
      (hNb w hw).trans (mul_le_mul_of_nonneg_left (hw2 w hw.1) h5)).trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  have hle : a ≤ a + (a + b) * K := by nlinarith [mul_nonneg (add_nonneg ha hb) hK]
  have hdir : ∀ w ∈ ball z ρ ∩ D.contourᶜ,
      ‖Ψ w * (R w)⁻¹ - E w‖ ≤ (a + (a + b) * K) * ‖w‖ ^ (-m) := fun w hw ↦
    ((hX (hw1 w hw.1).1).2.2.2.1 hw.2).2.2.trans (by gcongr)
  rcases hz with hz | ⟨k, hk1, hk2, hk3⟩
  · refine fin _ (fun w hw ↦ DifferentiableAt.differentiableWithinAt ?_) .rfl hdir
    refine (hd.differentiableAt (hΓo.mem_nhds (hz hw))).mul (DifferentiableAt.matrix_inv
      ((hX (hw1 w hw).1).2.2.2.1 (hz hw)).1 ?_)
    filter_upwards [isOpen_ball.mem_nhds hw] with x hx
    exact ((hX (hw1 x hx).1).2.2.2.1 (hz hx)).2.1
  · obtain ⟨G, hG, hGr, hGl⟩ := D.exists_extension
      (fun w hw ↦ (hX (hw1 w hw.1).1).2.2.2.2.1 k hw.2) (hJ1 k) hd hj isOpen_ball
      (fun w hw ↦ (hX (hw1 w hw).1).2.2.2.2.2.1) hk3 hk1
    have hth : ∀ w ∈ ball z ρ, w ∈ thickening (2 * ρ) (D.ray k).carrier := by
      intro w hw
      obtain ⟨x, hx, hxk⟩ := hk2
      refine mem_thickening_iff.2 ⟨x, hxk, ?_⟩
      have := dist_triangle_right w x z
      linarith [mem_ball.1 hw, mem_ball.1 hx]
    have hside : ∀ w ∈ ball z ρ ∩ D.contourᶜ, w ∈ (D.ray k).left ∨ w ∈ (D.ray k).right := by
      intro w hw
      rcases hk3 hw.1 with h | h
      · exact h
      · refine absurd (mem_iUnion.2 ⟨k, ?_⟩) hw.2
        rw [Ray.closedCarrier_eq]; exact mem_insert_of_mem _ h
    have hzb : z ∈ ball z ρ := mem_ball_self hρ
    have hJu : IsUnit (J k).det := by rw [hJ1]; exact isUnit_one
    -- the bound on the other side of the ray
    have hother : ∀ (w : ℂ) (Q R' : Matrix n n ℂ), w ∈ ball z ρ ∩ D.contourᶜ →
        ‖R w * Q * R' - 1‖ ≤ K * ‖w‖ ^ (-m) →
        ‖Ψ w * Q * R' - E w‖ ≤ (a + (a + b) * K) * ‖w‖ ^ (-m) := by
      intro w Q R' hw hQ
      obtain ⟨i1, -, i3, i4, -⟩ := hX (hw1 w hw.1).1
      obtain ⟨-, i5, i6⟩ := i4 hw.2
      have hRu : IsUnit (R w).det := by rw [i5]; exact isUnit_one
      have h5 : Ψ w * Q * R' = (Ψ w * (R w)⁻¹ - E w + E w) * (1 + (R w * Q * R' - 1)) := by
        rw [sub_add_cancel, add_sub_cancel]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (R w)⁻¹, Matrix.nonsing_inv_mul _ hRu, Matrix.one_mul]
      rw [h5]
      exact norm_other_side_le i6 i3 hQ ha hb
        (Real.rpow_le_one_of_one_le_of_nonpos i1 (by linarith))
    rcases hside z ⟨hzb, hzΓ⟩ with hzl | hzr
    · -- `z` on the left: continue `Ψ` from the left
      refine fin (fun w ↦ G w * J k * (Rl k w)⁻¹) (fun w hw ↦ ?_) ?_ fun w hw ↦ ?_
      · refine DifferentiableAt.differentiableWithinAt
          (((hG.differentiableAt (isOpen_ball.mem_nhds hw)).mul_const _).mul
            (DifferentiableAt.matrix_inv ((hX (hw1 w hw).1).2.2.2.2.2.2 k (hth w hw)).2.1.1 ?_))
        filter_upwards [isOpen_ball.mem_nhds hw] with x hx
        exact ((hX (hw1 x hx).1).2.2.2.2.2.2 k (hth x hx)).2.1.2
      · filter_upwards [isOpen_ball.mem_nhds hzb, (Ray.isOpen_left _).mem_nhds hzl] with w hw hwl
        rw [hGl w ⟨hw, hwl⟩, ((hX (hw1 w hw).1).2.2.2.2.2.2 k (hth w hw)).2.2.2.1 hwl]
      · obtain ⟨-, -, -, i4, -, i6⟩ := (hX (hw1 w hw.1).1).2.2.2.2.2.2 k (hth w hw.1)
        rcases hside w hw with hwl | hwr
        · rw [← hGl w ⟨hw.1, hwl⟩, i4 hwl]
          exact hdir w hw
        · rw [← hGr w ⟨hw.1, hwr⟩]
          exact hother w _ _ hw (i6 hwr)
    · refine fin (fun w ↦ G w * (Rr k w)⁻¹) (fun w hw ↦ ?_) ?_ fun w hw ↦ ?_
      · refine DifferentiableAt.differentiableWithinAt
          ((hG.differentiableAt (isOpen_ball.mem_nhds hw)).mul
            (DifferentiableAt.matrix_inv ((hX (hw1 w hw).1).2.2.2.2.2.2 k (hth w hw)).1.1 ?_))
        filter_upwards [isOpen_ball.mem_nhds hw] with x hx
        exact ((hX (hw1 x hx).1).2.2.2.2.2.2 k (hth x hx)).1.2
      · filter_upwards [isOpen_ball.mem_nhds hzb, (Ray.isOpen_right _).mem_nhds hzr] with w hw hwr
        rw [hGr w ⟨hw, hwr⟩, ((hX (hw1 w hw).1).2.2.2.2.2.2 k (hth w hw)).2.2.1 hwr]
      · obtain ⟨-, -, i3, -, i5, -⟩ := (hX (hw1 w hw.1).1).2.2.2.2.2.2 k (hth w hw.1)
        rcases hside w hw with hwl | hwr
        · have h5 : G w = Ψ w * (J k)⁻¹ := by
            rw [hGl w ⟨hw.1, hwl⟩, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJu, Matrix.mul_one]
          rw [h5]
          exact hother w _ _ hw (i5 hwl)
        · rw [← hGr w ⟨hw.1, hwr⟩, i3 hwr]
          exact hdir w hw

end RiemannHilbert
