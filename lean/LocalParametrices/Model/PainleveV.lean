module

public import LocalParametrices.Model.SqrtProblem
public import LocalParametrices.RiemannHilbert.SeveralPoints

/-!
# The Painlevé V model problem

The model problem of two regular singular points `±1`, joined by the segment `Γ₀ = [-1, 1]`, with
the exponential `exp (i s ζ σ₃ / 2)` at infinity.

* `PVParam`: the parameters `α₁, α₂, β₁, β₂`, and the jump matrices `PVParam.J k` on `Γ₀, …, Γ₅`.
* `pvRay`, `pvJumpData`: the contour. The segment `Γ₀` is the part `re ζ < 1` of the ray from `-1`
  through `1`; the jump matrix is `1` on the rest of this ray.
* `pvLocal`: the local forms at `±1`, with a logarithm if `2 αⱼ` is an integer.
* `pvLocalLeft_hasJump`, `pvLocalRight_hasJump`: the local forms have the jumps of the problem.
* `pvRHP`: the model problem.
* `pv_det_eq_one`, `pv_unique`: determinant one and uniqueness, for all parameters.
* `pv_isLaxProblem`: the conditions for the Lax pair, for `|im s| < re s`.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator Real

namespace RiemannHilbert

/-! ### The data -/

/-- The parameters `α₁, α₂, β₁, β₂`. -/
structure PVParam where
  /-- The root exponent at `-1`. -/
  α₁ : ℂ
  /-- The root exponent at `1`. -/
  α₂ : ℂ
  /-- The jump exponent at `-1`. -/
  β₁ : ℂ
  /-- The jump exponent at `1`. -/
  β₂ : ℂ

namespace PVParam

/-- `α = α₁ + α₂`. -/
def α (q : PVParam) : ℂ := q.α₁ + q.α₂

/-- `β = β₁ + β₂`. -/
def β (q : PVParam) : ℂ := q.β₁ + q.β₂

/-- The jump matrices `J₀, …, J₅`. -/
noncomputable def J (q : PVParam) : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![exp (2 * π * I * q.β₂), -exp (-(π * I * (q.α₁ - q.α₂))); exp (π * I * (q.α₁ - q.α₂)), 0],
    !![1, -exp (-(π * I * q.α)); 0, 1],
    !![1, exp (π * I * (q.α - 2 * q.β)); 0, 1],
    !![exp (-(2 * π * I * q.β)), 0; 0, exp (2 * π * I * q.β)],
    !![1, 0; -exp (-(π * I * (q.α + 2 * q.β))), 1],
    !![1, 0; exp (π * I * q.α), 1]]

/-- The monodromy coefficient `c₁`. -/
noncomputable def c₁ (q : PVParam) : ℂ := exp (π * I * (2 * q.β₂ - q.α₂)) *
  (exp (π * I * (q.α₁ + 2 * q.β₁)) - exp (-(π * I * q.α₁)))

/-- The monodromy coefficient `c₂`. -/
noncomputable def c₂ (q : PVParam) : ℂ := exp (π * I * q.α₁) *
  (exp (π * I * (q.α₂ + 2 * q.β₂)) - exp (-(π * I * q.α₂)))

end PVParam

open Classical in
/-- `κ = c / (exp (2πiα) - exp (-2πiα))`, if `2α` is not an integer. -/
noncomputable def pvKappa (α c : ℂ) : ℂ :=
  if ∃ k : ℤ, 2 * α = k then 0 else c / (exp (2 * π * I * α) - exp (-(2 * π * I * α)))

open Classical in
/-- `μ = -(-1) ^ (2α) c / (2πi)`, if `2α` is an integer. -/
noncomputable def pvMu (α c : ℂ) : ℂ :=
  if ∃ k : ℤ, 2 * α = k then -(exp (2 * π * I * α) * c / (2 * π * I)) else 0

/-- The connection matrix of the upper region, `[[0, 1], [-1, 0]] * [[1, 0], [-κ, 1]]`. -/
noncomputable def pvConn (α c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![-pvKappa α c, 1; -1, 0]

/-- The angles at `-1`. -/
noncomputable def pvAngleLeft : Fin 4 → ℝ := ![-(3 * π / 4), 0, 3 * π / 4, π]

/-- The angles at `1`. The last one belongs to the segment. -/
noncomputable def pvAngleRight : Fin 3 → ℝ := ![-(π / 4), π / 4, π]

variable {q : PVParam} {s ζ : ℂ}

namespace PVParam

/-- The jumps on the rays from `-1`. -/
noncomputable def jumpLeft (q : PVParam) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![q.J 4, q.J 0, q.J 2, q.J 3]

/-- The jumps on the rays from `1`, all of them oriented outward. -/
noncomputable def jumpRight (q : PVParam) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![q.J 5, q.J 1, (q.J 0)⁻¹]

/-- The connection matrices of the four sectors at `-1`. -/
noncomputable def connLeft (q : PVParam) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![pvConn q.α₁ q.c₁ * (q.J 0)⁻¹ * (q.J 4)⁻¹, pvConn q.α₁ q.c₁ * (q.J 0)⁻¹, pvConn q.α₁ q.c₁,
    pvConn q.α₁ q.c₁ * q.J 2]

/-- The connection matrices of the three sectors at `1`. -/
noncomputable def connRight (q : PVParam) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![pvConn q.α₂ q.c₂ * (q.J 1)⁻¹ * (q.J 5)⁻¹, pvConn q.α₂ q.c₂ * (q.J 1)⁻¹, pvConn q.α₂ q.c₂]

end PVParam

/-- The local form at `-1`, in the variable `ξ = ζ + 1`. -/
noncomputable def pvLocalLeft (q : PVParam) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  sectorForm pvAngleLeft (logPow q.α₁ (-pvMu q.α₁ q.c₁)) q.connLeft

/-- The local form at `1`, in the variable `ξ = ζ - 1`. -/
noncomputable def pvLocalRight (q : PVParam) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  sectorForm pvAngleRight (logPow q.α₂ (-pvMu q.α₂ q.c₂)) q.connRight

/-- The starting points of `Γ₀, …, Γ₅`. -/
def pvBase : Fin 6 → ℂ := ![-1, 1, -1, -1, -1, 1]

/-- The angles of `Γ₀, …, Γ₅`. -/
noncomputable def pvAngle : Fin 6 → ℝ := ![0, π / 4, 3 * π / 4, π, -(3 * π / 4), -(π / 4)]

/-- The rays which contain `Γ₀, …, Γ₅`. -/
noncomputable def pvRay (k : Fin 6) : Ray := Ray.ofAngleAt (pvBase k) (pvAngle k)

/-- The contour and the jumps. The jump on `Γ₀ = [-1, 1]` is `J₀`, and the jump on `(1, ∞)` is `1`.
-/
noncomputable def pvJumpData (q : PVParam) : JumpData (Fin 2) (Fin 6) where
  ray := pvRay
  jump k ζ := if k = 0 ∧ 1 ≤ ζ.re then 1 else q.J k

/-- The jumps far out. -/
noncomputable def pvJumpInf (q : PVParam) (k : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then 1 else q.J k

/-- The right factor `ζ ^ (β σ₃) exp (i s ζ σ₃ / 2)`. -/
noncomputable def pvRight (β : ℂ) : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  expRight ![β, -β] fun i s ζ ↦ ![I * s * ζ / 2, -(I * s * ζ / 2)] i

/-- **The Painlevé V model problem.** -/
noncomputable def pvRHP (q : PVParam) (s : ℂ) : ModelRHP (Fin 2) (Fin 6) where
  toJumpData := pvJumpData q
  localBehavior Ψ :=
    HasLocalForm (fun ζ ↦ pvLocalLeft q (ζ - (-1))) Ψ (pvJumpData q).contour (-1) ∧
      HasLocalForm (fun ζ ↦ pvLocalRight q (ζ - 1)) Ψ (pvJumpData q).contour 1
  leftFactor _ := 1
  rightFactor := pvRight q.β s
  expansion _ := 1
  decay := 1

/-! ### The jump matrices -/

theorem det_pvJ (k : Fin 6) : (q.J k).det = 1 := by
  fin_cases k <;> simp [PVParam.J, Matrix.det_fin_two, ← exp_add]

theorem isUnit_det_pvJ (k : Fin 6) : IsUnit (q.J k).det := by rw [det_pvJ]; exact isUnit_one

theorem det_pvConn (α c : ℂ) : (pvConn α c).det = 1 := by simp [pvConn, Matrix.det_fin_two]

theorem det_pvConnLeft (k : Fin 4) : (q.connLeft k).det = 1 := by
  fin_cases k <;> simp [PVParam.connLeft, det_pvConn, det_pvJ, Matrix.det_nonsing_inv]

theorem det_pvConnRight (k : Fin 3) : (q.connRight k).det = 1 := by
  fin_cases k <;> simp [PVParam.connRight, det_pvConn, det_pvJ, Matrix.det_nonsing_inv]

/-- The connection matrix diagonalizes the monodromy, or brings it to the form with a logarithm. -/
theorem pvConn_monodromy (α c : ℂ) : logMonodromy α (-pvMu α c) * pvConn α c =
    pvConn α c * !![exp (2 * π * I * α), 0; c, exp (-(2 * π * I * α))] := by
  have hπ : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have h1 : exp (2 * π * I * α) ≠ 0 := exp_ne_zero _
  rw [logMonodromy, pvConn, Matrix.mul_fin_two, Matrix.mul_fin_two, exp_neg]
  set x := exp (2 * π * I * α) with hx
  by_cases h : ∃ k : ℤ, 2 * α = k
  · have h2 : pvKappa α c = 0 := by rw [pvKappa, ite_eq_left h]
    have h3 : pvMu α c = -(x * c / (2 * π * I)) := by rw [pvMu, ite_eq_left h]
    have h4 : x ^ 2 = 1 := by
      obtain ⟨k, hk⟩ := h
      rw [hx, ← exp_natCast_mul, exp_eq_one_iff]
      exact ⟨k, by push_cast; linear_combination (2 * π * I) * hk⟩
    rw [h2, h3]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  · have h3 : pvMu α c = 0 := by rw [pvMu, ite_eq_right h]
    have h4 : x - x⁻¹ ≠ 0 := by
      intro h5
      refine h ?_
      have h6 : x ^ 2 = 1 := by field_simp at h5; linear_combination h5
      rw [hx, ← exp_natCast_mul, exp_eq_one_iff] at h6
      obtain ⟨k, hk⟩ := h6
      refine ⟨k, mul_left_cancel₀ hπ ?_⟩
      push_cast at hk
      linear_combination hk
    have h2 : pvKappa α c * (x - x⁻¹) = c := by
      rw [pvKappa, ite_eq_right h, exp_neg, div_mul_cancel₀ _ h4]
    rw [h3]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination h2

/-- The exponentials of the jump matrices in terms of four numbers. -/
private theorem pv_exp (q : PVParam) : ∃ a b p r : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ p ≠ 0 ∧ r ≠ 0 ∧
    q.J = ![!![r ^ 2, -(b * a⁻¹); a * b⁻¹, 0], !![1, -(a * b)⁻¹; 0, 1],
      !![1, a * b * (p ^ 2 * r ^ 2)⁻¹; 0, 1], !![(p ^ 2 * r ^ 2)⁻¹, 0; 0, p ^ 2 * r ^ 2],
      !![1, 0; -(a * b * p ^ 2 * r ^ 2)⁻¹, 1], !![1, 0; a * b, 1]] ∧
    q.c₁ = r ^ 2 * b⁻¹ * (a * p ^ 2 - a⁻¹) ∧ q.c₂ = a * (b * r ^ 2 - b⁻¹) ∧
    exp (2 * π * I * q.α₁) = a ^ 2 ∧ exp (2 * π * I * q.α₂) = b ^ 2 := by
  refine ⟨exp (π * I * q.α₁), exp (π * I * q.α₂), exp (π * I * q.β₁), exp (π * I * q.β₂),
    exp_ne_zero _, exp_ne_zero _, exp_ne_zero _, exp_ne_zero _, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : exp (2 * π * I * q.β₂) = exp (π * I * q.β₂) ^ 2 := by
      rw [← exp_natCast_mul]; congr 1; push_cast; ring
    have e2 : exp (-(π * I * (q.α₁ - q.α₂))) = exp (π * I * q.α₂) * (exp (π * I * q.α₁))⁻¹ := by
      rw [← exp_neg, ← exp_add]; congr 1; ring
    have e3 : exp (π * I * (q.α₁ - q.α₂)) = exp (π * I * q.α₁) * (exp (π * I * q.α₂))⁻¹ := by
      rw [← exp_neg, ← exp_add]; congr 1; ring
    have e4 : exp (-(π * I * (q.α₁ + q.α₂))) = (exp (π * I * q.α₁) * exp (π * I * q.α₂))⁻¹ := by
      rw [← exp_add, ← exp_neg]; congr 1; ring
    have e5 : exp (π * I * (q.α₁ + q.α₂ - 2 * (q.β₁ + q.β₂))) = exp (π * I * q.α₁) *
        exp (π * I * q.α₂) * (exp (π * I * q.β₁) ^ 2 * exp (π * I * q.β₂) ^ 2)⁻¹ := by
      simp only [← exp_natCast_mul, ← exp_add, ← exp_neg]; congr 1; push_cast; ring
    have e6 : exp (-(2 * π * I * (q.β₁ + q.β₂))) =
        (exp (π * I * q.β₁) ^ 2 * exp (π * I * q.β₂) ^ 2)⁻¹ := by
      simp only [← exp_natCast_mul, ← exp_add, ← exp_neg]; congr 1; push_cast; ring
    have e7 : exp (2 * π * I * (q.β₁ + q.β₂)) =
        exp (π * I * q.β₁) ^ 2 * exp (π * I * q.β₂) ^ 2 := by
      simp only [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
    have e8 : exp (-(π * I * (q.α₁ + q.α₂ + 2 * (q.β₁ + q.β₂)))) = (exp (π * I * q.α₁) *
        exp (π * I * q.α₂) * exp (π * I * q.β₁) ^ 2 * exp (π * I * q.β₂) ^ 2)⁻¹ := by
      simp only [← exp_natCast_mul, ← exp_add, ← exp_neg]; congr 1; push_cast; ring
    have e9 : exp (π * I * (q.α₁ + q.α₂)) = exp (π * I * q.α₁) * exp (π * I * q.α₂) := by
      rw [← exp_add]; congr 1; ring
    simp only [PVParam.J, PVParam.α, PVParam.β]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  · simp only [PVParam.c₁, ← exp_neg, ← exp_add, ← exp_natCast_mul, mul_sub]
    congr 2 <;> push_cast <;> ring
  · simp only [PVParam.c₂, ← exp_neg, ← exp_add, ← exp_natCast_mul, mul_sub]
    congr 2; push_cast; ring
  · rw [← exp_natCast_mul]; congr 1; push_cast; ring
  · rw [← exp_natCast_mul]; congr 1; push_cast; ring

/-- The product of the jumps around `-1`. -/
theorem pv_monodromy_left (q : PVParam) : q.J 2 * q.J 3 * q.J 4 * q.J 0 =
    !![exp (2 * π * I * q.α₁), 0; q.c₁, exp (-(2 * π * I * q.α₁))] := by
  obtain ⟨a, b, p, r, ha, hb, hp, hr, h1, h2, -, h3, -⟩ := pv_exp q
  rw [h1, h2, exp_neg, h3]
  simp only [Matrix.cons_val, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb] <;> field_simp <;> ring

/-- The product of the jumps around `1`. -/
theorem pv_monodromy_right (q : PVParam) : (q.J 0)⁻¹ * q.J 5 * q.J 1 =
    !![exp (2 * π * I * q.α₂), 0; q.c₂, exp (-(2 * π * I * q.α₂))] := by
  rw [inv_eq_of_det_one (det_pvJ 0)]
  obtain ⟨a, b, p, r, ha, hb, hp, hr, h1, -, h2, -, h3⟩ := pv_exp q
  rw [h1, h2, exp_neg, h3]
  simp only [Matrix.cons_val, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-! ### The contour -/

/-- The angles as multiples of `π / 4`. -/
private def pvStep : Fin 6 → ℤ := ![0, 1, 3, 4, -3, -1]

private theorem pvAngle_eq (k : Fin 6) : pvAngle k = π / 4 * (pvStep k : ℝ) := by
  match k with
  | 0 => simp [pvAngle, pvStep]
  | 1 => simp [pvAngle, pvStep]
  | 2 => simp [pvAngle, pvStep]; ring
  | 3 => simp [pvAngle, pvStep]
  | 4 => simp [pvAngle, pvStep]; ring
  | 5 => simp [pvAngle, pvStep]

theorem pvAngle_mem (k : Fin 6) : pvAngle k ∈ Ioc (-π) π := by
  have h1 : -4 < pvStep k ∧ pvStep k ≤ 4 := by decide +revert
  have h2 : (-4 : ℝ) < pvStep k := by exact_mod_cast h1.1
  have h3 : (pvStep k : ℝ) ≤ 4 := by exact_mod_cast h1.2
  rw [pvAngle_eq]
  constructor <;> nlinarith [Real.pi_pos]

theorem pvAngle_mem_Ioo {k : Fin 6} (hk : k ≠ 3) : pvAngle k ∈ Ioo (-π) π := by
  have h1 : pvStep k < 4 := by decide +revert
  have h3 : (pvStep k : ℝ) < 4 := by exact_mod_cast h1
  refine ⟨(pvAngle_mem k).1, ?_⟩
  rw [pvAngle_eq]
  nlinarith [Real.pi_pos]

theorem pvAngle_injective : Function.Injective pvAngle := by
  intro j k hjk
  rw [pvAngle_eq, pvAngle_eq] at hjk
  have h2 := mul_left_cancel₀ (by positivity) hjk
  have h3 : Function.Injective pvStep := by decide
  exact h3 (by exact_mod_cast h2)

theorem pvRay_dir_injective : Function.Injective fun k ↦ (pvRay k).dir := by
  intro j k hjk
  have h1 : ∀ k, arg (pvRay k).dir = pvAngle k := fun k ↦ by
    rw [pvRay, Ray.dir_ofAngleAt, arg_exp_mul_I, (toIocMod_eq_self _).2]
    refine ⟨(pvAngle_mem k).1, ?_⟩
    linarith [(pvAngle_mem k).2]
  refine pvAngle_injective ?_
  rw [← h1, ← h1]
  exact congrArg arg hjk

/-- The position of the six rays. -/
theorem pvRay_position {k : Fin 6} (h : ζ ∈ (pvRay k).carrier) :
    (![ζ.im = 0 ∧ -1 < ζ.re, 0 < ζ.im ∧ 1 < ζ.re, 0 < ζ.im ∧ ζ.re < -1, ζ.im = 0 ∧ ζ.re < -1,
      ζ.im < 0 ∧ ζ.re < -1, ζ.im < 0 ∧ 1 < ζ.re] : Fin 6 → Prop) k := by
  have hπ := Real.pi_pos
  obtain ⟨r, hr, rfl⟩ := h
  have hre : ((pvRay k).base + r * (pvRay k).dir).re =
      (pvBase k).re + r * Real.cos (pvAngle k) := by
    rw [pvRay, Ray.dir_ofAngleAt, Ray.base_ofAngleAt, add_re, re_ofReal_mul, exp_ofReal_mul_I_re]
  have him : ((pvRay k).base + r * (pvRay k).dir).im =
      (pvBase k).im + r * Real.sin (pvAngle k) := by
    rw [pvRay, Ray.dir_ofAngleAt, Ray.base_ofAngleAt, add_im, im_ofReal_mul, exp_ofReal_mul_I_im]
  rw [hre, him]
  have c1 : 0 < Real.cos (π / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s1 : 0 < Real.sin (π / 4) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have c3 : Real.cos (3 * π / 4) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have s3 : 0 < Real.sin (3 * π / 4) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have := mul_pos hr c1
  have := mul_pos hr s1
  have := mul_neg_of_pos_of_neg hr c3
  have := mul_pos hr s3
  match k with
  | 0 => simpa [pvBase, pvAngle] using hr
  | 1 | 2 | 3 | 4 | 5 =>
    simp only [pvBase, pvAngle, Matrix.cons_val, neg_re, neg_im, one_re, one_im, Real.cos_neg,
      Real.sin_neg, Real.cos_pi, Real.sin_pi]
    constructor <;> linarith

theorem pv_disjoint :
    Pairwise fun j k ↦ Disjoint ((pvJumpData q).ray j).carrier ((pvJumpData q).ray k).carrier := by
  intro j k hjk
  refine disjoint_left.2 fun z hj hk ↦ ?_
  have h1 := pvRay_position hj
  have h2 := pvRay_position hk
  fin_cases j <;> fin_cases k <;> first
    | exact hjk rfl
    | (simp only [Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 h2
       linarith [h1.1, h1.2, h2.1, h2.2])

theorem pv_basePoints : (pvJumpData q).basePoints = {-1, 1} := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k <;> simp [pvJumpData, pvRay, pvBase]
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem pv_isPiecewiseLinear :
    IsPiecewiseLinear (pvJumpData q).contour (pvJumpData q).basePoints :=
  (pvJumpData q).isPiecewiseLinear pv_disjoint

theorem pv_notMem {k : Fin 6} (h : ζ ∈ (pvJumpData q).contourᶜ) :
    ζ - pvBase k ≠ 0 ∧ arg (ζ - pvBase k) ≠ pvAngle k := by
  have h1 : ζ ∉ (pvRay k).closedCarrier := fun h1 ↦ h (mem_iUnion.2 ⟨k, h1⟩)
  rwa [pvRay, Ray.mem_closed_ofAngleAt, Ray.mem_closedCarrier_ofAngle (pvAngle_mem k), not_or] at h1

/-- The contour contains the real axis. -/
theorem pv_im_ne_zero (h : ζ ∈ (pvJumpData q).contourᶜ) : ζ.im ≠ 0 := by
  intro him
  have h0 := pv_notMem (k := 0) h
  have h3 := pv_notMem (k := 3) h
  simp only [pvBase, pvAngle, Matrix.cons_val, sub_neg_eq_add] at h0 h3
  rcases le_or_gt 0 (ζ + 1).re with h1 | h1
  · exact h0.2 (arg_eq_zero_iff.2 ⟨h1, by simp [him]⟩)
  · exact h3.2 (arg_eq_pi_iff.2 ⟨h1, by simp [him]⟩)

theorem pv_mem_slitPlane (h : ζ ∈ (pvJumpData q).contourᶜ) : ζ ∈ slitPlane :=
  Or.inr (pv_im_ne_zero h)

/-! ### The local forms -/

theorem pvAngleLeft_sector : IsSectorAngles pvAngleLeft := by
  have := Real.pi_pos
  refine ⟨?_, ?_, rfl⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · change -(3 * π / 4) < 0; linarith
    · change 0 < 3 * π / 4; linarith
    · change 3 * π / 4 < π; linarith
  · change -π < -(3 * π / 4); linarith

theorem pvAngleRight_sector : IsSectorAngles pvAngleRight := by
  have := Real.pi_pos
  refine ⟨?_, ?_, rfl⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · change -(π / 4) < π / 4; linarith
    · change π / 4 < π; linarith
  · change -π < -(π / 4); linarith

/-- Off the contour, one is off the rays from `-1`. -/
theorem pv_mem_left (h : ζ ∈ (pvJumpData q).contourᶜ) :
    ζ - (-1) ∈ (rayJumpData pvAngleLeft q.jumpLeft).contourᶜ := by
  rw [pvAngleLeft_sector.mem_contour_compl fun _ ↦ rfl]
  refine ⟨(pv_notMem (k := 0) h).1, fun k ↦ ?_⟩
  fin_cases k
  exacts [(pv_notMem (k := 4) h).2, (pv_notMem (k := 0) h).2, (pv_notMem (k := 2) h).2,
    (pv_notMem (k := 3) h).2]

/-- Off the contour, one is off the rays from `1`. -/
theorem pv_mem_right (h : ζ ∈ (pvJumpData q).contourᶜ) :
    ζ - 1 ∈ (rayJumpData pvAngleRight q.jumpRight).contourᶜ := by
  rw [pvAngleRight_sector.mem_contour_compl fun _ ↦ rfl]
  refine ⟨(pv_notMem (k := 1) h).1, fun k ↦ ?_⟩
  fin_cases k
  · exact (pv_notMem (k := 5) h).2
  · exact (pv_notMem (k := 1) h).2
  · intro h1
    exact pv_im_ne_zero h (by simpa using (arg_eq_pi_iff.1 h1).2)

private theorem pvMu_cases (α c : ℂ) : -pvMu α c = 0 ∨ ∃ k : ℤ, 2 * α = k := by
  by_cases h : ∃ k : ℤ, 2 * α = k
  · exact Or.inr h
  · left; rw [pvMu, ite_eq_right h, neg_zero]

private theorem mul_inv_mul_cancel' {A B : Matrix (Fin 2) (Fin 2) ℂ} (h : A.det = 1) :
    B * A⁻¹ * A = B := by
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rw [h]; exact isUnit_one), Matrix.mul_one]

private theorem mul_mul_inv_cancel' {A B : Matrix (Fin 2) (Fin 2) ℂ} (h : A.det = 1) :
    B * A * A⁻¹ = B := by
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [h]; exact isUnit_one), Matrix.mul_one]

/-- **Consistency of the local form at `-1`**: it has the jumps `J₄, J₀, J₂, J₃`. -/
theorem pvLocalLeft_hasJump (q : PVParam) :
    (rayJumpData pvAngleLeft q.jumpLeft).HasJump (pvLocalLeft q) := by
  refine logForm_hasJump pvAngleLeft_sector (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun j ↦ ?_)
    (pvMu_cases _ _) ?_
  · match j with
    | 0 => exact (mul_inv_mul_cancel' (det_pvJ 4)).symm
    | 1 => exact (mul_inv_mul_cancel' (det_pvJ 0)).symm
    | 2 => rfl
  · change logMonodromy q.α₁ (-pvMu q.α₁ q.c₁) * (pvConn q.α₁ q.c₁ * (q.J 0)⁻¹ * (q.J 4)⁻¹) =
      pvConn q.α₁ q.c₁ * q.J 2 * q.J 3
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pvConn_monodromy, ← pv_monodromy_left]
    simp only [← Matrix.mul_assoc]
    rw [mul_mul_inv_cancel' (det_pvJ 0), mul_mul_inv_cancel' (det_pvJ 4)]

/-- **Consistency of the local form at `1`**: it has the jumps `J₅, J₁, J₀⁻¹`. The last one belongs
to the segment `Γ₀`, which is oriented towards `1`. -/
theorem pvLocalRight_hasJump (q : PVParam) :
    (rayJumpData pvAngleRight q.jumpRight).HasJump (pvLocalRight q) := by
  refine logForm_hasJump pvAngleRight_sector (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun j ↦ ?_)
    (pvMu_cases _ _) ?_
  · match j with
    | 0 => exact (mul_inv_mul_cancel' (det_pvJ 5)).symm
    | 1 => exact (mul_inv_mul_cancel' (det_pvJ 1)).symm
  · change logMonodromy q.α₂ (-pvMu q.α₂ q.c₂) * (pvConn q.α₂ q.c₂ * (q.J 1)⁻¹ * (q.J 5)⁻¹) =
      pvConn q.α₂ q.c₂ * (q.J 0)⁻¹
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pvConn_monodromy, ← pv_monodromy_right]
    simp only [← Matrix.mul_assoc]
    rw [mul_mul_inv_cancel' (det_pvJ 1), mul_mul_inv_cancel' (det_pvJ 5)]

/-- The factor `L` of the chapter in the upper region, `ξ ^ (-α σ₃) [[1, 0], [-κ + μ log ξ, 1]]`. -/
noncomputable def pvL (α c ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ξ ^ (-α), 0; 0, ξ ^ α] * !![1, 0; -pvKappa α c + pvMu α c * log ξ, 1]

private theorem pvL_aux (α c : ℂ) {ξ : ℂ} (h : ξ ≠ 0) :
    logPow α (-pvMu α c) (log ξ) * pvConn α c = !![0, 1; -1, 0] * pvL α c ξ := by
  rw [logPow, pvConn, pvL, cpow_def_of_ne_zero h, cpow_def_of_ne_zero h, Matrix.mul_fin_two,
    Matrix.mul_fin_two, Matrix.mul_fin_two, mul_neg, mul_comm (log ξ)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]
  ring

/-- Near `-1`, in the upper region, the local form is the one of the chapter, up to a constant
matrix on the left, which does not matter in `HasLocalForm`. -/
theorem pvLocalLeft_eq {ξ : ℂ} (h0 : ξ ≠ 0) (h : arg ξ ∈ Ioo 0 (3 * π / 4)) :
    pvLocalLeft q ξ = !![0, 1; -1, 0] * pvL q.α₁ q.c₁ ξ := by
  rw [← pvL_aux _ _ h0]
  exact sectorForm_isSectorial pvAngleLeft_sector _ _ 2 ξ h0 h

/-- The same near `1`. -/
theorem pvLocalRight_eq {ξ : ℂ} (h0 : ξ ≠ 0) (h : arg ξ ∈ Ioo (π / 4) π) :
    pvLocalRight q ξ = !![0, 1; -1, 0] * pvL q.α₂ q.c₂ ξ := by
  rw [← pvL_aux _ _ h0]
  exact sectorForm_isSectorial pvAngleRight_sector _ _ 2 ξ h0 h

/-! ### Uniqueness -/

private theorem pv_sum (β : ℂ) : ∑ i, (![β, -β] : Fin 2 → ℂ) i = 0 := by simp

private theorem pv_sum_phase (s ζ : ℂ) :
    ∑ i, (![I * s * ζ / 2, -(I * s * ζ / 2)] : Fin 2 → ℂ) i = 0 := by simp

theorem det_pvRight (β s ζ : ℂ) : (pvRight β s ζ).det = 1 :=
  det_expRight (pv_sum β) pv_sum_phase s ζ

/-- The right factor as in the chapter. -/
theorem pvRight_eq {β : ℂ} (h : ζ ≠ 0) : pvRight β s ζ =
    !![ζ ^ β * exp (I * s * ζ / 2), 0; 0, ζ ^ (-β) * exp (-(I * s * ζ / 2))] := by
  rw [pvRight, expRight, cpow_def_of_ne_zero h, cpow_def_of_ne_zero h, ← exp_add, ← exp_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

theorem pv_admissible : (pvRHP q s).Admissible := by
  refine .of_localForms (F := fun b ζ ↦ if b = 1 then pvLocalRight q (ζ - 1)
    else pvLocalLeft q (ζ - (-1))) pv_disjoint (fun k z ↦ ?_) (fun _ ↦ rfl)
    (.of_forall fun ζ ↦ det_pvRight q.β s ζ) (fun _ ↦ rfl) one_pos (fun Ψ hΨ b hb ↦ ?_)
    fun b _ ↦ .of_forall fun ζ ↦ ?_
  · change (if k = 0 ∧ 1 ≤ z.re then 1 else q.J k).det = 1
    split_ifs
    exacts [Matrix.det_one, det_pvJ k]
  · change b ∈ (pvJumpData q).basePoints at hb
    rw [pv_basePoints] at hb
    rcases hb with rfl | rfl
    · simp only [show (-1 : ℂ) ≠ 1 by norm_num, ite_false]; exact hΨ.1
    · simp only [ite_true]; exact hΨ.2
  · split_ifs
    exacts [det_sectorForm det_logPow det_pvConnRight _, det_sectorForm det_logPow det_pvConnLeft _]

/-- Every solution has determinant one. -/
theorem pv_det_eq_one {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : (pvRHP q s).IsSolution Ψ) :
    ∀ ζ ∈ (pvJumpData q).contourᶜ, (Ψ ζ).det = 1 := pv_admissible.det_eq_one hΨ

/-- The problem has at most one solution. -/
theorem pv_unique {Ψ Ψ' : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : (pvRHP q s).IsSolution Ψ) (hΨ' : (pvRHP q s).IsSolution Ψ') :
    ∀ ζ ∈ (pvJumpData q).contourᶜ, Ψ ζ = Ψ' ζ := pv_admissible.unique hΨ hΨ'

/-! ### The conditions for the Lax pair -/

theorem pv_isPiecewiseConst : (pvJumpData q).IsPiecewiseConst (pvJumpInf q) where
  eventually_eq k z hz hzb := by
    by_cases hk : k = 0
    · subst hk
      have h1 : z.re ≠ 1 := by
        intro h
        refine hzb ?_
        rw [pv_basePoints]
        exact Or.inr (Complex.ext h (pvRay_position hz).1)
      rcases lt_or_gt_of_ne h1 with h2 | h2
      · filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h2] with w hw _
        have hw' : ¬ 1 ≤ w.re := not_le.2 hw
        simp [pvJumpData, hw', not_le.2 h2]
      · filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h2] with w hw _
        have hw' : 1 ≤ w.re := le_of_lt hw
        simp [pvJumpData, hw', h2.le]
    · exact .of_forall fun w _ ↦ by simp [pvJumpData, hk]
  infinity k := by
    by_cases hk : k = 0
    · subst hk
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with w hw hwk
      obtain ⟨h1, h2⟩ := pvRay_position hwk
      have h3 : ‖w‖ = |w.re| := (abs_re_eq_norm.2 h1).symm
      have h4 : 1 ≤ w.re := by
        rw [h3] at hw
        rcases le_abs.1 hw with h | h <;> linarith
      simp [pvJumpData, pvJumpInf, h4]
    · exact .of_forall fun w _ ↦ by simp [pvJumpData, pvJumpInf, hk]
  det_jump k z := by
    change (if k = 0 ∧ 1 ≤ z.re then 1 else q.J k).det = 1
    split_ifs
    exacts [Matrix.det_one, det_pvJ k]
  det_infinity k := by
    rw [pvJumpInf]
    split_ifs
    exacts [Matrix.det_one, det_pvJ k]

/-- The sector of parameters `s` in which the exponentials are damped on the fixed rays. -/
def pvSector : Set ℂ := {s | |s.im| < s.re}

/-- The matrix of `∂_ζ R = Q R`. -/
noncomputable def pvQ (β s ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i ↦ (![β, -β] : Fin 2 → ℂ) i / ζ + ![I * s / 2, -(I * s / 2)] i

/-- The matrix of `∂_s R = Q R`. -/
noncomputable def pvQs (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i ↦ (![I * ζ / 2, -(I * ζ / 2)] : Fin 2 → ℂ) i

private theorem upper_cases {t : ℂ} {i j : Fin 2}
    (h : ((!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0 ∨
      ((!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ - 1) i j ≠ 0) : i = 0 ∧ j = 1 := by
  rw [upper_inv] at h
  fin_cases i <;> fin_cases j <;> simp at h ⊢

private theorem lower_cases {t : ℂ} {i j : Fin 2}
    (h : ((!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ) - 1) i j ≠ 0 ∨
      ((!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ - 1) i j ≠ 0) : i = 1 ∧ j = 0 := by
  rw [lower_inv] at h
  fin_cases i <;> fin_cases j <;> simp at h ⊢

private theorem pv_dir (θ : ℝ) (s ε : ℂ) (hε : ε.im = 0) : (ε * I * s * exp (θ * I)).re =
    -ε.re * (s.im * Real.cos θ + s.re * Real.sin θ) := by
  have h1 := exp_ofReal_mul_I_re θ
  have h2 := exp_ofReal_mul_I_im θ
  simp only [mul_re, mul_im, I_re, I_im, h1, h2, hε]
  ring

/-- The conditions for the Lax pair, on any open subset of the sector. -/
theorem pv_isLaxProblem {U : Set ℂ} (hU : IsOpen U) (hUs : U ⊆ pvSector) :
    IsLaxProblem (pvRHP q) (pvJumpData q) (pvJumpInf q) U (pvQ q.β) fun _ ↦ pvQs := by
  have hπ := Real.pi_pos
  have hz : ∀ i s z, HasDerivAt ((fun i s ζ ↦ ![I * s * ζ / 2, -(I * s * ζ / 2)] i :
      Fin 2 → ℂ → ℂ → ℂ) i s) (![I * s / 2, -(I * s / 2)] i) z := by
    intro i s z
    have h1 : HasDerivAt (fun ζ ↦ I * s * ζ / 2) (I * s / 2) z := by
      simpa using ((hasDerivAt_id z).const_mul (I * s)).div_const 2
    fin_cases i
    exacts [h1, h1.neg]
  refine isLaxProblem_expRight_of_gauge (a := ![q.β, -q.β])
    (φ := fun i s ζ ↦ ![I * s * ζ / 2, -(I * s * ζ / 2)] i)
    (φz := fun i s _ ↦ ![I * s / 2, -(I * s / 2)] i)
    (φs := fun i _ ζ ↦ ![I * ζ / 2, -(I * ζ / 2)] i)
    hU (fun _ ↦ rfl) (fun _ _ ↦ pv_admissible) pv_isPiecewiseConst (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (pv_sum q.β) pv_sum_phase hz ?_ ?_ (fun _ ↦ pv_mem_slitPlane)
    (JumpData.separated_of_dir pvRay_dir_injective 1) ?_
  · intro i s z
    have h1 : HasDerivAt (fun s ↦ I * s * z / 2) (I * z / 2) s := by
      simpa using (((hasDerivAt_id s).const_mul I).mul_const z).div_const 2
    fin_cases i
    exacts [h1, h1.neg]
  · intro i
    fin_cases i
    · change Continuous fun p : ℂ × ℂ ↦ I * p.1 * p.2 / 2; fun_prop
    · change Continuous fun p : ℂ × ℂ ↦ -(I * p.1 * p.2 / 2); fun_prop
  · intro s hs N k
    have hs' : |s.im| < s.re := hUs hs
    obtain ⟨hs1, hs2⟩ := abs_lt.1 hs'
    have c1 : 0 < Real.cos (π / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have s1 : Real.sin (π / 4) = Real.cos (π / 4) := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have e3 : 3 * π / 4 = π - π / 4 := by ring
    -- the damped exponentials
    have key : ∀ (θ : ℝ) (ε : ℂ), ε.im = 0 →
        0 < ε.re * (s.im * Real.cos θ + s.re * Real.sin θ) → ∀ b M : ℝ,
        (fun w ↦ exp (ε * 2 * q.β * log w + ε * I * s * w))
          =O[cobounded ℂ ⊓ 𝓟 (thickening (2 * (1 + b)) (Ray.ofAngle θ).carrier)]
            fun w ↦ ‖w‖ ^ M := by
      intro θ ε h1 h2 b M
      refine Ray.isBigO_exp_linear (Ray.base_ofAngle θ) (1 + b) ?_ (ε * 2 * q.β) M
      rw [Ray.dir_ofAngle, pv_dir θ s ε h1]
      linarith
    match k with
    | 0 =>
      refine ⟨_, _, rayGauge_expRight_at (pv_sum q.β) pv_sum_phase hz _
        (pvAngle_mem_Ioo (by decide)) N ?_⟩
      intro i j hij
      simp [pvJumpInf] at hij
    | 1 =>
      refine ⟨_, _, rayGauge_expRight_at (pv_sum q.β) pv_sum_phase hz _
        (pvAngle_mem_Ioo (by decide)) N ?_⟩
      intro i j hij M
      obtain ⟨rfl, rfl⟩ := upper_cases (t := -exp (-(π * I * q.α))) hij
      refine (key (π / 4) 1 (by simp) ?_ _ M).congr_left fun w ↦ ?_
      · rw [s1, one_re]; nlinarith
      · congr 1; simp; ring
    | 2 =>
      refine ⟨_, _, rayGauge_expRight_at (pv_sum q.β) pv_sum_phase hz _
        (pvAngle_mem_Ioo (by decide)) N ?_⟩
      intro i j hij M
      obtain ⟨rfl, rfl⟩ := upper_cases (t := exp (π * I * (q.α - 2 * q.β))) hij
      refine (key (3 * π / 4) 1 (by simp) ?_ _ M).congr_left fun w ↦ ?_
      · rw [e3, Real.cos_pi_sub, Real.sin_pi_sub, s1, one_re]; nlinarith
      · congr 1; simp; ring
    | 3 =>
      obtain ⟨Rr, Rl, h⟩ := rayGauge_expRight_pi_at (pv_sum q.β) pv_sum_phase hz (b := -1)
        (by norm_num) N s
      refine ⟨Rr, Rl, ?_⟩
      have e1 : ((-1 : ℝ) : ℂ) = -1 := by push_cast; rfl
      have e2 : pvJumpInf q 3 =
          Matrix.diagonal fun i ↦ exp (-(2 * π * I * (![q.β, -q.β] : Fin 2 → ℂ) i)) := by
        change !![exp (-(2 * π * I * q.β)), 0; 0, exp (2 * π * I * q.β)] = _
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [e1] at h
      rw [e2]
      exact h
    | 4 =>
      refine ⟨_, _, rayGauge_expRight_at (pv_sum q.β) pv_sum_phase hz _
        (pvAngle_mem_Ioo (by decide)) N ?_⟩
      intro i j hij M
      obtain ⟨rfl, rfl⟩ := lower_cases (t := -exp (-(π * I * (q.α + 2 * q.β)))) hij
      refine (key (-(3 * π / 4)) (-1) (by simp) ?_ _ M).congr_left fun w ↦ ?_
      · rw [Real.cos_neg, Real.sin_neg, e3, Real.cos_pi_sub, Real.sin_pi_sub, s1, neg_re, one_re]
        nlinarith
      · congr 1; simp; ring
    | 5 =>
      refine ⟨_, _, rayGauge_expRight_at (pv_sum q.β) pv_sum_phase hz _
        (pvAngle_mem_Ioo (by decide)) N ?_⟩
      intro i j hij M
      obtain ⟨rfl, rfl⟩ := lower_cases (t := exp (π * I * q.α)) hij
      refine (key (-(π / 4)) (-1) (by simp) ?_ _ M).congr_left fun w ↦ ?_
      · rw [Real.cos_neg, Real.sin_neg, s1, neg_re, one_re]; nlinarith
      · congr 1; simp; ring

end RiemannHilbert
