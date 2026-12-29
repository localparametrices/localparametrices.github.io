module

public import LocalParametrices.Model.PainleveILax
public import LocalParametrices.Model.SqrtSymmetry

/-!
# Symmetries of the Painlevé I model problem

* `pi_schwarz`: if `s` and `s₀` are real, `s₁ = conj s₋₁` and `s₂ = conj s₋₂`, then
  `σ₃ conj (Ψ (conj ζ)) σ₃ = Ψ ζ`. Hence `a₁`, `H`, `y` are real (`pi_real`).
* `isReal_ofKapaev`: the reality condition in the symmetric coordinates.
* `isReal_tritronquee_iff`: among the five tritronquée points only the first one is real.
-/

@[expose] public section

open Filter Topology Bornology Set Complex Asymptotics Metric
open scoped Matrix.Norms.Operator ComplexConjugate Real

namespace RiemannHilbert

variable {q : PIStokes} {s : ℂ}

/-- The reality condition on the Stokes multipliers. -/
def PIStokes.IsReal (q : PIStokes) : Prop :=
  conj q.s₀ = q.s₀ ∧ q.s₁ = conj q.t₁ ∧ q.s₂ = conj q.t₂

/-- The reality condition in the symmetric coordinates. -/
theorem isReal_ofKapaev {c : Fin 5 → ℂ} :
    (PIStokes.ofKapaev c).IsReal ↔ conj (c 0) = -c 0 ∧ c 1 = -conj (c 4) ∧ c 2 = -conj (c 3) := by
  simp only [PIStokes.IsReal, PIStokes.ofKapaev, map_mul, map_neg, conj_I, neg_neg]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro h; exact mul_left_cancel₀ I_ne_zero (by linear_combination h)
    · intro h; rw [h]; ring
  · constructor
    · intro h; exact mul_left_cancel₀ I_ne_zero (by linear_combination h)
    · intro h; rw [h]; ring
  · constructor
    · intro h; exact mul_left_cancel₀ I_ne_zero (by linear_combination -h)
    · intro h; rw [h]; ring

/-- Among the tritronquée points only the first one is real. -/
theorem isReal_tritronquee_iff (r : Fin 5) :
    (PIStokes.ofKapaev (tritronquee r)).IsReal ↔ r = 0 := by
  have h : ¬ (0 : ℂ) = I := I_ne_zero.symm
  rw [isReal_ofKapaev]
  fin_cases r <;> simp [tritronquee, h]

/-- The reflection of the six rays. -/
def piRefl : Fin 6 → Fin 6 := ![4, 3, 2, 1, 0, 5]

theorem pi_isSqrtReflection (h : q.IsReal) : IsSqrtReflection piAngle (piJump q) piRefl where
  angle j := by
    fin_cases j <;> simp [piAngle, piRefl]
  last := rfl
  jump k := by
    obtain ⟨h0, h1, h2⟩ := h
    have h1' : conj q.s₁ = q.t₁ := by rw [h1, conj_conj]
    have h2' : conj q.s₂ = q.t₂ := by rw [h2, conj_conj]
    fin_cases k
    · change pauli₃ * (!![1, q.s₂; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ *
        !![1, q.t₂; 0, 1] = 1
      rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]; simp [h2']
    · change pauli₃ * (!![1, 0; q.s₁, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ *
        !![1, 0; q.t₁, 1] = 1
      rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]; simp [h1']
    · change pauli₃ * (!![1, q.s₀; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ *
        !![1, q.s₀; 0, 1] = 1
      rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]; simp [h0]
    · change pauli₃ * (!![1, 0; q.t₁, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ *
        !![1, 0; q.s₁, 1] = 1
      rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]; simp [h1]
    · change pauli₃ * (!![1, q.t₂; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ *
        !![1, q.s₂; 0, 1] = 1
      rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]; simp [h2]
    · change pauli₃ * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).map conj * pauli₃ *
        !![0, -1; 1, 0] = 1
      rw [pauli₃_map_conj, Matrix.mul_fin_two, Matrix.one_fin_two]; simp

theorem conj_piPoly (hs : conj s = s) (z : ℂ) : conj (piPoly s (conj z)) = piPoly s z := by
  simp [piPoly, hs, map_ofNat]

/-- **Schwarz symmetry.** -/
theorem pi_schwarz (hq : q.IsCyclic) (h : q.IsReal) (hs : conj s = s)
    {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : (piRHP q s).IsSolution Ψ) {ζ : ℂ}
    (hζ : ζ ∈ (piRHP q s).contourᶜ) : pauli₃ * (Ψ (conj ζ)).map conj * pauli₃ = Ψ ζ :=
  sqrt_schwarz (pi_isSqrtData hq) (pi_isSqrtReflection h) (conj_piPoly hs) hΨ hζ

/-- **Reality**: for real `s`, the functions `a₁`, `H`, `y` are real and `b₁`, `c₁` are
imaginary. -/
theorem pi_real (hq : q.IsCyclic) (h : q.IsReal) (hs : conj s = s) {U : Set ℂ}
    {Ψ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {C : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : IsPIFamily q U Ψ C) (hU : IsOpen U) (hsU : s ∈ U) :
    conj (sqrtA C s) = sqrtA C s ∧ conj (sqrtH C s) = sqrtH C s ∧ conj (piY C s) = piY C s ∧
      conj (C 1 s 0 1) = -C 1 s 0 1 ∧ conj (C 1 s 1 0) = -C 1 s 1 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := sqrt_real (pi_isSqrtData hq) (pi_isSqrtReflection h) (conj_piPoly hs)
    hf hU hsU (by norm_num)
  refine ⟨h1, h2, ?_, h3, h4⟩
  rw [piY_eq hq hf hU hsU]
  simp [h1, h2, map_ofNat]

end RiemannHilbert
