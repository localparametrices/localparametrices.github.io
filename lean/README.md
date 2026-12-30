# Local parametrices in Lean (all 19 chapters: folders 01–07, 11, 13, 15–24)

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`. The main theorems use only Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## License

Copyright 2026 Guido Mazzuca. The files in this folder are released under the Apache License 2.0, the
license of Mathlib (see `LICENSE`).

## Check it yourself

With [Lean](https://lean-lang.org/install/) installed, run in this folder:

```bash
lake exe cache get              # downloads compiled Mathlib, several GB
lake build                      # Lean checks every proof
lake env lean Certificate.lean  # prints the axioms behind each main theorem
```

`certificate.txt` is the output of the last command on a machine where the build succeeded, and
`SHA256SUMS` identifies the files that were checked.

## Where to look

| Library | Lean | File (in `LocalParametrices/`) |
|---|---|---|
| Contour, `+` side on the left, jump `Ψ₊ = Ψ₋ J` | `Ray`, `JumpData`, `JumpData.HasJump` | `RiemannHilbert/Basic.lean` |
| A model problem (jumps, behavior at 0, normalization) | `ModelRHP`, `ModelRHP.IsSolution` | `RiemannHilbert/Basic.lean` |
| `det Ψ = 1` and uniqueness, for any admissible problem | `Admissible.det_eq_one`, `Admissible.unique` | `RiemannHilbert/Basic.lean` |
| Removing a contour with no jump and weak singularities | `eq_const_of_noJump` | `RiemannHilbert/Gluing.lean` |
| **Ch. 1**, Airy Model RHP | `airyRHP` | `Model/Airy.lean` |
| **Ch. 1**, explicit solution | `airyPsi` | `Model/Airy.lean` |
| **Ch. 1**, existence, uniqueness, `det Ψ = 1` | `airy_existsUnique` | `Model/Airy.lean` |
| **Ch. 1**, condition (d), the expansion to every order | `airy_expansion` | `Model/Airy.lean` |
| **Ch. 1**, `Ψ_k`, and `Ψ_1`, `Ψ_2` in closed form | `airyPsiCoeff`, `airyPsiCoeff_one`, `airyPsiCoeff_two` | `Model/Airy.lean` |
| Ai: equation, connection formula, Wronskian | `airyAi`, `airyAi_connection`, `airyAi_wronskian` | `SpecialFunctions/Airy.lean` |
| Ai, Ai': expansions to every order, with `u_k`, `v_k` | `exists_airyAi_expansion`, `exists_deriv_airyAi_expansion`, `airyU`, `airyV` | `SpecialFunctions/AiryExpansion.lean` |
| **Ch. 2**, Bessel Model RHP, real `α > -1` | `besselRHP α` | `Model/Bessel.lean` |
| **Ch. 2**, explicit solution | `besselPsi α` | `Model/Bessel.lean` |
| **Ch. 2**, existence, uniqueness, `det Ψ = 1` | `bessel_existsUnique` | `Model/Bessel.lean` |
| **Ch. 2**, solution as printed, with Hankel functions | `besselPsiHankel α`, `besselHankel_existsUnique` | `Model/BesselHankel.lean` |
| **Ch. 2**, the `K` and Hankel forms agree | `besselPsiHankel_eq` | `Model/BesselHankel.lean` |
| Y, H⁽¹⁾, H⁽²⁾: definitions, existence of the limit, relation to `K` | `besselY`, `hankelH1`, `hankelH2`, `tendsto_besselY`, `besselK_I_mul`, `besselK_neg_I_mul` | `SpecialFunctions/Hankel.lean` |
| I, K: definitions, Wronskian, connection formulas | `besselI`, `besselK`, `besselI_mul_besselK_wronskian`, `besselK_neg_arg_upper`, `besselK_neg_arg_lower` | `SpecialFunctions/Bessel*.lean` |
| I, K: two-term asymptotics | `exists_besselI_asymptotics'`, `exists_besselK_asymptotics'` | `SpecialFunctions/BesselGeneral.lean` |
| **Ch. 16**, focusing Model RHP, every complex `r₀` | `pcFocusingRHP r₀`, `pcFocusing_jump` | `Model/ParabolicCylinder.lean` |
| **Ch. 16**, explicit solution with `D_α`, sector by sector | `pcFocusingPsi r₀`, `pcMat`, `pcPsi_sector_one` | `Model/ParabolicCylinder.lean` |
| **Ch. 16**, existence and uniqueness, focusing | `pcFocusing_existsUnique` | `Model/ParabolicCylinder.lean` |
| **Ch. 16**, existence and uniqueness, defocusing, `‖r₀‖ < 1` | `pcDefocusing_existsUnique`, `pcDefocusing_jump` | `Model/ParabolicCylinder.lean` |
| **Ch. 16**, `β₁₂ = -conj β₂₁`, `β₁₂ β₂₁ = -ν`, `‖β₂₁‖² = ν` | `pcFocusing_beta`, `pcFocusing_beta_mul`, `pcFocusing_normSq_beta` | `Model/ParabolicCylinder.lean` |
| **Ch. 16**, expansion with `Ψ₁`, `Ψ₂` and error `O(ζ⁻³)` | `pcPsi_expansion` | `Model/ParabolicCylinder.lean` |
| **Ch. 16**, `det Ψ = 1`, `Ψ' = A Ψ` | `pc_det_eq_one`, `hasDerivAt_pcPsi` | `Model/ParabolicCylinder.lean` |
| **Ch. 16**, Schwarz symmetry, focusing | `pcFocusingPsi_conj` | `Model/ParabolicCylinder.lean` |
| **Ch. 4**, eight-ray Model RHP with all cases of the condition at the origin | `chRHP α β`, `CHOrigin`, `CHParam` | `Model/ConfluentCH.lean` |
| **Ch. 4**, explicit solution with Tricomi's `U`, for every `α` with `Re α > -1/2` | `chPsi` | `Model/ConfluentCH.lean` |
| **Ch. 4**, the eight jump relations and the cyclic product | `chPsi_hasJump`, `ch_cyclic` | `Model/ConfluentCH.lean` |
| **Ch. 4**, behaviour at the origin, and the first column with Kummer's function outside the lenses | `chPsi_origin`, `chPsi_eq_kummer` | `Model/ConfluentCHOrigin.lean` |
| **Ch. 4**, existence and uniqueness | `ch_existsUnique` | `Model/ConfluentCHSolution.lean` |
| **Ch. 4**, `det Ψ = 1` for every solution | `ch_det_eq_one` | `Model/ConfluentCHSolution.lean` |
| **Ch. 4**, expansion with `Ψ₁` and error `O(ζ⁻²)` | `chPsi_expansion` | `Model/ConfluentCHSolution.lean` |
| **Ch. 4**, `Ψ' = (-(i/2) σ₃ + A₀/ζ) Ψ` | `hasDerivAt_chPsi` | `Model/ConfluentCHSolution.lean` |
| Helper (used by Ch. 4), 3-ray Tricomi building block | `endpointRHP κ ν sp sm`, `EndpointCoeff`, `endpointP` | `Model/EndpointCH.lean` |
| Helper (used by Ch. 4), origin, expansion, differential equation | `endpointP_expansion`, `endpointP_frobenius`, `hasDerivAt_endpointP` | `Model/EndpointCHSolution.lean` |
| **Ch. 16 (Miller form)**, Model RHP, complex `p`, `τ₊`, `τ₋` | `millerRHP p τp τm` | `Model/Miller.lean` |
| **Ch. 16 (Miller form)**, explicit solution, sector by sector | `millerP`, `millerQ_eq_parabolicU` | `Model/Miller.lean`, `Model/MillerClassification.lean` |
| **Ch. 16 (Miller form)**, existence and uniqueness under `P ξ^(ipσ₃) → 1` | `miller_existsUnique` | `Model/MillerSolution.lean` |
| **Ch. 16 (Miller form)**, the whole solvability table: solvable or not | `miller_solvable_iff` | `Model/MillerClassification.lean` |
| **Ch. 16 (Miller form)**, `det P = 1` | `miller_det_eq_one` | `Model/MillerSolution.lean` |
| **Ch. 16 (Miller form)**, expansion with `F₁`, `F₂`, `F₃` and errors `O(ξ⁻⁴)`, `O(ξ⁻⁵)` | `millerP_entry_isBigO`, `millerExpansion` | `Model/MillerSolution.lean` |
| **Ch. 16 (Miller form)**, `Q' = B Q` | `hasDerivAt_millerQ` | `Model/MillerSolution.lean` |
| **Ch. 16 (Miller form)**, coefficients `r`, `s`, with `rs = -2p` | `MillerCoeff`, `exists_millerCoeff`, `MillerCoeff.r_eq`, `MillerCoeff.s_eq` | `Model/MillerClassification.lean` |
| **Ch. 16 (Miller form)**, rescaling, parity, Schwarz reflection | `millerP_rescale`, `millerP_neg`, `millerP_conj`, `miller_focusing`, `miller_defocusing` | `Model/MillerClassification.lean` |
| **Ch. 16 (Miller form)**, cyclic relation of the jumps | `miller_cyclic` | `Model/MillerClassification.lean` |
| Weber's `U(a, z)` for complex `a`, `z`: recurrences, connection formula, expansion | `parabolicU`, `weberH`, `weberH_connection`, `exists_weberH_asymptotics` | `SpecialFunctions/ParabolicCylinder.lean` |
| Tricomi's `U(a, b, z)` for all complex `a`, `b`: contiguous relations, connection formula, integral, expansion, behaviour at 0 | `tricomi`, `tricomiU`, `tricomi_connection`, `tricomiIntegral_eq_tricomi`, `exists_tricomi_asymptotics`, `exists_norm_tricomi_nat_le` | `SpecialFunctions/TricomiGeneral.lean` |
| The formula for `U` with two Kummer functions, `b ∉ ℤ` | `tricomiLog`, `tricomi_eq_tricomiLog` | `SpecialFunctions/Tricomi.lean`, `TricomiGeneral.lean` |
| Kummer's transformation and three-term relations | `kummer_transformation`, `kummer_three_term` | `SpecialFunctions/KummerRelations.lean` |
| Kummer's equation and series, for Mathlib's `regularizedHGFun` | `hasSum_kummer`, `hasDerivAt_kummer` | `SpecialFunctions/Kummer.lean` |
| Solutions given sector by sector: jumps and estimates | `IsSectorAngles`, `IsSectorial` | `RiemannHilbert/Sectors.lean` |
| Stirling's formula for `Γ(w + h)` in `|arg w| ≤ θ < π`, to every order | `exists_Gamma_stirling` | `SpecialFunctions/Stirling.lean` |
| Expansion of a function in Bernoulli polynomials (Euler-Maclaurin) | `norm_sub_sum_bernoulliFun_le` | `SpecialFunctions/Stirling.lean` |
| **Ch. 3**, Hermite Model RHP, `k ≥ 0`, with `Y_{k,1}`, `Y_{k,2}` and error `O(ζ⁻³)` | `hermiteRHP k` | `Model/Hermite.lean` |
| **Ch. 3**, explicit solution | `hermiteY k` | `Model/Hermite.lean` |
| **Ch. 3**, existence and uniqueness | `hermite_existsUnique` | `Model/Hermite.lean` |
| **Ch. 3**, the same under the weaker `I + O(ζ⁻¹)` | `hermiteWeak_existsUnique` | `Model/Hermite.lean` |
| **Ch. 3**, `det Y = det Ψ = 1` | `hermiteY_det`, `hermitePsi_det` | `Model/Hermite.lean` |
| **Ch. 3**, constant jumps of `Ψ`, and `Ψ' = A Ψ` | `hermitePsi_hasJump`, `hasDerivAt_hermitePsi` | `Model/Hermite.lean` |
| **Ch. 3**, reflection and parity symmetries | `hermiteY_conj`, `hermiteY_neg` | `Model/Hermite.lean` |
| Cauchy transform on the real line: Sokhotski-Plemelj, expansion, derivative | `cauchyTransform`, `exists_cauchyTransform_boundary`, `cauchyTransform_expansion` | `SpecialFunctions/CauchyTransform.lean` |
| Monic Hermite polynomials: recurrence, orthogonality, Cauchy transforms | `hermiteMonic`, `integral_hermiteMonic_mul`, `hermiteCauchy` | `SpecialFunctions/HermiteWeight.lean` |
| **Ch. 10**, Model RHP, with the condition `Ψ = H ζ^(ασ₃) E_k` at the origin | `piiRHP α s₁ s₂ s₃ s`, `IsFuchsian` | `Model/PainleveII.lean`, `RiemannHilbert/Fuchsian.lean` |
| **Ch. 10**, uniqueness and `det Ψ = 1`, for `α = 0` or `2α ∉ ℤ` | `pii_admissible` | `Model/PainleveII.lean` |
| **Ch. 10**, `tr (S₁ ⋯ S₆) = 2 cos 2πα` | `pii_trace_monodromy` | `Model/PainleveII.lean` |
| **Ch. 10 and 12**, parity `Ψ(-ζ) = σ₁ Ψ(ζ) σ₁` | `pii_parity` | `Model/PainleveIISymmetry.lean` |
| **Ch. 10**, residue `α σ₁` of `Ψ' Ψ⁻¹` at the origin | `pii_residue` | `Model/PainleveIISymmetry.lean` |
| **Ch. 10 and 12**, the Lax pair | `pii_lax_zeta`, `IsPIIFamily.lax_param` | `Model/PainleveIILax.lean` |
| **Ch. 10 and 12**, zero curvature | `pii_zero_curvature` | `Model/PainleveIILax.lean` |
| **Ch. 10 and 12**, `u'' = s u + 2 u³ - α` for `u = 2i (Ψ₁)₁₂` | `IsPIIFamily.equation`, `piiHom_equation` | `Model/PainleveIIEquation.lean`, `PainleveIIHomogeneous.lean` |
| **Ch. 10 and 12**, Hamiltonian, `Ψ₁` and `Ψ₂` in terms of `u`, `u'`, `H` | `IsPIIFamily.hasDerivAt_hamiltonian`, `IsPIIFamily.coeff_one`, `IsPIIFamily.coeff_two` | `Model/PainleveIIEquation.lean` |
| **Ch. 12**, Model RHP, `Ψ` bounded at the origin; uniqueness | `piiHomRHP s₁ s₂ s₃ s`, `piiHom_admissible` | `Model/PainleveII.lean` |
| **Ch. 12**, `S₁ ⋯ S₆ = 1` if and only if `s₁ + s₂ + s₃ + s₁ s₂ s₃ = 0` | `pii_cyclic_iff` | `Model/PainleveII.lean` |
| **Ch. 12**, the bounded problem is the case `α = 0` of Ch. 10 | `piiHom_isSolution_iff` | `Model/PainleveIIHomogeneous.lean` |
| **Ch. 12**, Schwarz symmetries and reality for real `s` | `piiHom_schwarz`, `piiHom_schwarz_imag`, `piiHom_coeff_real` | `Model/PainleveIIHomogeneous.lean` |
| **Ch. 12**, sign flip, solution without jumps | `piiHom_sign`, `piiHom_trivial` | `Model/PainleveIIHomogeneous.lean` |
| **Ch. 15**, Model RHP | `p34RHP α b κ c s`; the chapter has `b = 1`, `κ = p34Log α`, `c = p34Const α` | `Model/PainleveXXXIV.lean` |
| **Ch. 15**, the local form has the right jumps, for the chapter's `E_k` and for integer `α` and any `b` | `p34Local_hasJump`, `p34Rel_std`, `p34Rel_int` | `Model/PainleveXXXIV.lean` |
| **Ch. 15**, `J₁ J₂ J₃ J₄` and its trace `2 cos πα` | `p34_monodromy`, `p34_monodromy_trace` | `Model/PainleveXXXIV.lean` |
| **Ch. 15**, `det Ψ = 1` and uniqueness, for every `α` | `p34_admissible`, `p34_det_eq_one`, `p34_unique` | `Model/PainleveXXXIV.lean` |
| **Ch. 15**, the Lax pair | `p34_lax_zeta`, `p34_lax_s` | `Model/PainleveXXXIVLax.lean` |
| **Ch. 15**, `det A₋₁ = -α²/4` and the relations between `q, p, a, u, c` | `p34_det_residue`, `hasDerivAt_p34q`, `p34p_eq`, `hasDerivAt_p34u`, `hasDerivAt_p34a` | `Model/PainleveXXXIVLax.lean` |
| **Ch. 15**, the Painlevé XXXIV equation | `p34_equation`, `p34_equation'` | `Model/PainleveXXXIVLax.lean` |
| **Ch. 15**, Miura transformation to Painlevé II, both directions | `IsP2Solution.miura`, `IsP34Solution.miura`, `IsP34Solution.miura_recover`, `p34_isP2Solution` | `Model/PainleveXXXIVMiura.lean` |
| **Ch. 15**, special solutions for `α = ±1/2` and `α = ±1` | `isP34Solution_linear`, `isP34Solution_airy`, `isP34Solution_airyAi` | `Model/PainleveXXXIVMiura.lean` |
| **Ch. 15**, Schwarz symmetry and reality for real `s`, `α` | `p34_schwarz_std`, `p34Real_std`, `p34_real` | `Model/PainleveXXXIVSymmetry.lean` |
| Lax pairs for families of problems, compatibility condition | `IsLaxProblem`, `IsSolutionFamily.lax_z`, `.lax_s`, `.compatibility` | `RiemannHilbert/LaxFamily.lean` |
| Explicit local forms `Ψ = H F` and residues; right factors with fractional powers | `HasLocalForm`, `RayGauge.of_exp`, `RayGauge.of_exact` | `RiemannHilbert/LaxPair.lean` |
| **Ch. 13**, Model RHP | `pivRHP q s`, with the data `q : PIVParam` (`s₁, s₂, s₄, s₅, κ, ν, c₀, C₀`) and the conditions `PIVParam.IsData` | `Model/PainleveIV.lean` |
| **Ch. 13**, `M = J₁ J₂ J₃ J₄ J₅`, the monodromy equation, existence of `C₀` and `c₀` on the whole monodromy manifold | `pivCyclic_eq`, `piv_manifold_iff`, `PIVParam.IsData.manifold`, `exists_pivData` | `Model/PainleveIV.lean` |
| **Ch. 13**, the local form has the right jumps | `pivLocal_hasJump` | `Model/PainleveIV.lean` |
| **Ch. 13**, `det Ψ = 1` and uniqueness, for all parameters | `piv_admissible`, `piv_det_eq_one`, `piv_unique` | `Model/PainleveIV.lean` |
| **Ch. 13**, the Lax pair | `piv_lax_xi`, `piv_lax_s` | `Model/PainleveIVLax.lean` |
| **Ch. 13**, the first integrals `z² + u v = ν²`, `b c = 2i (z + κ)` and the equations for `b, c, z, u, v` | `piv_integral`, `piv_integral'`, `hasDerivAt_pivb`, `hasDerivAt_pivc`, `hasDerivAt_pivz`, `hasDerivAt_pivu`, `hasDerivAt_pivv` | `Model/PainleveIVLax.lean` |
| **Ch. 13**, the Painlevé IV equation with `α = 2κ - 1`, `β = -8ν²`, and `w = -2x - (log p₁₂)'` | `piv_isP4Solution`, `pivw_eq_logDeriv`, `IsPIVSystem.isP4Solution` | `Model/PainleveIVEquation.lean` |
| **Ch. 13**, Hamiltonian system, shift to the Hamiltonian of Jimbo and Miwa, `σ` form | `IsPIVSystem.hamilton`, `IsPIVSystem.hamiltonian_eq`, `pivHamiltonianJM_eq`, `IsPIVSystem.sigma_form`, `IsPIVSystem.sigma_form_JM`, `piv_sigma_eq` | `Model/PainleveIVEquation.lean` |
| **Ch. 13**, Riccati, Weber, `erfc`, `erfi` and rational solutions, dual rotation | `isP4Solution_riccati`, `isP4Solution_weber`, `isP4Solution_erfc`, `isP4Solution_erfi`, `isP4Solution_rational`, `IsP4Solution.dual` | `Model/PainleveIVEquation.lean` |
| **Ch. 13**, Schwarz symmetry and its consequences; the data of the gluing recipe satisfy its conditions | `piv_schwarz`, `piv_imag`, `pivGlue_isData`, `pivGlue_isReal` | `Model/PainleveIVSymmetry.lean` |
| **Ch. 13**, parabolic cylinder reduction: solution for every `s`, uniqueness, `Ψ₁`, `Ψ₂`, `A₋₁ = 0` | `pivPCSol_isSolution`, `pivPC_unique`, `pivPC_isPIVFamily`, `pivPC_exists`, `pivPCCoeff`, `pivPC_residue` | `Model/PainleveIVReduction.lean` |
| Local forms with a power and a logarithm at the origin, connection matrices | `sectorForm`, `logForm_hasJump`, `exists_connection`, `exists_logResidue` | `RiemannHilbert/LogForm.lean` |
| Right factors `z ^ a exp φ` with constant jumps on several rays | `expRight`, `isLaxProblem_expRight` | `RiemannHilbert/ExpGauge.lean` |
| Expansion of `W (ξ + s)` at infinity, locally uniformly in `s` | `isBigO_shift` | `RiemannHilbert/Shift.lean` |
| **Ch. 11**, Model RHP | `piRHP q s`, with the Stokes multipliers `q : PIStokes` and the condition `PIStokes.IsCyclic` | `Model/PainleveI.lean` |
| **Ch. 11**, the Stokes manifold, Kapaev's coordinates and the five charts | `PIStokes.isCyclic_iff`, `isCyclic_ofKapaev`, `IsKapaev.shift`, `IsKapaev.exists_chart`, `isKapaev_chart_iff` | `Model/PainleveI.lean` |
| **Ch. 11**, tronquée and tritronquée data, the table of the five points | `isKapaev_tronquee_iff`, `isKapaev_tritronquee_iff`, `tritronquee_isKapaev`, `tritronquee_shift`, `ofKapaev_tritronquee` | `Model/PainleveI.lean` |
| **Ch. 11**, `det Ψ = 1` and uniqueness | `pi_det_eq_one`, `pi_unique` | `Model/PainleveI.lean` |
| **Ch. 11**, Theorem (i): the Lax pair and `2 a₁ = H² - y` | `pi_lax_zeta`, `pi_lax_s`, `piY_eq` | `Model/PainleveILax.lean` |
| **Ch. 11**, Theorem (ii): the canonical Lax pair | `pi_lax_canonical` | `Model/PainleveILax.lean` |
| **Ch. 11**, Theorem (iii): `y'' = 6 y² + s` and the Hamiltonian | `pi_equation`, `pi_hamiltonian`, `hasDerivAt_piH` | `Model/PainleveILax.lean` |
| **Ch. 11**, Schwarz symmetry, reality; only the first tritronquée point is real | `pi_schwarz`, `pi_real`, `isReal_ofKapaev`, `isReal_tritronquee_iff` | `Model/PainleveISymmetry.lean` |
| **Ch. 11**, the five-fold rotation | `pi_rotation`, `pi_rotation_coeff`, `pi_rotation_y`, `tritronquee_rotation` | `Model/PainleveIRotation.lean` |
| **Auxiliary ($\mathrm{P}_{\mathrm{I}}^{(2)}$, outside Ch. 11)**, fourth-order model: `det Ψ = 1`, uniqueness, Schwarz symmetry | `pi2RHP t s`, `pi2_det_eq_one`, `pi2_unique`, `pi2_schwarz` | `Model/PainleveITwo.lean` |
| **Auxiliary ($\mathrm{P}_{\mathrm{I}}^{(2)}$, outside Ch. 11)**, fourth-order equation, Hamiltonian | `pi2_equation`, `pi2_hamiltonian`, `hasDerivAt_pi2H` | `Model/PainleveITwoLax.lean` |
| **Auxiliary ($\mathrm{P}_{\mathrm{I}}^{(2)}$, outside Ch. 11)**, three linear equations, KdV equation, reality | `pi2_lax_canonical`, `pi2_lax_canonical_t`, `pi2_kdv`, `pi2_real` | `Model/PainleveITwoKdV.lean` |
| Bounded solutions with constant jumps on several rays | `partialProd`, `exists_entire_of_bounded`, `entire_mul_sectorForm` | `RiemannHilbert/BoundedForm.lean` |
| Right factors `ζ ^ (-σ₃/4) M exp (-ζ ^ (1/2) p(s, ζ) σ₃)` with a polynomial `p`: uniqueness, Lax pair, trace of `A²` | `sqrtRHP`, `IsSqrtData.admissible`, `IsSqrtFamily.lax_s`, `IsSqrtFamily.lax_zeta`, `IsSqrtFamily.tendsto_trace_sq`, `sqrt_schwarz` | `Model/SqrtProblem.lean`, `Model/SqrtSymmetry.lean` |
| **Ch. 7**, Model RHP of the text, with `exp (s/(2ζ) σ₃) ζ ^ (α/2 σ₃)` and the matrices `1, J₁, J₃⁻¹` at the origin | `hardEdgePIIIRHP α s`, `hardEdgePIIIForm_one`, `hardEdgePIIIForm_two`, `hardEdgePIIIForm_three`, `hardEdgePIIIRHP_rightFactor` | `Model/HardEdgePainleveIII.lean` |
| **Ch. 7**, the matrices `1, J₁, J₃⁻¹` are consistent with the jumps | `isEssForm_hardEdgePIIIConn` | `Model/HardEdgePainleveIII.lean` |
| **Ch. 7**, `det Ψ = 1`, uniqueness, Schwarz symmetry | `hardEdgePIII_det_eq_one`, `hardEdgePIII_unique`, `hardEdgePIII_schwarz` | `Model/HardEdgePainleveIII.lean` |
| **Ch. 7**, the Lax pair with `A₋₁`, `A₋₂` and `B = -A₋₂ / (s ζ)` | `IsHardEdgePIIIFamily.lax_zeta`, `IsHardEdgePIIIFamily.lax_s` | `Model/HardEdgePainleveIII.lean` |
| **Ch. 7**, the invariants `det A₋₂ = -s²/4` and `tr (A₋₁ A₋₂) = -α s / 2`, `b₂ = i s y`, and `a₁' = y` | `IsHardEdgePIIIFamily.det_A₂`, `IsHardEdgePIIIFamily.trace_A₁_mul_A₂`, `IsPIIIFamily.A₂_apply`, `IsHardEdgePIIIFamily.hasDerivAt_a₁` | `Model/HardEdgePainleveIII.lean`, `Model/PainleveIIIEquation.lean` |
| **Ch. 7**, the Painlevé III (D₇) equation with `+α/s²`, its canonical form with `+4α`, reality of `y` | `IsHardEdgePIIIFamily.painleveIII`, `IsHardEdgePIIIFamily.painleveIII_canonical`, `IsHardEdgePIIIFamily.conj_y` | `Model/HardEdgePainleveIII.lean` |
| **Ch. 7**, relation to the general problem below | `hardEdgePIII_isSolution_iff`, `IsHardEdgePIIIFamily.isPIIIFamily` | `Model/HardEdgePainleveIII.lean` |
| **Ch. 7**, general `β`: the problem with the matrices `E k` and the exponent `β/2` at the origin as data | `piiiRHP α β E s`, `IsPIIIData` | `Model/PainleveIII.lean` |
| **Ch. 7**, general `β`: two consistent choices of the matrices `E k`, for `β = -α` and `β = α` | `isPIIIData_neg`, `isPIIIData_self` | `Model/PainleveIII.lean` |
| **Ch. 7**, general `β`: `det Ψ = 1`, uniqueness, Schwarz symmetry | `piii_det_eq_one`, `piii_unique`, `piii_schwarz` | `Model/PainleveIIISymmetry.lean` |
| **Ch. 7**, general `β`: the Lax pair with `A₋₁`, `A₋₂` and `B = -A₋₂ / (s ζ)` | `IsPIIIFamily.lax_zeta`, `IsPIIIFamily.lax_s` | `Model/PainleveIIILax.lean` |
| **Ch. 7**, general `β`: the invariants `det A₋₂ = -s²/4` and `tr (A₋₁ A₋₂) = β s / 2` | `IsPIIIFamily.det_A₂`, `IsPIIIFamily.trace_A₁_mul_A₂` | `Model/PainleveIIILax.lean`, `Model/PainleveIIIEquation.lean` |
| **Ch. 7**, general `β`: `b₂ = i s y`, `a₁' = y`, the Painlevé III (D₇) equation and its canonical form | `IsPIIIFamily.A₂_apply`, `IsPIIIFamily.hasDerivAt_a₁`, `IsPIIIFamily.painleveIII`, `IsPIIIFamily.painleveIII_canonical` | `Model/PainleveIIIEquation.lean` |
| **Ch. 7**, general `β`: reality of `y` | `piii_real` | `Model/PainleveIIISymmetry.lean` |
| Linear equations for problems with essential singularities at infinity and at the origin | `hasDerivAt_of_smul`, `hasDerivAt_param_of_smul`, `isBigO_deriv_at_zero` | `RiemannHilbert/TwoPoint.lean` |
| Local forms `(Q + O(z)) diag (z ^ (a i) exp (c i / z)) E k` at the origin | `essForm`, `IsEssForm`, `IsEssForm.isBigO_logDeriv`, `HasEssExpansion.isBigO_logDeriv_param`, `ModelRHP.Admissible.of_isBigO_one` | `RiemannHilbert/EssentialForm.lean` |
| **Ch. 14**, Model RHP (rotated horizontal form), for all complex `α₁, α₂, β₁, β₂` | `PVParam`, `pvRHP q s` | `Model/PainleveV.lean` |
| **Ch. 14**, monodromy around `±1`, and the local forms have the right jumps | `pv_monodromy_left`, `pv_monodromy_right`, `pvLocalLeft_hasJump`, `pvLocalRight_hasJump`, `pvLocalLeft_eq`, `pvLocalRight_eq` | `Model/PainleveV.lean` |
| **Ch. 14**, `det Ψ = 1`, uniqueness | `pv_det_eq_one`, `pv_unique` | `Model/PainleveV.lean` |
| **Ch. 14**, the Lax pair and its coefficients in terms of `Ψ₁` | `IsPVFamily.lax_zeta`, `IsPVFamily.lax_s`, `pvA_sum`, `pvB₀_eq` | `Model/PainleveVLax.lean` |
| **Ch. 14**, `det A₋₁ = -α₁²`, `det A₁ = -α₂²`, and the equations for `A₋₁'`, `A₁'` | `IsPVFamily.det_ALeft`, `IsPVFamily.det_ARight`, `IsPVFamily.hasDerivAt_ALeft`, `IsPVFamily.hasDerivAt_ARight` | `Model/PainleveVLax.lean` |
| **Ch. 14**, `σ'`, `σ` in terms of the residues, the `σ`-form, the case of the sine kernel | `IsPVFamily.hasDerivAt_sigma`, `IsPVFamily.sigma_eq_trace`, `IsPVFamily.trace_coeff`, `IsPVFamily.sigma_form`, `IsPVFamily.sigma_form_JMMS` | `Model/PainleveVEquation.lean` |
| **Ch. 14**, the Jimbo–Miwa–Okamoto form, Hamilton's equations | `IsPVFamily.sigma_form_JMO`, `IsPVFamily.hamilton`, `IsPVFamily.hamiltonian_eq` | `Model/PainleveVEquation.lean` |
| **Ch. 14**, the Painlevé V equation for `y` and for `1 / y` | `IsPVFamily.isP5Solution`, `IsPVFamily.isP5Solution_inv`, `IsP5Solution.eq_div` | `Model/PainleveVEquation.lean` |
| **Ch. 14**, the explicit solution for `α₁ = α₂ = β₁ = β₂ = 0` | `pvTrivial_isSolution`, `pvTrivial_isBigO` | `Model/PainleveVSpecial.lean` |
| **Ch. 14**, the jumps for the sine kernel and the map to the problem of Its, Izergin, Korepin and Slavnov | `pvPure_J`, `pvIIKS_hasJump_segment`, `pvIIKS_no_jump`, `pvIIKS_matrix` | `Model/PainleveVSpecial.lean` |
| Rays from any base point, poles at any point | `Ray.ofAngleAt`, `rayGauge_expRight_at`, `hasExpansion_inv_sub`, `exists_logResidue_at`, `ModelRHP.Admissible.of_localForms` | `RiemannHilbert/SeveralPoints.lean`, `RiemannHilbert/LogForm.lean`, `RiemannHilbert/LaxPair.lean` |
| **Ch. 18**, Model RHP (ten rays, `4 × 4`), for all complex `s₁, s₂, τ` | `tacRHP`, `tacShiftRHP`, `tacShift_isSolution_iff` | `Model/Tacnode.lean` |
| **Ch. 18**, the jumps multiply to one, determinant, uniqueness | `tacJump_cyclic`, `tac_admissible`, `tacShift_det`, `tacShift_unique` | `Model/Tacnode.lean` |
| **Ch. 18**, the Lax pair along any curve in `(s₁, s₂, τ)`, the compatibility condition | `IsTacFamily.lax_z`, `IsTacFamily.lax_t`, `IsTacFamily.hasDerivAt_U` | `Model/TacnodeLax.lean` |
| **Ch. 18**, two identities from the traces of `U²` and `U⁴` | `IsTacFamily.trace_two`, `IsTacFamily.trace_four` | `Model/TacnodeTrace.lean` |
| **Ch. 18**, the matrix `Ψ₁` and the matrix `U` in terms of `c, c̃, d, d̃` and two more functions; the closed system for them | `IsTacFamily.coeff_one_eq`, `IsTacFamily.U_eq`, `IsTacFamily.hasDerivAt_d`, `IsTacFamily.hasDerivAt_X`, `IsTacFamily.hasDerivAt_c`, `IsTacFamily.mul_c` | `Model/TacnodeAlgebra.lean`, `Model/TacnodeEquation.lean` |
| **Ch. 18**, the symplectic symmetry, `ζ ↦ -ζ`, Schwarz reflection | `tac_inv_transpose`, `tac_coeff_symm`, `tac_isSolution_neg`, `tac_schwarz` | `Model/TacnodeSymmetry.lean` |
| **Ch. 18**, Painlevé II, and the entries `c, c̃, d, d̃, b, b̃, β, β̃` of `Ψ₁` | `IsTacFamily.hasDerivAt_tacq`, `IsTacFamily.hasDerivAt_tacp`, `IsTacFamily.tacq_eq`, `IsTacFamily.painleveII`, `IsTacFamily.entries`, `IsTacFamily.entries_off` | `Model/TacnodePainleve.lean` |
| **Ch. 9**, Model RHP (ten rays, `4 × 4`), for all complex `s₁, s₂, l` | `htacRHP` | `Model/HardEdge.lean` |
| **Ch. 9**, the connection matrix at the origin exists for every `ν`, with and without logarithm | `isHtacConn_generic`, `isHtacConn_log`, `exists_isHtacConn` | `Model/HardEdgeJump.lean` |
| **Ch. 9**, the local form has the right jumps, determinant, uniqueness, `ζ ↦ -ζ` | `htacLocal_hasJump`, `htac_det_eq_one`, `htac_unique`, `htac_isSolution_neg` | `Model/HardEdge.lean` |
| **Ch. 9**, the problem does not depend on the choice of the connection matrix; the symplectic symmetry | `IsHtacConn.isSolution`, `htac_inv_transpose` | `Model/HardEdgeSymmetry.lean` |
| **Ch. 9**, Schwarz reflection | `htac_schwarz` | `Model/HardEdgeSchwarz.lean` |
| **Ch. 9**, the simple pole of `Ψ' Ψ⁻¹` at the origin, the Lax pair along any curve of parameters, compatibility | `htac_exists_residue`, `htac_residue_symm`, `IsHtacFamily.lax_z`, `IsHtacFamily.lax_t`, `IsHtacFamily.compatibility` | `Model/HardEdgeLax.lean` |
| **Ch. 9**, for `r₁ = r₂ = 1`, `s₁ = s₂`: the form of `Ψ₁`, the matrices `U, V, W`, Painlevé II with the term `-ν`, the entries `b, c, d, h` and the relations for `g` and `f` | `IsHtacFamily.coeff_one_eq`, `IsHtacFamily.lax_z_symm`, `IsHtacFamily.lax_t_symm`, `IsHtacFamily.painleveII`, `IsHtacFamily.entries` | `Model/HardEdgeAlgebra.lean`, `Model/HardEdgePainleve.lean` |
| **Ch. 5**, Model RHP on `(-∞, 1]`, with the local forms at `0` and `1` | `HGParam`, `HGParam.hgRHP`, `HGParam.IsLocal` | `Model/Hypergeometric.lean` |
| **Ch. 5**, the solution, the formula with `₂F₁ (1/ζ)`, the Fuchsian equation, `det Ψ = 1` | `HGData.hgSol`, `HGParam.hgSol_apply`, `HGData.hasDerivAt_hgSol`, `HGData.det_hgSol` | `Model/HypergeometricSolution.lean`, `Model/Hypergeometric.lean` |
| **Ch. 5**, it solves the problem, and it is the only solution | `HGParam.hgSol_isSolution`, `HGParam.hgRHP_regular`, `HGParam.hgRHP_unique` | `Model/Hypergeometric.lean` |
| **Ch. 5**, the jump on `(0, 1)` is the trigonometric matrix `M₁`; `det M₁ = 1`, `M_∞ M₁ M₀ = I` | `HGData.Connection.monodromy_eq`, `HGParam.det_M₁`, `HGParam.MInf_mul_M₁_mul_M₀` | `Model/HypergeometricConnection.lean`, `Model/Hypergeometric.lean` |
| **Ch. 5**, `p₁₂ p₂₁`, `det A₀`, `det A₁`, `A₁` in terms of `Ψ₁` | `HGParam.pCoeff_mul`, `HGData.det_A₀`, `HGData.det_A₁`, `HGParam.A₁_eq` | `Model/HypergeometricConnection.lean`, `Model/HypergeometricEquation.lean` |
| `₂F₁` on the unit disk: derivative, contiguous relations, the coefficient at `x = 1` | `hasDerivAt_gauss`, `gauss_contiguous`, `tendsto_gauss_one`, `connection_coeff` | `SpecialFunctions/GaussHypergeometric.lean`, `SpecialFunctions/GaussConnection.lean` |
| Linear equations `Y' = A Y` on star-shaped domains, comparison of solutions | `exists_hasDerivAt_mul`, `exists_eq_mul_const`, `exists_frobenius` | `RiemannHilbert/StarEquation.lean`, `RiemannHilbert/FuchsianSolution.lean`, `Model/HypergeometricFrobenius.lean` |
| Problems on a segment (rays which overlap) | `ModelRHP.Regular`, `Regular.det_eq_one`, `Regular.unique` | `RiemannHilbert/Basic.lean` |
| **Ch. 17**, the Pearcey model RHP (3 × 3, six rays) | `pearceyRHP`, `pearceyRHP_admissible`, `pearceyJump_cyclic` | `Model/Pearcey.lean` |
| **Ch. 17**, the Pearcey integrals `p₀, …, p₅`: relations, `p''' - ρ p' - ζ p = 0`, `∂_ρ p = p'' / 2` | `pearceyP`, `pearceyD`, `pearceyD_relations`, `pearceyD_three`, `hasDerivAt_pearceyD_param` | `SpecialFunctions/PearceyIntegral.lean` |
| **Ch. 17**, the explicit solution, its asymptotics with `M₁`, existence | `pearceyPsi`, `pearceyPsi_isBigO_atInfinity`, `pearceyPsi_isSolution` | `Model/Pearcey.lean`, `Model/PearceyAsymptotics.lean` |
| **Ch. 17**, uniqueness, `det Ψ = 1`, `det Φ = -(2π)^(3/2) exp (ρ²/2)` | `pearcey_unique`, `pearcey_det_eq_one`, `det_pearceyPhi` | `Model/PearceyAsymptotics.lean` |
| **Ch. 17**, the Lax pair, zero curvature, the parity and Schwarz symmetries | `pearceyPsi_hasDerivAt`, `pearceyPsi_hasDerivAt_param`, `pearcey_zero_curvature`, `pearceyPsi_neg`, `conj_pearceyPsi` | `Model/PearceyLax.lean` |
| Integrals along rays, contour deformation, and the method of steepest descent for quartic exponents, with uniform errors | `rayIntegral_sub_rayIntegral`, `rayIntegral_quartic_expansion`, `quarticAxis_line`, `quarticAxis_corner` | `SpecialFunctions/RayIntegral.lean`, `SpecialFunctions/QuarticLaplace.lean`, `SpecialFunctions/QuarticValleys.lean`, `SpecialFunctions/QuarticAxis.lean` |
| **Ch. 6**, the general Meijer-G model RHP (`(r + 1) × (r + 1)`, three rays), its data | `meijerRHP`, `IsMeijerParam`, `meijerRho`, `meijerJump`, `meijerL0_conjTranspose_mul` | `Model/GeneralMeijer.lean` |
| **Ch. 6**, the functions `G^{m,0}_{0,q}`: Mellin-Barnes integral, equation, connection formula, behavior at 0 | `meijerG`, `eulerProd_meijerG`, `meijerG_eq_sum`, `isOriginO_meijerG`, `meijerG_singleton_eq_series` | `SpecialFunctions/LoopIntegral.lean`, `SpecialFunctions/MeijerG.lean`, `SpecialFunctions/MeijerOrigin.lean`, `SpecialFunctions/MeijerSeries.lean` |
| **Ch. 6**, the expansion of `G^{q,0}_{0,q}` at infinity, with all coefficients | `tendsto_meijerG_univ`, `exists_norm_meijerMode_sub_le`, `cyclicQ` | `SpecialFunctions/GammaLaplace.lean`, `SpecialFunctions/MeijerLaplace.lean`, `SpecialFunctions/TailEstimate.lean`, `SpecialFunctions/CyclicSystem.lean`, `SpecialFunctions/CyclicInfinity.lean`, `SpecialFunctions/MeijerInfinity.lean` |
| **Ch. 6**, the explicit solution: jumps, column bounds at 0, asymptotics with `M₁`, existence | `meijerPsi`, `meijerPsi_hasJump`, `meijerPsi_localBehavior`, `meijerPsi_isBigO`, `meijerPsi_isSolution` | `Model/GeneralMeijerSolution.lean`, `Model/GeneralMeijerOrigin.lean`, `Model/GeneralMeijerAsymptotics.lean`, `Model/GeneralMeijerTheorem.lean` |
| **Ch. 6**, uniqueness and `det Ψ = 1` | `meijer_unique`, `meijer_det_eq_one` | `Model/GeneralMeijerTheorem.lean` |
| **Ch. 6**, the companion equation, the first row and the trace of `M₁`, monodromy | `meijerPsi_hasDerivAt`, `meijerQ_zero_one`, `meijerM1_row_zero`, `trace_meijerM1`, `meijerW_monodromy` | `Model/GeneralMeijerLax.lean` |
| **Ch. 6**, the Muttalib-Borodin case, Schwarz reflection | `meijerJ1_muttalibBorodin`, `meijerJ3_muttalibBorodin`, `meijerPsi_schwarz` | `Model/GeneralMeijerMuttalibBorodin.lean`, `Model/GeneralMeijerSchwarz.lean` |
| Uniqueness from one known solution, when the entries are not bounded by integrable powers | `ModelRHP.IsSolution.eq_of_weak`, `IsAlmostO` | `RiemannHilbert/Reference.lean`, `RiemannHilbert/AlmostPower.lean` |
| **Ch. 6 ($3\times 3$ case $r = 2$)**, the Meijer-G model RHP for `θ = 1/2` (3 × 3, three rays), its explicit matrices | `mgRHP`, `mgPsi`, `mgC0`, `mgPsi_eq` (relation to general `r`) | `Model/HardEdgeMeijer.lean` |
| **Ch. 6 ($3\times 3$ case $r = 2$)**, existence, uniqueness, `det Ψ = 1`, for every `α > -1` | `mgPsi_isSolution`, `mg_unique`, `mg_det_eq_one` | `Model/HardEdgeMeijerTheorem.lean` |
| **Ch. 6 ($3\times 3$ case $r = 2$)**, the first order system, the first row and the trace of `M₁` | `mgPsi_hasDerivAt`, `mgM1_row_zero`, `trace_mgM1` | `Model/HardEdgeMeijerTheorem.lean` |
| **Ch. 6 ($3\times 3$ case $r = 2$)**, connection formulas, series of `g₀`, monodromy and its eigenvalues, Schwarz reflection | `mgG3_sub_eq`, `mgG3_add_eq`, `mgG2_add`, `mgG3_connection`, `mgG0_eq_series`, `mg_monodromy`, `det_sub_mgMonodromy`, `mgPsi_schwarz` | `Model/HardEdgeMeijerFormulas.lean` |
| **Ch. 6**, the entrywise condition at 0, if the parameters differ by less than one | `meijerPsi_isSolution_entry`, `meijer_unique_entry` | `Model/GeneralMeijerEntrywise.lean` |
| **Ch. 19**, Model RHP (six rays, `3 × 3`), for all complex `s₁, …, s₄, y`; the cyclic relation; real data | `p43RHP`, `p43_cyclic_iff`, `p43_real_relation` | `Model/PainleveIVThree.lean` |
| **Ch. 19**, determinant, uniqueness, decay of the jumps, the solution without jumps | `p43_det_eq_one`, `p43_unique`, `p43_damped`, `p43_trivial` | `Model/PainleveIVThree.lean` |
| **Ch. 19**, the threefold symmetry and the form of `Ψ₁`; the reflection | `p43_rotation`, `p43_coeff_one`, `p43_schwarz`, `p43_coeff_real` | `Model/PainleveIVThreeSymmetry.lean` |
| **Ch. 19**, the Lax pair, compatibility, the system for `φ₁, φ₂, φ₃`, Painlevé IV | `IsP43Family.lax_zeta`, `IsP43Family.lax_y`, `IsP43Family.hasDerivAt_U`, `IsP43Family.deriv_phi₁`, `deriv_phi₂`, `deriv_phi₃`, `IsP43Family.painleveIV`, `IsP43Family.phi_add`, `IsP43Family.conj_P` | `Model/PainleveIVThreeLax.lean` |
| **Reduction**, hard-edge tacnode (Ch. 9) with `α = -1/2` (`ν = 0`) is the tacnode problem (Ch. 18) | `htac_zero_isSolution_iff`, `htac_zero_eq_tac` | `Model/DegenerationHardEdgeTacnode.lean` |
| **Reduction**, Painlevé XXXIV (Ch. 15) with `α = 0`, `b = 1` is the Airy parametrix (Ch. 1) at `ζ + s` | `p34Airy_isSolution`, `p34_eq_airy` | `Model/DegenerationP34Airy.lean` |
| **Reduction**, confluent hypergeometric (Ch. 4) with `β = 0` in terms of Bessel functions `K` | `chPsi_zero_eq_right`, `chPsi_zero_eq_left`, `chPsi_zero_sector_one_real` | `Model/DegenerationConfluentBessel.lean` |
| **Reduction**, the even and the odd part of the Bessel kernel at the origin (Ch. 4) are hard-edge Bessel kernels (Ch. 2) | `besselOriginKernel_add`, `besselOriginKernel_sub` | `Model/DegenerationBesselFold.lean` |
| **Reduction**, general Meijer-G (Ch. 6) with `r = 1` is the Bessel parametrix (Ch. 2) | `meijerG_univ_eq_besselK`, `meijerG_zero_eq_besselJ`, `meijerPsi_eq_besselPsi_upper`, `meijerPsi_eq_besselPsi_lower` | `Model/DegenerationMeijerBessel.lean` |
| **Reduction**, Painlevé V (Ch. 14) with `α₂ = β₂ = 0` is the confluent hypergeometric parametrix (Ch. 4) at `s (ζ + 1)` | `pvConfluent_isSolution`, `pv_eq_chPsi` | `Model/DegenerationPVConfluent.lean` |
| **Ch. 8**, the hard-edge Pearcey integrals `p₀, p₋, p_u, p_l`, their equation and connection formulas | `hepP`, `hepV`, `hpRecessive_eq_integral`, `hp_ode`, `hepV_ode`, `hepP_sub_shift`, `hepP_add_two_pi` | `SpecialFunctions/HardEdgePearceyIntegral.lean`, `Model/HardEdgePearceyTheorem.lean` |
| **Ch. 8**, the formal solution with `d₁, d₂`, and the asymptotics of the integrals | `exists_isHepSeries`, `exists_hepP_sub_le`, `exists_hepN_sub_le`, `exists_hepV_sub_le` | `SpecialFunctions/HardEdgePearceySeries.lean`, `…Asymptotics.lean` |
| **Ch. 8**, the model RHP with a condition at 0, the explicit solution, its jumps and its expansion, `det L = 1` | `hpRHP`, `hpPsi`, `hpPsi_hasJump`, `hpPsi_isBigO`, `det_hpL` | `Model/HardEdgePearcey.lean`, `Model/HardEdgePearceyInfinity.lean` |
| **Ch. 8**, existence, uniqueness, `det Ψ = 1`, for all real `α` and `σ` | `hpPsi_isSolution`, `hp_unique`, `hpPsi_det`, `hp_admissible` | `Model/HardEdgePearceyTheorem.lean`, `Model/HardEdgePearceyOrigin.lean` |
| **Ch. 8 (3-ray adjoint)**, first order system, Wronskian, monodromy and its eigenvalues, Schwarz reflection | `hpPsi_hasDerivAt`, `det_hpPhi`, `hpW_monodromy`, `det_sub_hpMonodromy`, `hpPsi_schwarz` | `Model/HardEdgePearceyTheorem.lean` |
| **Ch. 8 (direct 6-ray)**, exact rays $0, \pm\frac{\pi}{4}, \pm\frac{3\pi}{4}, \pi$, jumps, $\det\Phi_\alpha = \zeta^{-\alpha}$, ODE, asymptotics | `kmfwPhi`, `kmfwPhi_hasJump`, `kmfwPhi_det`, `kmfwPhi_hasDerivAt`, `kmfwPhi_isBigO`, `kmfwPhi_isBigO_left` | `Model/HardEdgePearceyDirect.lean` |
| **Ch. 8 (direct 6-ray)**, existence ($\alpha > -1$, $\tau \in \mathbb{R}$), origin behavior, 3-parameter left-gauge classification, strict uniqueness under $\mathcal{O}(\zeta^{-1})$ or ODE | `kmfwPhi_isSolution`, `kmfwPhi_isSolution_pos`, `kmfwRHP_det`, `kmfwRHP_classification`, `kmfwStrongRHP_unique`, `kmfwRHP_unique_of_ode` | `Model/HardEdgePearceyDirectTheorem.lean` |
| Expansions in `1/z`: uniqueness of the coefficients, sums, products | `HasExpansion` | `RiemannHilbert/Expansion.lean` |
| Lax pairs from constant jumps: equation in `ζ`, equation in a parameter | `hasDerivAt_of_tendsto`, `hasDerivAt_param_of_expansion`, `HasExpansion.deriv_of_gauge` | `RiemannHilbert/Isomonodromy.lean` |
| Fuchsian points: local form from a growth condition, residue of `Ψ' Ψ⁻¹` | `exists_isFuchsian`, `IsFuchsian.isBigO_logDeriv` | `RiemannHilbert/Fuchsian.lean` |
| Symmetries `ζ ↦ -ζ`, `ζ ↦ conj ζ` of model problems | `ModelRHP.IsSolution.comp_neg`, `.comp_conj`, `.sandwich` | `RiemannHilbert/Symmetry.lean` |
| Rotation `ζ ↦ c ζ` of model problems, for unimodular `c` | `ModelRHP.IsSolution.comp_rot` | `Model/PainleveIVThreeSymmetry.lean` |
| Problems on the real axis, admissibility for bounded problems | `realRays`, `Admissible.of_bounded` | `RiemannHilbert/RealAxis.lean` |
| Previous literature equivalences across all 19 chapters (Vanlessen, KMVAV, DIK, IK, FMS, ILP, Kapaev, Dai–Kuijlaars, Claeys–Krasovsky, CK, CKV, IKO, Delvaux, Kuijlaars–Molag, Miller, DMM, BJM, Deift–Zhou, DKMVZ, Bleher–Kuijlaars, Duits–Geudens, Wang–Zhu) | `vanlessenBesselPsi_isSolution`, `dikPsi_hasJump_outward`, `hgSol_eq_ilpPhi_mul`, `kapaev_asymp_eq`, `dkPsi_origin_equiv`, `ckPsi_local_posI`, `ikoFnPii_cutShift_eq`, `iko2008_left_freedom`, `wangZhu_m_hasJump`, `millerQ_hasJump`, `duitsGeudens_hasJump`, `kmPhi_asymptotics` | `Model/LiteratureEquivA.lean`, `Model/LiteratureEquivB.lean`, `Model/LiteratureEquivC.lean`, `Model/LiteratureEquivPC.lean`, `Model/LiteratureEquivHigher.lean`, `Model/LiteratureEquivPainleve.lean`, `RiemannHilbert/Gauge.lean` |
| Extended model properties (DKMVZ Airy gauge, $\sigma_2$-gauge, 6-ray tacnode collapse, etc.) | `airyDKMVZLeft_mul_airyLeft`, `piiSigma2_isSolution_iff`, `tac_collapse_6ray` | `Model/*Ext.lean` |

## Differences from the text

* Ch. 1: the problem `airyRHP` asks only for the leading term, with error `O(ζ^(-3/2))`. That is
  enough for uniqueness. The higher terms are then a theorem about the solution (`airy_expansion`).
* Ch. 2: the prescribed term `Ψ₁(α) ζ^(-1/2)` is part of the problem, with error `O(ζ⁻¹)`. The
  coefficient `Ψ₂(α)` is not included.
* Ch. 2: for `|arg ζ| > 2π/3` the solution `besselPsi` is written with `K_α(± 2ζ^(1/2))`. The
  formula printed in the chapter, with Hankel functions of `2(-ζ)^(1/2)`, is `besselPsiHankel`.
  `besselPsiHankel_eq` proves that the two are the same function for every real `α`.
* Mathlib has `J` but not `Y` or the Hankel functions. Here `Y_ν` is the limit of
  `(J_μ cos (πμ) - J_{-μ}) / sin (πμ)` as `μ → ν` [DLMF 10.2.3], which is proved to exist for every
  complex order, and `H = J ± iY` [DLMF 10.4.3].
* Ch. 2: `α` is real. The extension to complex `α` with `Re α > -1` is not included.
* Ch. 1 and 2: the differential equations in `ζ` and the symmetry relations are not included.
* Ch. 16 (Parabolic Cylinder): the focusing and defocusing forms are deduced from the complex-parameter Miller form (`Model/Miller.lean`) with `ξ = ζ/√2` (`pcPsi_eq`). In the defocusing case `ν`
  is negative, `ν = -ν_d`. The value at `ζ = 0`, the limit `r₀ → 0`, and the NLS asymptotics are not included.
* Ch. 4: the solution is assembled from the 3-ray Tricomi building block (`Model/EndpointCH.lean`) with `κ = β`, `ν = α`, times
  constant matrices, instead of `H_R` and `H_L`. In the sectors `Ω₂, Ω₃, Ω₆, Ω₇` the condition on the
  first column is required for every `α`; when `Re α < 0`, or `Re α = 0` and `α ≠ 0`, it follows from
  the bound on all entries.
* Ch. 4: the reflection `ζ ↦ -ζ` and 6-ray reductions are proved in `Model/ConfluentCHExt.lean`; the half-plane form of the expansion and the
  gluing recipe are not included.
* Ch. 4 and `EndpointCH`: `tricomi a b L` is `U(a, b, exp L)`, so that both sides of the cut are values of one
  entire function of `L`. For integer `b` it is the limit in `b`. The expansion is proved up to and
  including the cut, `|Im L| ≤ π`.
* `EndpointCH` (helper for Ch. 4): the problem only asks that `H₀` is holomorphic near `0`; that it is invertible is then proved.
  The eigenvector relation of `F^±` with the monodromy matrix, Schwarz symmetry, cyclic relation, weaker origin condition, logarithmic case `ν = 0`, and gluing recipes are not included.
* Ch. 16 (Miller form): `weberH s z` is the entire function `exp (z²/4) U(s - 1/2, z)`. It absorbs the exponential
  factors, so that the solution `millerP` has no exponentials. For `p ∈ iℤ` the solution is given by the same formula with `U`, not by Cauchy integrals. The 4-ray collapse `millerZ_hasJump_fourRay` is proved in `Model/ParabolicCylinderExt.lean`.
* Ch. 3 (Birth-of-a-Cut Hermite): the boundary values come from the Sokhotski-Plemelj formula for Lipschitz functions
  instead of shifting the contour. The formula with `erfc` is not included; rescaled weight jumps are proved in `Model/LiteratureEquivC.lean`, and the Laguerre companion RHP is proved in `Model/HermiteExt.lean`.
* Ch. 10 and 12 (Inhomogeneous and Homogeneous Painlevé II): existence of the solution is a hypothesis. So are its holomorphy in `s` and the
  expansion up to `Ψ₃ ζ⁻³ + O(ζ⁻⁴)`, locally uniformly in `s`, as in the proposition of Ch. 12. All
  this is the structure `IsPIIFamily`.
* Ch. 10: the matrices `E k` satisfy `E (k+1) = E k * J k` along the rays, and the relation for one turn
  around the origin, as in the text. Lean numbers the sectors from the negative axis, by increasing
  angle, so its indices are not those of the sectors `Ω_k` of the text.
  Uniqueness is proved for `α = 0` or `2α ∉ ℤ`; the resonant case with logarithms is not included.
* Ch. 10: the sign of `α` in the equation is fixed by `s₁ + s₂ + s₃ + s₁ s₂ s₃ = -2i sin πα`. The
  local form alone does not distinguish `α` from `-α`.
* Ch. 12: solvability for every real `s`, the Airy limit, and the Hastings-McLeod asymptotics are not included (the `σ₂`-gauge equivalence is proved in `Model/PainleveExt.lean`). Ch. 10: the Bäcklund shift and rational/Airy special solutions are proved in `Model/PainleveExt.lean`.
* Ch. 15 (Painlevé XXXIV): existence of the solution is a hypothesis for general `α > -1/2`, together with its holomorphy in `s` and an
  expansion `1 + Ψ₁/ζ + Ψ₂/ζ² + O(ζ⁻³)` which is locally uniform in `s` (`IsP34Family`). The text
  only writes the term `Ψ₁/ζ`; `Ψ₂` is used to compare one more coefficient.
* Ch. 15: the residue entry called `c` in the text is `d` in the code. The parameter `b` of the
  remark on the hard-to-soft edge is included in the problem, the Lax pair and the equation.
* Ch. 15: solvability for every real `s` and the asymptotics for `s → ±∞` are not included. Existence and the explicit Airy formula for `α = 0`, `b = 1` ARE proved for every `s ∈ ℂ` in `Model/DegenerationP34Airy.lean` (`p34Airy_isSolution`, `p34_eq_airy`).
* Ch. 13 (Painlevé IV): for general data the existence of the solution is a hypothesis, together with its
  holomorphy in `s` and an expansion with three terms which is locally uniform in `s`
  (`IsPIVFamily`; `σ = 2i exp (iπ/4) p₁₁` needs a fourth term). For the parabolic cylinder data the
  existence is proved, for every `s` (`pivPC_exists`).
* Ch. 13, remark on the Schwarz symmetry: `q₂₁ = -conj q₁₂` is part of `piv_imag`. For the symmetry
  `s₅ = conj s₁`, `s₂ = conj s₄` are enough.
* Ch. 13: the reduction is written with the functions of Ch. 16 (Miller's normalization), so the
  constant is `exp (i s² / 2)` instead of `d(s)`.
* Ch. 13: the Painlevé property, the explicit solution of the model problem for the `erfc` family,
  and the outer parametrix and error estimate of the gluing recipe are not included.
* Ch. 11 (Painlevé I): the existence of the solution is a hypothesis, together with its holomorphy in `s` and an
  expansion at infinity which is locally uniform in `s` (`IsPIFamily`). The auxiliary fourth-order `PainleveITwo*.lean` modules (outside the 19-chapter catalog) assume `IsPI2Family` / `IsPI2FamilyT`.
* Ch. 11: the coefficients `a₁, b₁, y` are taken as functions of complex `s`; the real case
  of the text is the restriction to the real line.
* Ch. 11: the asymptotic expansions of the tritronquée solutions, the
  pole sectors, the Painlevé property, and the gluing
  (outer parametrix and error estimates) are not included (the Flaschka–Newell variable `λ = ζ ^ (1/2)` is proved in `Model/PainleveExt.lean`).
* Ch. 7 (Hard-Edge Painlevé III): `Model/HardEdgePainleveIII.lean` states the problem and the results as in the text. They are
  proved from a more general problem, with `exp (-s/(2ζ) σ₃) ζ ^ (β/2 σ₃) E k` at the origin, where
  `β` is a second parameter and the matrices `E k` are data. `hardEdgePIII_isSolution_iff` proves that
  the problem of the text is the case `β = -α`: a constant matrix which exchanges the two exponentials
  is moved into `Q₀`. `isPIIIData_self` gives another choice, for `β = α`, not used in the text.
* Ch. 7: the existence of the solution is a hypothesis, together with its holomorphy in `s` and
  expansions at infinity and at the origin which are locally uniform in `s` (`IsHardEdgePIIIFamily`).
  For the Painlevé equation the expansion at infinity is needed up to `O(ζ⁻³)`; the text writes it up
  to `O(ζ⁻²)`. The equation is stated where `y ≠ 0`.
* Ch. 7: the limits `s → 0` (Bessel) and `s → ∞` (Airy) and the matching are not included.
* Ch. 14 (Painlevé V): Lean formalizes the rotated horizontal `[-1, 1]` outward-ray problem (`pvRHP`), and `Model/LiteratureEquivB.lean` proves the jump, phase, segment, and right-factor equivalence to the vertical `[-i, i]` problem of Ch. 14 (`[ClaeysKrasovsky2015, §3.1]`). Contours are made of full rays, so the segment `[-1, 1]` is the part `re z < 1` of the
  ray from `-1`, and the jump on `(1, ∞)` is the identity.
* Ch. 14: for general parameters the existence of the solution is a hypothesis, together with its holomorphy in `s` and an
  expansion up to `O(z⁻³)` which is locally uniform in `s` (`IsPVFamily`). Existence is proved for the one-point confluent hypergeometric case `α₂ = β₂ = 0` (`pvConfluent_isSolution` in `Model/DegenerationPVConfluent.lean`) and the trivial case `α_j = β_j = 0` (`pvTrivial_isSolution` in `Model/PainleveVSpecial.lean`). The parameter `s` lies
  in the sector `|im s| < re s`, where the exponentials decay on the fixed rays.
* Ch. 14: `y = -v₀ / v₁` is formed with the entries of `A₋₁` and `A₁` at `s = -i t / 2`. The
  conjugation by `exp (t σ₃ / 4)` changes neither `y` nor the diagonal entries. The
  equation for `y` is stated where `v₁ ≠ 0`, the one for `1 / y` where `v₀ ≠ 0`.
* Ch. 14: not included are the solvability for the sine kernel, the Fredholm determinants, the
  expansions for small and large `s`, the small-`s` limit to the confluent hypergeometric problem, the
  Stokes multipliers, and the applications.
* Ch. 18 (Tacnode): the proofs use the problem `tacRHP`, whose solutions have determinant one. It differs
  from the problem with the exponents of the chapter (`tacShiftRHP`) by an entire scalar factor,
  and `tacShift_isSolution_iff` carries solutions from one to the other.
* Ch. 18: the existence of the solution is a hypothesis, together with its holomorphy in the
  parameters and an expansion up to `O(ζ⁻³)` which is locally uniform in them (`IsTacFamily`).
* Ch. 18: `q` is defined from the entry `d` of `Ψ₁`, and is proved to satisfy Painlevé II. That
  the two functions built from `d` and `d̃` agree is proved on a connected set of parameters which
  meets `τ = 0`. That `q` is the Hastings–McLeod solution is not proved.
* Ch. 18: not included are the tacnode kernel,
  the formulas with Airy resolvents, the decoupling limit, and the matching (the 6-ray collapse and dilation symmetry are proved in `Model/TacnodeExt.lean`).
* Ch. 9 (Hard-Edge Tacnode): the behaviour at the origin is stated as in the chapter's remark, `Ψ = (holomorphic) ×
  (local form)`, and not as the bounds on the entries.
* Ch. 9: the existence of the solution is a hypothesis, together with its holomorphy in the
  parameters and an expansion up to `O(ζ⁻³)` which is locally uniform in them (`IsHtacFamily`).
* Ch. 9: `q` is defined from the entry `d` of `Ψ₁`, and is proved to satisfy
  `q'' = σ q + 2 q³ - ν`. That `q` is the Hastings–McLeod solution is not proved.
* Ch. 9: the theorems on the Lax pair ask for `c = 0` or `1 ≤ 2 Re ν`. `IsHtacConn.re_nu` shows
  that this holds for `-1/2 < Re ν`, the range of the chapter.
* Ch. 9: not included are the problem with six rays, the dilation symmetry, the realness of the
  entries of `Ψ₁` and `g = a` at `τ = 0`, the kernel, the special limits, and the matching.
* Ch. 5 (Gauss Hypergeometric): the segment `(0, 1)` is part of the ray from `1` to `-∞`, so that its orientation is
  opposite to the chapter's and its jump is `M₁⁻¹`. The contour is exactly `(-∞, 1]`.
* Ch. 5: Mathlib has `₂F₁` on the unit disk only. The chapter's formula is stated for `1 < |ζ|`, and
  the solution elsewhere is its analytic continuation, whose existence is proved.
* Ch. 5: not included are uniqueness from the `L²` bounds alone, the confluent limit to Chapter 4, and the
  matching for Painlevé VI (the `(1, ∞)` cut, diagonal/Jimbo gauges, and sign symmetries are proved in `Model/HypergeometricExt.lean`).
* Ch. 17 (Pearcey): the rays are listed by increasing angle, from `-3π/4` to `π`, so that `pearceyJump 2` is
  the chapter's `J₀`. The asymptotics are proved for each fixed `ρ`, as in the model problem.
* Ch. 17: `pearceyM2` is computed algebraically in `pearcey_rows`, while `pearceyPiece_estimate`
  bounds the remainder by `O(‖ζ‖⁻²)` (the same order as `ζ⁻²`), so `pearceyM2` is not pinned down
  analytically as an `o(‖ζ‖⁻²)` asymptotic coefficient. The gluing recipe is not included (the Cauchy-rotated relation to `Pe` and weak-normalization non-uniqueness are proved in `Model/PearceyExt.lean`).
* Ch. 6 (General Meijer-G): `r ≥ 1` and any angle `0 < φ < π` are allowed (the chapter takes `r ≥ 2` and
  `π/2 < φ < π`). The parameters `b 1, …, b r` are listed in decreasing order, as the chapter's
  `b'`. The rays are listed by increasing angle, so `meijerJump` is `J₃, J₁, J₂`.
* Ch. 6: existence holds for every power of the logarithm which is at least `meijerMult` (it counts
  equal parameters; the chapter counts them modulo integers, so its power is not smaller), and
  uniqueness holds for any power. The Gauss multiplication form of `g₀` and the gluing recipe are not included (monodromy eigenvalues and Jordan blocks are proved in `Model/MeijerGExt.lean`).
* Ch. 6 (`3 × 3` case `r = 2`, `Model/HardEdgeMeijer*.lean`): the functions `g₀, …, g₃` are functions of `ℓ = log z`, so that all sheets are covered.
  The determinant of the leading matrix at 0 and the gluing recipe are not included (the 4-ray contour jump equivalence is proved in `Model/MeijerGExt.lean`).
* Ch. 8 (Hard-Edge Pearcey): the 3-ray adjoint model `hpRHP` uses the local condition at 0 with `Z = Ψ J₃` in `Ω₃`, `Z = Ψ` in `Ω₁`,
  and `Z = Ψ J₁⁻¹` in `Ω₂`. As
  `ζ → 0` the first column of `Z` is `O(|ζ|^((2 - α)/3 + min(0, α - 2)) (1 + |log |ζ||))`, and the
  other two are `O(|ζ|^((2 - α)/3))`. For `α > 2` also `(1 - q) Z₁ - Z₂ + q Z₃ =
  O(|ζ|^(2 (α - 2)/3))`, with `q = exp(2 π i α)`. The monodromy is a theorem, not a condition.
  The functions `p₀, p₋, p_u, p_l` are defined as integrals in the variable `v = log s`.
* Ch. 19 (3×3 Painlevé IV): the existence of the solution is a hypothesis, together with its holomorphy in `y` and an
  expansion which is locally uniform in `y` (`IsP43Family`). Not included is the use in the Boussinesq equation (the compatibility converse and `π`-rotation are proved in `Model/PainleveIVThreeExt.lean` and `Model/LiteratureEquivB.lean`).
* Exact reductions: only exact parameter/fold identities are formalized, not scaling limits from the
  literature. The reduction between inhomogeneous Painlevé II (Ch. 10) and Painlevé XXXIV (Ch. 15) is proved for the
  Painlevé equations (the Miura map), not for the two model problems.
* The matching with the outer parametrix (the gluing recipes) is not included in any chapter.
