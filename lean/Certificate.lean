import LocalParametrices

/-!
Prints the axioms behind every main theorem. Run it, after `lake build`, with
`lake env lean Certificate.lean`. A complete proof lists at most `propext`, `Classical.choice` and
`Quot.sound`. An unfinished proof would list `sorryAx`.
-/

-- General theory
#print axioms RiemannHilbert.eq_const_of_noJump
#print axioms RiemannHilbert.ModelRHP.Admissible.det_eq_one
#print axioms RiemannHilbert.ModelRHP.Admissible.unique

-- Chapter 1: Airy
#print axioms RiemannHilbert.airyPsi_isSolution
#print axioms RiemannHilbert.airy_det_eq_one
#print axioms RiemannHilbert.airy_unique
#print axioms RiemannHilbert.airy_existsUnique
#print axioms RiemannHilbert.airy_expansion
#print axioms RiemannHilbert.airyPsiCoeff_one
#print axioms RiemannHilbert.airyPsiCoeff_two
#print axioms RiemannHilbert.airyY_sum
#print axioms RiemannHilbert.airyY'_sum
#print axioms Complex.hasDerivAt_deriv_airyAi
#print axioms Complex.airyAi_wronskian
#print axioms Complex.airyLine_eq
#print axioms Complex.exists_airyAi_expansion
#print axioms Complex.exists_deriv_airyAi_expansion

-- Chapter 2: Bessel
#print axioms RiemannHilbert.besselPsi_isSolution
#print axioms RiemannHilbert.bessel_det_eq_one
#print axioms RiemannHilbert.bessel_unique
#print axioms RiemannHilbert.bessel_existsUnique
#print axioms Complex.besselI_mul_besselK_wronskian
#print axioms Complex.besselK_neg_arg_upper
#print axioms Complex.besselK_neg_arg_lower
#print axioms Complex.exists_besselI_asymptotics'
#print axioms Complex.exists_besselK_asymptotics'
#print axioms Complex.differentiable_besselJ_order
#print axioms Complex.tendsto_besselY
#print axioms Complex.besselY_eq_div
#print axioms Complex.besselJ_eq_hankel
#print axioms Complex.besselI_neg_order_real
#print axioms Complex.besselK_I_mul
#print axioms Complex.besselK_neg_I_mul
#print axioms RiemannHilbert.besselPsi_eq_hankel_two
#print axioms RiemannHilbert.besselPsi_eq_hankel_three
#print axioms RiemannHilbert.besselPsiHankel_eq
#print axioms RiemannHilbert.besselHankel_existsUnique

-- Chapter 19: birth of a cut (Hermite)
#print axioms RiemannHilbert.hermite_existsUnique
#print axioms RiemannHilbert.hermiteWeak_existsUnique
#print axioms RiemannHilbert.hermite_det_eq_one
#print axioms RiemannHilbert.hermitePsi_hasJump
#print axioms RiemannHilbert.hasDerivAt_hermitePsi
#print axioms RiemannHilbert.hermiteY_conj
#print axioms RiemannHilbert.hermiteY_neg
#print axioms Complex.exists_cauchyTransform_boundary
#print axioms Complex.cauchyTransform_expansion
#print axioms Complex.hasDerivAt_cauchyTransform
#print axioms integral_hermiteMonic_mul
#print axioms hermiteCauchy_isBigO

-- Chapter 10: parabolic cylinder with complex parameters (Miller)
#print axioms RiemannHilbert.miller_existsUnique
#print axioms RiemannHilbert.miller_solvable_iff
#print axioms RiemannHilbert.miller_det_eq_one
#print axioms RiemannHilbert.millerP_entry_isBigO
#print axioms RiemannHilbert.millerP_isBigO
#print axioms RiemannHilbert.hasDerivAt_millerQ
#print axioms RiemannHilbert.millerQ_eq_parabolicU
#print axioms RiemannHilbert.exists_millerCoeff
#print axioms RiemannHilbert.MillerCoeff.r_eq
#print axioms RiemannHilbert.MillerCoeff.s_eq
#print axioms RiemannHilbert.millerP_rescale
#print axioms RiemannHilbert.millerP_neg
#print axioms RiemannHilbert.millerP_conj
#print axioms RiemannHilbert.miller_focusing
#print axioms RiemannHilbert.miller_defocusing
#print axioms RiemannHilbert.miller_cyclic
#print axioms Complex.weberH_connection
#print axioms Complex.exists_weberH_asymptotics
#print axioms Complex.weberH_recurrence

-- Chapter 3: parabolic cylinder
#print axioms RiemannHilbert.pcFocusing_existsUnique
#print axioms RiemannHilbert.pcDefocusing_existsUnique
#print axioms RiemannHilbert.pc_existsUnique
#print axioms RiemannHilbert.pcFocusing_jump
#print axioms RiemannHilbert.pcDefocusing_jump
#print axioms RiemannHilbert.pcFocusing_beta
#print axioms RiemannHilbert.pcFocusing_beta_mul
#print axioms RiemannHilbert.pcFocusing_normSq_beta
#print axioms RiemannHilbert.pcPsi_expansion
#print axioms RiemannHilbert.pc_det_eq_one
#print axioms RiemannHilbert.hasDerivAt_pcPsi
#print axioms RiemannHilbert.pcPsi_sector_one
#print axioms RiemannHilbert.pcFocusingPsi_conj
#print axioms RiemannHilbert.pcPsi_eq

-- Chapter 9: endpoint confluent hypergeometric
#print axioms RiemannHilbert.endpoint_existsUnique
#print axioms RiemannHilbert.endpointP_hasJump
#print axioms RiemannHilbert.EndpointCoeff.alpha_mul_beta
#print axioms RiemannHilbert.endpoint_det_eq_one
#print axioms RiemannHilbert.endpoint_frobenius_det
#print axioms RiemannHilbert.endpointP_expansion
#print axioms RiemannHilbert.endpointP_frobenius
#print axioms RiemannHilbert.det_endpointH₀
#print axioms RiemannHilbert.hasDerivAt_endpointP
#print axioms RiemannHilbert.endpointP_neg
#print axioms RiemannHilbert.endpointP_gauge
#print axioms Complex.tricomiLog_connection
#print axioms Complex.tricomiLog_symm
#print axioms Complex.exists_tricomi_asymptotics
#print axioms Complex.tricomiIntegral_eq

-- Tricomi's function for every b
#print axioms Complex.tricomi_eq_tricomiLog
#print axioms Complex.tricomi_connection
#print axioms Complex.hasDerivAt_tricomi
#print axioms Complex.tricomiIntegral_eq_tricomi
#print axioms Complex.exists_norm_tricomi_nat_le

-- Chapter 4: confluent hypergeometric
#print axioms RiemannHilbert.ch_existsUnique
#print axioms RiemannHilbert.chPsi_hasJump
#print axioms RiemannHilbert.ch_cyclic
#print axioms RiemannHilbert.chPsi_origin
#print axioms RiemannHilbert.chPsi_eq_kummer
#print axioms RiemannHilbert.ch_det_eq_one
#print axioms RiemannHilbert.chPsi_expansion
#print axioms RiemannHilbert.hasDerivAt_chPsi

-- Tools for the Painlevé chapters
#print axioms RiemannHilbert.HasExpansion.unique
#print axioms RiemannHilbert.HasExpansion.mul
#print axioms RiemannHilbert.HasExpansion.deriv_of_gauge
#print axioms RiemannHilbert.hasDerivAt_of_tendsto
#print axioms RiemannHilbert.hasDerivAt_param_of_expansion
#print axioms RiemannHilbert.exists_isFuchsian
#print axioms RiemannHilbert.IsFuchsian.isBigO_logDeriv
#print axioms RiemannHilbert.ModelRHP.IsSolution.comp_neg
#print axioms RiemannHilbert.ModelRHP.IsSolution.comp_conj

-- Chapters 20 and 5: Painlevé II
#print axioms RiemannHilbert.pii_admissible
#print axioms RiemannHilbert.piiHom_admissible
#print axioms RiemannHilbert.pii_cyclic_iff
#print axioms RiemannHilbert.pii_trace_monodromy
#print axioms RiemannHilbert.pii_parity
#print axioms RiemannHilbert.pii_residue
#print axioms RiemannHilbert.pii_lax_zeta
#print axioms RiemannHilbert.IsPIIFamily.lax_param
#print axioms RiemannHilbert.pii_zero_curvature
#print axioms RiemannHilbert.IsPIIFamily.equation
#print axioms RiemannHilbert.IsPIIFamily.hasDerivAt_hamiltonian
#print axioms RiemannHilbert.IsPIIFamily.coeff_one
#print axioms RiemannHilbert.IsPIIFamily.coeff_two
#print axioms RiemannHilbert.piiHom_isSolution_iff
#print axioms RiemannHilbert.piiHom_lax
#print axioms RiemannHilbert.piiHom_equation
#print axioms RiemannHilbert.piiHom_schwarz
#print axioms RiemannHilbert.piiHom_schwarz_imag
#print axioms RiemannHilbert.piiHom_coeff_real
#print axioms RiemannHilbert.piiHom_sign
#print axioms RiemannHilbert.piiHom_trivial

-- Chapter 7: Painlevé XXXIV
#print axioms RiemannHilbert.HasLocalForm.exists_residue
#print axioms RiemannHilbert.IsSolutionFamily.lax_z
#print axioms RiemannHilbert.IsSolutionFamily.lax_s
#print axioms RiemannHilbert.IsSolutionFamily.compatibility
#print axioms RiemannHilbert.p34Local_hasJump
#print axioms RiemannHilbert.p34Rel_std
#print axioms RiemannHilbert.p34Rel_int
#print axioms RiemannHilbert.p34_admissible
#print axioms RiemannHilbert.p34_unique
#print axioms RiemannHilbert.p34_monodromy
#print axioms RiemannHilbert.p34_monodromy_trace
#print axioms RiemannHilbert.p34_lax_zeta
#print axioms RiemannHilbert.p34_lax_s
#print axioms RiemannHilbert.p34_det_residue
#print axioms RiemannHilbert.hasDerivAt_p34q
#print axioms RiemannHilbert.p34p_eq
#print axioms RiemannHilbert.hasDerivAt_p34u
#print axioms RiemannHilbert.hasDerivAt_p34a
#print axioms RiemannHilbert.p34_equation
#print axioms RiemannHilbert.p34_equation'
#print axioms RiemannHilbert.IsP2Solution.miura
#print axioms RiemannHilbert.IsP34Solution.miura
#print axioms RiemannHilbert.IsP34Solution.miura_recover
#print axioms RiemannHilbert.p34_isP2Solution
#print axioms RiemannHilbert.isP34Solution_linear
#print axioms RiemannHilbert.isP34Solution_airy
#print axioms RiemannHilbert.isP34Solution_airyAi
#print axioms RiemannHilbert.p34_schwarz_std
#print axioms RiemannHilbert.p34_real

-- Chapter 13: Painlevé IV
#print axioms RiemannHilbert.logForm_hasJump
#print axioms RiemannHilbert.exists_connection
#print axioms RiemannHilbert.exists_logResidue
#print axioms RiemannHilbert.isLaxProblem_expRight
#print axioms RiemannHilbert.isBigO_shift
#print axioms RiemannHilbert.exists_pivData
#print axioms RiemannHilbert.piv_manifold_iff
#print axioms RiemannHilbert.PIVParam.IsData.manifold
#print axioms RiemannHilbert.pivLocal_hasJump
#print axioms RiemannHilbert.piv_admissible
#print axioms RiemannHilbert.piv_det_eq_one
#print axioms RiemannHilbert.piv_unique
#print axioms RiemannHilbert.piv_lax_xi
#print axioms RiemannHilbert.piv_lax_s
#print axioms RiemannHilbert.piv_integral
#print axioms RiemannHilbert.piv_integral'
#print axioms RiemannHilbert.hasDerivAt_pivb
#print axioms RiemannHilbert.hasDerivAt_pivc
#print axioms RiemannHilbert.hasDerivAt_pivz
#print axioms RiemannHilbert.hasDerivAt_pivu
#print axioms RiemannHilbert.hasDerivAt_pivv
#print axioms RiemannHilbert.piv_isP4Solution
#print axioms RiemannHilbert.pivw_eq_logDeriv
#print axioms RiemannHilbert.IsPIVSystem.hamilton
#print axioms RiemannHilbert.IsPIVSystem.hamiltonian_eq
#print axioms RiemannHilbert.IsPIVSystem.sigma_form
#print axioms RiemannHilbert.IsPIVSystem.sigma_form_JM
#print axioms RiemannHilbert.piv_sigma_eq
#print axioms RiemannHilbert.isP4Solution_riccati
#print axioms RiemannHilbert.isP4Solution_weber
#print axioms RiemannHilbert.isP4Solution_erfc
#print axioms RiemannHilbert.isP4Solution_erfi
#print axioms RiemannHilbert.isP4Solution_rational
#print axioms RiemannHilbert.IsP4Solution.dual
#print axioms RiemannHilbert.piv_schwarz
#print axioms RiemannHilbert.piv_imag
#print axioms RiemannHilbert.pivGlue_isData
#print axioms RiemannHilbert.pivGlue_isReal
#print axioms RiemannHilbert.pivPCSol_isSolution
#print axioms RiemannHilbert.pivPC_unique
#print axioms RiemannHilbert.pivPC_isPIVFamily
#print axioms RiemannHilbert.pivPC_exists
#print axioms RiemannHilbert.pivPC_residue

-- Chapter 11: Painlevé I
#print axioms RiemannHilbert.exists_entire_of_bounded
#print axioms RiemannHilbert.entire_mul_sectorForm
#print axioms RiemannHilbert.IsSqrtData.admissible
#print axioms RiemannHilbert.IsSqrtFamily.lax_s
#print axioms RiemannHilbert.IsSqrtFamily.lax_zeta
#print axioms RiemannHilbert.IsSqrtFamily.tendsto_trace_sq
#print axioms RiemannHilbert.sqrt_schwarz
#print axioms RiemannHilbert.PIStokes.isCyclic_iff
#print axioms RiemannHilbert.isCyclic_ofKapaev
#print axioms RiemannHilbert.IsKapaev.exists_chart
#print axioms RiemannHilbert.isKapaev_chart_iff
#print axioms RiemannHilbert.isKapaev_tronquee_iff
#print axioms RiemannHilbert.isKapaev_tritronquee_iff
#print axioms RiemannHilbert.tritronquee_isKapaev
#print axioms RiemannHilbert.ofKapaev_tritronquee
#print axioms RiemannHilbert.pi_det_eq_one
#print axioms RiemannHilbert.pi_unique
#print axioms RiemannHilbert.pi_lax_zeta
#print axioms RiemannHilbert.pi_lax_s
#print axioms RiemannHilbert.piY_eq
#print axioms RiemannHilbert.pi_lax_canonical
#print axioms RiemannHilbert.pi_equation
#print axioms RiemannHilbert.pi_hamiltonian
#print axioms RiemannHilbert.hasDerivAt_piH
#print axioms RiemannHilbert.pi_schwarz
#print axioms RiemannHilbert.pi_real
#print axioms RiemannHilbert.isReal_ofKapaev
#print axioms RiemannHilbert.isReal_tritronquee_iff
#print axioms RiemannHilbert.pi_rotation
#print axioms RiemannHilbert.pi_rotation_coeff
#print axioms RiemannHilbert.pi_rotation_y
#print axioms RiemannHilbert.tritronquee_rotation
#print axioms RiemannHilbert.pi2_det_eq_one
#print axioms RiemannHilbert.pi2_unique
#print axioms RiemannHilbert.pi2_schwarz
#print axioms RiemannHilbert.pi2_lax_zeta
#print axioms RiemannHilbert.pi2_equation
#print axioms RiemannHilbert.pi2_hamiltonian
#print axioms RiemannHilbert.hasDerivAt_pi2H
#print axioms RiemannHilbert.pi2_lax_canonical
#print axioms RiemannHilbert.pi2_lax_t
#print axioms RiemannHilbert.pi2_lax_canonical_t
#print axioms RiemannHilbert.pi2_kdv
#print axioms RiemannHilbert.pi2_real

-- Chapter 18: hard-edge Painlevé III
#print axioms RiemannHilbert.exists_punctured_hasDerivAt
#print axioms RiemannHilbert.hasDerivAt_of_smul
#print axioms RiemannHilbert.hasDerivAt_param_of_smul
#print axioms RiemannHilbert.isBigO_deriv_at_zero
#print axioms RiemannHilbert.ModelRHP.Admissible.of_isBigO_one
#print axioms RiemannHilbert.IsEssForm.isBigO_deriv
#print axioms RiemannHilbert.IsEssForm.isBigO_logDeriv
#print axioms RiemannHilbert.HasEssExpansion.isBigO_logDeriv_param
#print axioms RiemannHilbert.isPIIIData_neg
#print axioms RiemannHilbert.isPIIIData_self
#print axioms RiemannHilbert.piii_admissible
#print axioms RiemannHilbert.piii_det_eq_one
#print axioms RiemannHilbert.piii_unique
#print axioms RiemannHilbert.piii_schwarz
#print axioms RiemannHilbert.IsPIIIFamily.lax_s
#print axioms RiemannHilbert.IsPIIIFamily.lax_zeta
#print axioms RiemannHilbert.IsPIIIFamily.det_A₂
#print axioms RiemannHilbert.IsPIIIFamily.trace_A₁_mul_A₂
#print axioms RiemannHilbert.IsPIIIFamily.hasDerivAt_deriv_coeff
#print axioms RiemannHilbert.IsPIIIFamily.A₂_apply
#print axioms RiemannHilbert.IsPIIIFamily.hasDerivAt_a₁
#print axioms RiemannHilbert.IsPIIIFamily.painleveIII
#print axioms RiemannHilbert.IsPIIIFamily.painleveIII_canonical
#print axioms RiemannHilbert.piii_real
#print axioms RiemannHilbert.isEssForm_hardEdgePIIIConn
#print axioms RiemannHilbert.hardEdgePIIIForm_one
#print axioms RiemannHilbert.hardEdgePIIIForm_two
#print axioms RiemannHilbert.hardEdgePIIIForm_three
#print axioms RiemannHilbert.hardEdgePIIIRHP_rightFactor
#print axioms RiemannHilbert.hardEdgePIII_isSolution_iff
#print axioms RiemannHilbert.hardEdgePIII_unique
#print axioms RiemannHilbert.hardEdgePIII_det_eq_one
#print axioms RiemannHilbert.hardEdgePIII_schwarz
#print axioms RiemannHilbert.IsHardEdgePIIIFamily.isPIIIFamily
#print axioms RiemannHilbert.IsHardEdgePIIIFamily.lax_zeta
#print axioms RiemannHilbert.IsHardEdgePIIIFamily.lax_s
#print axioms RiemannHilbert.IsHardEdgePIIIFamily.det_A₂
#print axioms RiemannHilbert.IsHardEdgePIIIFamily.trace_A₁_mul_A₂
#print axioms RiemannHilbert.IsHardEdgePIIIFamily.hasDerivAt_a₁
#print axioms RiemannHilbert.IsHardEdgePIIIFamily.painleveIII
#print axioms RiemannHilbert.IsHardEdgePIIIFamily.painleveIII_canonical
#print axioms RiemannHilbert.IsHardEdgePIIIFamily.conj_y

-- Chapter 6: Painlevé V
#print axioms RiemannHilbert.rayGauge_expRight_at
#print axioms RiemannHilbert.hasExpansion_inv_sub
#print axioms RiemannHilbert.exists_logResidue_at
#print axioms RiemannHilbert.ModelRHP.Admissible.of_localForms
#print axioms RiemannHilbert.isLaxProblem_expRight_of_gauge
#print axioms RiemannHilbert.pv_monodromy_left
#print axioms RiemannHilbert.pv_monodromy_right
#print axioms RiemannHilbert.pvLocalLeft_hasJump
#print axioms RiemannHilbert.pvLocalRight_hasJump
#print axioms RiemannHilbert.pvLocalLeft_eq
#print axioms RiemannHilbert.pvLocalRight_eq
#print axioms RiemannHilbert.pv_admissible
#print axioms RiemannHilbert.pv_det_eq_one
#print axioms RiemannHilbert.pv_unique
#print axioms RiemannHilbert.pv_isLaxProblem
#print axioms RiemannHilbert.pvA_sum
#print axioms RiemannHilbert.pvB₀_eq
#print axioms RiemannHilbert.IsPVFamily.lax_zeta
#print axioms RiemannHilbert.IsPVFamily.lax_s
#print axioms RiemannHilbert.IsPVFamily.det_ALeft
#print axioms RiemannHilbert.IsPVFamily.det_ARight
#print axioms RiemannHilbert.IsPVFamily.hasDerivAt_ALeft
#print axioms RiemannHilbert.IsPVFamily.hasDerivAt_ARight
#print axioms RiemannHilbert.IsPVFamily.isPVSystem
#print axioms RiemannHilbert.IsPVFamily.hasDerivAt_sigma
#print axioms RiemannHilbert.IsPVFamily.sigma_eq_trace
#print axioms RiemannHilbert.IsPVFamily.trace_coeff
#print axioms RiemannHilbert.IsPVFamily.sigma_form
#print axioms RiemannHilbert.IsPVFamily.sigma_form_JMMS
#print axioms RiemannHilbert.IsPVFamily.sigma_form_JMO
#print axioms RiemannHilbert.IsPVFamily.isP5Solution
#print axioms RiemannHilbert.IsPVFamily.isP5Solution_inv
#print axioms RiemannHilbert.IsP5Solution.eq_div
#print axioms RiemannHilbert.IsPVFamily.hamilton
#print axioms RiemannHilbert.IsPVFamily.hamiltonian_eq
#print axioms RiemannHilbert.pvTrivial_isSolution
#print axioms RiemannHilbert.pvTrivial_isBigO
#print axioms RiemannHilbert.pvPure_J
#print axioms RiemannHilbert.pvIIKS_matrix
#print axioms RiemannHilbert.pvIIKS_hasJump_segment
#print axioms RiemannHilbert.pvIIKS_no_jump

-- Chapter 17: the tacnode
#print axioms RiemannHilbert.tacJump_cyclic
#print axioms RiemannHilbert.tac_admissible
#print axioms RiemannHilbert.tac_damped
#print axioms RiemannHilbert.isLaxProblem_tac
#print axioms RiemannHilbert.tacShift_isSolution_iff
#print axioms RiemannHilbert.tacShift_det
#print axioms RiemannHilbert.tacShift_unique
#print axioms RiemannHilbert.ModelRHP.IsSolution.smul
#print axioms RiemannHilbert.IsTacFamily.lax_z
#print axioms RiemannHilbert.IsTacFamily.lax_t
#print axioms RiemannHilbert.IsTacFamily.coeff_two
#print axioms RiemannHilbert.IsTacFamily.hasDerivAt_U
#print axioms RiemannHilbert.IsSolutionFamily.exists_conj
#print axioms RiemannHilbert.IsTacFamily.trace_two
#print axioms RiemannHilbert.IsTacFamily.trace_four
#print axioms RiemannHilbert.IsTacFamily.coeff_one_eq
#print axioms RiemannHilbert.IsTacFamily.U_eq
#print axioms RiemannHilbert.IsTacFamily.hasDerivAt_d
#print axioms RiemannHilbert.IsTacFamily.hasDerivAt_c
#print axioms RiemannHilbert.IsTacFamily.hasDerivAt_X
#print axioms RiemannHilbert.IsTacFamily.mul_c
#print axioms RiemannHilbert.ModelRHP.IsSolution.inv_transpose
#print axioms RiemannHilbert.tac_inv_transpose
#print axioms RiemannHilbert.tac_coeff_symm
#print axioms RiemannHilbert.tac_isSolution_neg
#print axioms RiemannHilbert.tac_schwarz
#print axioms RiemannHilbert.eq_zero_of_linear
#print axioms RiemannHilbert.IsTacFamily.hasDerivAt_tacq
#print axioms RiemannHilbert.IsTacFamily.hasDerivAt_tacp
#print axioms RiemannHilbert.IsTacFamily.symm_zero
#print axioms RiemannHilbert.IsTacFamily.tacq_eq
#print axioms RiemannHilbert.IsTacFamily.painleveII
#print axioms RiemannHilbert.IsTacFamily.entries
#print axioms RiemannHilbert.IsTacFamily.entries_off

-- Chapter 23: the hard-edge tacnode
#print axioms RiemannHilbert.isHtacConn_generic
#print axioms RiemannHilbert.isHtacConn_log
#print axioms RiemannHilbert.exists_isHtacConn
#print axioms RiemannHilbert.htacLocal_hasJump
#print axioms RiemannHilbert.htac_admissible
#print axioms RiemannHilbert.htac_det_eq_one
#print axioms RiemannHilbert.htac_unique
#print axioms RiemannHilbert.htac_isSolution_neg
#print axioms RiemannHilbert.IsHtacConn.isSolution
#print axioms RiemannHilbert.IsHtacConn.re_nu
#print axioms RiemannHilbert.htac_inv_transpose
#print axioms RiemannHilbert.htac_schwarz
#print axioms RiemannHilbert.htac_exists_residue
#print axioms RiemannHilbert.htac_residue_symm
#print axioms RiemannHilbert.IsTacCurve.isLaxProblem_htac
#print axioms RiemannHilbert.IsHtacFamily.lax_z
#print axioms RiemannHilbert.IsHtacFamily.coeff_two
#print axioms RiemannHilbert.IsHtacFamily.lax_t
#print axioms RiemannHilbert.IsHtacFamily.compatibility
#print axioms RiemannHilbert.IsHtacFamily.trace_four
#print axioms RiemannHilbert.htac_coeff_neg
#print axioms RiemannHilbert.IsHtacFamily.coeff_one_eq
#print axioms RiemannHilbert.IsHtacFamily.lax_z_symm
#print axioms RiemannHilbert.IsHtacFamily.lax_t_symm
#print axioms RiemannHilbert.IsHtacFamily.hasDerivAt_htacq
#print axioms RiemannHilbert.IsHtacFamily.hasDerivAt_htacp
#print axioms RiemannHilbert.IsHtacFamily.painleveII
#print axioms RiemannHilbert.IsHtacFamily.c_eq
#print axioms RiemannHilbert.IsHtacFamily.entries

-- Chapter 21: the Gauss hypergeometric problem
#print axioms RiemannHilbert.ModelRHP.Regular.det_eq_one
#print axioms RiemannHilbert.ModelRHP.Regular.unique
#print axioms RiemannHilbert.hasDerivAt_starPrimitive
#print axioms RiemannHilbert.exists_hasDerivAt_mul
#print axioms RiemannHilbert.exists_eq_mul_const
#print axioms RiemannHilbert.exists_det_eq
#print axioms RiemannHilbert.exists_frobenius
#print axioms RiemannHilbert.HGData.det_A₀
#print axioms RiemannHilbert.HGData.det_A₁
#print axioms RiemannHilbert.HGData.hasDerivAt_hgMat
#print axioms RiemannHilbert.HGData.det_hgMat
#print axioms RiemannHilbert.HGData.hasDerivAt_hgSol
#print axioms RiemannHilbert.HGData.hgSol_eq
#print axioms RiemannHilbert.HGData.det_hgSol
#print axioms RiemannHilbert.HGData.exists_connection
#print axioms RiemannHilbert.HGData.Connection.entries
#print axioms RiemannHilbert.HGData.Connection.monodromy_eq
#print axioms RiemannHilbert.HGParam.pCoeff_mul
#print axioms RiemannHilbert.HGParam.det_M₁
#print axioms RiemannHilbert.HGParam.MInf_mul_M₁_mul_M₀
#print axioms RiemannHilbert.HGParam.A₁_eq
#print axioms RiemannHilbert.HGParam.hgRHP_regular
#print axioms RiemannHilbert.HGParam.hgSol_apply
#print axioms RiemannHilbert.HGParam.hgSol_isSolution
#print axioms RiemannHilbert.HGParam.hgRHP_unique
#print axioms GaussHypergeometric.hasDerivAt_gauss
#print axioms GaussHypergeometric.gauss_contiguous
#print axioms GaussHypergeometric.gauss_lower
#print axioms GaussHypergeometric.gauss_one_one
#print axioms GaussHypergeometric.tendsto_gauss_one
#print axioms GaussHypergeometric.connection_coeff

-- Chapter 15: the Pearcey problem
#print axioms RiemannHilbert.norm_exp_sub_taylor_le
#print axioms RiemannHilbert.rayIntegral_sub_rayIntegral
#print axioms RiemannHilbert.rayIntegral_quartic_expansion
#print axioms RiemannHilbert.quarticAxis_sub_expansion
#print axioms RiemannHilbert.quarticAxis_line
#print axioms RiemannHilbert.quarticAxis_corner
#print axioms RiemannHilbert.quarticLead_dominated
#print axioms RiemannHilbert.hasDerivAt_pearceyD
#print axioms RiemannHilbert.hasDerivAt_pearceyD_param
#print axioms RiemannHilbert.pearceyD_three
#print axioms RiemannHilbert.pearceyD_relations
#print axioms RiemannHilbert.pearceyRHP_admissible
#print axioms RiemannHilbert.pearceyJump_cyclic
#print axioms RiemannHilbert.pearceyPsi_hasJump
#print axioms RiemannHilbert.pearceyPsi_isBigO
#print axioms RiemannHilbert.pearceyEntry
#print axioms RiemannHilbert.pearcey_rows
#print axioms RiemannHilbert.pearceyPsi_isBigO_atInfinity
#print axioms RiemannHilbert.pearceyPsi_isSolution
#print axioms RiemannHilbert.pearcey_unique
#print axioms RiemannHilbert.pearcey_det_eq_one
#print axioms RiemannHilbert.det_pearceyPhi
#print axioms RiemannHilbert.pearceyPsi_hasDerivAt
#print axioms RiemannHilbert.pearceyPsi_hasDerivAt_param
#print axioms RiemannHilbert.pearcey_zero_curvature
#print axioms RiemannHilbert.pearceyPsi_neg
#print axioms RiemannHilbert.conj_pearceyPsi
#print axioms RiemannHilbert.conj_pearceyPsi_of_real

-- Chapter 16: the general Meijer-G problem
#print axioms RiemannHilbert.IsLoopKernel.eulerProd_loopInt
#print axioms RiemannHilbert.eulerProd_meijerG
#print axioms RiemannHilbert.prod_reflection
#print axioms RiemannHilbert.meijerG_eq_sum
#print axioms RiemannHilbert.isOriginO_meijerG
#print axioms RiemannHilbert.exists_sub_isOriginO_meijerG
#print axioms RiemannHilbert.eq_zero_of_eulerProd_eq
#print axioms RiemannHilbert.tendsto_meijerG_univ
#print axioms RiemannHilbert.IsCyclicSolution.exists_norm_sub_le
#print axioms RiemannHilbert.IsCyclicSolution.exists_norm_sub_le_slitPlane
#print axioms RiemannHilbert.iteratedDeriv_meijerG_card
#print axioms RiemannHilbert.exists_norm_meijerMode_sub_le
#print axioms RiemannHilbert.meijerG_singleton_eq_series
#print axioms RiemannHilbert.meijerG_singleton_sub
#print axioms RiemannHilbert.ModelRHP.IsSolution.det_eq_one_of_weak
#print axioms RiemannHilbert.ModelRHP.IsSolution.eq_of_weak
#print axioms RiemannHilbert.meijerL0_conjTranspose_mul
#print axioms RiemannHilbert.meijerRho_sum
#print axioms RiemannHilbert.meijerG0_eq_sum
#print axioms RiemannHilbert.meijerPsi_hasJump
#print axioms RiemannHilbert.meijerPsi_localBehavior
#print axioms RiemannHilbert.meijerPsi_isBigO
#print axioms RiemannHilbert.meijerPsi_isSolution
#print axioms RiemannHilbert.meijerPsi_det
#print axioms RiemannHilbert.meijer_unique
#print axioms RiemannHilbert.meijer_det_eq_one
#print axioms RiemannHilbert.trace_meijerCompanion
#print axioms RiemannHilbert.hasDerivAt_meijerW
#print axioms RiemannHilbert.meijerPsi_hasDerivAt
#print axioms RiemannHilbert.meijerW_monodromy
#print axioms RiemannHilbert.meijerM1_row_zero
#print axioms RiemannHilbert.meijerQ_zero_one
#print axioms RiemannHilbert.trace_meijerM1
#print axioms RiemannHilbert.isMeijerParam_muttalibBorodin
#print axioms RiemannHilbert.meijerRho_muttalibBorodin
#print axioms RiemannHilbert.meijerRho_ratio_muttalibBorodin
#print axioms RiemannHilbert.meijerJ1_muttalibBorodin
#print axioms RiemannHilbert.meijerJ3_muttalibBorodin
#print axioms RiemannHilbert.conj_meijerG
#print axioms RiemannHilbert.meijerPsi_schwarz

-- Chapter 8: the Meijer-G problem for theta = 1/2
#print axioms RiemannHilbert.meijerPsi_isSolution_entry
#print axioms RiemannHilbert.meijer_unique_entry
#print axioms RiemannHilbert.ModelRHP.IsSolution.const_mul
#print axioms RiemannHilbert.mgJumpData_eq
#print axioms RiemannHilbert.mgRight_eq
#print axioms RiemannHilbert.mgC0_eq
#print axioms RiemannHilbert.mgPsi_eq
#print axioms RiemannHilbert.meijerQ_two_two
#print axioms RiemannHilbert.mgPsi_isSolution
#print axioms RiemannHilbert.mgPsi_columns
#print axioms RiemannHilbert.mg_unique
#print axioms RiemannHilbert.det_mgPsi
#print axioms RiemannHilbert.mg_det_eq_one
#print axioms RiemannHilbert.mgPsi_hasDerivAt
#print axioms RiemannHilbert.trace_mgA
#print axioms RiemannHilbert.mgM1_row_zero
#print axioms RiemannHilbert.trace_mgM1
#print axioms RiemannHilbert.mgG3_sub_eq
#print axioms RiemannHilbert.mgG3_add_eq
#print axioms RiemannHilbert.mgG3_connection
#print axioms RiemannHilbert.mgG2_add
#print axioms RiemannHilbert.mgG0_eq_series
#print axioms RiemannHilbert.mgMonodromy_eq
#print axioms RiemannHilbert.mg_monodromy
#print axioms RiemannHilbert.det_sub_mgMonodromy
#print axioms RiemannHilbert.mgPsi_schwarz

-- Chapter 22: the hard-edge Pearcey problem
#print axioms RiemannHilbert.hasDerivAt_hepP
#print axioms RiemannHilbert.hepP_recurrence
#print axioms RiemannHilbert.hasDerivAt_hepV
#print axioms RiemannHilbert.hepV_recurrence
#print axioms RiemannHilbert.hepP_sub_shift
#print axioms RiemannHilbert.hepP_add_two_pi
#print axioms RiemannHilbert.hepP_log
#print axioms RiemannHilbert.exists_isHepSeries
#print axioms RiemannHilbert.exists_hepP_sub_le
#print axioms RiemannHilbert.exists_hepN_sub_le
#print axioms RiemannHilbert.exists_hepV_sub_le
#print axioms RiemannHilbert.hpPsi_differentiableOn
#print axioms RiemannHilbert.hpPsi_hasJump
#print axioms RiemannHilbert.det_hpL
#print axioms RiemannHilbert.hpPsi_isBigO
#print axioms RiemannHilbert.hpPsi_localBehavior
#print axioms RiemannHilbert.hp_admissible
#print axioms RiemannHilbert.hpPsi_isSolution
#print axioms RiemannHilbert.hpPsi_det
#print axioms RiemannHilbert.hp_unique
#print axioms RiemannHilbert.hpRecessive_eq_integral
#print axioms RiemannHilbert.hepV_ode
#print axioms RiemannHilbert.hp_ode
#print axioms RiemannHilbert.trace_hpCompanion
#print axioms RiemannHilbert.hpPsi_hasDerivAt
#print axioms RiemannHilbert.det_hpW
#print axioms RiemannHilbert.det_hpPhi
#print axioms RiemannHilbert.hpW_monodromy
#print axioms RiemannHilbert.det_sub_hpMonodromy
#print axioms RiemannHilbert.hpPsi_schwarz

-- Chapter 24: the three by three Painlevé IV problem
#print axioms RiemannHilbert.ModelRHP.IsSolution.comp_rot
#print axioms RiemannHilbert.p43_cyclic_iff
#print axioms RiemannHilbert.p43_real_relation
#print axioms RiemannHilbert.p43_admissible
#print axioms RiemannHilbert.p43_det_eq_one
#print axioms RiemannHilbert.p43_unique
#print axioms RiemannHilbert.p43_damped
#print axioms RiemannHilbert.p43_isLaxProblem
#print axioms RiemannHilbert.p43_isBigO_logDeriv
#print axioms RiemannHilbert.p43_trivial
#print axioms RiemannHilbert.p43_rotation
#print axioms RiemannHilbert.p43_coeff_one
#print axioms RiemannHilbert.p43_schwarz
#print axioms RiemannHilbert.p43_coeff_real
#print axioms RiemannHilbert.IsP43Family.lax_zeta
#print axioms RiemannHilbert.IsP43Family.lax_y
#print axioms RiemannHilbert.IsP43Family.hasDerivAt_U
#print axioms RiemannHilbert.IsP43Family.deriv_phi₁
#print axioms RiemannHilbert.IsP43Family.deriv_phi₂
#print axioms RiemannHilbert.IsP43Family.deriv_phi₃
#print axioms RiemannHilbert.IsP43Family.isP4Solution
#print axioms RiemannHilbert.IsP43Family.painleveIV
#print axioms RiemannHilbert.IsP43Family.phi_add
#print axioms RiemannHilbert.IsP43Family.conj_P

-- The exact arrows of the degeneration scheme
#print axioms RiemannHilbert.htac_zero_isSolution_iff
#print axioms RiemannHilbert.htac_zero_eq_tac
#print axioms RiemannHilbert.besselOriginKernel_add
#print axioms RiemannHilbert.besselOriginKernel_sub
#print axioms RiemannHilbert.chPsi_zero_eq_right
#print axioms RiemannHilbert.chPsi_zero_eq_left
#print axioms RiemannHilbert.chPsi_zero_sector_one
#print axioms RiemannHilbert.chPsi_zero_sector_one_real
#print axioms RiemannHilbert.meijerG_univ_eq_besselK
#print axioms RiemannHilbert.meijerG_zero_eq_besselJ
#print axioms RiemannHilbert.meijerPsi_eq_besselPsi_upper
#print axioms RiemannHilbert.meijerPsi_eq_besselPsi_lower
#print axioms RiemannHilbert.p34Airy_isSolution
#print axioms RiemannHilbert.p34_eq_airy
#print axioms RiemannHilbert.pvConfluent_isSolution
#print axioms RiemannHilbert.pv_eq_chPsi

-- General gauge & coordinate transformations
#print axioms RiemannHilbert.exists_boundaryValues_reverse
#print axioms RiemannHilbert.ModelRHP.IsSolution.const_gauge
#print axioms RiemannHilbert.ModelRHP.IsSolution.const_conj
#print axioms RiemannHilbert.ModelRHP.IsSolution.comp_affine
#print axioms RiemannHilbert.JumpData.HasJump.mul_right_holo
#print axioms RiemannHilbert.JumpData.HasJump.inv_transpose

-- Chapter 1 (Airy) extensions
#print axioms RiemannHilbert.hasDerivAt_airyPsi
#print axioms RiemannHilbert.airyJump_cyclic
#print axioms RiemannHilbert.airyPsi_conj
#print axioms RiemannHilbert.airyLeftGauge_existsUnique
#print axioms RiemannHilbert.airyU_eq_prod

-- Chapter 2 (Bessel) extensions
#print axioms RiemannHilbert.hasDerivAt_besselPsi
#print axioms RiemannHilbert.besselJump_monodromy
#print axioms RiemannHilbert.trace_besselJump_monodromy
#print axioms RiemannHilbert.besselPsi_conj
#print axioms RiemannHilbert.besselLeftGauge_existsUnique
#print axioms RiemannHilbert.besselWeakRHP_lowerTri_isSolution
#print axioms RiemannHilbert.bessel_expansion_two

-- Chapter 3 (Birth-of-a-Cut Hermite & Laguerre) extensions
#print axioms RiemannHilbert.hermitePsiJump_cyclic
#print axioms RiemannHilbert.hasDerivAt_deriv_hermitePsi
#print axioms RiemannHilbert.hasDerivAt_deriv_hermitePsi_row0
#print axioms RiemannHilbert.hasDerivAt_deriv_hermitePsi_row1
#print axioms RiemannHilbert.integral_laguerreMonic_mul
#print axioms RiemannHilbert.laguerreY_hasJump
#print axioms RiemannHilbert.laguerreY_det
#print axioms RiemannHilbert.laguerreY_isBigO

-- Chapter 4 (Confluent Hypergeometric) extensions
#print axioms RiemannHilbert.chPsi_neg
#print axioms RiemannHilbert.chJump_zero_alpha
#print axioms RiemannHilbert.chHatPsi_hasJump
#print axioms RiemannHilbert.chSixPsi_hasJump

-- Chapter 5 (Gauss Hypergeometric) extensions
#print axioms RiemannHilbert.HGParam.trace_MInf
#print axioms RiemannHilbert.HGParam.trace_M₁
#print axioms RiemannHilbert.HGParam.trace_M₀
#print axioms RiemannHilbert.HGParam.hgSol_diagGauge_isSolution
#print axioms RiemannHilbert.HGParam.jimbo_gauge_exists
#print axioms RiemannHilbert.HGParam.altPsi_hasJump
#print axioms RiemannHilbert.HGParam.altPsi_analytic_neg
#print axioms RiemannHilbert.HGParam.hgSol_negθ₀
#print axioms RiemannHilbert.HGParam.hgSol_negθ
#print axioms RiemannHilbert.HGParam.hgSol_negθ₁

-- Chapters 7 & 12 (Meijer-G) extensions
#print axioms RiemannHilbert.mgMonodromy_jordanForm
#print axioms RiemannHilbert.mgMonodromy_jordan_block
#print axioms RiemannHilbert.mgMonodromy_not_diagonalizable
#print axioms RiemannHilbert.mg4Psi_hasJump
#print axioms RiemannHilbert.mgPsi_eq_mg4Psi
#print axioms RiemannHilbert.det_sub_meijerMonodromy
#print axioms RiemannHilbert.meijerMonodromy_minpoly_eq_charpoly
#print axioms RiemannHilbert.meijerMonodromy_jordan_of_resonance
#print axioms RiemannHilbert.muttalibBorodin_resonance_iff
#print axioms RiemannHilbert.meijerM1_topRight_muttalibBorodin

-- Chapter 19 (Pearcey) extensions
#print axioms RiemannHilbert.pearceyWeakRHP_leftGauge
#print axioms RiemannHilbert.pearceyWeakRHP_nonunique
#print axioms RiemannHilbert.pearceyP_zero_eq_pearceyPe
#print axioms RiemannHilbert.pearceyP_zero_eq_pearceyPeCont

-- Chapters 8, 11, 13, 14, 15 (Painlevé 2×2) extensions
#print axioms RiemannHilbert.piii_zero_curvature_iff
#print axioms RiemannHilbert.piiBacklund_solves
#print axioms RiemannHilbert.pii_zero_sol
#print axioms RiemannHilbert.pii_rational_one
#print axioms RiemannHilbert.pii_rational_two
#print axioms RiemannHilbert.pii_airy_sol
#print axioms RiemannHilbert.pi_lax_lambda
#print axioms RiemannHilbert.pi_zero_curvature_lambda
#print axioms RiemannHilbert.piiSigma2_isSolution_iff
#print axioms RiemannHilbert.piiSigma2_parity
#print axioms RiemannHilbert.piv_upper_shear_isSolution_iff
#print axioms RiemannHilbert.piv_lower_shear_distinct
#print axioms RiemannHilbert.pivJM_isSolution_iff

-- Chapter 18 (Parabolic Cylinder) extensions
#print axioms RiemannHilbert.pcDefocusingPsi_conj
#print axioms RiemannHilbert.pcDefocusing_schwarz
#print axioms RiemannHilbert.pcZ_noJump_sigma3
#print axioms RiemannHilbert.pcZ_hasJump_fourRay
#print axioms RiemannHilbert.pcZ_differentiableOn_fourRay
#print axioms RiemannHilbert.millerZ_noJump_sigma3
#print axioms RiemannHilbert.millerZ_hasJump_fourRay
#print axioms RiemannHilbert.millerZ_differentiableOn_fourRay

-- Chapters 10 & 20 (Tacnode & Hard-Edge Tacnode) extensions
#print axioms RiemannHilbert.IsHtacFamily.zero_curvature_VW
#print axioms RiemannHilbert.htac_entries_real
#print axioms RiemannHilbert.tac_collapse_6ray
#print axioms RiemannHilbert.htac_collapse_6ray
#print axioms RiemannHilbert.tac_dilation
#print axioms RiemannHilbert.htac_dilation

-- Chapter 21 (3×3 Painlevé IV) extensions
#print axioms RiemannHilbert.p43_phase_diff_re_on_ray
#print axioms RiemannHilbert.p43_norm_exp_phase_diff_on_ray
#print axioms RiemannHilbert.p43_damped_quad
#print axioms RiemannHilbert.p43_pi_rotation
#print axioms RiemannHilbert.p43_compat_of_system

-- Primary-paper change-of-variables equivalences (all 11 remarks)
#print axioms RiemannHilbert.vanlessenBesselPsi_isSolution
#print axioms RiemannHilbert.vanlessenBessel_unique
#print axioms RiemannHilbert.dikPsi_eval_I_mul
#print axioms RiemannHilbert.dikPsi_hasJump_outward
#print axioms RiemannHilbert.dikPsi_asymptotics
#print axioms RiemannHilbert.dikPsi_itsKrasovsky
#print axioms RiemannHilbert.chJump_fms
#print axioms RiemannHilbert.HGParam.hgSol_eq_ilpPhi_mul
#print axioms RiemannHilbert.HGParam.ilpPhi_jump_segment
#print axioms RiemannHilbert.HGParam.ilpPhi_jump_pos
#print axioms RiemannHilbert.HGParam.ilpPhi_asymptotics
#print axioms RiemannHilbert.molagPsi_hasJump
#print axioms RiemannHilbert.xdzPiii_isSolution
#print axioms RiemannHilbert.xdz_y_eq_deriv_r
#print axioms RiemannHilbert.xdz_painleveIII_ode
#print axioms RiemannHilbert.kmfwPhiInvT_hasJump
#print axioms RiemannHilbert.kmfwPhi_hasJump_of_adj
#print axioms RiemannHilbert.mgPsi_eq_kmPhi
#print axioms RiemannHilbert.kmPhi_hasJump
#print axioms RiemannHilbert.kapaev_hasJump
#print axioms RiemannHilbert.bertolaTovbis_hasJump
#print axioms RiemannHilbert.bertolaTovbis_equation
#print axioms RiemannHilbert.dkPsi_hasJump
#print axioms RiemannHilbert.pvPsi_eq_ckPsi
#print axioms RiemannHilbert.ck_jump_matrices
#print axioms RiemannHilbert.ckPsi_jump_segment
#print axioms RiemannHilbert.wangZhu_scaling
#print axioms RiemannHilbert.wangZhu_param_conversion
#print axioms RiemannHilbert.wangZhu_painleveIV
#print axioms RiemannHilbert.wangZhu_pi_rotation
#print axioms RiemannHilbert.wangZhu_stokes_pi_rotation

-- Part B/C asymptotic & literature equivalences
#print axioms RiemannHilbert.kapaev_asymp_eq
#print axioms RiemannHilbert.dkPsi_rightFactor_eq
#print axioms RiemannHilbert.ckPsi_rightFactor_eq
#print axioms RiemannHilbert.bertolaTovbis_realTritronquee_isCyclic
#print axioms RiemannHilbert.tac_coeff_schwarz
#print axioms RiemannHilbert.dkmvzAiry_hasJump
#print axioms RiemannHilbert.kmvavBessel_hasJump
#print axioms RiemannHilbert.hermite_classical_hasJump
#print axioms RiemannHilbert.hermitePsi_classical_hasJump
#print axioms RiemannHilbert.hermiteScaledY_hasJump
#print axioms RiemannHilbert.xdzPiii_classical_hasJump
#print axioms RiemannHilbert.delvauxN_hasJump
#print axioms RiemannHilbert.ckPii_classical_hasJump
#print axioms RiemannHilbert.iko_rho_eq
#print axioms RiemannHilbert.ikoP34_classical_hasJump
#print axioms RiemannHilbert.itsPc_classical_hasJump
#print axioms RiemannHilbert.millerSym_classical_hasJump
#print axioms RiemannHilbert.bkPearcey_classical_hasJump

-- Chapter 8 (Hard-Edge Pearcey direct 6-ray formulation on exact 0, ±π/4, ±3π/4, π rays)
#print axioms RiemannHilbert.kmfwPhi_differentiableOn
#print axioms RiemannHilbert.kmfwPhi_hasJump
#print axioms RiemannHilbert.kmfwPhi_det
#print axioms RiemannHilbert.kmfwPhi_hasDerivAt
#print axioms RiemannHilbert.kmfwPhi_isBigO_left
#print axioms RiemannHilbert.kmfwPhi_isBigO
#print axioms RiemannHilbert.kmfwLocalBehaviorPos_iff
#print axioms RiemannHilbert.kmfwRHPPos_isSolution_iff
#print axioms RiemannHilbert.kmfwPhi_localBehavior
#print axioms RiemannHilbert.kmfwPhi_localBehavior_pos
#print axioms RiemannHilbert.kmfwPhi_isSolution
#print axioms RiemannHilbert.kmfwPhi_isSolution_pos
#print axioms RiemannHilbert.kmfwPhi_isSolution_strong
#print axioms RiemannHilbert.kmfwRHP_det
#print axioms RiemannHilbert.kmfwRHPPos_det
#print axioms RiemannHilbert.kmfwRHP_leftGauge
#print axioms RiemannHilbert.kmfwRHPPos_leftGauge
#print axioms RiemannHilbert.kmfwRHP_nonunique
#print axioms RiemannHilbert.kmfwRHPPos_nonunique
#print axioms RiemannHilbert.kmfwRHP_classification
#print axioms RiemannHilbert.kmfwRHPPos_classification
#print axioms RiemannHilbert.kmfwStrongRHP_unique
#print axioms RiemannHilbert.kmfwRHP_unique_of_ode
#print axioms RiemannHilbert.kmfwRHPPos_unique_of_ode

-- Literature equivalence completions (Ch. 1, 3, 16: LiteratureEquivPC)
#print axioms RiemannHilbert.millerP_eq_millerQ_mul_exp
#print axioms RiemannHilbert.millerQ_hasJump
#print axioms RiemannHilbert.millerQ_classical_hasJump
#print axioms RiemannHilbert.millerQ_det
#print axioms RiemannHilbert.millerQ_asymp
#print axioms RiemannHilbert.millerQ_isBigO
#print axioms RiemannHilbert.dmmU_hasJump
#print axioms RiemannHilbert.dmmP_classical_hasJump
#print axioms RiemannHilbert.dmmP_det
#print axioms RiemannHilbert.dmmP_asymptotics
#print axioms RiemannHilbert.bjmM_noJump_sigma3
#print axioms RiemannHilbert.bjmM_hasJump
#print axioms RiemannHilbert.bjmM_det
#print axioms RiemannHilbert.bjmM_asymptotics
#print axioms RiemannHilbert.dzPsi_hasJump_real
#print axioms RiemannHilbert.dzH_hasJump_real
#print axioms RiemannHilbert.dzPsi_asymptotics
#print axioms RiemannHilbert.dzH_asymptotics
#print axioms RiemannHilbert.dkmvzAiryP_det
#print axioms RiemannHilbert.dkmvzAiry_expansion
#print axioms RiemannHilbert.dkmvzAiry_asymptotics
#print axioms RiemannHilbert.hermitePsi_isSolution_iff
#print axioms RiemannHilbert.hermitePsi_existsUnique
#print axioms RiemannHilbert.hermiteScaledY_asymptotics
#print axioms RiemannHilbert.hermiteScaledY_det

-- Literature equivalence completions (Ch. 6, 8, 9, 17, 18: LiteratureEquivHigher)
#print axioms RiemannHilbert.kmfwPhi_classical_hasJump
#print axioms RiemannHilbert.bkPearceyPhi_det
#print axioms RiemannHilbert.bkPearceyPhi_asymptotics
#print axioms RiemannHilbert.bkPearceyPhi_asymptotics_strong
#print axioms RiemannHilbert.duitsGeudens_det
#print axioms RiemannHilbert.duitsGeudens_shift_det
#print axioms RiemannHilbert.duitsGeudens_hasJump
#print axioms RiemannHilbert.duitsGeudens_shift_hasJump
#print axioms RiemannHilbert.dkzTac_classical_hasJump
#print axioms RiemannHilbert.delvauxN_det
#print axioms RiemannHilbert.delvauxN_asymptotics
#print axioms RiemannHilbert.molagPsi_det
#print axioms RiemannHilbert.molagPsi_asymptotics
#print axioms RiemannHilbert.molagPsi_asymptotics_right
#print axioms RiemannHilbert.kmPhi_det
#print axioms RiemannHilbert.kmPhi_asymptotics
#print axioms RiemannHilbert.kmPhi_asymptotics_right

-- Literature equivalence completions (Ch. 10, 13, 14, 15, 19: LiteratureEquivPainleve)
#print axioms RiemannHilbert.ikoFnPii_pow_shift
#print axioms RiemannHilbert.ikoFnPii_cutShift_eq
#print axioms RiemannHilbert.ckvPii_stokes_rel
#print axioms RiemannHilbert.ckvPii_drop_imag_rays
#print axioms RiemannHilbert.ckvPii_classical_hasJump
#print axioms RiemannHilbert.jimboMiwa_piv_sigma
#print axioms RiemannHilbert.dk_piv_ode_equiv
#print axioms RiemannHilbert.dkPsi_origin_equiv
#print axioms RiemannHilbert.ckPsi_local_posI
#print axioms RiemannHilbert.ckPsi_local_negI
#print axioms RiemannHilbert.ck_pv_sigma_equiv
#print axioms RiemannHilbert.p34_isSolution_iko2008Weak
#print axioms RiemannHilbert.iko2008_left_freedom
#print axioms RiemannHilbert.wangZhu_m_hasJump
#print axioms RiemannHilbert.wangZhu_m_asymptotics
