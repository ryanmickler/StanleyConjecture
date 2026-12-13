import StanleyConj
import Lean

/-!
# Dependency graph of the main declarations of `StanleyConj`

Run from the repository root:

    PATH=$HOME/.elan/bin:$PATH lake env lean tools/DepGraph.lean
    tred depgraph/stanleyconj_deps.dot > depgraph/stanleyconj_deps_reduced.dot
    dot -Tsvg depgraph/stanleyconj_deps_reduced.dot -o depgraph/stanleyconj_deps.svg

The script also writes `blueprint/src/generated.tex`, the sections of the `leanblueprint` website
(see the end of this file). Build the website from `blueprint/src` with

    plastex -c plastex.cfg web.tex

and serve `blueprint/web` over HTTP to browse it, for example with
`python3 -m http.server 8765 --directory blueprint/web` and http://localhost:8765.

The nodes are the declarations listed in `headlines`. There is an edge `B → A` when `A` uses `B`,
directly or through declarations of `StanleyConj` that are not in the list (Mathlib is not
followed). The colour of a theorem comes from `Lean.collectAxioms`, as in `#print axioms`:
- green: proved, no `sorry` anywhere below it;
- red: its own proof is `sorry` without a cited input,
- gray: an external result left as `sorry`,
- teal: an admission combining a published result with an argument from our notes,
- orange: proved from statements that are `sorry` somewhere below it.
Definitions are blue, open statements (a `def … : Prop` stating a conjecture or a theorem not
proved here) yellow, and assumed hypotheses purple.
-/

open Lean Elab Command

/-- The main declarations, by file. -/
def headlines : List (String × List Name) :=
  [ ("SymFun, Schur, Homogeneity",
      [``SymFun.IsOrthoTriangular, ``lrCoeff, ``SymFun.schur, ``SymFun.isHomogeneous_schur,
       ``SymFun.diagForm_eq_zero_of_isHomogeneous, ``lrCoeff_ne_zero_size]),
    ("Jack, Macdonald",
      [``SymFun.IsJackP, ``SymFun.jackPair, ``SymFun.macdonald1995_vi_sec_10_jack_exists_unique, ``SymFun.IsMacdonaldP,
       ``SymFun.macJ, ``SymFun.macPair, ``SymFun.bddPair, ``SymFun.macdonald1995_vi_eq_4_7_existence]),
    ("Uniqueness (Injectivity, Monomial, Uniqueness, MacdonaldUnique)",
      [``SymFun.toPoly_injective_of_homogeneous, ``SymFun.eq_zero_of_monCoeff,
       ``SymFun.finite_monSupport, ``SymFun.mem_span_of_monCoeff, ``SymFun.IsOrthoTriangular.unique,
       ``SymFun.macForm_anisotropic, ``SymFun.macdonald1995_vi_eq_4_7_uniqueness]),
    ("MonomialBasis",
      [``SymFun.monomialSF, ``SymFun.eq_of_expVec_mem_orbit, ``SymFun.monCoeff_monomialSF,
       ``SymFun.eq_sum_monomialSF]),
    ("Inversion: Macdonald VI (4.14)(iv), (8.5)",
      [``SymFun.macKappa, ``SymFun.macForm_inv, ``SymFun.IsMacdonaldP.macdonald1995_vi_eq_4_14_iv_inverse_parameters, ``SymFun.macC_inv,
       ``SymFun.macdonald1995_vi_eq_8_5_integral_form_inverse_parameters, ``SymFun.IsMacdonaldP.map, ``exists_inversion,
       ``SymFun.macdonald1995_vi_eq_4_14_iv_p_fixed_by_inversion, ``SymFun.macdonald1995_vi_eq_8_5_j_under_inversion]),
    ("WeightZero: staircase.tex Lemma 2.5",
      [``SymFun.macPair_map_inversion, ``StanleyDiagram.value_macHook_map_inversion,
       ``SymFun.value_macHook_ne_zero, ``SymFun.weight_eq_zero_of_macPair_eq_value]),
    ("StanleyDiagram, Conjectures",
      [``StanleyDiagram.value, ``StanleyDiagram.weight,
       ``StanleyDiagram.exists_stanleyForm_iff_exists_diagram,
       ``stanley1989_conj_8_3_nonnegativity, ``stanley1989_conj_8_5_c1_hook_product,
       ``mickler_2401_01582v3_conj_1_5_c1_diagram_exists,
       ``stanley_conj_8_5_macdonald_c1_common_diagram_exists,
       ``bendali_daddario_2404_03904v2_conj_3_nonnegativity,
       ``mickler_2401_01582v3_conj_1_7_general_structure_jack,
       ``stanley1989_conj_8_5_c1_hook_product_iff_mickler_2401_01582v3_conj_1_5_c1_diagram_exists,
       ``stanley1989_conj_8_3_nonnegativity_iff_unique_jack_family]),
    ("Proposition 8.6 (MaximalFilling, MaxFillCancel)",
      [``maxFillDiagram, ``mickler_2401_01582v3_thm_1_11_maximal_filling_jack,
       ``macdonald_maximal_filling_diagram_formula, ``MaxFill.stage, ``MaxFill.phi,
       ``MaxFill.maxFill_cancellation, ``MaxFill.weight_maxFillDiagram]),
    ("Matveev–Wei rule (MWRule, MWRuleLemmas, MWRulePartA, MWRulePartB, MWRuleSpec)",
      [``MWTab.ruleDiagram, ``MWTab.pairProd, ``MWTab.psiBlocks, ``matveev_wei_2301_06500v1_thm_1_4_pair_form, ``rule_spec,
       ``mw_rule, ``StanleyDiagram.value_ofPreds, ``StanleyDiagram.weight_ofPreds,
       ``MWTab.size_lam_eq, ``MWTab.N_le_N_succ_add, ``MWTab.N_succ_le_N_add,
       ``MWTab.classEntry_inj, ``MWTab.partA_prod_div_eq_pairProd,
       ``MWTab.card_partALam_eq_card_partAMu, ``MWTab.one_le_leg_of_partALam,
       ``MWTab.partAMu_of_gap, ``MWTab.partB_prod_div_eq_psiBlocks,
       ``MWTab.card_partBLam_add_card_partBMu, ``MWTab.mem_cells_partAMu_of_partBMu,
       ``MWTab.leg_eq_zero_of_partBLam, ``SymFun.one_sub_macQ_zpow_mul_macT_pow_ne_zero]),
    ("Existence of P (Vandermonde, MacdonaldOperator, GMonomial, KernelSymmetry, macdonald1995_vi_eq_3_12_kernel_identity_d1, OperatorExistence, MacdonaldExistence, MacdonaldExists)",
      [``MvPolynomial.exists_unique_symmetric_of_isAntisymmetric, ``SymFun.macD,
       ``SymFun.macdonald1995_vi_eq_3_7_macd_triangular, ``SymFun.macdonald1995_vi_eq_3_8_macd_diagonal_coeff,
       ``SymFun.macdonald1995_vi_eq_2_11_g_dual_to_monomial, ``SymFun.macdonald1995_vi_ex_2_1_g_monomial_expansion, ``kernelSum_symm,
       ``SymFun.macdonald1995_vi_eq_3_12_kernel_identity_r_1_g_basis, ``SymFun.exists_isOrthoTriangular_of_operators, ``SymFun.macE,
       ``SymFun.macdonald1995_vi_sec_3_eigenvalues_distinct, ``SymFun.macdonald1995_vi_eq_4_6_e_self_adjoint_of_kernel_identity,
       ``SymFun.macdonald1995_vi_eq_4_7_existence_of_kernel_identity, ``SymFun.macdonald1995_vi_eq_4_7_exists_unique]),
    ("Matveev–Wei stage 6a (matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff)",
      [``matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff, ``MWPsiBlocks, ``macdonald1995_vi_eq_6_19_norm_formula, ``mwPairForm_of_mwFormula,
       ``mw_rule_of_mwFormula]),
    ("Matveev–Wei stage 6b (MWPairFormProof)",
      [``macdonald1995_vi_eq_6_24_iv_vertical_pieri, ``macdonald1995_vi_eq_6_24_i_horizontal_pieri, ``macdonald1995_vi_eq_4_9_one_row, ``macdonald1995_vi_eq_4_15_d1_eigenvalue,
       ``SymFun.mac_inversion_coeff, ``PairForm.IsDensityFn.eq_zero_of_eq_zero_on_D,
       ``MWTab.R_rowVec_eq_pairProd, ``PairForm.Phi_eq_R, ``pair_form, ``mwPairForm_of_pairForm,
       ``mw_rule_of_macdonald]),
    ("Macdonald VI (4.9) and VI (4.15) for r = 1 (MacOneRow, MacEigen, MWRuleOfPieri)",
      [``macdonald1995_vi_eq_4_9_one_row_holds, ``MacBook.macD_toPoly_P_size, ``MacBook.killHom_macD,
       ``macdonald1995_vi_eq_4_15_d1_eigenvalue_holds, ``mw_rule_of_pieri]),
    ("Macdonald VI §6: the Pieri formulas, and matveev_wei_2301_06500v1_thm_1_4_pair_form, matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff, MWPsiBlocks (MacEvalOp, MacCommute, MacEigenAll, MacNondeg, MacSymmetry, MacVPieri, MacDualPieri, MacHPieri, MWOfPieri, MWPsiLimit, MacPieriHolds, MWRuleHolds)",
      [``MacPieri.macD_one_comm, ``MacPieri.macdonald1995_vi_eq_4_15_dr_eigenvalue, ``MacPieri.macdonald1995_vi_eq_6_8_det_monomial_eval_ne_zero,
       ``MacPieri.step, ``MacPieri.macdonald1995_vi_eq_6_6_symmetry, ``MacPieri.macdonald1995_vi_eq_6_7_pieri_formula_e, ``MacPieri.macdonald1995_vi_eq_6_13_vertical_pieri_coeff,
       ``macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds, ``MacDual.varpi_eFun, ``MacDual.varpi_macP,
       ``macHorizontalPieri_of_vertical, ``macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds, ``mwPairForm_of_pieri,
       ``mwPsiBlocks_of_pieri, ``mwFormula_of_pieri, ``matveev_wei_2301_06500v1_thm_1_4_pair_form_holds, ``mwPsiBlocks_holds,
       ``matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff_holds, ``mw_rule_holds, ``matveev_wei_2301_06500v1_thm_1_4_as_printed]),
    ("Congruences (MacCongruenceDefs, MacCongruence, ShiftedMacExistence, MacShiftLaurent, MacCongruenceInputs, MacCongruenceMain)",
      [``MacCongruence.IsShiftedMacJ, ``MacCongruence.IsShiftedLR,
       ``MacCongruence.mickler_2606_17822v3_lem_5_and_6_pivot_shifted_eval_cong, ``MacCongruence.mickler_2606_17822v3_eq_11_u_factor_pivot,
       ``MacCongruence.shiftedLR_symm, ``MacCongruence.okounkov_q_alg_9605013v2_prop_4_6_extra_vanishing,
       ``MacCongruence.eq_zero_of_shiftedEval_eq_zero, ``MacCongruence.exists_isShiftedMacJ,
       ``MacCongruence.exists_isShiftedLR, ``MacCongruence.bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part,
       ``MacCongruence.knop_q_alg_9603028v1_prop_5_3_integrality, ``MacCongruence.mickler_2606_17822v3_thm_3_laurent_shift_iff,
       ``MacNorm.macdonald1995_vi_eq_6_19_norm_formula_proof, ``MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds,
       ``MacCongruence.varpi_macJ, ``KnopTopPart.shiftedMacJ_top_holds,
       ``MacCongruence.knop_q_alg_9603028v1_prop_5_3_integrality_holds,
       ``MacCongruence.mickler_2606_17822v3_lem_8_skew_sum_dual_laurent, ``MacCongruence.varpi_dual_eq,
       ``MacCongruence.macJ_isLaurent, ``MacCongruence.mickler_2606_17822v3_prop_6_skew_laurent,
       ``KnopInterp.knop_q_alg_9603028v1_thm_3_6_xi_eigen, ``KnopInterp.toPoly_shiftedMacJ_eq_smul_P,
       ``MacCongruence.mickler_2606_17822v3_thm_2_mac_lr_laurent, ``MacCongruence.mickler_2606_17822v3_prop_5_mac_output_pivot,
       ``MacCongruence.mickler_2606_17822v3_prop_7_mac_input_pivot, ``MacCongruence.mickler_2606_17822v3_thm_2_pivot_congruence_lambda,
       ``MacCongruence.mickler_2606_17822v3_thm_2_pivot_congruence_nu, ``MacCongruence.mickler_2606_17822v3_thm_2_pivot_congruence_mu]),
    ("Window nonnegativity: cited results (GeoExternal) and dimension theory (GeoKrull*, GeoZeroLocus)",
      [``Geo.knutson_miller2005_thm_d_positivity_multidegree_prime, ``Geo.knutson_miller2005_thm_i_7_1_additivity_multidegree, ``Geo.krullDim_eq_of_hilb_eq,
       ``Geo.krullDim_extSum, ``Geo.isPrime_extSum, ``Geo.eq_of_le_of_krullDim_eq,
       ``Geo.le_krullDim_of_injective, ``Geo.krullDim_ker_le, ``Geo.krullDim_le_of_zeroLocus_subset]),
    ("Window nonnegativity: Theorem 1 (GeoDet, GeoMultidegree … GeoTheorem1, GeoTwo)",
      [``Geo.irreducible_det, ``Geo.kPoly, ``Geo.mdeg, ``Geo.Nideal, ``Geo.Pideal, ``Geo.classN,
       ``Geo.classP,
       ``Geo.kPoly_support_finite, ``Geo.exists_degeneration, ``Geo.mdeg_extSum,
       ``Geo.ClassPNonneg, ``Geo.ClassNNonneg, ``Geo.classP_nonneg, ``Geo.classN_nonneg,
       ``Geo.JackIdentification, ``Geo.PCNonneg, ``Geo.PC_nonneg_of_jackIdentification,
       ``Geo.MacKIdentificationP, ``Geo.MacKIdentificationN, ``Geo.KWindowNonneg,
       ``Geo.kWindowNonneg_two, ``Geo.macKIdentificationP_two]),
    ("Window nonnegativity: Theorem 2, walls of the K-polynomials (GeoKTheory, GeoKWalls*)",
      [``Geo.kPush_slice, ``Geo.kPoly_ker_graph, ``Geo.kwall_N_lattice, ``Geo.kwall_P_lattice,
       ``Geo.kwall_P_pivot, ``Geo.kwall_N_reverse, ``Geo.kwall_P_reverse]),
    ("Window nonnegativity: the polynomials W_C, P_C and their walls (GeoJackPoly, GeoJackWalls)",
      [``Geo.WuF, ``Geo.PuF, ``Geo.exists_poly_WuF, ``Geo.exists_poly_PuF,
       ``Geo.eq_C_mul_prod_of_mem_span, ``Geo.WuF_lattice_wall, ``Geo.PuF_lattice_wall,
       ``Geo.PuF_pivot_wall, ``Geo.WuF_reverse_wall, ``Geo.PuF_reverse_wall]),
    ("Window nonnegativity: walls of the classes, 𝒞(𝒫) = ε P_C (GeoMoments, GeoClassWalls*, GeoIdentification)",
      [``Geo.mom_altSum, ``Geo.finsum_expW_injective, ``Geo.eq_zero_of_mem_span_of_lt,
       ``Geo.kMoment_P, ``Geo.kMoment_N, ``Geo.classN_lattice_wall, ``Geo.classP_lattice_wall,
       ``Geo.classP_pivot_wall, ``Geo.classN_reverse_wall, ``Geo.classP_reverse_wall,
       ``Geo.classP_two, ``Geo.PuF_two, ``Geo.classP_eq_of_PuF, ``Geo.classP_eq_eps_PC,
       ``Geo.PC_nonneg]),
    ("Union correspondence: statements (UnionChart, UnionConjectures, UnionGerm, UnionExplicit)",
      [``UnionCorr.unionIdeal, ``UnionCorr.tangentConeIdeal, ``UnionCorr.classTC,
       ``UnionCorr.kTC, ``UnionCorr.UnionJack, ``UnionCorr.UnionMac, ``UnionCorr.UnionDim,
       ``UnionCorr.union_jack_and_union_dim_implies_stanley1989_conj_8_3_nonnegativity,
       ``UnionCorr.Check11, ``UnionCorr.Check12, ``UnionCorr.Yideal,
       ``UnionCorr.YnClassEq, ``UnionCorr.GermConj, ``UnionCorr.GermCorner,
       ``UnionCorr.GermStaircase, ``UnionCorr.ChartNuIdentities, ``UnionCorr.HilbertBurchChart,
       ``UnionCorr.NestedCommuting, ``UnionCorr.StaircaseMac, ``UnionCorr.Case2Jack]),
    ("Union correspondence: Grojnowski's Statement F and Lemma 2.2 (UnionGrojnowski)",
      [``UnionCorr.eulerJ, ``UnionCorr.corrRestr, ``UnionCorr.corrProd, ``UnionCorr.toSym,
       ``UnionCorr.StatementF, ``UnionCorr.StatementFBasis, ``UnionCorr.StatementFIffBasis,
       ``UnionCorr.TangentSpaceNonzero, ``UnionCorr.FImpliesUnionJack,
       ``UnionCorr.UnionJackImpliesF, ``SymFun.jackForm_jackJ_self,
       ``UnionCorr.statementFIffBasis, ``UnionCorr.fImpliesUnionJack,
       ``UnionCorr.unionJackImpliesF, ``UnionCorr.statementF_iff_unionJack,
       ``UnionCorr.grojnowski1996_thm_2_product_comm_assoc_unit, ``UnionCorr.UnionContainment,
       ``UnionCorr.UnionIrreducible]),
    ("Union correspondence: the route to Stanley's conjecture, R7–R9 (UnionRoute)",
      [``UnionCorr.dPlus, ``UnionCorr.dMinus, ``UnionCorr.dPlusTC, ``UnionCorr.dMinusTC,
       ``UnionCorr.corrRestrAT, ``UnionCorr.IsHookPositive, ``UnionCorr.UnionPositivity,
       ``UnionCorr.ClaimDFixed, ``UnionCorr.UnionDimImpliesClaimDFixed,
       ``UnionCorr.jack_pair_nat_combination_of_hook_products,
       ``UnionCorr.jack_pair_nat_combination_of_hook_products_implies_stanley1989_conj_8_3_nonnegativity,
       ``UnionCorr.UnionRouteToStanley, ``UnionCorr.UnionPositivityTC,
       ``UnionCorr.ClaimDFixedTC, ``UnionCorr.ClaimDFixedTCImplies,
       ``UnionCorr.UnionRouteToStanleyTC, ``UnionCorr.PunctualLowerBound66,
       ``UnionCorr.ClaimDFalse, ``UnionCorr.ClaimDFixedFalse, ``UnionCorr.UnionDimSmall,
       ``UnionCorr.UnionPositivityWeak, ``UnionCorr.UnionStanleyAtTriple]),
    ("Union correspondence: Haiman's chart and the algebra of Appendix A (UnionChartBasis, UnionPsi, UnionPsiProofs)",
      [``UnionCorr.MonomialBasisOf, ``UnionCorr.chart_monomialBasis,
       ``UnionCorr.chart_of_monomialBasis, ``UnionCorr.NLoc, ``UnionCorr.psiMap,
       ``UnionCorr.costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes, ``UnionCorr.StatementFPsi, ``UnionCorr.nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi,
       ``UnionCorr.psiMap_mul, ``UnionCorr.psiMap_one, ``UnionCorr.statementFPsi_of_GrojnowskiProduct,
       ``UnionCorr.statementFBasis_of_psi, ``UnionCorr.statementF_of_GrojnowskiProduct,
       ``UnionCorr.unionJack_of_GrojnowskiProduct]),
    ("Union correspondence: Step 3 of Prop. 10.1 and the algebra of Prop. 10.5 (UnionStep3, UnionDFailsAlgebra)",
      [``UnionCorr.graphStar, ``UnionCorr.graphClosure_zero_fibre,
       ``UnionCorr.graphClosure_zero_fibre_snd, ``UnionCorr.maxIdeal0,
       ``UnionCorr.finrank_quot_maxIdeal0_pow, ``UnionCorr.finrank_map_add_colength,
       ``UnionCorr.colength_span_coprime_forms]),
    ("Union correspondence: the Jack equality g_T = (-1)^N [TC_T] (UnionJackTheorem)",
      [``UnionCorr.costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds, ``UnionCorr.nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds, ``UnionCorr.tangentSpaceNonzero,
       ``UnionCorr.statementFPsi, ``UnionCorr.statementF, ``UnionCorr.unionJack]),
    ("General triples: tangent cones, equivariance, the cited K-polynomial of V_T (GenTangentConeDefs, GenTangentCone, GenTangentConeClass, GenTCMaps)",
      [``UnionCorr.TangentSpaceKPoly, ``UnionCorr.tangentSpaceKPoly,
       ``UnionCorr.hilb_tangentCone_eq_of_equiv, ``UnionCorr.IsLinearIso, ``UnionCorr.tcLocal,
       ``UnionCorr.tangentCone_map_mem]),
    ("Union correspondence: the tangent cone at the staircase triples, Cor. 6.3 (UnionStaircaseTC)",
      [``UnionCorr.StairTC.tangentSpaceNonzero_of_kPoly, ``UnionCorr.StairTC.stair_altSum,
       ``UnionCorr.StairTC.projT_mdeg_TCY, ``UnionCorr.StairTC.kEval_TCY,
       ``UnionCorr.StairTC.stair_classTC_refined, ``UnionCorr.StairTC.stair_classTC,
       ``UnionCorr.StairTC.stair_kTC, ``UnionCorr.StairTC.onUnion_stair,
       ``UnionCorr.StairTC.staircaseMac_of_unionMac, ``UnionCorr.StairTC.stair_jack]),
    ("Removing an empty row: window_germ_note.tex, Thm. 1.3 as a hypothesis (Window*)",
      [``UnionCorr.Window.WindowGermTC, ``UnionCorr.Window.Aideal,
       ``UnionCorr.Window.RowsMatchStatement, ``UnionCorr.Window.rowsMatch,
       ``UnionCorr.Window.VertexLemma, ``UnionCorr.Window.vertexLemma,
       ``UnionCorr.Window.DerivativeOnto, ``UnionCorr.Window.derivativeOnto,
       ``UnionCorr.Window.AidealReindex, ``UnionCorr.Window.aidealReindex,
       ``UnionCorr.Window.AidealHomogeneous, ``UnionCorr.Window.aidealHomogeneous,
       ``UnionCorr.Window.window_altSum, ``UnionCorr.Window.window_class,
       ``UnionCorr.Window.window_class_VT, ``UnionCorr.Window.window_rows_kA,
       ``UnionCorr.Window.window_rows_class, ``UnionCorr.Window.window_rows_classTC]),
    ("The union correspondence and Statement F_K (Appendices C and F)",
      [``UnionCorr.eulerK, ``UnionCorr.normK, ``UnionCorr.corrRestrK, ``UnionCorr.corrProdK,
       ``UnionCorr.toSymK, ``UnionCorr.union_correspondence_k_product_eq_macdonald_j_product,
       ``UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_on_fixed_points,
       ``UnionCorr.UnionMacAll, ``UnionCorr.OffUnionVanish, ``UnionCorr.TangentSpaceKNonzero,
       ``UnionCorr.eulerK_eq, ``UnionCorr.macMono_eq,
       ``UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_iff_on_fixed_points_holds,
       ``UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_at_every_triple_holds,
       ``UnionCorr.unionMacAllIff,
       ``UnionCorr.tangentSpaceKNonzero_of_kPoly,
       ``UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_and_off_union_vanish_of_mac_norm_formula,
       ``UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_and_off_union_vanish,
       ``UnionCorr.coefK_eq_shiftedLR_of_tor_restriction,
       ``UnionCorr.coefK_eq_shiftedLR, ``UnionCorr.unionMacAll,
       ``UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_holds,
       ``UnionCorr.unionMac, ``UnionCorr.offUnionVanish]),
    ("The ordered resolution and tangent-cone comparison for Statement F_K",
      [``UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat,
       ``UnionCorr.haiman2001_theorem_2_monomial_fibre,
       ``UnionCorr.nonempty_unionResolutionChart,
       ``UnionCorr.Isospectral.monomialLocalUnionResolution,
       ``UnionCorr.Isospectral.monomialLocalDualSpecialization,
       ``UnionCorr.UnionResolutionChart.torEuler_eq_fixedHomology,
       ``UnionCorr.Isospectral.fixedDualHomology_eulerTrace_eq_terms,
       ``UnionCorr.FilteredTrace.difference_jetTraces_euler,
       ``UnionCorr.Isospectral.difference_unionJetTrace,
       ``UnionCorr.FilteredTrace.jetTraces_eq_conePrefix,
       ``UnionCorr.Isospectral.difference_conePrefix,
       ``UnionCorr.UnionResolutionChart.torEuler_mul_kTS,
       ``UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK_iff_mul_kTS,
       ``UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK,
       ``UnionCorr.union_correspondence_k_product_iff_tor_restriction]),
    ("Smoothness at multiplicity one and Stanley’s Conjecture 8.5",
      [``UnionCorr.StanleySmooth.Horn.fulton2000_thm_11_12_horn,
       ``UnionCorr.StanleySmooth.Horn.gutschwager2011_sec_2_conjugation,
       ``UnionCorr.StanleySmooth.Horn.gutschwager2011_lem_3_1_row_union,
       ``UnionCorr.StanleySmooth.Horn.knutson_tao_woodward2004_sec_6_1_stretch,
       ``UnionCorr.StanleySmooth.Horn.Flags.belkale_0511664v1_sec_3_5_sections,
       ``UnionCorr.StanleySmooth.Horn.positive_of_onUnion,
       ``UnionCorr.StanleySmooth.Horn.obstruction_or_transpose,
       ``UnionCorr.StanleySmooth.Horn.separated_of_nonisotropic,
       ``UnionCorr.StanleySmooth.Horn.fixed_decomposition,
       ``UnionCorr.StanleySmooth.Horn.etale_split,
       ``UnionCorr.StanleySmooth.Horn.smoothAtDim_of_one,
       ``UnionCorr.StanleySmooth.StatementS,
       ``macdonald_c1_diagram_value_exists,
       ``UnionCorr.StanleySmooth.statementS_holds,
       ``UnionCorr.StanleySmooth.macdonald_c1_diagram_value_exists_holds,
       ``UnionCorr.StanleySmooth.stanley1989_conj_8_5_c1_hook_product_holds,
       ``UnionCorr.StanleySmooth.stanley_conj_8_5_macdonald_c1_common_diagram_exists_holds,
       ``UnionCorr.StanleySmooth.mickler_2401_01582v3_conj_1_5_c1_diagram_exists_holds]),
    ("Stanley sums from degenerations of the tangent cone: stanley_sums_note.tex (StanleySum*)",
      [``UnionCorr.StanleySum.diagOf, ``UnionCorr.StanleySum.StanleyDegeneration,
       ``UnionCorr.StanleySum.JackAtOne,
       ``UnionCorr.StanleySum.mickler_2401_01582v3_conj_1_7_general_structure_jack_without_weight,
       ``UnionCorr.StanleySum.jack_stanley_sum_with_sign_rule_exists,
       ``UnionCorr.StanleySum.WeightCorrection, ``UnionCorr.StanleySum.KappaZeroClass,
       ``UnionCorr.StanleySum.dictValue, ``UnionCorr.StanleySum.dictWeight,
       ``UnionCorr.StanleySum.diagOf_bijective,
       ``UnionCorr.StanleySum.weightCorrection, ``UnionCorr.StanleySum.signedSum_eq_lrCoeff,
       ``UnionCorr.StanleySum.jack_stanley_sum_with_sign_rule_exists_of_stanley_degeneration_and_jack_at_one,
       ``UnionCorr.StanleySum.mickler_2401_01582v3_conj_1_7_general_structure_jack_without_weight_of_stanley_degeneration_and_jack_at_one,
       ``UnionCorr.StanleySum.mickler_2401_01582v3_conj_1_7_general_structure_jack_at_three_boxes_of_stanley_degeneration_and_jack_at_one,
       ``UnionCorr.StanleySum.kappaZeroClass]),
    ("General triples: splittings and the factorization of King, Tollu and Toumazet, ktt_tangent_cones_note.tex §§1, 6 (GenKTT, GenKTTSchur)",
      [``UnionCorr.KTT.ConeProdIso, ``UnionCorr.KTT.SmoothAtDim,
       ``UnionCorr.KTT.TwistedStableIso, ``UnionCorr.KTT.IsSplitting,
       ``UnionCorr.KTT.IsEssentialHorn, ``UnionCorr.KTT.king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn, ``UnionCorr.KTT.macdonald1995_i_eq_5_17_schur_pieri_column_for_ktt,
       ``UnionCorr.KTT.macdonald1995_i_eq_4_8_schur_orthonormal_for_ktt, ``UnionCorr.KTT.SplittingOnUnion,
       ``UnionCorr.KTT.KTTStatement, ``UnionCorr.KTT.FirstRowLin, ``UnionCorr.KTT.FirstRowTC,
       ``UnionCorr.KTT.FirstRowClassId, ``UnionCorr.KTT.lrCoeffRectOne,
       ``UnionCorr.KTT.essentialHornSingleton]),
    ("General triples: characters and the window germ statement (GenCharacters, GenTanChar, GenWindowGerm)",
      [``UnionCorr.TanChar.tanChar_eq, ``UnionCorr.WGA.WindowGermTCw,
       ``UnionCorr.WGA.WindowGermTCwAt, ``UnionCorr.WGA.windowGermTCw_iff]),
    ("Tangent cones at the triples with ν = (2, 1^k): ktt_tangent_cones_note.tex, statements (KTTDefs)",
      [``UnionCorr.KTT.VertexCone, ``UnionCorr.KTT.stripHom, ``UnionCorr.KTT.HookModel,
       ``UnionCorr.KTT.SchurTC]),
    ("Tangent cones at the triples with ν = (2, 1^k): layer A (KTTStrip, KTTMatrix, KTTYn, KTTYPt)",
      [``UnionCorr.KTT.stripOrder, ``UnionCorr.KTT.skewXZero, ``UnionCorr.KTT.skewYRank,
       ``UnionCorr.KTT.stripHookLp, ``UnionCorr.KTT.stripHomCorner,
       ``UnionCorr.KTT.schurDet, ``UnionCorr.KTT.schurAdj, ``UnionCorr.KTT.yMem21,
       ``UnionCorr.KTT.ySymm, ``UnionCorr.KTT.yMemA11, ``UnionCorr.KTT.yPtZero]),
    ("The zeta characters and the windowing moves: positivity_notes.md Prop. 55.1 (ZetaDefs, ZetaBasic, ZetaMoves, ZetaGaps)",
      [``UnionCorr.Zeta.zetaHom, ``UnionCorr.Zeta.zetaTt, ``UnionCorr.Zeta.zetaTranspose,
       ``UnionCorr.Zeta.zetaHp, ``UnionCorr.Zeta.stripPositions, ``UnionCorr.Zeta.gapCounts,
       ``UnionCorr.Zeta.mcolNonneg, ``UnionCorr.Zeta.moveRow, ``UnionCorr.Zeta.moveCol,
       ``UnionCorr.Zeta.moveBox, ``UnionCorr.Zeta.zetaBasis, ``UnionCorr.Zeta.zetaFormula,
       ``UnionCorr.Zeta.zetaInjective]),
    ("The geometric link g_T = F_T · O · P_C and Stanley's 8.3 for ν = (2, 1^k) (ZetaLink, ZetaReversal, ZetaLinkGap, ZetaLinkSign, ZetaLinkTable*)",
      [``UnionCorr.Zeta.extWeights, ``UnionCorr.Zeta.extProdJ, ``UnionCorr.Zeta.obsJ,
       ``UnionCorr.Zeta.PCat, ``UnionCorr.Zeta.coreJ,
       ``UnionCorr.Zeta.SchurTCw, ``UnionCorr.Zeta.TCYNoLinear, ``UnionCorr.Zeta.TCYClass,
       ``UnionCorr.Zeta.EqCharFormula, ``UnionCorr.Zeta.ExtWeightsTable,
       ``UnionCorr.Zeta.ClassStrip, ``UnionCorr.Zeta.ExtSign, ``UnionCorr.Zeta.CoreStaircase,
       ``UnionCorr.Zeta.JackWindowing, ``UnionCorr.Zeta.JackLink, ``UnionCorr.Zeta.GapNonneg,
       ``UnionCorr.Zeta.ClassPReversal,
       ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples,
       ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k,
       ``UnionCorr.Zeta.classPReversal,
       ``UnionCorr.Zeta.gapNonneg, ``UnionCorr.Zeta.extSign, ``UnionCorr.Zeta.extWeightsTable]),
    ("The S_6 × ℤ_2 symmetry of the germ at C = 2: positivity_notes.md Prop. 14.2 (S6Defs, S6Wedge, S6Plucker, S6Hilbert, S6Symmetry)",
      [``UnionCorr.S6.classG, ``UnionCorr.S6.YPlucker, ``UnionCorr.S6.S6Invariance,
       ``UnionCorr.S6.ComplementInvariance, ``UnionCorr.S6.yPlucker, ``UnionCorr.S6.s6Invariance,
       ``UnionCorr.S6.complementInvariance]),
    ("The geometric symmetry group and the geometric Weyl group at C = 2: GL_6 acting on Y_3 (S6GeomDefs, S6GeomBinet, S6GeomGroup, S6GeomDuality, S6GeomClass)",
      [``UnionCorr.S6.geomWeylGroup, ``UnionCorr.S6.gTwPt, ``UnionCorr.S6.gL6Preserves,
       ``UnionCorr.S6.gL6Action, ``UnionCorr.S6.torusWeights, ``UnionCorr.S6.permMatrices,
       ``UnionCorr.S6.torusNormalizer, ``UnionCorr.S6.dualityNormalizes,
       ``UnionCorr.S6.geomWeylGroupIso, ``UnionCorr.S6.torusIdentification,
       ``UnionCorr.S6.classFromGL6, ``UnionCorr.S6.latticeSubgroup]),
    ("The geometric Weyl group is the monomial symmetry group of Y_3: positivity_notes.md Thm. 58.4 (b) (S6MonDefs, S6MonSymm)",
      [``UnionCorr.S6.monSymm, ``UnionCorr.S6.PairPoint, ``UnionCorr.S6.JohnsonAut,
       ``UnionCorr.S6.MonSymmY3, ``UnionCorr.S6.pairPoint, ``UnionCorr.S6.johnsonAut,
       ``UnionCorr.S6.monSymmY3]),
    ("[Y_n] = [D_n]: union note Prop. 3.1, from DetColon (UnionYnClass, UnionYnClassDEP)",
      [``UnionCorr.YnSection, ``UnionCorr.minorIdeal, ``UnionCorr.Fk, ``UnionCorr.DetColon,
       ``UnionCorr.ynClassEq_of_section, ``UnionCorr.ynSection_of_detColon,
       ``UnionCorr.detColon_of_ynSection, ``UnionCorr.ynClassEq_of_detColon,
       ``UnionCorr.symbPow, ``UnionCorr.de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors, ``UnionCorr.bruns_conca_math_0302058v3_sec_2_order_additive_minors,
       ``UnionCorr.detColon_of_published, ``UnionCorr.de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors_holds,
       ``UnionCorr.bruns_conca_math_0302058v3_sec_2_order_additive_minors_holds, ``UnionCorr.detColon]),
    ("Stanley's 8.3 at the L-shaped triples, assembled (ZetaAssembly, ZetaClass, ZetaTCYClass, ZetaTarget)",
      [``UnionCorr.Zeta.CharBalance,
       ``UnionCorr.Zeta.Assembly.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_jack_link,
       ``UnionCorr.Zeta.Assembly.jackLink_of_classStrip,
       ``UnionCorr.Zeta.Assembly.jackWindowing_of_jackLink,
       ``UnionCorr.Zeta.classStrip_of, ``UnionCorr.Zeta.jackLink_of,
       ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_all_inputs,
       ``UnionCorr.Zeta.Balance.charBalance, ``UnionCorr.Zeta.tcYClass,
       ``UnionCorr.Zeta.jackLink_of_three,
       ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w_and_hook_model_and_det_colon,
       ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w_and_hook_model_and_dep_symbolic_power_and_minor_order_additive,
       ``UnionCorr.Zeta.jackLink_of_two,
       ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w_and_hook_model,
       ``UnionCorr.Zeta.coreStaircase_of_jackWindowing,
       ``UnionCorr.Zeta.coreStaircase_of_two, ``UnionCorr.Zeta.windowing_of_two,
       ``UnionCorr.Zeta.jackLink_of_wga,
       ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w,
       ``UnionCorr.Zeta.jackLink,
       ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_holds]),
    ("Stanley's 8.3 for every triple with ν = (2, 1^k): the double Pieri rule and the five shapes (NatPoly, JackPieri, JackLimitMain, Hook21Pieri, Hook21Zero, Hook21TwoCol, Hook21Domino, Hook21Target, Hook21BddTarget, BddJackSpecialization, Hook21Combined)",
      [``SymFun.NatPoly, ``SymFun.jackVPieriCoeff, ``knop_sahi1996_thm_6_3_jack_vertical_pieri, ``knop_sahi1996_thm_6_3_jack_vertical_pieri_holds,
       ``UnionCorr.Hook21.cK, ``UnionCorr.Hook21.gP, ``UnionCorr.Hook21.jackPair_hook21,
       ``UnionCorr.Hook21.gP_eq_zero, ``UnionCorr.Hook21.gP_oneCol,
       ``UnionCorr.Hook21.twoColF, ``UnionCorr.Hook21.gP_twoCol,
       ``UnionCorr.Hook21.natPoly_twoCol,
       ``UnionCorr.Hook21.gP_domino, ``UnionCorr.Hook21.natPoly_domino,
       ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_l_shaped_triples,
       ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds,
       ``SymFun.BddNonneg, ``SymFun.bddNonneg_residue, ``SymFun.jack_nonneg_of_bdd,
       ``UnionCorr.Zeta.bddNonneg_hook21_of_lShaped,
       ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_bdd,
       ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_bdd_and_pieri]),
    ("KTT note Lemma 2.1 for tangent cones (HookModel): hook_model_algebraic.tex (KTTHookModel*)",
      [``UnionCorr.KTT.hookModel]),
    ("The Schur complement at y_T with weights: KTT note Lemma 2.2 (KTTSchurTCBlock, KTTSchurTCForm, KTTSchurTCMaps, KTTSchurTCStrip, KTTSchurTC)",
      [``UnionCorr.Zeta.schurTCw]),
    ("The window germ theorem, Stages 0 and 2: window_germ_algebraic.tex Lemma 3.1, Prop. 3.2 (WGADefs, WGAStage0, WGAGraded, WGAAux, WGATangent, WGAOnto, WGAStage2)",
      [``UnionCorr.WGA.TCLocalIdeal, ``UnionCorr.WGA.TangentLinearParts,
       ``UnionCorr.WGA.TangentChart, ``UnionCorr.WGA.DerivativeOnto,
       ``UnionCorr.WGA.BorderCharIdentity, ``UnionCorr.WGA.PathLift,
       ``UnionCorr.WGA.tcLocalIdeal, ``UnionCorr.WGA.tangentLinearParts,
       ``UnionCorr.WGA.tangentChart, ``UnionCorr.WGA.coordChar_tanSpace,
       ``UnionCorr.WGA.derivativeOnto, ``UnionCorr.WGA.borderCharIdentity,
       ``UnionCorr.WGA.pathLift]),
    ("The window germ theorem, Stage 1: the explicit chart, window_germ_algebraic.tex §2 (WGAChartDefs, WGAChartBasic, WGAChartCount, WGAChartNested, WGAChartNum, WGAChartTC, WGAChartIso, WGAChartGen, WGAChartGraded, WGAChartStage1)",
      [``UnionCorr.WGA.calE, ``UnionCorr.WGA.psiMap, ``UnionCorr.WGA.psiInv,
       ``UnionCorr.WGA.piIdeal, ``UnionCorr.WGA.aIdeal, ``UnionCorr.WGA.aPt,
       ``UnionCorr.WGA.TrivialColumns, ``UnionCorr.WGA.NestedChart, ``UnionCorr.WGA.ChartIso,
       ``UnionCorr.WGA.ChartTC, ``UnionCorr.WGA.trivialColumns, ``UnionCorr.WGA.nestedChart,
       ``UnionCorr.WGA.chartIso, ``UnionCorr.WGA.chartTC]),
    ("The window germ theorem, Stage 3b: Lemma 4.2 (ii), (iii) without completions, and Lemma 4.1 (WGAFlat*)",
      [``UnionCorr.WGA.NzdTransfer, ``UnionCorr.WGA.ReducedTransfer, ``UnionCorr.WGA.LocalRegular,
       ``UnionCorr.WGA.DimLowerBound, ``UnionCorr.WGA.nzdTransfer, ``UnionCorr.WGA.reducedTransfer,
       ``UnionCorr.WGA.localRegular_of_dimLowerBound, ``UnionCorr.WGA.stacks_00nq_lem_regular_system_of_parameters_regular_sequence_holds,
       ``UnionCorr.WGA.stacks_00mg_lem_flat_quotient_regular_sequence_holds, ``UnionCorr.WGA.stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local_holds, ``UnionCorr.WGA.stacks_00tf_lem_smooth_at_prime_of_flat_and_smooth_fibre_holds,
       ``UnionCorr.WGA.stacks_033b_lem_smooth_over_reduced_is_reduced_holds, ``UnionCorr.WGA.stacks_00kq_prop_dim_le_generators_maximal_ideal_holds, ``UnionCorr.WGA.dimLowerBound,
       ``UnionCorr.WGA.localRegular]),
    ("General triples: the window factor identity (D) of Jack windowing, positivity_notes.md §65.6–65.7 (WindowDBasic, WindowDDefs, WindowDLemmaP, WindowDSteps, WindowDMain, WindowDSplit, WindowDEval)",
      [``UnionCorr.Windowing.E, ``UnionCorr.Windowing.F, ``UnionCorr.Windowing.lemmaP,
       ``UnionCorr.Windowing.e1_E, ``UnionCorr.Windowing.e1_F, ``UnionCorr.Windowing.e2_E,
       ``UnionCorr.Windowing.e2_F, ``UnionCorr.Windowing.lemmaC,
       ``UnionCorr.Windowing.ef_translation_invariant, ``UnionCorr.Windowing.windowF_eq_one,
       ``UnionCorr.Windowing.windowE_connected, ``UnionCorr.Windowing.prop65_2,
       ``UnionCorr.Windowing.windowE_connected_eval]),
    ("The window germ theorem, Stage 5: window_germ_algebraic.tex Prop. 6.1 (WGAIdealDefs, WGAIdealMatch, WGAIdeal)",
      [``UnionCorr.WGA.IdealLocal, ``UnionCorr.WGA.idealLocal,
       ``UnionCorr.WGA.tcAt_aIdeal_eq_piIdeal]),
    ("The window germ theorem, Stage 5: Cor. 4.4 and the assembly of Theorem 1.2 (WGACor44*, WGAAssembly)",
      [``UnionCorr.WGA.InitialChart, ``UnionCorr.WGA.LowFormsA, ``UnionCorr.WGA.initialChart,
       ``UnionCorr.WGA.lowFormsA, ``UnionCorr.isEquivariant_trans,
       ``UnionCorr.WGA.windowGermTCwAt_of_mem, ``UnionCorr.WGA.windowGermTCw]),
    ("The window germ theorem for μ = ∅: window_germ_algebraic.tex §7 (WGAEmptyDefs, WGAEmptyChart, WGAEmptyNum, WGAEmpty)",
      [``UnionCorr.WGA.Empty.windowGermTCw_empty, ``UnionCorr.WGA.Empty.windowGermTCw_of_nonempty]),
    ("The window germ theorem, Stage 3a: lowest forms, window_germ_algebraic.tex Lemma 4.3 (WGALowDefs, WGALowAux, WGALowTensor, WGALowReg, WGALow)",
      [``UnionCorr.WGA.LowFormAdd, ``UnionCorr.WGA.LowFormDisjoint,
       ``UnionCorr.WGA.LowFormRegular, ``UnionCorr.WGA.lowFormAdd,
       ``UnionCorr.WGA.lowFormDisjoint, ``UnionCorr.WGA.lowFormRegular]),
    ("The window germ theorem, Stage 4: irreducibility of nested pairs in two charts (WGANested)",
      [``UnionCorr.WGA.nestedSet, ``UnionCorr.WGA.gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_chart_irreducible,
       ``UnionCorr.WGA.gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds]),
    ("The window germ theorem, Stage 4: window_germ_algebraic.tex Prop. 5.2, density (WGADenseDefs, WGADenseAlg, WGADensePoints, WGADenseChart, WGADenseOpen, WGADense)",
      [``UnionCorr.WGA.IsIrrSet, ``UnionCorr.WGA.DenseDis, ``UnionCorr.WGA.PiOIrreducible,
       ``UnionCorr.WGA.PiDisOpen, ``UnionCorr.WGA.denseDis]),
    ("The window germ theorem, Stage 4: window_germ_algebraic.tex Lemma 5.1 (WGAOpenDefs, WGAOpenPoint, WGAOpen)",
      [``UnionCorr.WGA.aPoly, ``UnionCorr.WGA.AOpen, ``UnionCorr.WGA.AOpenComponents,
       ``UnionCorr.WGA.AOpenAvoid, ``UnionCorr.WGA.aOpen, ``UnionCorr.WGA.aOpenComponents,
       ``UnionCorr.WGA.aOpenAvoid]) ]

/-- Statements that are assumed as hypotheses of other theorems and are not proved in Lean. -/
def assumptions : List Name :=
  [``UnionCorr.KTT.SchurTC, ``UnionCorr.KTT.VertexCone]

/-- Statements (`Prop`s) that a theorem of the library proves outright, with that theorem. -/
def provedBy : Name → Option Name
  | ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples =>
    some ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_bdd
  | ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k =>
    some ``UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_bdd_and_pieri
  | ``UnionCorr.StanleySmooth.StatementS =>
    some ``UnionCorr.StanleySmooth.statementS_holds
  | ``macdonald_c1_diagram_value_exists =>
    some ``UnionCorr.StanleySmooth.macdonald_c1_diagram_value_exists_holds
  | ``stanley1989_conj_8_5_c1_hook_product =>
    some ``UnionCorr.StanleySmooth.stanley1989_conj_8_5_c1_hook_product_holds
  | ``stanley_conj_8_5_macdonald_c1_common_diagram_exists =>
    some ``UnionCorr.StanleySmooth.stanley_conj_8_5_macdonald_c1_common_diagram_exists_holds
  | ``mickler_2401_01582v3_conj_1_5_c1_diagram_exists =>
    some ``UnionCorr.StanleySmooth.mickler_2401_01582v3_conj_1_5_c1_diagram_exists_holds
  | ``macdonald1995_vi_eq_6_19_norm_formula => some ``MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds
  | ``macdonald1995_vi_eq_4_9_one_row => some ``macdonald1995_vi_eq_4_9_one_row_holds
  | ``macdonald1995_vi_eq_4_15_d1_eigenvalue => some ``macdonald1995_vi_eq_4_15_d1_eigenvalue_holds
  | ``macdonald1995_vi_eq_6_24_iv_vertical_pieri => some ``macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds
  | ``macdonald1995_vi_eq_6_24_i_horizontal_pieri => some ``macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds
  | ``matveev_wei_2301_06500v1_thm_1_4_pair_form => some ``matveev_wei_2301_06500v1_thm_1_4_pair_form_holds
  | ``matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff => some ``matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff_holds
  | ``MWPsiBlocks => some ``mwPsiBlocks_holds
  | ``UnionCorr.de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors => some ``UnionCorr.de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors_holds
  | ``UnionCorr.bruns_conca_math_0302058v3_sec_2_order_additive_minors => some ``UnionCorr.bruns_conca_math_0302058v3_sec_2_order_additive_minors_holds
  | ``UnionCorr.DetColon => some ``UnionCorr.detColon
  | ``UnionCorr.union_correspondence_k_product_eq_macdonald_j_product =>
    some ``UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_holds
  | ``UnionCorr.UnionMacAll => some ``UnionCorr.unionMacAll
  | ``UnionCorr.UnionMac => some ``UnionCorr.unionMac
  | ``UnionCorr.OffUnionVanish => some ``UnionCorr.offUnionVanish
  | _ => none

/-- Admissions with both a published input and an argument from our notes.
These are the `mixed` entries of `scripts/sorry_report.py`. -/
def mixedAdmissions : List Name :=
  [``UnionCorr.costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds,
   ``UnionCorr.nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds,
   ``UnionCorr.WGA.gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds]

/-- Both kinds of cited admission count when listing transitive dependencies and preferring
a proved theorem over an admission of the same proposition. -/
def citedAdmissions : List Name :=
  mixedAdmissions ++
  [``UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat,
   ``UnionCorr.StanleySmooth.Horn.fulton2000_thm_11_12_horn,
   ``UnionCorr.StanleySmooth.Horn.knutson_tao_woodward2004_sec_6_1_stretch,
   ``UnionCorr.StanleySmooth.Horn.Flags.belkale_0511664v1_sec_3_5_sections,
   ``UnionCorr.haiman2001_theorem_2_monomial_fibre,
   ``Geo.knutson_miller2005_thm_d_positivity_multidegree_prime, ``Geo.knutson_miller2005_thm_i_7_1_additivity_multidegree,
   ``UnionCorr.KTT.king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn,
   ``UnionCorr.de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors_holds, ``UnionCorr.bruns_conca_math_0302058v3_sec_2_order_additive_minors_holds,
   ``UnionCorr.WGA.stacks_00mg_lem_flat_quotient_regular_sequence_holds,
   ``UnionCorr.WGA.stacks_00tf_lem_smooth_at_prime_of_flat_and_smooth_fibre_holds, ``UnionCorr.WGA.stacks_033b_lem_smooth_over_reduced_is_reduced_holds]

/-- Labels for statements in the dependency graph. -/
def statementLabel : Name → Option String
  | ``stanley1989_conj_8_3_nonnegativity =>
    some "stanley1989_conj_8_3_nonnegativity\\nStanley Conj. 8.3"
  | ``stanley1989_conj_8_5_c1_hook_product =>
    some "stanley1989_conj_8_5_c1_hook_product\\nStanley Conj. 8.5"
  | ``mickler_2401_01582v3_conj_1_5_c1_diagram_exists =>
    some "mickler_2401_01582v3_conj_1_5_c1_diagram_exists\\nweight-0 diagram form"
  | ``stanley_conj_8_5_macdonald_c1_common_diagram_exists =>
    some "stanley_conj_8_5_macdonald_c1_common_diagram_exists\\nMacdonald form of 8.5"
  | ``bendali_daddario_2404_03904v2_conj_3_nonnegativity =>
    some "bendali_daddario_2404_03904v2_conj_3_nonnegativity\\nBDD Conj. 3"
  | ``mickler_2401_01582v3_conj_1_7_general_structure_jack =>
    some "mickler_2401_01582v3_conj_1_7_general_structure_jack\\nMickler Conj. 1.7"
  | ``mickler_2401_01582v3_thm_1_11_maximal_filling_jack =>
    some "mickler_2401_01582v3_thm_1_11_maximal_filling_jack\\nStanley Prop. 8.6"
  | ``macdonald_maximal_filling_diagram_formula =>
    some "macdonald_maximal_filling_diagram_formula\\nProp. 8.6, Macdonald"
  | ``matveev_wei_2301_06500v1_thm_1_4_pair_form => some "matveev_wei_2301_06500v1_thm_1_4_pair_form\\nMatveev–Wei Thm 1.4, pair form (proved)"
  | ``matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff => some "matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff\\nMatveev–Wei Thm 1.4 as printed (proved)"
  | ``MWPsiBlocks => some "MWPsiBlocks\\nmw_rule.tex Lemma 4.5 (proved)"
  | ``macdonald1995_vi_eq_6_19_norm_formula => some "macdonald1995_vi_eq_6_19_norm_formula\\nMacdonald VI (6.19) (proved)"
  | ``macdonald1995_vi_eq_6_24_iv_vertical_pieri => some "macdonald1995_vi_eq_6_24_iv_vertical_pieri\\nMacdonald VI (6.24)(iv) (proved)"
  | ``macdonald1995_vi_eq_6_24_i_horizontal_pieri => some "macdonald1995_vi_eq_6_24_i_horizontal_pieri\\nMacdonald VI (6.24)(i) (proved)"
  | ``macdonald1995_vi_eq_4_9_one_row => some "macdonald1995_vi_eq_4_9_one_row\\nMacdonald VI (4.9) (proved)"
  | ``macdonald1995_vi_eq_4_15_d1_eigenvalue => some "macdonald1995_vi_eq_4_15_d1_eigenvalue\\nMacdonald VI (4.15), r = 1 (proved)"
  | ``Geo.ClassPNonneg => some "ClassPNonneg n\\nTheorem 1 (i), for 𝒞(𝒫)"
  | ``Geo.ClassNNonneg => some "ClassNNonneg n\\nTheorem 1 (ii), for 𝒞(𝒩)"
  | ``Geo.PCNonneg => some "PCNonneg n\\nP_C nonnegative"
  | ``Geo.JackIdentification => some "JackIdentification\\n𝒞(𝒩) = -εW_C, 𝒞(𝒫) = εP_C"
  | ``Geo.MacKIdentificationP => some "MacKIdentificationP\\nP^Mac = ε e^… 𝒦(𝒫) (conjecture)"
  | ``Geo.MacKIdentificationN => some "MacKIdentificationN\\nW^Mac = -ε e^… 𝒦(𝒩)"
  | ``Geo.KWindowNonneg => some "KWindowNonneg\\nK-theory nonnegativity"
  | ``UnionCorr.UnionJack => some "UnionJack\\nConj. 1: g_T = (-1)^N [TC_T]"
  | ``UnionCorr.UnionMac => some "UnionMac\\nConj. 2 (Claim K)"
  | ``UnionCorr.UnionDim => some "UnionDim\\nClaim D (reported false, r, s ≥ 6)"
  | ``UnionCorr.union_jack_and_union_dim_implies_stanley1989_conj_8_3_nonnegativity =>
    some ("union_jack_and_union_dim_implies_stanley1989_conj_8_3_nonnegativity" ++
      "\\nConj. 1 + Claim D ⇒ Stanley 8.3")
  | ``UnionCorr.GermConj => some "GermConj\\nConj. 4 (tangent cones)"
  | ``UnionCorr.GermCorner => some "GermCorner\\ngerm note Thm 1.2"
  | ``UnionCorr.GermStaircase => some "GermStaircase\\ngerm note Thm 1.1"
  | ``UnionCorr.YnClassEq => some "YnClassEq\\nunion note Prop. 3.1"
  | ``UnionCorr.DetColon => some "DetColon\\n(F_{k+2} : det B) ⊆ F_k (from DEP80)"
  | ``UnionCorr.YnSection => some "YnSection\\nY_n ∩ {a_p = 0} reduced"
  | ``UnionCorr.de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors => some "de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors\\n[DEP80] Thm 7.1 (2), published"
  | ``UnionCorr.bruns_conca_math_0302058v3_sec_2_order_additive_minors => some "bruns_conca_math_0302058v3_sec_2_order_additive_minors\\nBruns–Conca §2, published"
  | ``UnionCorr.ChartNuIdentities => some "ChartNuIdentities\\n(E1)"
  | ``UnionCorr.HilbertBurchChart => some "HilbertBurchChart\\n(E2) Lemma 2.1"
  | ``UnionCorr.NestedCommuting => some "NestedCommuting\\n(E2) Lemma 3.1"
  | ``UnionCorr.StaircaseMac => some "StaircaseMac\\n(E3)"
  | ``UnionCorr.Case2Jack => some "Case2Jack\\n(E4)"
  | ``UnionCorr.Check11 => some "Check11\\nunion note Ex. 2.5"
  | ``UnionCorr.Check12 => some "Check12\\nunion note Ex. 2.6"
  | ``UnionCorr.StatementF => some "StatementF\\nGrojnowski, localized"
  | ``UnionCorr.StatementFBasis => some "StatementFBasis\\nF on fixed-point classes"
  | ``UnionCorr.StatementFIffBasis => some "StatementFIffBasis\\nthe two forms agree"
  | ``UnionCorr.TangentSpaceNonzero => some "TangentSpaceNonzero\\n[V_T] ≠ 0 at (α, −1)"
  | ``UnionCorr.FImpliesUnionJack => some "FImpliesUnionJack\\nF ⇒ Conj. 1"
  | ``UnionCorr.UnionJackImpliesF => some "UnionJackImpliesF\\nConj. 1 ⇒ F"
  | ``UnionCorr.grojnowski1996_thm_2_product_comm_assoc_unit => some "grojnowski1996_thm_2_product_comm_assoc_unit\\nGro96 Thm 2 (product)"
  | ``UnionCorr.UnionContainment => some "UnionContainment\\nunion note Lemma 2.2 (iii)"
  | ``UnionCorr.UnionIrreducible => some "UnionIrreducible\\nunion note Lemma 2.2 (i)"
  | ``UnionCorr.UnionPositivity => some "UnionPositivity\\nR8, Prop. 10.1"
  | ``UnionCorr.ClaimDFixed => some "ClaimDFixed\\nR9: d₊ = d₋ = N (reported false)"
  | ``UnionCorr.PunctualLowerBound66 => some "PunctualLowerBound66\\npunctual 𝔏₆,₆ has dim ≥ 12"
  | ``UnionCorr.ClaimDFalse => some "ClaimDFalse\\n¬ Claim D (reported)"
  | ``UnionCorr.ClaimDFixedFalse => some "ClaimDFixedFalse\\n¬ R9 (reported, at T₀)"
  | ``UnionCorr.UnionDimSmall => some "UnionDimSmall\\nClaim D for min(r, s) ≤ 3"
  | ``UnionCorr.UnionPositivityWeak => some "UnionPositivityWeak\\n2N of the 4N weights"
  | ``UnionCorr.UnionStanleyAtTriple => some "UnionStanleyAtTriple\\nCor. 10.2: where d₊ + d₋ = 2N"
  | ``UnionCorr.costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes => some "costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes\\nThm A.2 (needs Chow groups)"
  | ``UnionCorr.StatementFPsi => some "StatementFPsi\\nCor. A.3 (Statement F)"
  | ``UnionCorr.nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi => some "nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi\\nThm A.6 (Nakajima, with Prop. A.5)"
  | ``UnionCorr.UnionDimImpliesClaimDFixed => some "UnionDimImpliesClaimDFixed\\nlines ⇒ fixed points"
  | ``UnionCorr.jack_pair_nat_combination_of_hook_products =>
    some "jack_pair_nat_combination_of_hook_products\\ngoal: N upper, N lower hooks"
  | ``UnionCorr.jack_pair_nat_combination_of_hook_products_implies_stanley1989_conj_8_3_nonnegativity =>
    some "jack_pair_nat_combination_of_hook_products_implies_stanley1989_conj_8_3_nonnegativity"
  | ``UnionCorr.UnionRouteToStanley => some "UnionRouteToStanley\\nR7 + R8 + R9 ⇒ goal"
  | ``UnionCorr.UnionPositivityTC => some "UnionPositivityTC\\nR8 for the tangent cone"
  | ``UnionCorr.ClaimDFixedTC => some "ClaimDFixedTC\\nR9 for the tangent cone"
  | ``UnionCorr.ClaimDFixedTCImplies => some "ClaimDFixedTCImplies\\nlocal ⇒ ClaimDFixed"
  | ``UnionCorr.UnionRouteToStanleyTC => some "UnionRouteToStanleyTC\\nlocal route ⇒ goal"
  | _ => none

def inStanleyConj (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (`StanleyConj).isPrefixOf (env.header.moduleNames[idx.toNat]!)
  | none => false

/-- The constants used in the type and value of `n` (and in the constructors of a structure). -/
def usedConsts (env : Environment) (n : Name) : Array Name := Id.run do
  match env.find? n with
  | none => #[]
  | some info =>
    let mut out := info.type.getUsedConstants
    if let some v := info.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
    if let .inductInfo ind := info then
      for c in ind.ctors do
        if let some ci := env.find? c then out := out ++ ci.type.getUsedConstants
    return out

/-- The headline declarations that `start` uses, directly or through non-headline declarations of
`StanleyConj`. -/
partial def headlineDeps (env : Environment) (heads : NameSet) (start : Name)
    (init : List Name := (usedConsts env start).toList) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut stack : List Name := init
  while !stack.isEmpty do
    match stack with
    | [] => pure ()
    | c :: rest =>
      stack := rest
      if seen.contains c then continue
      seen := seen.insert c
      if heads.contains c then
        if c != start then found := found.insert c
      else if inStanleyConj env c then
        stack := (usedConsts env c).toList ++ stack
  return found

def nodeId (n : Name) : String := "\"" ++ n.toString ++ "\""

/-- The type `∀ x₁ … xₖ, Prop`: the type of a statement with parameters. -/
def resultIsProp : Expr → Bool
  | .forallE _ _ b _ => resultIsProp b
  | e => e == .sort .zero

/-! ## The blueprint

The same data, written as LaTeX for `leanblueprint` (`blueprint/src/generated.tex`): one section
per group, with the docstrings of its modules, and one environment per declaration with its
docstring, `\lean`, `\leanok` and `\uses`. -/

/-- Escape the characters that are special in LaTeX text. -/
def texEscape (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '\\' => "\\textbackslash{}"
    | '{' => "\\{"
    | '}' => "\\}"
    | '$' => "\\$"
    | '&' => "\\&"
    | '#' => "\\#"
    | '%' => "\\%"
    | '_' => "\\_"
    | '~' => "\\textasciitilde{}"
    | '^' => "\\textasciicircum{}"
    | c => c.toString) ""

/-- Code spans in backticks become `\texttt`, the rest is escaped. -/
def texCode (s : String) : String := Id.run do
  let parts := s.splitOn "`"
  let mut out := ""
  let mut i := 0
  for p in parts do
    out := out ++ (if i % 2 == 1 then "\\texttt{" ++ texEscape p ++ "}" else texEscape p)
    i := i + 1
  return out

/-- One line of Markdown: bold `**…**` (which may contain code spans), then code spans. -/
def texInline (s : String) : String := Id.run do
  let parts := s.splitOn "**"
  if parts.length % 2 == 0 then return texCode s
  let mut out := ""
  let mut i := 0
  for p in parts do
    out := out ++ (if i % 2 == 1 then "\\textbf{" ++ texCode p ++ "}" else texCode p)
    i := i + 1
  return out

/-- Render paragraphs, indented bullet lists and headings from a Markdown docstring as LaTeX. -/
def mdToTex (doc : String) : String := Id.run do
  let mut out := ""
  let mut depth := 0
  for raw in doc.splitOn "\n" do
    let indent := (raw.takeWhile (· == ' ')).positions.length
    let line := raw.trimAscii.toString
    if line.startsWith "* " || line.startsWith "- " then
      let lvl := indent / 2 + 1
      while depth < lvl do
        out := out ++ "\\begin{itemize}\n"
        depth := depth + 1
      while depth > lvl do
        out := out ++ "\\end{itemize}\n"
        depth := depth - 1
      out := out ++ "\\item " ++ texInline (line.drop 2).toString ++ "\n"
    else if line.isEmpty then
      out := out ++ "\n"
    else
      if indent == 0 && depth > 0 then
        while depth > 0 do
          out := out ++ "\\end{itemize}\n"
          depth := depth - 1
      if line.startsWith "#" then
        out := out ++ "\\par\\textbf{" ++ texInline (line.dropWhile (· == '#')).trimAscii.toString ++ "}\\par\n"
      else
        out := out ++ texInline line ++ "\n"
  while depth > 0 do
    out := out ++ "\\end{itemize}\n"
    depth := depth - 1
  return out

run_cmd do
  let env ← getEnv
  let all := headlines.flatMap (·.2)
  let missing := all.filter (fun n => !env.contains n)
  unless missing.isEmpty do
    logWarning m!"not found, skipped: {missing}"
  let present := all.filter env.contains
  let heads : NameSet := present.foldl (·.insert ·) {}
  -- for each statement `S`, a theorem `t : S` of the library, preferring one that is not a cited
  -- result, so that a proved statement is not reported as open
  let provers : NameMap Name := env.constants.fold (init := {}) fun acc c ci =>
    match ci with
    | .thmInfo t =>
      match t.type with
      | .const s [] =>
        if !inStanleyConj env c then acc
        else match acc.find? s with
          | none => acc.insert s c
          | some c' => if citedAdmissions.contains c' && !citedAdmissions.contains c then acc.insert s c else acc
      | _ => acc
    | _ => acc
  let proverOf : Name → Option Name := fun n => provedBy n <|> provers.find? n
  let mut out := "digraph StanleyConj {\n  rankdir=LR; newrank=true;\n" ++
    "  node [style=filled, fontname=\"Helvetica\", fontsize=11];\n" ++
    "  edge [color=\"#78909c\", arrowsize=0.6];\n"
  let mut counts : Array (String × Nat) := #[]
  for (group, names) in headlines do
    out := out ++ s!"  subgraph \"cluster_{group}\" \{\n    label=\"{group}\"; fontname=\"Helvetica\"; " ++
      "fontsize=12; color=\"#b0bec5\"; style=rounded;\n"
    for n in names.filter env.contains do
      let info := (env.find? n).get!
      let axs ← Lean.collectAxioms n
      let usesSorry := axs.contains ``sorryAx
      let directSorry := match info.value? (allowOpaque := true) with
        | some v => v.getUsedConstants.contains ``sorryAx
        | none => false
      let isProp : Bool := match info with
        | .defnInfo d => d.type == .sort .zero || (resultIsProp d.type && (statementLabel n).isSome)
        | _ => false
      let short := n.toString
      let prover := if isProp then proverOf n else none
      let proverSorry ← match prover with
        | some p => pure ((← Lean.collectAxioms p).contains ``sorryAx)
        | none => pure false
      let (shape, fill, label, kind) :=
        if assumptions.contains n then
          ("hexagon", "#d1c4e9", (statementLabel n).getD short, "assumed")
        else if isProp then
          let lbl := (statementLabel n).getD short
          match prover with
          | some p =>
            if mixedAdmissions.contains p then ("hexagon", "#a5ded6", lbl, "statement, mixed")
            else if citedAdmissions.contains p then ("hexagon", "#cfd8dc", lbl, "statement, cited")
            else if proverSorry then ("hexagon", "#ffcc80", lbl, "statement, proved from sorry")
            else ("hexagon", "#c8e6c9", lbl, "statement, proved")
          | none => ("hexagon", "#fff59d", lbl, "statement")
        else match info with
          | .thmInfo _ =>
            if directSorry && mixedAdmissions.contains n then
              ("box", "#a5ded6", short ++ "\\n(mixed, sorry)", "mixed")
            else if directSorry && citedAdmissions.contains n then
              ("box", "#cfd8dc", short ++ "\\n(external result, sorry)", "external")
            else if directSorry then ("box", "#ef9a9a", short ++ "\\n(sorry)", "sorry")
            else if usesSorry then ("box", "#ffcc80", short, "inherits sorry")
            else ("box", "#c8e6c9", short, "proved")
          | _ => ("ellipse", "#e3f2fd", short, "definition")
      counts := counts.push (kind, 1)
      out := out ++ s!"    {nodeId n} [shape={shape}, fillcolor=\"{fill}\", label=\"{label}\"];\n"
    out := out ++ "  }\n"
  -- legend
  out := out ++ "  subgraph cluster_legend {\n    label=\"Legend\"; fontname=\"Helvetica\"; " ++
    "color=\"#b0bec5\"; style=rounded;\n" ++
    "    L1 [shape=box, fillcolor=\"#c8e6c9\", label=\"theorem, proved\\n(no sorry below)\"];\n" ++
    "    L2 [shape=box, fillcolor=\"#ef9a9a\", label=\"theorem of ours, proof is sorry\"];\n" ++
    "    L7 [shape=box, fillcolor=\"#cfd8dc\", label=\"external result, cited, sorry\"];\n" ++
    "    L10 [shape=box, fillcolor=\"#a5ded6\", label=\"mixed, published input and our argument, sorry\"];\n" ++
    "    L3 [shape=box, fillcolor=\"#ffcc80\", label=\"theorem, uses a sorry below\"];\n" ++
    "    L4 [shape=ellipse, fillcolor=\"#e3f2fd\", label=\"definition\"];\n" ++
    "    L5 [shape=hexagon, fillcolor=\"#fff59d\", label=\"statement, not proved here\"];\n" ++
    "    L8 [shape=hexagon, fillcolor=\"#c8e6c9\", label=\"statement, proved\\n(no sorry below)\"];\n" ++
    "    L9 [shape=hexagon, fillcolor=\"#ffcc80\", label=\"statement, proved\\nfrom a sorry below\"];\n" ++
    "    L6 [shape=hexagon, fillcolor=\"#d1c4e9\", label=\"assumed hypothesis\"];\n" ++
    "    L1 -> L2 -> L7 -> L10 -> L3 -> L4 -> L5 -> L8 -> L9 -> L6 [style=invis];\n  }\n"
  let mut nEdges := 0
  for n in present do
    for d in (headlineDeps env heads n).toList do
      out := out ++ s!"  {nodeId d} -> {nodeId n};\n"
      nEdges := nEdges + 1
  out := out ++ "}\n"
  IO.FS.createDirAll "depgraph"
  IO.FS.writeFile "depgraph/stanleyconj_deps.dot" out
  -- the blueprint
  let depMap : NameMap (List Name) :=
    present.foldl (fun m n => m.insert n (headlineDeps env heads n).toList) {}
  let citedBelow : Name → Array Name := fun start => Id.run do
    let mut seen : NameSet := {}
    let mut stack : List Name := (depMap.find? start).getD []
    let mut ext : Array Name := #[]
    while !stack.isEmpty do
      match stack with
      | [] => pure ()
      | c :: rest =>
        stack := rest
        if seen.contains c then continue
        seen := seen.insert c
        if citedAdmissions.contains c then ext := ext.push c
        stack := (depMap.find? c).getD [] ++ stack
    return ext
  let mut tex := "% Generated by tools/DepGraph.lean from the Lean library. Do not edit.\n\n"
  for (group, names) in headlines do
    let ns := names.filter env.contains
    tex := tex ++ "\\section{" ++ texEscape group ++ "}\n\n"
    let mut mods : Array Name := #[]
    for n in ns do
      if let some idx := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[idx.toNat]!
        unless mods.contains m do mods := mods.push m
    for m in mods do
      if let some docs := getModuleDoc? env m then
        if h : 0 < docs.size then
          tex := tex ++ "\\par\\noindent\\textbf{File \\texttt{" ++ texEscape m.toString ++
            "}.}\\par\n" ++ mdToTex docs[0].doc ++ "\n"
    for n in ns do
      let info := (env.find? n).get!
      let axs ← Lean.collectAxioms n
      let usesSorry := axs.contains ``sorryAx
      let directSorry := match info.value? (allowOpaque := true) with
        | some v => v.getUsedConstants.contains ``sorryAx
        | none => false
      let isStmt : Bool := match info with
        | .defnInfo d => d.type == .sort .zero || (resultIsProp d.type && (statementLabel n).isSome)
        | _ => false
      let doc := (← findDocString? env n).getD ("The Lean declaration " ++ n.toString ++ ".")
      let usesOf : List Name → String := fun l => if l.isEmpty then "" else
        "\\uses{" ++ ",".intercalate (l.map toString) ++ "}\n"
      -- for a theorem, the statement uses what its type uses and the proof the rest
      let (stmtUses, proofUses) : List Name × List Name := match info with
        | .thmInfo t =>
          let s := (headlineDeps env heads n t.type.getUsedConstants.toList).toList
          ((s, ((depMap.find? n).getD []).filter (fun d => !s.contains d)))
        | _ => ((depMap.find? n).getD [], [])
      let usesTex := usesOf stmtUses
      let proofUsesTex := usesOf proofUses
      let nm := texEscape n.toString
      let head := fun (env' extra : String) =>
        "\\begin{" ++ env' ++ "}[\\texttt{" ++ nm ++ "}" ++ extra ++ "]\\label{" ++ n.toString ++
          "}\n\\lean{" ++ n.toString ++ "}\\leanok\n" ++ usesTex ++ mdToTex doc ++
          "\\end{" ++ env' ++ "}\n"
      -- a written proof that follows the Lean proof, if there is one (8 December 2026)
      let pf : System.FilePath := "blueprint/src/proofs" / (n.toString ++ ".tex")
      let written : Option String ←
        if ← pf.pathExists then some <$> IO.FS.readFile pf else pure none
      if assumptions.contains n then
        tex := tex ++ head "theorem" " (assumed)" ++
          "\\begin{proof}Assumed as a hypothesis of other theorems; not proved in Lean.\\end{proof}\n\n"
      else if isStmt then
        match proverOf n with
        | some p =>
          let pTex := "\\texttt{" ++ texEscape p.toString ++ "}"
          let status ←
            if mixedAdmissions.contains p then
              pure ("A published input with our argument, " ++ pTex ++ ", left as \\texttt{sorry} in Lean.")
            else if citedAdmissions.contains p then
              pure ("A cited result, " ++ pTex ++ ", left as \\texttt{sorry} in Lean.")
            else if (← Lean.collectAxioms p).contains ``sorryAx then
              let cited := citedBelow p
              let citedTex := if cited.isEmpty then "results left as \\texttt{sorry}" else
                ", ".intercalate (cited.toList.map fun c => "\\texttt{" ++ texEscape c.toString ++ "}")
              pure ("Proved in Lean by " ++ pTex ++ ", from " ++ citedTex ++ ".")
            else pure ("Proved in Lean by " ++ pTex ++ ", with no \\texttt{sorry} below.")
          tex := tex ++ head "theorem" " (statement)" ++
            "\\begin{proof}" ++ status ++ "\\end{proof}\n\n"
        | none =>
          tex := tex ++ head "theorem" " (statement)" ++
            "\\begin{proof}A statement; not proved in Lean.\\end{proof}\n\n"
      else match info with
        | .thmInfo _ =>
          if directSorry && mixedAdmissions.contains n then
            tex := tex ++ head "theorem" " (mixed)" ++
              "\\begin{proof}A published input with our argument, left as \\texttt{sorry} in Lean.\\end{proof}\n\n"
          else if directSorry && citedAdmissions.contains n then
            tex := tex ++ head "theorem" " (cited)" ++
              "\\begin{proof}A cited result, left as \\texttt{sorry} in Lean.\\end{proof}\n\n"
          else if directSorry then
            tex := tex ++ head "theorem" "" ++
              "\\begin{proof}The proof in Lean is \\texttt{sorry}.\\end{proof}\n\n"
          else if usesSorry then
            let cited := citedBelow n
            let citedTex := if cited.isEmpty then "results left as \\texttt{sorry}" else
              ", ".intercalate (cited.toList.map fun c => "\\texttt{" ++ texEscape c.toString ++ "}")
            let status := "Proved in Lean from " ++ citedTex ++ "."
            let body := match written with
              | some s => s ++ "\n\n\\emph{" ++ status ++ "}"
              | none => status
            tex := tex ++ head "theorem" "" ++ "\\begin{proof}\\leanok\n" ++ proofUsesTex ++
              body ++ "\\end{proof}\n\n"
          else
            let status := "Proved in Lean, with no \\texttt{sorry} below."
            let body := match written with
              | some s => s ++ "\n\n\\emph{" ++ status ++ "}"
              | none => status
            tex := tex ++ head "theorem" "" ++ "\\begin{proof}\\leanok\n" ++ proofUsesTex ++
              body ++ "\\end{proof}\n\n"
        | _ => tex := tex ++ head "definition" "" ++ "\n"
  IO.FS.createDirAll "blueprint/src"
  IO.FS.writeFile "blueprint/src/generated.tex" tex
  let tally := ["proved", "sorry", "external", "mixed", "inherits sorry", "definition", "statement",
      "statement, proved", "statement, proved from sorry", "statement, cited", "statement, mixed", "assumed"].map
    fun k => s!"{k}: {(counts.filter (·.1 == k)).size}"
  logInfo m!"wrote depgraph/stanleyconj_deps.dot: {present.length} nodes, {nEdges} edges; {tally}"
