import StanleyConj
import Lean

/-!
# What the highlighted results rest on

Run from the repository root, after `lake build`:

    lake env lean scripts/Highlights.lean

For each declaration listed in `highlights` below, this prints the axioms it depends on
(`#print axioms`) and the declarations of the library with a `sorry` that it rests on. A result
with no `sorry` below it has `propext`, `Classical.choice` and `Quot.sound` only. The output is
compared with `scripts/highlights.expected` in CI, so a statement in `HIGHLIGHTS.md` that a result
is proved cannot silently stop being true.

A declaration is found by its full name or by the last component of its name.
-/

open Lean Elab Command

namespace Highlights

/-- The highlighted declarations, by full name or by the last component. -/
def highlights : List String :=
  [ -- Stanley's Conjecture 8.3 and 8.5
    "UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds",
    "UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_holds",
    "SymFun.HookRibbon.stanley1989_conj_8_3_nonnegativity_for_hook_inputs_holds",
    "SymFun.jack_nonneg_of_bdd",
    "stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_geometric_window",
    "stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_geometric_window",
    "UnionCorr.Zeta.bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k_holds",
    "SymFun.HookRibbon.hook_mixedDifference_holds",
    "SymFun.HookRibbon.bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs_holds",
    "UnionCorr.Zeta.bddNonneg_hook21_of_lShaped",
    "UnionCorr.Zeta.HookFan.WindowExpansion_holds",
    "stanley1989_conj_8_3_nonnegativity_iff_unique_jack_family",
    "stanley1989_conj_8_5_c1_hook_product_iff_mickler_2401_01582v3_conj_1_5_c1_diagram_exists",
    "UnionCorr.WGA.Stacks00NQProof.stacks_00np_lem_regular_local_ring_is_domain",
    "UnionCorr.WGA.stacks_00nq_lem_regular_system_of_parameters_regular_sequence_holds",
    "UnionCorr.WGA.stacks_00mg_lem_flat_quotient_regular_sequence_holds",
    "UnionCorr.WGA.stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local_holds",
    "UnionCorr.WGA.stacks_00tf_lem_smooth_at_prime_of_flat_and_smooth_fibre_holds",
    "UnionCorr.WGA.stacks_00kq_prop_dim_le_generators_maximal_ideal_holds",
    "UnionCorr.WGA.stacks_033b_lem_smooth_over_reduced_is_reduced_holds",
    "UnionCorr.StanleySmooth.statementS_holds",
    "UnionCorr.StanleySmooth.macdonald_c1_diagram_value_exists_holds",
    "UnionCorr.StanleySmooth.stanley1989_conj_8_5_c1_hook_product_holds",
    "UnionCorr.StanleySmooth.stanley_conj_8_5_macdonald_c1_common_diagram_exists_holds",
    "UnionCorr.StanleySmooth.mickler_2401_01582v3_conj_1_5_c1_diagram_exists_holds",
    "stanley1989_conj_8_5_c1_hook_product_of_smoothness",
    "stanley1989_conj_8_5_c1_hook_product_of_macdonald_c1_diagram_value_exists",
    -- Hives, saturation, Horn inequalities and essential factorization
    "Hive.nonempty_intHive_of_ratHive",
    "Hive.lrCoeff_pos_of_stretch_pos",
    "Hive.exists_hive_of_horn",
    "UnionCorr.StanleySmooth.Horn.fulton2000_thm_11_12_horn",
    "UnionCorr.StanleySmooth.Horn.knutson_tao_woodward2004_sec_6_1_stretch",
    "UnionCorr.KTT.king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn",
    -- Geometric KTT
    "UnionCorr.KTT.onUnion_iff_of_isEssentialHorn",
    "UnionCorr.KTT.RowUnion.coneProdIso",
    "UnionCorr.KTT.kttStatement_holds",
    "UnionCorr.KTT.geometricKTT_holds",
    "UnionCorr.KTT.SplitCoordinates.lrCoeff_eq_mul",
    "UnionCorr.KTT.GeometricKTT.lrCoeff_factorization",
    "UnionCorr.KTT.equivariantMacdonald_factorization",
    "UnionCorr.KTT.scaledEquivariantMacdonald_factorization",
    -- The power-sum presentation in characteristic zero
    "SymFun.seriesEquiv",
    "SymFun.seriesEquiv_schur",
    "SymFun.hallInner_seriesEquiv",
    "SymFun.coeff_seriesEquiv_symm",
    -- The classical coefficient and the LR steps used in the induction
    "lrCoeff_eq_hallForm",
    "SchurFacts.lrCoeff_eq_card_tableaux",
    "SchurFacts.lrCoeff_eq_one_iff_unique_tableau",
    "UnionCorr.StanleySmooth.Horn.gutschwager2011_sec_2_conjugation",
    "UnionCorr.StanleySmooth.Horn.gutschwager2011_lem_3_1_row_union",
    "UnionCorr.StanleySmooth.Honeycomb.Cuts.positive",
    -- Canonical hook counts and the ordered Stanley diagram
    "UnionCorr.StanleySmooth.armLegCount_eq_of_macPair_eq_value",
    "UnionCorr.StanleySmooth.canonical_arm_leg_counts",
    "UnionCorr.StanleySmooth.Honeycomb.honeycomb_formula",
    "UnionCorr.StanleySmooth.Honeycomb.honeycomb_formula_of_unique_tableau",
    "UnionCorr.StanleySmooth.Honeycomb.Cuts.diagram_eq",
    "UnionCorr.StanleySmooth.Honeycomb.Cuts.common_iff",
    -- Jack and Macdonald polynomials
    "macPair_is_polynomial",
    "macPair_integral",
    "macJ_monomial_integral",
    "bddPair_polynomial_with_jack_specialization",
    "bddPair_is_polynomial",
    "jackPair_is_polynomial",
    "lapointe_vinet1995_thm_2_monomial_integral",
    "monomial_integral_of_rodrigues",
    "macdonald1995_i_ex_6_10_augmented_monomial_integral",
    "knop_sahi1996_lem_5_2_empty_row_swap",
    "knop_sahi1996_lem_5_3_tableau_rotation",
    "knop_sahi1996_cor_4_9_squarefree",
    "knop_sahi1996_thm_4_10_specialization",
    "nonsymF_monic_limit",
    "knop_sahi1996_thm_5_1_nonsymmetric",
    "knop_sahi1996_thm_5_1_symmetric",
    "knop_sahi1996_thm_5_1_tableau_formulas",
    "knop_sahi1996_thm_5_1_tableau_coeff",
    "tableauP_vertical_pieri",
    "tableau_formula_iff_vertical_pieri",
    "sum_weight_eq_factor_mul",
    "knop_sahi1996_thm_1_1_augmented_monomial",
    "macdonald1995_vi_remark_10_33_jackPair_integral_of_augmented",
    "jackPair_integral",
    -- Shifted Jack products
    "SymFun.jackJ_powerSumCoeff_integral",
    "ShiftedJack.pairing_of_expansion",
    "ShiftedJack.pairing_laurent_of_interpolation",
    "ShiftedJack.pairing_laurent_of_character_products",
    "ShiftedJack.pairing_polynomial_of_interpolation",
    "ShiftedJack.pairing_laurent_by_interpolation",
    "ShiftedJack.pairing_laurent_by_characters",
    "ShiftedJack.alexandersson_feray_1912_05203v1_prop_2_integer_strengthening",
    "ShiftedJack.shiftedJ_mul",
    "ShiftedJack.shiftedJ_mul_by_characters",
    "ShiftedJack.pairing_eq_jackPair",
    -- Shifted Schur multiplicity one and the shifted strong Stanley conjecture
    "ShiftedJack.shiftedP_mul",
    "ShiftedJack.pairing_eq_monic",
    "ShiftedJack.Molev.repeated_denominator_counterexample",
    "ShiftedJack.Molev.defect",
    "ShiftedJack.Molev.strict",
    "ShiftedJack.Molev.deletion",
    "ShiftedJack.Molev.strict_iff",
    "ShiftedJack.pairing_common_corner",
    "ShiftedJack.Incidence.simultaneous",
    "ShiftedJack.alexandersson_mickler_2309_13870v3_conj_4_1_shifted_strong_stanley_holds",
    "SymFun.CaiJing.cai_jing_1108_2007v2_thm_4_7_rectangular_pairing",
    "SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_thm_1_6_rectangular_diagram",
    "SymFun.AlexanderssonMickler.jackPair_eq_swappedRectangularDiagram",
    "SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_cor_2_8_rectangular_coefficient",
    "SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_eq_21_rectangular_coefficients",
    "SymFun.JackWindow.coefficient_crop",
    "SymFun.JackWindow.extend_pairing",
    "SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_cor_3_6_rectangular_union",
    "SymFun.AlexanderssonMickler.jackPair_union_ne_zero_iff",
    "SymFun.AlexanderssonMickler.rectangularUnion_coefficients",
    "SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_thm_1_7_rectangular_union",
    "SymFun.AlexanderssonMickler.jackPair_eq_swappedRectangularUnionDiagram",
    "macdonald1995_vi_sec_10_jack_exists_unique",
    "macdonald1995_vi_eq_4_7_exists_unique",
    "macdonald1995_vi_eq_4_15_d1_eigenvalue_holds",
    "macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds",
    "macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds",
    "macdonald1995_vi_eq_6_19_norm_formula_holds",
    "knop_sahi1996_thm_6_3_jack_vertical_pieri_holds",
    "jackForm_jackJ_self",
    "stanley1989_thm_6_1_jack_pieri_one_row_holds",
    "stanley1989_cor_3_5_jack_duality_holds",
    "stanley_conj_8_5_macdonald_c1_common_diagram_exists_iff_macdonald_c1_diagram_value_exists",
    -- Matveev–Wei, weight zero
    "mw_rule_holds",
    "matveev_wei_2301_06500v1_thm_1_4_as_printed",
    "weight_eq_zero_of_macPair_eq_value",
    -- Mickler's statements (arXiv:2401.01582v3)
    "mickler_2401_01582v3_conj_1_5_c1_diagram_exists_of_macdonald_c1_diagram_value_exists",
    "UnionCorr.StanleySum.stanleyDegeneration_holds",
    "UnionCorr.StanleySum.jack_stanley_sum_with_sign_rule_exists_holds",
    "mickler_2401_01582v3_conj_1_7_general_structure_jack_without_weight_holds",
    "mickler_2401_01582v3_conj_1_7_general_structure_jack_at_three_boxes",
    "mickler_2401_01582v3_thm_1_11_maximal_filling_jack",
    "macdonald_maximal_filling_diagram_formula",
    -- The 26-term Petersen sum and the 27-term alternate at the base triple
    "jackPair_eq_petersenJackValue",
    "micklerWindow_zero",
    "MicklerPetersenWindowConjecture",
    "phiPetersen_represents",
    "jackPair_eq_directJackValue",
    "c2PaperSum_holds",
    -- Mickler's congruences paper (arXiv:2606.17822v3)
    "mickler_2606_17822v3_thm_2_mac_lr_laurent",
    "mickler_2606_17822v3_thm_2_pivot_congruence_lambda",
    "mickler_2606_17822v3_thm_2_pivot_congruence_nu",
    "mickler_2606_17822v3_thm_2_pivot_congruence_mu",
    "mickler_2606_17822v3_thm_3_laurent_shift_iff",
    "mickler_2606_17822v3_prop_5_mac_output_pivot",
    "mickler_2606_17822v3_prop_6_skew_laurent",
    "mickler_2606_17822v3_prop_7_mac_input_pivot",
    "mickler_2606_17822v3_lem_8_skew_sum_dual_laurent",
    -- the geometry
    "unionJack",
    "UnionCorr.UnionResolutionChart.torEuler_eq_fixedHomology",
    "UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK_iff_mul_kTS",
    "torEuler_eq_corrRestrK",
    "coefK_eq_shiftedLR",
    "unionMacAll",
    "union_correspondence_k_product_eq_macdonald_j_product_holds",
    "unionMac",
    "offUnionVanish",
    "UnionCorr.TypeOne.gorenstein_of_last_betti_one",
    "UnionCorr.Isospectral.union_isGorensteinRing",
    "UnionCorr.Plucker.GrassmannianLinearSection_holds",
    "tangentCone_lagrangian",
    "unionDimLowerBound",
    -- Geometric symmetry groups, characters, and the three models
    "normalizer_isMonomial",
    "diagonalWeylEquiv",
    "weyl_smul_coordinateCharacter",
    "frameSymmEquiv",
    "specialize_mdeg_invariant",
    "exteriorCube_eq_one_iff",
    "pluckerGeometricWeyl",
    "exteriorTorusWeyl",
    "exteriorTorus_zeta_action",
    "frameSymmC2",
    "PluckerLinearClassification",
    "latticeSemidirectEquivY",
    "latticeIntoTangentWeyl_injective",
    "latticeGroupY_le_frameSymm",
    "UnionCorr.WeylInv.tangentWeylEquiv",
    "UnionCorr.WeylInv.frameSymm_lattice_eq",
    "UnionCorr.StripCone.pivot_product_not_mem",
    "UnionCorr.StripCone.pivot_product_sq_mem",
    "UnionCorr.StripCone.HasBlocks.necessary",
    "UnionCorr.StripCone.rankOne_preserver",
    "UnionCorr.StripCone.stripNormalForm_of_mem",
    "UnionCorr.StripCone.mem_linSymm_iff_normalForm",
    "UnionCorr.StripCone.finrank_shearParameters",
    "UnionCorr.StripCone.shearEquiv",
    "UnionCorr.StripCone.leftRight_ker",
    "UnionCorr.StripCone.swapped_factors",
    "UnionCorr.StripCone.stripGSGEquivOfCoeff",
    "UnionCorr.Zeta.tcYNoLinear",
    "UnionCorr.StripCone.vertSet_eq_zero",
    "lattice_family_specialization",
    "case2GeometricWeyl",
    "case2GeometricWeyl_card",
    "case2_specialize_class",
    "case2_zetaTwice_injective",
    "frameSymmCase2",
    "maxima_smul",
    "initIdeal_refine_eventually",
    "frameKPoly_sub_dvd",
    "frameKPoly_sub_dvd_smul",
    "petersenWall_frameKPoly_sub_dvd",
    "petersenWall_tables",
    "petersenWall_table_difference",
    -- K-theoretic lifts
    "specialize_kPoly_invariant",
    "UnionCorr.equivariantMacPair_weyl",
    "UnionCorr.evalEquivariantMacPair_physical",
    "SymFun.HookRibbon.Characters.refinedHookNonnegativity_holds",
    "SymFun.HookRibbon.Characters.weightedHookNonnegativity",
    "SymFun.HookRibbon.Scaled.scaled_expansion",
    "SymFun.HookRibbon.Scaled.exact_lowest",
    "SymFun.HookRibbon.Scaled.equivariant_strong",
    "SymFun.HookRibbon.Scaled.equivariant_order",
    "UnionCorr.ConeTor.restrict_macdonaldClass",
    "UnionCorr.Zeta.kMacLink",
    "UnionCorr.Zeta.macPair_hook21_hookNonneg_of_kWindowNonneg",
    "normalizedMacPair_eq_chamber",
    "kPoly_smul",
    "macSchurNormalization",
    "weight_clause",
    "windowGermTCw",
    "normalizedMacPair_eq_window_removeRows",
    "prop65_2_kEval",
    "macPair_pivot",
    "wallConeK_pivot_of_edge",
    "macPair_cyclotomic_wall_of_restrictions",
    "no_macExpansion_of_three_exponents",
    -- The flow polytope of a triple
    "MacdonaldFlow.macPair_eq_flowPairing",
    -- Macdonald cumulants
    "Dolega.dolega_1707_02656v2_conj_1_2_macdonald_positivity",
    "Dolega.Moving.disjointComparisonAll_holds",
    "Dolega.Moving.endpointGradings_holds",
    "Dolega.dolega_1707_02656v2_conj_1_2_macdonald_positivity_holds" ]

def inProject (env : Environment) (modules : Array Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (`StanleyConj).isPrefixOf modules[idx.toNat]!
  | none => false

/-- The declaration that an auxiliary declaration (`foo._proof_1`, `foo.match_1`) belongs to. -/
partial def root (n : Name) : Name :=
  match n with
  | .str p s => if s.startsWith "_" || s.startsWith "proof_" || s.startsWith "match_" then root p else n
  | _ => n

def deps (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

/-- A library definition of a proposition: a statement, such as a conjecture, not a proof. -/
def isStatement (env : Environment) (c : Name) : Bool :=
  inProject env env.header.moduleNames c && match env.find? c with
    | some (.defnInfo ci) => (match ci.type with | .sort .zero => true | _ => false)
    | _ => false

/-- The statements of the library that a declaration takes as hypotheses. -/
partial def assumed (env : Environment) : Expr → Array Name
  | .forallE _ d b _ =>
      (match d.getAppFn with
        | .const c _ => if isStatement env c then #[c] else #[]
        | _ => #[]) ++ assumed env b
  | _ => #[]

end Highlights

open Highlights in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  -- The declarations matching either a full or a short name in the list.
  let wanted : Std.HashSet String := highlights.foldl (·.insert ·) {}
  let found : Array (String × Name) := env.constants.fold (init := #[]) fun acc n _ =>
    if inProject env modules n && n == root n then
      let acc := if wanted.contains n.toString then acc.push (n.toString, n) else acc
      match n with
      | .str p s => if !p.isAnonymous && wanted.contains s then acc.push (s, n) else acc
      | _ => acc
    else acc
  let mut cache : Std.HashMap Name (Array Name × Bool) := {}
  let mut out := ""
  let mut missing : Array String := #[]
  for short in highlights do
    let found := (found.filter (·.1 == short)).map (·.2) |>.qsort (fun a b => a.toString < b.toString)
    if found.isEmpty then
      missing := missing.push short
      out := out ++ s!"{short}\n  NOT FOUND\n"
      continue
    for n in found do
      -- the declarations with a `sorry` below `n`, among those of the library
      let axs ← Lean.collectAxioms n
      let mut seen : NameSet := {}
      let mut stack : Array Name := if axs.contains ``sorryAx then #[n] else #[]
      let mut sorries : NameSet := {}
      while !stack.isEmpty do
        let m := stack.back!
        stack := stack.pop
        if seen.contains m then continue
        seen := seen.insert m
        -- the library declarations that `m` mentions, and whether `m` itself contains a `sorry`
        let (pd, hs) ← match cache.get? m with
          | some v => pure v
          | none => do
            -- Do not inspect large certificates on branches without a `sorry`.
            if !(← Lean.collectAxioms m).contains ``sorryAx then
              pure (#[], false)
            else
              match env.find? m with
              | none => pure (#[], false)
              | some ci =>
                let ds := deps ci
                pure (ds.filter fun d => d != ``sorryAx && inProject env modules d, ds.contains ``sorryAx)
        cache := cache.insert m (pd, hs)
        if hs then sorries := sorries.insert (root m)
        for d in pd do
          if !seen.contains d then stack := stack.push d
      let axNames := (axs.map (·.toString)).qsort (· < ·)
      let sorryList := sorries.toArray.qsort (fun a b => a.toString < b.toString)
      let kind := if isStatement env n then "statement (a proposition, not a proof)" else
        match env.find? n with
        | some (.defnInfo _) => "definition"
        | _ => "theorem"
      out := out ++ s!"{n}\n  kind: {kind}\n"
      if !isStatement env n then
        out := out ++ s!"  axioms: {", ".intercalate axNames.toList}\n"
        let asm := ((env.find? n).map (assumed env ·.type)).getD #[]
        let asm := (asm.map (·.toString)).qsort (· < ·)
        unless asm.isEmpty do
          out := out ++ s!"  assumes: {", ".intercalate asm.toList}\n"
      if !isStatement env n then
        out := out ++ (if sorryList.isEmpty then "  sorry below: none\n"
          else s!"  sorry below ({sorryList.size}): {", ".intercalate (sorryList.map (·.toString)).toList}\n")
  IO.print out
  unless missing.isEmpty do
    throwError "not found: {missing}"
