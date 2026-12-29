# Hook nonnegativity and regular closed points

Branch `codex/hook-proof-and-00ts` starts at `cbac109`, the head of PR #28.

## Stanley 8.3 for one hook input

At `16cc08af44ca0e1365581d11044bed697b1b23d3`,
`StanleyConj.BddJackSpecialization` proves `SymFun.jack_nonneg_of_bdd` in
matching degree. The substitution sends the two coordinates to α and ε.
Reduction modulo ε preserves natural coefficients. In
`StanleyConj.Hook21Combined` this proves nonnegativity for vertical strips
in at least three columns. `StanleyConj.Hook21Target` supplies the other
four cases to both proofs.

`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds`
has no admissions. The independent geometric proof,
`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_geometric_window`,
still uses the geometric window at higher multiplicities. Its dependencies are
[listed in the examples note](../hook_family/examples.md#published-inputs-of-the-independent-jack-proof).

Before the rename of the two proofs, the geometric proof was named `…_holds` and the proof
without admissions `…_of_bdd_and_pieri`. The three-column statement was renamed in the same way:
`…_at_l_shaped_triples_holds` is now the proof without admissions (formerly `…_of_bdd`), and
`…_at_l_shaped_triples_of_geometric_window` is the geometric proof (formerly
`…_at_l_shaped_triples_holds`).

`lake build StanleyConj.Hook21Combined`, `lake build` and `lake env leanchecker -v`
on both targets and both new modules passed. `#print axioms` and `#sorry_deps`
give only the three standard axioms and no admissions for the combined proof.
`lake env lean scripts/Highlights.lean` added three results without changing
the dependencies of any existing result.

## Regular closed points

At `9b75fd7cb5116af3ab2b727a056f4b6c02a7a557`, import
`StanleyConj.WGASmoothAtRegular`, also imported by `StanleyConj.WGAFlatStacks`.
`UnionCorr.WGA.stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local_holds`
proves [Stacks Project, Lemma 10.140.2, (1) ⇒ (4)](https://stacks.math.columbia.edu/tag/00TS).
At a regular closed point of a finite type algebra over an algebraically closed
field, choose local parameters. Their numerators give an unramified map to
affine space. The local standard étale presentation has zero kernel because
the source is a regular local domain of the same dimension as the target.
This proves smoothness on a principal neighborhood without admissions.

`lake build StanleyConj.WGAFlatStacks` and `lake build` passed on Lean 4.33.1
(9,547 jobs for the full build). `lake env leanchecker -v` replayed the 00TS
proof and its importing module. `#print axioms` and `#sorry_deps` checked
35 declarations, including both hook proofs and the two Tor identities
`UnionCorr.UnionResolutionChart.torEuler_eq_fixedHomology` and
`UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK_iff_mul_kTS` in
`StanleyConj.UnionFKDerivedRestriction`. Both Tor identities have no admissions.

`lake env lean scripts/Highlights.lean` gave identical output on two runs.
Against `cbac109`, 23 results lost exactly 00TS, 161 were unchanged and
six entries were added with no admissions. The geometric hook proof now has
[five admissions, two external and three mixed](../hook_family/examples.md#published-inputs-of-the-independent-jack-proof).
[F_K](../grojnowski_union/k_theoretic_union_theorem.md#published-inputs) uses only Haiman's Theorems 1 and 2.
[Statement (S), 8.5 and the diagram](smoothness_clifford.md#remaining-admissions)
also use Fulton, Belkale and Knutson–Tao–Woodward. The full Macdonald hook
proof uses those five inputs. The shifted result adds Molev and Lassalle.
Lean has since proved these two, and the results of Fulton and of
Knutson, Tao and Woodward.

`scripts/audit.sh` and `tools/check_layers.sh` passed.
`python3 scripts/sorry_report.py --strict` on the saved full build log
reported 17 external and three mixed admissions, all classified.
The updated `tools/DepGraph.lean` generated the graph and TeX in a scratch
directory. All 31 references in `blueprint/src/content.tex` resolved.
The overview compiled with `pdflatex`. Lean checked the 132 distinct
declarations linked by `scripts/docs_index.html`.

The next step is CI and review after [PR #28](https://github.com/ryanmickler/StanleyConjecture/pull/28).
The remaining Stacks admissions are 00MG, 00TF and 033B.
