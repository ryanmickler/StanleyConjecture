# Flow polytopes and flags of the skew module

**13 December 2026.** Local branch `codex/macdonald-flow-polytope`,
starting at `fea6c790ab59fcc316ab5c3de0e27ec218065a8b`. This continues
the [flow polytope work](../../progress/macdonald_flow_polytope.md).
The goal is to compare the algebraic, combinatorial and geometric
computations for arbitrary input, including multiple flags.
This effort owns this folder, `StanleyConj/MacdonaldFlowFlags.lean`,
its umbrella import, the two scripts in §7 of the
[correspondence note](correspondence.md) and the local notes index.

## Result at `6ab38529232e58e2a4a287f66eef26e3c634dc14`

Import `StanleyConj.MacdonaldFlowFlags`. For any contained skew shape,
`MacdonaldFlow.SkewFlag.pieriEquivFixedFlag` identifies Pieri chains
with flags of coordinate submodules for any list of horizontal steps
and any terminal vertical strip size. For the frame directions,
`MacdonaldFlow.SkewFlag.card_betaEntries` counts the diagonal entries
of the specified displacement by the two-by-two squares. These are
Lean proofs about finite sets of cells.

Sections 2–5 of the note give written proofs of the critical scheme
comparison for arbitrary words and the complex comparisons for full
words. At fixed skew diagram one family of complexes gives every
pairing by (9). Each square contributes an exterior generator of
weight one. Extract the coefficient at −1 of order the square count
before restoring the scalar factors. The change of basis is invertible
on the indicated first inputs. The scheme, complexes and comparison
of characters have not been formalized in Lean.

## Checks

~~~sh
lake build StanleyConj.MacdonaldFlowFlags
lake build
REPLAY_MODULE=StanleyConj.MacdonaldFlowFlags lake env lean -j1 scripts/Replay.lean
python3 -B scripts/replay.py 0 8
bash scripts/audit.sh
bash tools/check_layers.sh
python3 -B scripts/sorry_report.py --strict
~~~

Both builds passed, including the umbrella. Kernel replay passed for
the new module and for the first shard (93 of 741 modules). The
remaining seven shards were not run. Audit and layer checks passed.
The strict inventory reported the same 17 direct admissions, 14 cited
and three published with our part. No new admissions were introduced.

~~~sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowFlags/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in stageEquiv lowers_iff terminal_iff pieriEquivFixedFlag card_betaEntries
do
  printf '#print axioms MacdonaldFlow.SkewFlag.%s\n#sorry_deps MacdonaldFlow.SkewFlag.%s\n' "$name" "$name"
done
} | lake env lean --stdin
{ sed -e '1s/^import StanleyConj$/import StanleyConj.UnionFKTheorem/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
  echo '#print axioms UnionCorr.unionMacAll'
  echo '#sorry_deps UnionCorr.unionMacAll'
} | lake env lean --stdin
~~~

The five flag declarations use only `propext`, `Classical.choice` and
`Quot.sound`. Each has an empty `#sorry_deps` list. The separate
identification of the pairing with the signed monomial times the
union tangent cone K-polynomial on ordinary Schur support uses Claim K.
`UnionCorr.unionMacAll` in `StanleyConj.UnionFKTheorem` depends on
two cited published Haiman inputs,
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
and `UnionCorr.haiman2001_theorem_2_monomial_fibre`. Neither enters
the proof of (9).

~~~sh
python3 -B tools/check_flow_flags.py --size 10 --steps 3 --columns 4 --evaluate 8
python3 -B tools/check_flow_flag_pairing.py --size 9
~~~

Both exact checks passed. The first covered 2,412 skew pairs with at
most four growing columns and up to three steps, 1,747,946 histories
and 74,929 accepted flags. The two tangent calculations agreed at
each flag. Of 17,364 flags for full words, 2,898 had at least one
square and 599 had multiple squares. There were 14,261 rational
comparisons through size eight at $(q,u)=(2,3)$, including 4,242
for full words.

At each of $(q,t)=(2,1/3)$ and $(2/5,3/4)$, the second check
compared the flag formula with direct power-sum orthogonalization
on all 9,284 contained triples of matching sizes with nonempty
first input through output size nine. Of these, 2,573 had squares.
There were 2,623 nonzero pairings, including 272 with squares.
The check tests the extracted coefficient and the normalization.
It does not compute the individual homology groups in (5).

## Remaining comparison

The algebraic expansion only determines a sum of characters.
A resolution of the union tangent cone needs maps between the
complexes for different words. The next step is to vary the
commuting pair and compare the flag pushforwards on the transverse
slice to the cyclic module graph in §7. The two-chain example in
§6 requires retaining nonreduced structure.

## Hook resolution at `6991f6f10c83cd157ed7f27f3c504a21525c4ff3`

The [illustrated guide](guide.md) compares the algebraic,
combinatorial and geometric calculations on the three corners.
The [hook construction](hook-resolution.md) resolves the actual
scheme-theoretic cone for $\mu=(2,1^{k-2})$ on ordinary Schur
support, including a separate argument for the diagonal. This
effort also owns `tools/check_flow_hook_resolution.py` and the
scope update in `notes/macdonald_flow_resolution.md`.

For vertical strips in four or more columns use (2)–(4) of
the new proof. The determinant layer and the pivot ideal supply
two Koszul complexes and their extension maps. This uses the
scheme ideal in [the strip calculation](../../geometric_symmetries/hook_matrix_cone.md), §4.
The three-column lift works at arbitrary heights. At two columns
the circular determinant becomes a linear pivot equation. With one
horizontal adjacency the rank-one evaluation of the flow complex
gives the normal equations. In these smooth cases the strict
ordinary label convention may require extra identity pairs.
Cancelling units gives length $n^2+k$ in the flow ambient space,
where n counts the growing columns. The shorter complex need
not retain all labels.

The proof uses `b14e0a0:notes/bdd_hook_germ.md`, §§2–5 and the
one-vertex conormal resolution in the earlier note. It identifies
normal characters by the germ calculation independently of Claim K.
These are written results. This update makes no Lean changes and
introduces no admissions. The existing two Haiman inputs to the
general ambient comparison are listed above.

~~~sh
PYTHONPATH=tools python3 -B -c 'import check_flow_tangent_cone as c; c.check_example()'
sage -python -B tools/check_flow_hook_resolution.py --columns 5 --size 13
~~~

The independent Plücker check passed in 865 terms. The SageMath
10.9 run passed the 884 symbolic comparisons in (7), 13,427
nonempty-input candidates and 371 diagonal candidates through
output size 13. Of these 5,795 and 12 respectively were supported.
The ambient character checks passed at every supported triple.
The graded numerators agreed with the ideals for two through five
columns. The extra two gradings and both ordinary extension
identities passed for four and five columns. The large resolution
matrices have not been generated. The local Markdown checks used
`source_math` from `scripts/check_markdown_math.py`, checked
display spacing, inline lengths, braces, links, heading targets
and cited local Git objects. No push or GitHub preview was made.

The next open comparison is the analogue of the two extensions
for a second column of height two. Determine the scheme filtration
before assigning complexes to the two elementary words. A match
of alternating characters alone does not supply the extension maps.

## Flow polytope literature and tests at `d02ae0d2bea68f3737503883009722a25d11b4a9`

The [survey](literature.md) and `tools/check_flow_literature.py`
belong to this effort. The survey identifies the margin zonotope
and gives a regular unimodular triangulation after return projection.
The count remains log-concave along root directions. Its factorial
normalization can fail to be Lorentzian. At fixed through margins
the mask ideal has a cubical resolution, with a subgraph formula
for its Betti numbers. At fixed total margins the level-zero mask
and the boundary at one vertex give a generalized chessboard
complex. Section 7 expresses the signed contribution in terms of
shifted Segre modules with the inactive-vertex correction.

These are written deductions and finite computations. The
literature results and their hypotheses appear beside each use.
No Lean declaration or admission changed. The two Haiman inputs
above apply to the geometric interpretation. The counting and
chessboard arguments are independent of those inputs.

~~~sh
python3 -B tools/check_flow_literature.py
~~~

All assertions passed. The ranges and counts are in §10.
The script verified the marked Euler formula separately for each
power and activity state, including 21,629 and 49,201 groups for
the two capacity-two graphs on two columns. The local Markdown
checks used `source_math`, checked display spacing, inline lengths,
braces, local links, heading targets and cited Git objects.
The work remains local. There was no GitHub preview.

The sign change in §6 precludes a fixed sign on each through
group in the cleared sum. Next compute the maps on homology
when a mark is removed in the capacity-two formula, starting
with at most three columns. Comparing these maps with those in
a resolution of the actual tangent cone remains open.

## Capacity two at `e4536782064d1678bc030eb98ad9bbf15b51f187`

[The resolution note](chessboard-resolution.md) and
`tools/check_flow_chessboard_resolution.py` belong to this effort.
For supported first input $(2,2,1^{k-4})$ of size k and a vertical
strip in three columns of heights at least two, (2) gives the
scheme ideal after removing free parameters and linear equations.
The residual cone is Cohen–Macaulay of dimension 21 and
multiplicity 1,765 in 42 variables. Section 5 gives the complete
matrix recipe for a length-21 free resolution. Section 6 gives
an algorithm using relative boards and the actual cone ideal
for the whole family. Section 7 gives the two-copy subcomplex
for any number of columns of a vertical strip if every height
is at least two.

The local written inputs are the determinant graph in
`62e77ad:notes/bdd_two_column_germ.md` and the collision coordinates
in `614540e:notes/bdd_diagonal.md`. The scheme calculation uses
the exact finite-field certificate of §4 to bound a
characteristic-zero Hilbert series. These are written proofs
with exact computation. There are no new Lean statements or
admissions. The proof of exactness is independent of Claim K.

~~~sh
sage -python -B tools/check_flow_chessboard_resolution.py
~~~

The run passed with SageMath 10.9. It checked the Artinian section
over the field of 32,003 elements, the ten prolonged polynomial
maps, the 91 quadrics and all 560 linear syzygies over the
rationals. Relative chessboard chains were checked through degree
three, including all 223 cancellations in the lifted differential.
The full large matrices of §5 were not expanded. The first
direct 40-variable standard basis attempt was stopped for memory
usage. The 20-variable section suffices for the proof. Local
Markdown checks used `source_math`, inline lengths, display
spacing, braces, links, anchors, cited objects and `git diff --check`.
No push or GitHub preview was made.

The next case is four tall columns. Determine the ordinary
initial ideal at the two-root collision including the products
with the extra scalar. The three-column proof uses dominance
of the secant parametrization and ordinary homogeneity of the
hook equations. These require separate arguments in higher rank.
For general shapes the relative board construction still needs
scheme relations. Recovering them from the bounded flow weights
and constructing the prescribed maps without stabilization are
open questions.

## Four tall columns through degree three

**13 December 2026. Paused at Ryan's request.** The
[four-column calculation](four-columns.md) and
`tools/check_flow_four_columns.py` are the new files in this
effort. We use the same two-root coordinates as the three-column
proof at `e453678`, with the transpose convention specified
in the new note. For a supported capacity-two input and a
vertical strip with four growing columns each gaining at least
two cells, the residual cone in 70 variables has 184 minimal
quadrics, 52 minimal cubics and 1,448 linear syzygies on the
quadrics. Equations (2) and (3) describe the cubic generators.

~~~sh
python3 -B tools/check_flow_four_columns.py
~~~

The exact comparison of equation spaces passed in all 10, 72 and
386 representative weight blocks in degrees one through three.
It includes every possible higher correction at the tested
weights. The local Markdown checks covered `source_math`, inline
lengths, display spacing, braces, local links, anchors and cited
Git objects. No Lean code, admissions, push or GitHub preview
were involved.

The calculation uses the local determinant germ, the two-root
parametrization and the one-root scheme ideal cited in the note.
We have not proved generation in higher degrees, determined the
depth or completed the four-column resolution. If work resumes,
the first question is whether degree four requires any further
minimal generators.

## The three equalities

**13 December 2026. Local only.** The
[triangle note](triangle.md) gives the normalizations and the
proof of the reduction. This effort owns the two modules below,
their imports in `StanleyConj.lean`, this note and the links in
the guide and notes index. The final code revision is
`af79ff68bd3610c45d0d9b079d3a6820bf37e1eb` on
`codex/macdonald-flow-polytope`.

* `StanleyConj.MacdonaldFlowTriangle`, introduced at `7ae1001`,
  proves `MacdonaldFlow.pieri_latticeSum_eq_claimKFactor_mul_corrRestrK`
  for all triples. For the physical weights,
  `MacdonaldFlow.Cone.triangle_iff` proves the criterion on Schur
  support for any given graded presentation.
  `MacdonaldFlow.Cone.Presentation.changeAmbient` follows from
  the common Hilbert function. It requires only size matching
  once the presentation is supplied.
  At `af79ff6`, `MacdonaldFlow.prefactor_eq_zero_iff` identifies all
  zeros of the endpoint factor. `MacdonaldFlow.Supported.prefactor_ne_zero`
  excludes them under Schur support with a nonempty first input.
* `StanleyConj.MacdonaldFlowEndpointTransfer` at `83f36d6` proves
  `MacdonaldFlow.Cone.endpointIdentity_iff_of_same_skew` for
  equal-size first inputs with the specified ambient weights.
  `MacdonaldFlow.Cone.Triangle.of_same_skew` applies this to the
  comparison of pairings. Only the scalar identity transfers.
  The new input still needs its own presentation and word comparison.

### Local verification

~~~sh
lake build StanleyConj.MacdonaldFlowTriangle
lake build StanleyConj.MacdonaldFlowEndpointTransfer
lake build
for mod in MacdonaldFlowTriangle MacdonaldFlowEndpointTransfer
do
  REPLAY_MODULE=StanleyConj.$mod lake env lean -j1 scripts/Replay.lean
done
REPLAY_MODULE=StanleyConj lake env lean -j1 scripts/Replay.lean
python3 -B scripts/replay.py 0 8
bash scripts/audit.sh
bash tools/check_layers.sh
python3 -B scripts/sorry_report.py --strict
~~~

Both module builds and the full library build passed. The first replay
shard checked 93 of 743 modules. It began before the overlap proof
was added. Both new modules and the umbrella also passed direct
kernel replay on the final code. The other seven shards were not run.
The audit passed and the layer check found zero violations. The
strict inventory has the same 17 admissions, 14 cited and three
published with our part.

Local Markdown checks used `source_math` from
`scripts/check_markdown_math.py`, checked display spacing, inline
lengths, braces, links, anchors and cited Git objects, and ran
`git diff --check`. The branch remains local, so no GitHub preview
was performed.

~~~sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowEndpointTransfer/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in \
  macPair_eq_claimKFactor_mul_corrRestrK \
  pieri_latticeSum_eq_claimKFactor_mul_corrRestrK \
  Supported.macPair_ne_zero \
  Supported.diagrams_le \
  Supported.not_excessOverlap \
  prefactor_eq_zero_iff \
  Supported.prefactor_ne_zero \
  macPair_eq_prefactor_mul_clearedNumerator \
  Supported.eq_claimKFactor_mul_corrRestrK_div_iff \
  Supported.clearedNumerator_eq \
  Cone.HasAmbientWeights.weights_eq \
  Cone.Presentation.kPoly_eq \
  Cone.Presentation.kPoly_eq_of_presentation \
  Cone.Presentation.coneK_eq \
  Cone.AmbientIdentity.of_presentation \
  Cone.planeEuler_addDeg \
  Cone.tangentEuler_ne_zero \
  Cone.Presentation.changeAmbient_refined \
  Cone.Presentation.changeAmbient \
  Cone.EndpointIdentity.prefactor_ne_zero \
  Cone.EndpointIdentity.macPair_eq \
  Cone.endpointIdentity_of_macPair_eq \
  Cone.EndpointIdentity.ambientIdentity_iff \
  Cone.triangle_iff \
  Cone.triangle_of_fittingWords \
  Cone.ambientSpaceTheorem_iff_of_fittingWords \
  Cone.directWeights_succ \
  Cone.directWeight_eval \
  Cone.planeEuler_levelWeights \
  Cone.correction_succ \
  Cone.prefactor_succ \
  Cone.planeEuler_add \
  Cone.prefactor_mul_planeEuler_of_le \
  Cone.prefactor_mul_planeEuler_eq \
  Cone.claimKFactor_mul_coneMonomial \
  Cone.endpointIdentity_iff_of_same_skew \
  Cone.Triangle.of_same_skew
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
~~~

The checks covered all 37 public theorems. The 26 without transitive
admissions include the Hilbert-function argument, the conditional
comparison of the physical sum with the pairing and the transfer of
the scalar identity. The other eleven use Claim K and depend on exactly
the two cited inputs `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
and `UnionCorr.haiman2001_theorem_2_monomial_fibre`. There are no
new admissions.

### Exact calculations

~~~sh
PYTHONPATH=tools python3 -B -c 'import check_flow_tangent_cone as c; c.check_shapes(13); c.check_example()'
~~~

`tools/check_flow_tangent_cone.py` checked the virtual characters,
signs and monomial exponents for all nonempty skew diagrams with
output size at most 13. The 14,688 shapes include 2,890 with
two-by-two squares. Taking each capacity from the maximum adjacent
overlap through the skew size gave 78,890 cases. In the three-corner
example the 26,732 projected flows give 328 margins and the two
Laurent polynomials agree in all 865 terms. At $q=2$ and $t=3$
the numerator is $11118272/27$ and the pairing is 66,709,632.
These computations check the written formulas on those inputs.
They do not supply the general Lean hypotheses.

### Proof obligations at b08e9b2

The general Lean statement still needs `MacdonaldFlow.FittingWordComparisons`,
a `MacdonaldFlow.Cone.Presentation` for each supported triple with nonempty
inputs and `MacdonaldFlow.Cone.EndpointIdentity` for one such input per
fixed skew diagram. The written argument is in
`879bab1:notes/macdonald_flow_tangent_cone.md`, §§1–4, with the
word calculation in `f8eca6e:notes/bdd_triple_kernel.md`, §§2–5.
The next step is the comparison of virtual characters (9)–(11) in
§4, cancelling equal weights before evaluating the Euler products.

## Endpoint identity

**13 December 2026, local only.** At
`cf83d59df461feb6d65efeef938ff592dc609e92` the scalar identity (8)
of `879bab1:notes/macdonald_flow_tangent_cone.md`, §4, follows in Lean
from the prescribed ambient character on Schur support with positive
first input size. See the [proof outline](triangle.md#proof-of-the-endpoint-identity).

This effort owns `StanleyConj.MacdonaldFlowCharacter` and
`StanleyConj.MacdonaldFlowHookCharacter` at `bcfc13c` and
the modules with suffixes `Euler`, `Interaction`, `Determinant` and
`EndpointIdentity` at `cf83d59`, with the umbrella import.
Import `StanleyConj.MacdonaldFlowEndpointIdentity` for all of them.

~~~sh
lake build StanleyConj.MacdonaldFlowEndpointIdentity
lake build
for mod in Character HookCharacter Euler Determinant Interaction EndpointIdentity
do
  REPLAY_MODULE=StanleyConj.MacdonaldFlow$mod lake env lean -j1 scripts/Replay.lean
done
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowEndpointIdentity/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in \
  Cone.Character.character_identity \
  Cone.Character.record_endpointB \
  Cone.Character.antisymmetric_eq \
  Cone.Character.record_prefactor \
  Cone.Character.virtual_endpoint \
  Cone.HasAmbientWeights.endpointIdentity_of_not_excessOverlap \
  Cone.HasAmbientWeights.endpointIdentity \
  Cone.Presentation.triangle \
  Cone.Presentation.ambientIdentity_iff \
  Cone.ambientSpaceTheorem_iff
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
~~~

The two builds and all six targeted kernel replays passed.
`MacdonaldFlow.Cone.Character.virtual_endpoint` and
`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity` have no
transitive admissions, as do the other five character calculations
checked above. `MacdonaldFlow.Cone.Presentation.triangle`,
`MacdonaldFlow.Cone.Presentation.ambientIdentity_iff` and
`MacdonaldFlow.Cone.ambientSpaceTheorem_iff` use Claim K with the
two cited inputs `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
and `UnionCorr.haiman2001_theorem_2_monomial_fibre`.

The remaining obligations are the physical word comparison and the
construction of the graded presentation. The next step is to compare
the residual strip weights with the Pieri sum.


## The strip shift and the cone

**13 December 2026, local only.** The [proof and scope](triangle.md#the-strip-shift-and-the-cone)
are recorded in the triangle note. The work on
`codex/macdonald-flow-polytope` owns the following changes.

- `a609a09` exposes the unchanged-column calculation from
  `StanleyConj.MacHPieri` and the general vertical cell form in
  `StanleyConj.MacVerticalPieriCell`. The old import
  `StanleyConj.Hook21MacBox` and the declaration names are preserved.
- `37265f7` gives the endpoint normalization and the horizontal step.
  `5878c87` proves the vertical evaluation and its vanishing outside
  valid states. At `51c6f65a4f4aa4eeea8a4255c62cb596b6861128`,
  import `StanleyConj.MacdonaldFlowStripShift` for
  `MacdonaldFlow.stripShiftIdentity`.
- At `97f3b13e0d4f55f15eaa4daf329771dd2a2f753e`, import
  `StanleyConj.MacdonaldFlowShiftCone` for
  `MacdonaldFlow.macPair_eq_prefactor_mul_shiftNumerator` and
  `MacdonaldFlow.Cone.Presentation.shiftNumerator_eq`.
  The umbrella includes the comparison. Updated the proof status in
  the modules with suffixes `Pairing`, `Clearing` and `Triangle`.

~~~sh
lake build StanleyConj.MacdonaldFlowStripShift
lake build StanleyConj.MacdonaldFlowShiftCone
lake build
bash tools/check_layers.sh
for mod in MacHPieri MacVerticalPieriCell Hook21MacBox MacdonaldFlowStripBoundary MacdonaldFlowShiftPair MacdonaldFlowHorizontalStep MacdonaldFlowVerticalRows MacdonaldFlowVerticalSegment MacdonaldFlowVerticalState MacdonaldFlowShiftState MacdonaldFlowShiftIndicator MacdonaldFlowStripShift
do
  REPLAY_MODULE=StanleyConj.$mod lake env lean -j1 scripts/Replay.lean
done
REPLAY_MODULE=StanleyConj.MacdonaldFlowShiftCone lake env lean -j1 scripts/Replay.lean
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowStripShift/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Strip.endpoint_ratio \
  Strip.Step.shiftCoeff_eq \
  Strip.Covers.segment_product \
  Strip.State.stripProduct \
  Strip.exists_vertical_state \
  Strip.State.before \
  Strip.horizontal_indicator \
  Strip.vertical_indicator \
  Strip.horizontal_word \
  stripShiftIdentity \
  fittingWordComparisons_iff \
  macPair_eq_flowPairing_of_clearedWords
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowShiftCone/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in macPair_eq_prefactor_mul_shiftNumerator \
  prefactor_mul_shiftNumerator_eq \
  clearedNumerator_eq_shiftNumerator_iff \
  Cone.Presentation.shiftNumerator_eq \
  Cone.Presentation.triangle_iff_numerators \
  Cone.Presentation.triangle_of_clearedWords
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
~~~

The targeted builds, the full build (10,409 jobs), all thirteen targeted kernel replays and the
layer check passed. The twelve results checked with the strip import,
the identity of the pairing with the cleared shift sum and
`MacdonaldFlow.clearedNumerator_eq_shiftNumerator_iff` have no
transitive admissions. The other four results checked with the cone
import use Claim K and therefore the two cited theorems
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`. No admissions were added.

The two remaining tasks are the edge and block evaluation and the
existence of the graded presentation. For the first, the next step
is the partial fraction evaluation of a source alphabet, followed by
the block inversion in `fd31fdf:notes/bdd_kernel_flows.md`, §2.

## The edge calculation at one vertex and one block

**14 December 2026, local only.** On `codex/macdonald-flow-polytope`,
the constant term calculation of `fd31fdf:notes/bdd_kernel_flows.md`,
§2, now has the following components in Lean. All declaration names
below are in `MacdonaldFlow.Kernel`.

* At `09b48d10c3ac740539ef0eb3857dca1a110f8859` the new modules with
  suffixes `KernelSource`, `KernelInversion`, `KernelSubset` and
  `KernelBlock` prove the partial fractions, coefficient identities,
  inversion and the binomial average. Import
  `StanleyConj.MacdonaldFlowKernelBlock` for `marked_shift`. Its
  terminal function may depend arbitrarily on the selected letters.
* At `d49080ed74877f7161bb375a4ca7a77484087d3d` the modules with
  suffixes `KernelBox`, `KernelReceive`, `KernelPrefix`, `KernelVertex`
  and `KernelTransfer` prove the finite graph calculation under
  conservation. Import `StanleyConj.MacdonaldFlowKernelTransfer` for
  `prefixSum_transfer`. The incoming series must be the source product
  on the available letters. The outgoing edges must end at later
  vertices. Each demand is at most the chosen bound on the assignments.
* At `4c58e6d1da1a366ef8280ae44365c7c94a96a52e` the modules with
  suffixes `KernelWord` and `KernelEdges` give `partialMap_complete`
  and the edge series for the original graph. The former composes
  any earlier word with one more block on a regular alphabet.

~~~sh
lake build StanleyConj.MacdonaldFlowKernelBlock
lake build StanleyConj.MacdonaldFlowKernelWord
lake build StanleyConj.MacdonaldFlowKernelEdges
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowKernelBlock/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Kernel.residue_sum \
  Kernel.source_coeff \
  Kernel.source_erase \
  Kernel.source_shift \
  Kernel.invertBlock_succ \
  Kernel.subset_inversion \
  Kernel.elementary_shift \
  Kernel.marked_succ \
  Kernel.marked_block \
  Kernel.marked_shift
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
for mod in Source Inversion Subset Block
do
 REPLAY_MODULE=StanleyConj.MacdonaldFlowKernel$mod lake env lean -j1 scripts/Replay.lean
done
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowKernelWord/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Kernel.sum_box_union \
  Kernel.extract_receive \
  Kernel.prefixSum_split \
  Kernel.prefixSum_sources \
  Kernel.rowValue_sum \
  Kernel.rowValue_active \
  Kernel.prefixSum_transfer \
  Kernel.partialMap_succ \
  Kernel.partialMap_complete
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
for mod in Box Receive Prefix Vertex Transfer Word
do
 REPLAY_MODULE=StanleyConj.MacdonaldFlowKernel$mod lake env lean -j1 scripts/Replay.lean
done
~~~

All three builds and the ten targeted kernel replays passed. The
nineteen declarations checked above have no transitive admissions.
The next step is to evaluate the incoming series after each block
of the actual graph, then prove that the cutoff by the return-table
inequalities preserves the result. The graded presentation is a
separate remaining task.

## The signed edge and block formula

**14 December 2026.** Import `StanleyConj.MacdonaldFlowLatticeTriangle`
at `1756f3f3b81fde2e3f157bc984478cd350462eda` or
`StanleyConj.MacdonaldFlowLatticeWalls` at
`0b76acce2a35a9e3dbed699987cc0b004e927a53`. The latter is included
in the umbrella. This effort owns these modules, the
`MacdonaldFlowKernel` modules and their notes.

[From edges to shifts](triangle.md#from-edges-to-shifts) gives the
proof of `MacdonaldFlow.clearedNumerator_eq_shiftNumerator`.
`MacdonaldFlow.macPair_eq_flowPairing` holds for every triple.
`MacdonaldFlow.corrRestrK_eq_flowPairing_div` uses the original
relative cone class. In every prescribed graded presentation,
`MacdonaldFlow.Cone.Presentation.triangle_holds` proves all three
equalities on Schur support with positive first size. Both wall
restrictions now hold for the physical lattice sum and the pairing
without any finite word hypotheses.

~~~sh
lake build StanleyConj.MacdonaldFlowKernelCuts
lake build StanleyConj.MacdonaldFlowLatticeTriangle
lake build
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowKernelCuts/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Kernel.edgeSeries_coeff \
  Kernel.initial_sink \
  Kernel.emit_series \
  Kernel.completed_add \
  Kernel.prefixSum_word \
  Kernel.regular_Xnode \
  Kernel.sink_evaluation \
  Kernel.AtLeast.restrict \
  Kernel.path_order \
  Kernel.cuts_iff_forced \
  Kernel.restrict_cuts
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
for mod in Edges Targets State Positions Graph Sink Order Support Cuts
do
 REPLAY_MODULE=StanleyConj.MacdonaldFlowKernel$mod lake env lean -j1 scripts/Replay.lean
 echo "replay $mod passed"
done
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowLatticeTriangle/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Kernel.balance_demand_iff \
  Kernel.restricted_sum \
  Kernel.lattice_by_sink \
  Kernel.lattice_word \
  clearedWordIdentity \
  clearedNumerator_eq_shiftNumerator \
  fittingClearedWords \
  macPair_eq_flowPairing \
  macPair_eq_prefactor_mul_latticeSum \
  corrRestrK_eq_flowPairing_div \
  clearedNumerator_eq_corrRestrK_ratio \
  Cone.Presentation.triangle_of_not_excessOverlap \
  Cone.Presentation.triangle_holds \
  Cone.ambientSpaceTheorem_iff_nonempty_presentation
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
for mod in KernelMargins KernelSlice KernelFibres KernelClearing LatticeTriangle
do
 REPLAY_MODULE=StanleyConj.MacdonaldFlow$mod lake env lean -j1 scripts/Replay.lean
 echo "replay $mod passed"
done
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowLatticeWalls/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Wall.latticeSum_factorization \
  Wall.clearedNumerator_factorization \
  Wall.clearedNumerator_div_windowProduct \
  Wall.macPair_factorization_of_nested \
  Wall.coneK_factorization
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
REPLAY_MODULE=StanleyConj.MacdonaldFlowLatticeWalls lake env lean -j1 scripts/Replay.lean
echo "replay LatticeWalls passed"
bash scripts/audit.sh
bash tools/check_layers.sh
python3 -B scripts/sorry_report.py --strict | tail -10
~~~

The full build passed with 10,434 jobs. All 15 targeted module
replays passed. The layer and audit checks passed. The strict
inventory was unchanged at 17 direct admissions, 14 cited and
three published with our part. There are no transitive admissions
in the lattice, pairing or algebraic wall results. The cone
comparisons use only the two cited Haiman inputs to Claim K,
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`.

## The ambient theorem

**14 December 2026.** On local branch `codex/macdonald-flow-polytope`,
import `StanleyConj.MacdonaldFlowAmbient` at
`39c70afd569dfceb6a24c9a3d1ff6b6eeaa28ea5`.
[The triangle](triangle.md) now includes the construction of the
prescribed presentation. This step owns the `MacdonaldFlowGenerator`
modules, `MacdonaldFlowPresentation`, `MacdonaldFlowAmbient`, the
proof reference in `MacdonaldFlowCone` and the umbrella import.

* `4b839fd` constructs homogeneous quotient presentations from bounds
  on the multiplicities of degree-one generators.
* `8173c76` proves the framed bound. The linearized relation for the
  second column restricts the x variation to the direct slots when
  the other recorded variations vanish.
* `e047555` computes the mixed hooks and cancels the frame.
  `MacdonaldFlow.Cone.Generators.ambient_bound` gives exact subtraction
  and the requisite inequality in every plane weight.
* `39c70af` proves `MacdonaldFlow.Cone.nonempty_presentation_of_onUnion`
  for nested second diagram, matching sizes, nonempty inputs and
  a monomial point of the union. On Schur support with nonempty inputs,
  `MacdonaldFlow.Cone.triangle_exists` supplies one presentation for
  all families. `MacdonaldFlow.Cone.ambientSpaceTheorem_holds` proves
  §1, (4) of `879bab1:notes/macdonald_flow_tangent_cone.md`.

The full build passed all 10,449 jobs. All 15 new geometry modules
passed targeted kernel replay. The explicit use of the three fields
in [the example](triangle.md#the-three-equalities) passed
`lake env lean --stdin` with the umbrella import. The audit and
layer checks passed. The strict inventory from the full build
contained the same 17 direct admissions, 14 cited and three
published with our part.

The signed pairing formula and the geometric construction from a point
of the union have no transitive admissions. Membership from Schur
support and the comparison with the cone use only the two cited
Haiman results in Claim K,
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`.

The following commands reproduce the geometry checks from the
combined import. The initial module checks used the first import
containing each result.

~~~sh
export PATH=$HOME/.elan/bin:$PATH
lake build StanleyConj.MacdonaldFlowPresentation
lake build StanleyConj.MacdonaldFlowAmbient
lake build > /private/tmp/MacdonaldFlowAmbientFull.log 2>&1
bash scripts/audit.sh
bash tools/check_layers.sh
python3 -B scripts/sorry_report.py --log /private/tmp/MacdonaldFlowAmbientFull.log \
  --out /private/tmp/MacdonaldFlowAmbientReport --strict
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowAmbient/' \
    -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
  for name in Cone.Generators.number_le_of_equivariant \
    Cone.Generators.presentation_of_bound Cone.Generators.number_extend \
    Cone.Generators.number_le_of_detect Cone.Generators.second_equation \
    Cone.Generators.variation_cutoff Cone.Generators.chain_zero \
    Cone.Generators.label_weight Cone.Generators.graph_bound \
    Cone.Generators.number_swap_le Cone.Generators.on_union \
    Cone.Generators.framed_bound Cone.Generators.column_change \
    Cone.Generators.mixed_char Cone.Generators.balance \
    Cone.Generators.ambient_bound Cone.nonempty_presentation_of_onUnion \
    Cone.nonempty_presentation Cone.triangle_exists_of_onUnion \
    Cone.triangle_exists Cone.ambientSpaceTheorem_holds \
    macPair_eq_flowPairing macPair_eq_prefactor_mul_latticeSum \
    corrRestrK_eq_flowPairing_div Wall.coneK_factorization
  do
    printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
  done
} | lake env lean --stdin
for mod in GeneratorSpace GeneratorBound GeneratorFrame GeneratorTangent \
  GeneratorBorder GeneratorLinear GeneratorChains GeneratorGraph \
  GeneratorFramedBound GeneratorBoundary GeneratorMixed GeneratorBalance \
  GeneratorMultiplicity Presentation Ambient
do
  REPLAY_MODULE=StanleyConj.MacdonaldFlow$mod lake env lean -j1 scripts/Replay.lean
done
~~~

The three comparisons are complete in the stated scope. The
separate resolution problem is open. A next step is to realize
the labelling in `MacdonaldFlow.Cone.HasFlowResolution` for the
[hook construction](hook-resolution.md) and verify exactness
for the actual cone ideal.

## Documentation after merging main

**14 December 2026.** The local branch `codex/macdonald-flow-polytope`
includes `origin/main` at `0a9672a` through merge `36e06d1`. The
proofs at `39c70af` and the scope of the results are unchanged.
The merge updates the links to the reorganized notes.

At `cd778a71046365914143fe29d350fc234385021d` the Lean edits
are confined to docstrings. They cover the projection of integral
flows, the two weight formulas, the kernel calculation, the wall
restrictions and the graded presentation of the cone. In particular,
the [three comparisons](triangle.md#the-three-equalities) specify the
ambient space and factors used in each equality. The
[resolution criterion](../../macdonald_flow_stabilization.md#5-geometric-inputs-and-lean-status)
separates the proved ambient identity from the remaining hypotheses.

The full `lake build` passed all 10,449 jobs. With `import StanleyConj`,
the example in [the triangle note](triangle.md#the-three-equalities)
passed `lake env lean --stdin`. Comparing the text in the imported
environment with the source using `Lean.findDocString?` and
`Lean.getModuleDoc?` verified all 209 updated declaration and field
docstrings and all eight updated module introductions in 59 files.
The comparison ignored whitespace.

The commands above for `scripts/audit.sh`, `tools/check_layers.sh`
and `scripts/sorry_report.py --strict` passed with the new build log.
The direct inventory remains 14 cited admissions and three published
inputs with our part. Kernel replay passed for
`StanleyConj.MacdonaldFlowAmbient`. The checks with `#print axioms`
and `#sorry_deps` found no admissions for `MacdonaldFlow.macPair_eq_flowPairing`
or `MacdonaldFlow.Cone.nonempty_presentation_of_onUnion`. The only
admitted dependencies of `MacdonaldFlow.Cone.triangle_exists`,
`MacdonaldFlow.Cone.ambientSpaceTheorem_holds` and
`MacdonaldFlow.Wall.coneK_factorization` are the
[two cited Haiman results](triangle.md#scope-and-proof-dependencies)
in Claim K.

The next step for the general flow resolution via stabilization is
to prove `MacdonaldFlow.Cone.GradedResolutionTheorem` and
`MacdonaldFlow.Cone.FreeDiagramFormula`. Both are explicit hypotheses
of `MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`.
