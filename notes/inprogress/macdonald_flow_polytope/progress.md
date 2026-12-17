# Progress record: Macdonald flow polytope

**14 December 2026.** This effort compares three computations of the
integral Macdonald pairing $G_T$ of a triple $T=(\mu,\nu;\lambda)$:
Macdonald difference operators, the signed sum over the flow polytope
and the K-polynomial of the union tangent cone. The
[entry note](three_computations.md) defines the objects. The status of
the results is as follows.

- **Lean proofs without admissions.** The bijection between Pieri chains
  and torus-fixed flags of the skew module, and the equality between the
  number of diagonal entries of weight β of the displacement and the
  number of two-by-two squares
  ([MacdonaldFlowFlags](../../../StanleyConj/MacdonaldFlowFlags.lean)).
  That these entries give the generators of weight one is a written
  argument ([skew module flags](skew_module_flags.md), §5).
  The signed edge and block formula for every triple,
  [`MacdonaldFlow.macPair_eq_flowPairing`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean),
  and the equality of the edge and shift numerators,
  [`MacdonaldFlow.clearedNumerator_eq_shiftNumerator`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean).
  The change of ambient space, the endpoint identity from the ambient
  weights and the construction of a graded presentation from a point of
  the union correspondence,
  [`MacdonaldFlow.Cone.nonempty_presentation_of_onUnion`](../../../StanleyConj/MacdonaldFlowPresentation.lean).
  For first input $(2,1^k)$, the results of the
  [hook comparison](hook_triangulation.md): the signed sum on the
  bounded polytope equals the sum over the open faces of any
  triangulation of Mickler's cone, Mickler's wall factorization
  `thm:wallfacttri`, the cleared lattice wall product `thm:gwallsub` and
  the pivot completion. Mickler's manuscript leaves the proof of
  `thm:gwallsub` as TODO, with computer checks for n = 3, …, 6
  (`rem:gwallchecks`). For the
  [chain cancellation](hook_chain_cancellation.md), the invertibility of
  the matched block for a maximizing cost and the homotopy retraction
  (`Hook21FlowMatching` and `Hook21FlowRetraction`). The Jack forms of
  the face expansion and of `thm:gwallsub`, obtained by degeneration
  ([hook comparison, §8](hook_triangulation.md#8-the-jack-degeneration)).
  The volume theorem `thm:volume` for a triangulation, and the
  subdivision-algebra relations of the Mészáros variables
  ([hook comparison, §2](hook_triangulation.md#2-the-cone-sum-in-mészáros-variables)).
- **Lean proofs that use Claim K.** The three identities in one graded
  presentation for nonempty inputs and positive ordinary
  Littlewood–Richardson coefficient,
  [`MacdonaldFlow.Cone.threeEqualities_exists`](../../../StanleyConj/MacdonaldFlowAmbient.lean),
  and the ambient theorem,
  [`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](../../../StanleyConj/MacdonaldFlowAmbient.lean).
  For first input $(2,1^k)$, the identification of the open-face sum
  with the K-polynomial of the cone,
  [`MacdonaldFlow.Hook.exists_presentation_faces`](../../../StanleyConj/Hook21FlowCone.lean).
  Their only transitive admissions are two cited theorems of Haiman,
  [`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`](../../../StanleyConj/UnionProcesiFreeOpen.lean)
  and [`UnionCorr.haiman2001_theorem_2_monomial_fibre`](../../../StanleyConj/UnionFKHaimanCited.lean).
  The [Lean note](lean_formalization.md) gives the statements and proofs.
- **Written proofs with exact checks.** The scheme and complex
  comparisons for flags of the skew module
  ([skew module flags](skew_module_flags.md), §§2–5). The free
  resolution for first input $(2,1^{k-2})$
  ([hook resolution](hook_resolution.md)), and for nonempty second
  input the Cohen–Macaulay property with length $n^2+k$ (§7 there).
  Exact Tor computations confirm the projective dimension $n^2$ of the
  conormal ring for $n=2,3$. The lift of the repeated-edge cancellation
  to the actual cone ([chain cancellation](hook_chain_cancellation.md)).
  The free resolution for first
  input $(2,2,1^{k-4})$ and a vertical strip in three tall columns
  ([capacity-two resolution](chessboard_resolution.md)). The deductions
  in [flow polytopes and positivity](flow_polytopes_and_positivity.md).
- **Exact computations without a general proof.** The equations of the
  cone for four tall columns through degree three
  ([four tall columns](four_tall_columns.md)).
- **Written proof by stabilization.** For nonempty inputs with positive
  ordinary Littlewood–Richardson coefficient, [stabilization](stabilization.md)
  proves [`MacdonaldFlow.Cone.FlowResolutionConjecture`](../../../StanleyConj/MacdonaldFlowCone.lean)
  by adding identity pairs. An identity pair is a direct summand
  consisting of two free generators of equal shift in adjacent
  homological degrees, with the identity as differential. The Lean
  proof still requires
  `MacdonaldFlow.Cone.GradedResolutionTheorem` and
  `MacdonaldFlow.Cone.FreeDiagramFormula`. Constructing differentials
  directly from operations on flows remains open in general.

## Goal

Compare the algebraic, combinatorial and geometric computations of the
integral Macdonald pairing for arbitrary triples, including words with
several blocks, prove the comparisons in Lean, and construct free
resolutions of the union tangent cone whose generators are labelled by
flows.

## Branch

The work was done on the local branch `codex/macdonald-flow-polytope`
and continued on `docs/macdonald-flow-polytope`. That branch was merged
with `main` at `72e6502` and pushed on 14 December 2026. Ryan merged it
into `main` as PR #41, squash commit `6e4a6f2`, on 14 December 2026.
Ryan merged the guide section on the flow polytope of a triple as
PR #42, squash commit `f2b656f`, on 14 December 2026. Further work
starts from `main`. This stage started on 13 December 2026 at
`fea6c790ab59fcc316ab5c3de0e27ec218065a8b`. The earlier stage on the
same branch is recorded in the [construction record](construction_record.md).
The ambient proof is at `39c70af`. The documentation and declaration
renames at `68c6781` are the basis of the corrections recorded below.

The check scripts were in `tools/` when the runs below were recorded.
They are now in `checks/`, and the commands below use the new paths.
Two scripts were also renamed (see
[the documentation pass](#documentation-and-renames-on-14-december-2026)).
Module and declaration names inside command blocks are as they were
run. Some of these modules and declarations have since been renamed,
and the same section lists the old and new names.

## Files owned

- **Notes.** This folder and its entries in the
  [notes index](../../README.md).
- **Check scripts.** In `checks/`: `check_hook_triangulation.py`,
  `check_hook_chain_cancellation.py`, `check_flow_flags.py`,
  `check_flow_flag_pairing.py`, `check_flow_hook_resolution.py`,
  `check_flow_positivity.py`, `check_flow_chessboard_resolution.py` and
  `check_flow_four_columns.py`. The scripts
  `checks/check_flow_tangent_cone.py` and
  `checks/check_flow_plucker_resolution.py` belong to the earlier stage
  in the construction record.
- **Lean modules**, all in `StanleyConj/`, with their imports in
  `StanleyConj.lean`.
  - Hook polytope, Mickler's lattice sum and the chain cancellation,
    the 19 modules named `Hook21Flow*` listed below.
  - Flags: `MacdonaldFlowFlags`.
  - The three identities and the transfer: `MacdonaldFlowThreeEqualities` and
    `MacdonaldFlowEndpointTransfer`.
  - The endpoint identity: `MacdonaldFlowCharacter`,
    `MacdonaldFlowHookCharacter`, `MacdonaldFlowEuler`,
    `MacdonaldFlowInteraction`, `MacdonaldFlowDeterminant` and
    `MacdonaldFlowEndpointIdentity`.
  - The strip shift: `MacdonaldFlowStripBoundary`,
    `MacdonaldFlowShiftPair`, `MacdonaldFlowHorizontalStep`,
    `MacdonaldFlowVerticalRows`, `MacdonaldFlowVerticalSegment`,
    `MacdonaldFlowVerticalState`, `MacdonaldFlowShiftState`,
    `MacdonaldFlowShiftIndicator`, `MacdonaldFlowStripShift` and
    `MacdonaldFlowShiftCone`, the changes to `MacHPieri` and
    `MacVerticalPieriCell` at `a609a09`, and the proof-status updates in
    `MacdonaldFlowPairing`, `MacdonaldFlowClearing` and
    `MacdonaldFlowThreeEqualities`.
  - The edge calculation: the 23 modules `MacdonaldFlowKernel*`
    (`Source`, `Inversion`, `Subset`, `Block`, `Box`, `Receive`,
    `Prefix`, `Vertex`, `Transfer`, `Word`, `Edges`, `Targets`, `State`,
    `Positions`, `Graph`, `Sink`, `Order`, `Support`, `Cuts`, `Margins`,
    `Slice`, `Fibres` and `Clearing`).
  - The lattice formula and the walls: `MacdonaldFlowLatticeFormula`
    and `MacdonaldFlowLatticeWalls`.
  - The presentation: the 13 modules `MacdonaldFlowGenerator*`
    (`Space`, `Bound`, `Frame`, `Tangent`, `Border`, `Linear`, `Chains`,
    `Graph`, `FramedBound`, `Boundary`, `Mixed`, `Balance` and
    `Multiplicity`), `MacdonaldFlowPresentation`, `MacdonaldFlowAmbient`
    and the proof reference in `MacdonaldFlowCone`.

## Completed work

The entries are in the order of the commits.

### Flags of the skew module at `6ab38529232e58e2a4a287f66eef26e3c634dc14`

**13 December 2026.** Import `StanleyConj.MacdonaldFlowFlags`. For any
contained skew shape, any list of horizontal steps and any size of the
final vertical strip,
[`MacdonaldFlow.SkewFlag.pieriEquivFixedFlag`](../../../StanleyConj/MacdonaldFlowFlags.lean)
identifies the Pieri chains with the flags of coordinate submodules.
For the frame directions,
[`MacdonaldFlow.SkewFlag.card_betaEntries`](../../../StanleyConj/MacdonaldFlowFlags.lean)
proves that the number of diagonal entries of the specified
displacement equals the number of two-by-two squares. These are Lean
proofs about finite sets of cells.

The [skew module flags note](skew_module_flags.md), §§2–5, gives written
proofs of the critical scheme comparison for arbitrary words and of the
complex comparisons for words of full size. For fixed ν and λ one
family of complexes gives every pairing, by (9) of that note. Each
square contributes an exterior generator of weight one. One takes the
coefficient at −1 of order equal to the number of squares before
restoring the scalar factors. The change of basis is invertible on the
first inputs specified there. The scheme, the complexes and the
comparison of characters are not formalized in Lean.

```sh
lake build StanleyConj.MacdonaldFlowFlags
lake build
REPLAY_MODULE=StanleyConj.MacdonaldFlowFlags lake env lean -j1 scripts/Replay.lean
python3 -B scripts/replay.py 0 8
bash scripts/audit.sh
bash tools/check_layers.sh
python3 -B scripts/sorry_report.py --strict
```

Both builds passed, including the umbrella. Kernel replay passed for
the new module and for the first shard (93 of 741 modules). The other
seven shards were not run. The audit and layer checks passed. The
strict inventory reported the same 17 direct admissions, 14 cited and
three published with our part. No admissions were added.

```sh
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
```

The five flag declarations use only `propext`, `Classical.choice` and
`Quot.sound`, and each has an empty `#sorry_deps` list. The
identification of the pairing with the signed monomial times the
K-polynomial of the union tangent cone on ordinary Schur support uses
Claim K. [`UnionCorr.unionMacAll`](../../../StanleyConj/UnionFKTheorem.lean)
depends on the two cited Haiman inputs named above. Neither enters the
proof of (9) of the skew module flags note.

```sh
python3 -B checks/check_flow_flags.py --size 10 --steps 3 --columns 4 --evaluate 8
python3 -B checks/check_flow_flag_pairing.py --size 9
```

Both exact checks passed. The first covered 2,412 skew pairs with at
most four growing columns and up to three steps, 1,747,946 histories
and 74,929 accepted flags. The two tangent calculations agreed at each
flag. Of 17,364 flags for words of full size, 2,898 had at least one
square and 599 had several squares. There were 14,261 rational
comparisons through size eight at $(q,u)=(2,3)$, including 4,242 for
words of full size.

At each of $(q,t)=(2,1/3)$ and $(2/5,3/4)$, the second check compared
the flag formula with direct power-sum orthogonalization on all 9,284
contained triples of matching sizes with nonempty first input and
output size at most nine. Of these, 2,573 had squares. There were 2,623
nonzero pairings, including 272 with squares. The check tests the
extracted coefficient and the normalization. It does not compute the
individual homology groups in (5) of the skew module flags note.

### Hook resolution at `6991f6f10c83cd157ed7f27f3c504a21525c4ff3`

**13 December 2026.** The [entry note](three_computations.md) compares
the algebraic, combinatorial and geometric calculations for the
staircase triple. The [hook resolution](hook_resolution.md) resolves
the scheme-theoretic cone for $\mu=(2,1^{k-2})$ on ordinary Schur
support, with a separate argument for an empty second input. This
stage added `checks/check_flow_hook_resolution.py` and the change of
scope in [the one-vertex resolution](one_vertex_resolution.md).

For vertical strips in four or more columns the proof uses (2)–(4) of
the hook resolution note. The determinant layer and the pivot ideal
give two Koszul complexes and their extension maps. This uses the
scheme ideal of [the strip calculation](../../geometric_symmetries/hook_matrix_cone.md),
§4. The lift for three columns works at arbitrary heights. For two
columns the circular determinant becomes a linear pivot equation. With
one horizontal adjacency the rank-one evaluation of the flow complex
gives the normal equations. In these smooth cases the strict ordinary
label convention may require extra identity pairs. Cancelling units
gives length $n^2+k$ in the flow ambient space, where n counts the
growing columns. The shorter complex need not keep all labels. The
[revised proof](hook_resolution.md#7-shortening-the-complex) of this
length statement is dated 14 December 2026.

The proof uses the note `bdd_hook_germ.md`, §§2–5, on the unpushed
branch `codex/stanley-83` (commit `b14e0a0`), and the one-vertex
conormal resolution. It identifies the normal characters by the germ
calculation, independently of Claim K. These are written results. This
stage made no Lean changes and added no admissions.

```sh
PYTHONPATH=checks python3 -B -c 'import check_flow_tangent_cone as c; c.check_example()'
sage -python -B checks/check_flow_hook_resolution.py --columns 5 --size 13
```

The independent Plücker check passed in 865 terms. The SageMath 10.9
run passed the 884 symbolic comparisons in (7) of the hook resolution
note, 13,427 candidates with nonempty inputs and 371 candidates with an
empty second input through output size 13. Of these, 5,795 and 12
respectively were supported. The ambient character checks passed at
every supported triple. The graded numerators agreed with the ideals
for two through five columns. The two extra gradings and both ordinary
extension identities passed for four and five columns. The large
resolution matrices were not generated. The local Markdown checks used
`source_math` from `scripts/check_markdown_math.py` and checked display
spacing, inline lengths, braces, links, heading targets and cited local
Git objects. No push or GitHub preview was made.

### Flow polytope literature and tests at `d02ae0d2bea68f3737503883009722a25d11b4a9`

**13 December 2026.** This stage added the
[survey](flow_polytopes_and_positivity.md) and
`checks/check_flow_positivity.py`. The survey identifies the margin
polytope as a zonotope and gives a regular unimodular triangulation
after the projection that forgets the return edges. The count is
log-concave along root directions. Its factorial normalization can fail
to be Lorentzian. At fixed margins of the routes through intermediate
vertices, the mask ideal has a cubical resolution, with a formula for
its Betti numbers in terms of subgraphs. At fixed total margins, the
level-zero mask and the boundary edges at one vertex give a generalized
chessboard complex. Section 7 of the survey expresses the signed
contribution in terms of shifted Segre modules, with a correction for
inactive vertices.

These are written deductions and finite computations. Each use of a
published result states it with its hypotheses. No Lean declaration or
admission changed. The two Haiman inputs concern the geometric
interpretation. The counting and chessboard arguments do not use them.

```sh
python3 -B checks/check_flow_positivity.py
```

All assertions passed. The ranges and counts are in §10 of the survey.
The script verified the marked Euler formula separately for each power
and activity state, including 21,629 and 49,201 groups for the two
capacity-two graphs on two columns. The local Markdown checks used
`source_math` and checked display spacing, inline lengths, braces,
local links, heading targets and cited Git objects. There was no
GitHub preview.

The sign change in §6 of the survey excludes a fixed sign, in the
cleared sum, on each group of flows with the same margins through the
intermediate vertices.

### Capacity two at `e4536782064d1678bc030eb98ad9bbf15b51f187`

**13 December 2026.** This stage added
[the capacity-two resolution](chessboard_resolution.md) and
`checks/check_flow_chessboard_resolution.py`. For a supported first
input $(2,2,1^{k-4})$ of size k and a vertical strip in three columns
of heights at least two, (2) of that note gives the scheme ideal after
removing free parameters and linear equations. The residual cone is
Cohen–Macaulay of dimension 21 and multiplicity 1,765 in 42 variables.
Section 5 of the note gives the matrices of a free resolution of length
21. Section 6 gives an algorithm using relative boards and the actual
cone ideal for the whole family. Section 7 gives the subcomplex with
two copies of the hook syzygies for a vertical strip in any number of
columns, each of height at least two.

The written inputs are the determinant graph in the note
`bdd_two_column_germ.md` (commit `62e77ad`) and the collision
coordinates in the note `bdd_diagonal.md` (commit `614540e`), both on
the unpushed branch `codex/stanley-83`. The scheme calculation uses the
exact certificate over a finite field in §4 of the note to bound a
Hilbert series in characteristic zero. These are written proofs with
exact computation. There are no new Lean statements or admissions. The
proof of exactness does not use Claim K.

```sh
sage -python -B checks/check_flow_chessboard_resolution.py
```

The run passed with SageMath 10.9. It checked the Artinian section over
the field with 32,003 elements, the ten prolonged polynomial maps, the
91 quadrics and all 560 linear syzygies over the rationals. Relative
chessboard chains were checked through degree three, including all 223
cancellations in the lifted differential. The large matrices of §5 were
not expanded. A first attempt at a standard basis directly in 40
variables was stopped because of its memory use. The section in 20
variables suffices for the proof. The local Markdown checks used
`source_math`, inline lengths, display spacing, braces, links, anchors,
cited objects and `git diff --check`. No push or GitHub preview was
made.

### Four tall columns through degree three

**13 December 2026, at `4bd8e94`. Paused at Ryan's request.** This stage added the
[four-column calculation](four_tall_columns.md) and
`checks/check_flow_four_columns.py`. It uses the same two-root
coordinates as the three-column proof at `e453678`, with the transpose
convention specified in the note. For a supported capacity-two first
input and a vertical strip with four growing columns, each gaining at
least two cells, the residual cone in 70 variables has 184 minimal
quadrics, 52 minimal cubics and 1,448 linear syzygies on the quadrics.
Equations (2) and (3) of the note describe the cubic generators.

```sh
python3 -B checks/check_flow_four_columns.py
```

The exact comparison of equation spaces passed in all 10, 72 and 386
representative weight blocks in degrees one, two and three. It includes
every possible higher correction at the tested weights. The local
Markdown checks covered `source_math`, inline lengths, display spacing,
braces, local links, anchors and cited Git objects. No Lean code,
admissions, push or GitHub preview were involved.

The calculation uses the local determinant germ, the two-root
parametrization and the one-root scheme ideal cited in the note.
Generation in higher degrees, the depth and the four-column resolution
are not determined.

### The three equalities

**13 December 2026.** The [Lean note](lean_formalization.md) gives the
normalizations and the proof of the reduction. This stage added the two
modules below and their imports in `StanleyConj.lean`. The final code
revision is `af79ff68bd3610c45d0d9b079d3a6820bf37e1eb`.

- `StanleyConj.MacdonaldFlowThreeEqualities`, introduced at `7ae1001`, proves
  [`MacdonaldFlow.pieri_latticeSum_eq_claimKFactor_mul_corrRestrK`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
  for all triples. For the physical weights,
  [`MacdonaldFlow.Cone.threeEqualities_iff`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
  proves the criterion on ordinary Schur support for any given graded
  presentation.
  [`MacdonaldFlow.Cone.Presentation.changeAmbient`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
  follows from the common Hilbert function and needs only matching
  sizes once the presentation is given. At `af79ff6`,
  [`MacdonaldFlow.endpointFactor_eq_zero_iff`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
  identifies all zeros of the endpoint factor, and
  [`MacdonaldFlow.SchurSupported.endpointFactor_ne_zero`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
  excludes them on ordinary Schur support with a nonempty first input.
- `StanleyConj.MacdonaldFlowEndpointTransfer` at `83f36d6` proves
  [`MacdonaldFlow.Cone.endpointIdentity_iff_of_same_skew`](../../../StanleyConj/MacdonaldFlowEndpointTransfer.lean)
  for first inputs of equal size with the specified ambient weights.
  [`MacdonaldFlow.Cone.ThreeEqualities.of_same_skew`](../../../StanleyConj/MacdonaldFlowEndpointTransfer.lean)
  applies this to the comparison of pairings. Only the scalar identity
  transfers. The new input needs its own presentation and word
  comparison.

#### Local verification

```sh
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
```

Both module builds and the full library build passed. The first replay
shard checked 93 of 743 modules. It began before the proof for excess
overlap was added. Both new modules and the umbrella also passed direct
kernel replay on the final code. The other seven shards were not run.
The audit passed and the layer check found no violations. The strict
inventory has the same 17 admissions, 14 cited and three published with
our part.

The local Markdown checks used `source_math` from
`scripts/check_markdown_math.py`, checked display spacing, inline
lengths, braces, links, anchors and cited Git objects, and ran
`git diff --check`. The branch is local, so no GitHub preview was made.

```sh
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
```

The checks covered all 37 public theorems. The 26 without transitive
admissions include the argument with Hilbert functions, the conditional
comparison of the physical sum with the pairing and the transfer of the
scalar identity. The other eleven use Claim K and depend on exactly the
two cited Haiman inputs. No admissions were added.

#### Exact calculations

```sh
PYTHONPATH=checks python3 -B -c 'import check_flow_tangent_cone as c; c.check_shapes(13); c.check_example()'
```

`checks/check_flow_tangent_cone.py` checked the virtual characters,
signs and monomial exponents for all nonempty skew diagrams with output
size at most 13. The 14,688 shapes include 2,890 with two-by-two
squares. Taking each capacity from the maximum overlap of adjacent
columns through the skew size gave 78,890 cases. For the staircase
triple the 26,732 projected flows give 328 margins, and the two Laurent
polynomials agree in all 865 terms. At $q=2$ and $t=3$ the numerator is
$11118272/27$ and the pairing is 66,709,632. These computations check
the written formulas on those inputs. They do not prove the general
Lean hypotheses.

#### Proof obligations at `b08e9b2`

At this commit the general Lean statement still needed three
hypotheses:
[`MacdonaldFlow.FittingWordComparisons`](../../../StanleyConj/MacdonaldFlowClearing.lean),
a [`MacdonaldFlow.Cone.Presentation`](../../../StanleyConj/MacdonaldFlowCone.lean)
for each supported triple with nonempty inputs, and
[`MacdonaldFlow.Cone.EndpointIdentity`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
for one such input for each skew diagram. The written argument is in
[the ambient theorem note](ambient_theorem.md), §§1–4, with the word
calculation in the note `bdd_triple_kernel.md`, §§2–5, on the unpushed
branch `codex/bdd-circular-lattice` (commit `f8eca6e`). All three were
proved later: the endpoint identity at `cf83d59`, the word comparisons
at `1756f3f` (by `MacdonaldFlow.fittingWordComparisons_iff` and
`MacdonaldFlow.fittingClearedWords`) and the presentation at `39c70af`.

### Endpoint identity

**13 December 2026.** At `cf83d59df461feb6d65efeef938ff592dc609e92` the
scalar identity (8) of [the ambient theorem note, §4](ambient_theorem.md#4-the-exact-endpoint-identity)
follows in Lean from the prescribed ambient weights on ordinary Schur
support with nonempty first input. See the
[proof outline](lean_formalization.md#proof-of-the-endpoint-identity).

This stage added `StanleyConj.MacdonaldFlowCharacter` and
`StanleyConj.MacdonaldFlowHookCharacter` at `bcfc13c`, the modules
with suffixes `Euler`, `Interaction`, `Determinant` and
`EndpointIdentity` at `cf83d59`, and their umbrella imports. Import
`StanleyConj.MacdonaldFlowEndpointIdentity` for all of them.

```sh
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
```

The two builds and all six targeted kernel replays passed.
[`MacdonaldFlow.Cone.Character.virtual_endpoint`](../../../StanleyConj/MacdonaldFlowEndpointIdentity.lean)
and
[`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity`](../../../StanleyConj/MacdonaldFlowEndpointIdentity.lean)
have no transitive admissions, and neither have the other five
character calculations checked above.
[`MacdonaldFlow.Cone.Presentation.threeEqualities`](../../../StanleyConj/MacdonaldFlowEndpointIdentity.lean),
[`MacdonaldFlow.Cone.Presentation.ambientIdentity_iff`](../../../StanleyConj/MacdonaldFlowEndpointIdentity.lean)
and
[`MacdonaldFlow.Cone.ambientSpaceTheorem_iff`](../../../StanleyConj/MacdonaldFlowEndpointIdentity.lean)
use Claim K with the two cited Haiman inputs.

### The strip shift and the cone

**13 December 2026.** The [proof and scope](lean_formalization.md#the-strip-shift-and-the-cone)
are in the Lean note. This stage made the following changes.

- `a609a09` exposes the calculation for unchanged columns in
  `StanleyConj.MacHPieri` and the general cell form of the vertical
  Pieri coefficient in `StanleyConj.MacVerticalPieriCell`. The import
  `StanleyConj.Hook21MacBox` and the declaration names in
  `UnionCorr.Hook21Mac` are unchanged.
- `37265f7` gives the endpoint normalization and the horizontal step.
  `5878c87` proves the vertical evaluation and its vanishing outside
  valid states. At `51c6f65a4f4aa4eeea8a4255c62cb596b6861128`, import
  `StanleyConj.MacdonaldFlowStripShift` for
  [`MacdonaldFlow.stripShiftIdentity`](../../../StanleyConj/MacdonaldFlowStripShift.lean).
- At `97f3b13e0d4f55f15eaa4daf329771dd2a2f753e`, import
  `StanleyConj.MacdonaldFlowShiftCone` for
  [`MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator`](../../../StanleyConj/MacdonaldFlowShiftCone.lean)
  and
  [`MacdonaldFlow.Cone.Presentation.shiftNumerator_eq`](../../../StanleyConj/MacdonaldFlowShiftCone.lean).
  The umbrella includes the comparison. The proof status was updated in
  the modules with suffixes `Pairing`, `Clearing` and `ThreeEqualities`.

```sh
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
```

The targeted builds, the full build (10,409 jobs), all thirteen
targeted kernel replays and the layer check passed. The twelve results
checked with the strip import, the identity of the pairing with the
cleared shift sum and
[`MacdonaldFlow.clearedNumerator_eq_shiftNumerator_iff`](../../../StanleyConj/MacdonaldFlowShiftCone.lean)
have no transitive admissions. The other four results checked with the
cone import use Claim K and therefore the two cited Haiman inputs. No
admissions were added.

### The edge calculation at one vertex and one block

**14 December 2026.** The constant term calculation of the note
`bdd_kernel_flows.md`, §2, on the unpushed branch
`codex/bdd-circular-lattice` (commit `fd31fdf`), has the following
components in Lean. All declaration names below are in
`MacdonaldFlow.Kernel`.

- At `09b48d10c3ac740539ef0eb3857dca1a110f8859` the modules with
  suffixes `KernelSource`, `KernelInversion`, `KernelSubset` and
  `KernelBlock` prove the partial fractions, the coefficient identities,
  the inversion and the binomial average. Import
  `StanleyConj.MacdonaldFlowKernelBlock` for
  [`marked_shift`](../../../StanleyConj/MacdonaldFlowKernelBlock.lean).
  Its terminal function may depend arbitrarily on the selected letters.
- At `d49080ed74877f7161bb375a4ca7a77484087d3d` the modules with
  suffixes `KernelBox`, `KernelReceive`, `KernelPrefix`, `KernelVertex`
  and `KernelTransfer` prove the finite graph calculation under
  conservation. Import `StanleyConj.MacdonaldFlowKernelStateCombination` for
  [`prefixSum_transfer`](../../../StanleyConj/MacdonaldFlowKernelStateCombination.lean).
  The incoming series must be the source product on the available
  letters, the outgoing edges must end at later vertices, and each
  demand is at most the chosen bound on the assignments.
- At `4c58e6d1da1a366ef8280ae44365c7c94a96a52e` the modules with
  suffixes `KernelWord` and `KernelEdges` give
  [`partialMap_complete`](../../../StanleyConj/MacdonaldFlowKernelWord.lean)
  and the edge series for the original graph. The former composes any
  earlier word with one more block on a regular alphabet.

```sh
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
```

All three builds and the ten targeted kernel replays passed. The
nineteen declarations checked above have no transitive admissions.

### The signed edge and block formula

**14 December 2026.** Import `StanleyConj.MacdonaldFlowLatticeFormula`
at `1756f3f3b81fde2e3f157bc984478cd350462eda` or
`StanleyConj.MacdonaldFlowLatticeWalls` at
`0b76acce2a35a9e3dbed699987cc0b004e927a53`. The umbrella includes the
latter.

[From edges to shifts](lean_formalization.md#from-edges-to-shifts) gives the
proof of
[`MacdonaldFlow.clearedNumerator_eq_shiftNumerator`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean).
[`MacdonaldFlow.macPair_eq_flowPairing`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
holds for every triple.
[`MacdonaldFlow.corrRestrK_eq_flowPairing_div`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
uses the original relative cone class. In every prescribed graded
presentation,
[`MacdonaldFlow.Cone.Presentation.threeEqualities_holds`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
proves all three equalities on ordinary Schur support with nonempty
first input. Both wall restrictions hold for the physical lattice sum
and the pairing without hypotheses on the words.

```sh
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
```

The full build passed with 10,434 jobs. All 15 targeted module replays
passed. The layer and audit checks passed. The strict inventory was
unchanged at 17 direct admissions, 14 cited and three published with
our part. The lattice, pairing and algebraic wall results have no
transitive admissions. The comparisons with the cone use only the two
cited Haiman inputs to Claim K.

### The ambient theorem

**14 December 2026.** Import `StanleyConj.MacdonaldFlowAmbient` at
`39c70afd569dfceb6a24c9a3d1ff6b6eeaa28ea5`. The [Lean note](lean_formalization.md)
includes the construction of the prescribed presentation. This stage
added the `MacdonaldFlowGenerator` modules, `MacdonaldFlowPresentation`
and `MacdonaldFlowAmbient`, the proof reference in `MacdonaldFlowCone`
and the umbrella import.

- `4b839fd` constructs homogeneous quotient presentations from bounds on
  the multiplicities of degree-one generators.
- `8173c76` proves the framed bound. The linearized relation for the
  second column restricts the variation of multiplication by x to the
  direct slots when the other recorded variations vanish.
- `e047555` computes the mixed hooks and cancels the frame.
  [`MacdonaldFlow.Cone.Generators.ambient_bound`](../../../StanleyConj/MacdonaldFlowGeneratorMultiplicity.lean)
  gives exact subtraction and the required inequality in every plane
  weight.
- `39c70af` proves
  [`MacdonaldFlow.Cone.nonempty_presentation_of_onUnion`](../../../StanleyConj/MacdonaldFlowPresentation.lean)
  for $\nu\subseteq\lambda$, matching sizes, nonempty inputs and a
  monomial point of the union correspondence. On ordinary Schur support
  with nonempty inputs,
  [`MacdonaldFlow.Cone.threeEqualities_exists`](../../../StanleyConj/MacdonaldFlowAmbient.lean)
  gives one presentation for all Macdonald families, and
  [`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](../../../StanleyConj/MacdonaldFlowAmbient.lean)
  proves (4) of [the ambient theorem note, §1](ambient_theorem.md#1-the-two-formulas-and-the-result).

The full build passed all 10,449 jobs. All 15 new geometry modules
passed targeted kernel replay. The example that uses the three fields
in [the Lean note](lean_formalization.md#the-three-equalities) passed
`lake env lean --stdin` with the umbrella import. The audit and layer
checks passed. The strict inventory from the full build contained the
same 17 direct admissions, 14 cited and three published with our part.

The signed pairing formula and the construction from a point of the
union correspondence have no transitive admissions. Membership from
Schur support and the comparison with the cone use only the two cited
Haiman inputs to Claim K.

The following commands reproduce the geometry checks from the combined
import. The first module checks used the first import containing each
result.

```sh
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
```

The three comparisons are proved in the stated scope.

### Documentation after merging main

**14 December 2026.** The branch includes `origin/main` at `0a9672a`
through the merge `36e06d1`. The proofs at `39c70af` and the scope of
the results are unchanged. The merge updated the links to the
reorganized notes.

At `cd778a71046365914143fe29d350fc234385021d` the Lean edits are
confined to docstrings. They cover the projection of integral flows,
the two weight formulas, the kernel calculation, the wall restrictions
and the graded presentation of the cone. In particular, the
[three comparisons](lean_formalization.md#the-three-equalities) specify the
ambient space and the factors used in each equality. The
[resolution criterion](stabilization.md#5-geometric-inputs-and-lean-status)
separates the proved ambient identity from the remaining hypotheses.

The full `lake build` passed all 10,449 jobs. With `import StanleyConj`,
the example in [the Lean note](lean_formalization.md#the-three-equalities)
passed `lake env lean --stdin`. Comparing the docstrings in the
imported environment with the source, using `Lean.findDocString?` and
`Lean.getModuleDoc?`, verified all 209 updated declaration and field
docstrings and all eight updated module introductions in 59 files. The
comparison ignored whitespace.

The commands above for `scripts/audit.sh`, `tools/check_layers.sh` and
`scripts/sorry_report.py --strict` passed with the new build log. The
direct inventory remains 14 cited admissions and three published
inputs with our part. Kernel replay passed for
`StanleyConj.MacdonaldFlowAmbient`. The checks with `#print axioms` and
`#sorry_deps` found no admissions for
[`MacdonaldFlow.macPair_eq_flowPairing`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
or
[`MacdonaldFlow.Cone.nonempty_presentation_of_onUnion`](../../../StanleyConj/MacdonaldFlowPresentation.lean).
The only admitted dependencies of
[`MacdonaldFlow.Cone.threeEqualities_exists`](../../../StanleyConj/MacdonaldFlowAmbient.lean),
[`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](../../../StanleyConj/MacdonaldFlowAmbient.lean)
and
[`MacdonaldFlow.Wall.coneK_factorization`](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean)
are the [two cited Haiman inputs](lean_formalization.md#scope-and-proof-dependencies)
to Claim K.

### Documentation and renames on 14 December 2026

This pass is on the branch `docs/macdonald-flow-polytope`, based at
`19f8446`. It changes documentation and names only: no Lean statement
or proof changed.

- **Notes.** The notes of the effort were moved into this folder and
  rewritten. The earlier names were `notes/inprogress/flow-geometry/`
  (`guide.md`, `triangle.md`, `correspondence.md`, `literature.md`,
  `four-columns.md`, `chessboard-resolution.md`, `hook-resolution.md`
  and this record), `notes/macdonald_flow_tangent_cone.md`,
  `notes/macdonald_flow_jets.md`, `notes/macdonald_flow_resolution.md`,
  `notes/macdonald_flow_schreyer.md`,
  `notes/macdonald_flow_stabilization.md`,
  `notes/progress/macdonald_flow_polytope.md` and
  `notes/progress/gr36_resolution.md`. They are now
  [three_computations.md](three_computations.md),
  [lean_formalization.md](lean_formalization.md),
  [skew_module_flags.md](skew_module_flags.md),
  [flow_polytopes_and_positivity.md](flow_polytopes_and_positivity.md),
  [four_tall_columns.md](four_tall_columns.md),
  [chessboard_resolution.md](chessboard_resolution.md),
  [hook_resolution.md](hook_resolution.md), this record,
  [ambient_theorem.md](ambient_theorem.md),
  [lattice_flags.md](lattice_flags.md),
  [one_vertex_resolution.md](one_vertex_resolution.md),
  [plucker_resolution.md](plucker_resolution.md),
  [stabilization.md](stabilization.md),
  [construction_record.md](construction_record.md) and
  [plucker_resolution_record.md](plucker_resolution_record.md), in that
  order.
- **Scripts.** The ten check scripts moved from `tools/` to `checks/`.
  `check_flow_jets.py` is now `checks/check_flow_lattice_flags.py` and
  `check_flow_literature.py` is now `checks/check_flow_positivity.py`.
- **Docstrings.** Every module and declaration docstring of the 112
  modules of the effort was rewritten to state the claim of its Lean
  statement, with its hypotheses and sources. Docstrings that claimed
  more than the statement were corrected. Citations of notes by commit
  now name the note on this branch, or, for notes that exist only on
  the unpushed branches `codex/bdd-circular-lattice` and
  `codex/stanley-83`, give the note, section, branch and commit.
- **Declarations renamed.**

| Old name | New name |
| --- | --- |
| `MacdonaldFlow.prefactor` and every name containing `prefactor` | the same with `endpointFactor` |
| `MacdonaldFlow.Supported` and its lemmas `Supported.*` | `MacdonaldFlow.SchurSupported`, `SchurSupported.*` |
| `MacdonaldFlow.kernel` and `kernel_add`, `kernel_asFlow`, `kernel_mem_range`, `kernel_split`, `empty_word_kernel`, `direct_kernel` | `marginMonomial`, `marginMonomial_add`, …, `direct_marginMonomial` |
| `MacdonaldFlow.pathSum` and `pathSum_*` | `MacdonaldFlow.shiftSum`, `shiftSum_*` |
| `MacdonaldFlow.Cone.euler`, `euler_add`, `euler_shift`, `exists_euler` | `MacdonaldFlow.Cone.alternatingCharacter`, `alternatingCharacter_add`, … |
| `Gr36.o`, `Gr36.g`, `Gr36.l` | `Gr36.quadOrder`, `Gr36.quadColumn`, `Gr36.quadLead` |
| `MacdonaldFlow.Cone.Triangle`, `Triangle.of_same_skew`, `triangle_exists`, `triangle_exists_of_onUnion`, `triangle_iff`, `triangle_of_fittingWords` | `MacdonaldFlow.Cone.ThreeEqualities`, `ThreeEqualities.of_same_skew`, `threeEqualities_exists`, … |
| `MacdonaldFlow.Cone.Presentation.triangle`, `triangle_holds`, `triangle_iff_numerators`, `triangle_of_not_excessOverlap`, `triangle_of_clearedWords` | `Presentation.threeEqualities`, `threeEqualities_holds`, … |
| namespace `MacdonaldFlow.Wall.Cone` | `MacdonaldFlow.Wall.OpenCone` |
| `MacdonaldFlow.Cone.Generators.piece`, `number` and their lemmas | `weightSpan`, `weightMultiplicity` and the same lemma names |
| `MacdonaldFlow.Kernel.supply`, `receipt`, `AtLeast` and their lemmas | `sourceDegree`, `sinkDegree`, `HasOrderAtLeast` |
| `MacdonaldFlow.skipped`, `skipped_bounds` | `MacdonaldFlow.otherPieriTerms`, `otherPieriTerms_bounds` |
| `Gr36.col`, `col_injective`, `col_surjective` | `Gr36.lexCoord`, `lexCoord_injective`, `lexCoord_surjective` |
| namespace `Gr36.Short` | `Gr36.LengthTen` |
| `Gr36.Schreyer.IsBasis` and its lemmas | `Gr36.Schreyer.IsGroebnerBasis` |
| `Gr36.Resolution.GrusonSamWeyman2013Sec63` | `Gr36.Resolution.grusonSamWeyman2013_sec_6_3_minimal_resolution` |

- **Modules renamed.** Each new name states the content of the module.

| Old module | New module |
| --- | --- |
| `MacdonaldFlowTriangle` | `MacdonaldFlowThreeEqualities` |
| `MacdonaldFlowLatticeTriangle` | `MacdonaldFlowLatticeFormula` |
| `MacdonaldFlowGeneratorBoundary` | `MacdonaldFlowGeneratorMixedIncrement` |
| `MacdonaldFlowKernelOrder` | `MacdonaldFlowKernelVanishingOrder` |
| `MacdonaldFlowKernelSupport` | `MacdonaldFlowKernelSourceScaling` |
| `MacdonaldFlowKernelGraph` | `MacdonaldFlowKernelElimination` |
| `MacdonaldFlowKernelFibres` | `MacdonaldFlowKernelSinkDemands` |
| `MacdonaldFlowKernelTransfer` | `MacdonaldFlowKernelStateCombination` |
| `MacdonaldBoardKernel` | `MacdonaldCrossingWindowSum` |
| `Gr36Frame` | `Gr36LeadingTerms` |

- **Corrections to the notes.** Section 7 of the
  [hook resolution](hook_resolution.md#7-shortening-the-complex)
  deduced the length bound $n^2$ from $f\le m-p$. The bound obtained
  there is $m-p+j-i\le n^2-(p-f)$, which gives $n^2$ only for $f\le p$.
  At `68c6781` this left the length and Cohen–Macaulayness unresolved
  for the vertical strips in at least three columns. The revision below
  proves both conclusions.

**Verification.** `~/.elan/bin/lake build` passed all 10,449 jobs, with
the same warnings per file as before the pass. `scripts/audit.sh` and
`tools/check_layers.sh` passed (0 offending imports among 190 family and
603 general files). `python3 scripts/sorry_report.py --strict` reports
17 declarations with `sorry`: 14 cited and 3 published with our part.
`#sorry_deps` finds no admissions for
`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`,
`MacdonaldFlow.macPair_eq_flowPairing`,
`MacdonaldFlow.Cone.nonempty_presentation_of_onUnion`,
`MacdonaldFlow.fittingClearedWords`, `MacdonaldFlow.clearedWordIdentity`,
`MacdonaldFlow.stripShiftIdentity`,
`MacdonaldFlow.SkewFlag.pieriEquivFixedFlag`,
`MacdonaldFlow.SkewFlag.card_betaEntries`,
`MacdonaldFlow.Cone.hasFlowResolution_iff_integralFibres`,
`Gr36.cone_free_resolution` and `Gr36.first_minimal`. The only
admissions of `MacdonaldFlow.macPair_eq_claimKFactor_mul_corrRestrK`,
`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`,
`MacdonaldFlow.Cone.threeEqualities_exists` and
`MacdonaldFlow.Cone.Generators.on_union` are the two Haiman theorems.
All ten check scripts were run on 14 December 2026 with the commands in
their docstrings and printed the recorded outputs.

### Second docstring review on 14 December 2026

Every docstring of the 114 Lean files of the effort was read against its
Lean statement. The review changed comment text only.

- **Lean names in prose.** Docstrings no longer use Lean identifiers as
  mathematical nouns or inside formulas. Each module docstring now
  defines the notation its declarations use, for example the edge node
  $e_c$ and the row-end sum $R_c$ in the generator modules, the shift sum
  $𝒟_w$ and the cleared box factor $Γ_s$ in the kernel modules, and the
  support $`\mathrm{supp}\,a`$ and the open cone $`C^\circ_S`$ in
  `MacdonaldOpenCones`. The
  Lean name is given once in parentheses. At Ryan's request (14 December
  2026) this also covers the short operator names of the kernel modules:
  for example `extract`, `debit` and `receive` are now written
  $`[T^d]\,P`$, $𝔡_k$ and $𝔯_A$. The word weight and the edge weight are
  written $ω_κ$ and $ε_κ$, as in `MacdonaldFlowWeights`.
  The target and origin of an edge are written $e^+$ and $e^-$, as in
  `IntegralCirculation`, so that t again denotes only the Macdonald
  parameter.
- **Statements corrected.** Some docstrings and "Main results" lists
  omitted a hypothesis or described a different statement. Examples:
  `MacdonaldFlow.Kernel.omega_coeff`,
  `MacdonaldFlow.Kernel.emit_series`, the hypotheses of
  `MacdonaldFlow.macPair_eq_flowPairing` in `MacdonaldFlowPolytope`,
  `MacdonaldFlow.Cone.tangentEuler_ne_zero`, the Euler record in
  `MacdonaldFlowInteraction`, `MacdonaldFlow.Wall.OpenCone.cell_sub`,
  `Gr36.Cancellation.Blocks.exact_zero` and the Betti notation of `Gr36Betti`,
  where $b_{ij}$ had named both the prescribed table and the homology.
  The "Contents" of `MacdonaldFlowThreeEqualities` and the "Main
  results" of `MacdonaldFlowLatticeFormula` now list every public
  declaration of the module.
- **References.** `Geo.kEval` is corrected to `UnionCorr.kEval`.
  Citations of the wall restrictions now name §3 of the
  [construction record](construction_record.md). The source of
  `Gr36.Resolution.grusonSamWeyman2013_sec_6_3_minimal_resolution` was
  checked against arXiv:1203.2575v2, §6.3, pp. 30–31.

**Verification.** After removing comments, the code of all 112 changed
files is identical to the code before the review.
`~/.elan/bin/lake build` passed all 10,449 jobs. Every backticked Lean
name in the comments of the 114 files resolves to a declaration in the
built environment, apart from module names, namespaces, private lemmas,
names of script functions, dot notation such as `A.coneK` and
mathematical expressions written in backticks. `#sorry_deps` finds no admissions for
`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity`,
`MacdonaldFlow.Cone.Presentation.changeAmbient`,
`MacdonaldFlow.Wall.latticeSum_factorization`,
`SymFun.macdonald1995_vi_eq_4_7_exists_unique` and
`MacdonaldFlow.clearedNumerator_eq_shiftNumerator`. The only admissions
of `MacdonaldFlow.Wall.coneK_factorization` and
`MacdonaldFlow.corrRestrK_eq_flowPairing_div` are the two Haiman
theorems. `scripts/audit.sh`, `tools/check_layers.sh` and
`python3 scripts/sorry_report.py --strict` passed.

## Hook length and corrections on 14 December 2026

**Written proof.** [Section 7 of the hook resolution](hook_resolution.md#7-shortening-the-complex)
proves that for $\mu=(2,1^{k-2})$, $k\ge2$, nonempty $\nu$ and positive
ordinary Littlewood–Richardson coefficient the union tangent cone is
Cohen–Macaulay. For $n$ growing columns and $N:=|\lambda|$, the minimal
length is $n^2+k$ in $𝒱_1$ and $2N$ in the Hilbert ambient space.
Cancellation can remove labels. In (8) the degree bound is immediate
for $p\ge d$. For $p < d$ the twist $m-p-f$ is positive even for $f>p$.
Keeping the differential forms together and resolving only the exterior
power of $R_0$ gives $d-i\le l-j$ by Serre duality. This proves the
Tor bound for the conormal ring. Sections 4–6 give the extensions,
regular lift and smooth cases needed for the actual cone. This argument
has no Lean formalization.

**Corrections.** The [guide](three_computations.md) and Lean docstrings
now distinguish the written stabilization argument from the two remaining
Lean hypotheses and the question of constructing the maps from flows.
They specify zero throughput after the last block of a word. The notes
distinguish fixed-margin coefficients from the cleared numerator and
physical node substitution from specialization at $t=-q$. Only docstrings
changed in the Lean files and the Python checker.

**Verification.** All commands ran locally.

```sh
lake build
bash scripts/audit.sh
bash tools/check_layers.sh
python3 -B scripts/sorry_report.py --log /private/tmp/FlowLengthCheck.log --out /private/tmp/FlowLengthReport --strict
python3 -B checks/check_flow_tangent_cone.py --size 13
sage -python -B checks/check_flow_hook_resolution.py --columns 5 --size 13
```

The build passed all 10,449 jobs. The audit and layer checks passed.
The strict inventory has 14 cited admissions and three published inputs
with our part. Using `#print axioms` and `#sorry_deps` in
`lake env lean --stdin` with the command from `tools/SorryDeps.lean`
gave no admissions for `MacdonaldFlow.macPair_eq_flowPairing` or
`MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`.
`MacdonaldFlow.Cone.threeEqualities_exists` and
`MacdonaldFlow.Cone.ambientSpaceTheorem_holds` depend only on the two
cited Haiman admissions named above.

The square check verified all 4,624 fibres and the four values after
multiplication by $1+t/q$ in [the one-vertex note, §9](one_vertex_resolution.md#9-the-flow-resolution-conjecture).
The hook run reproduced the 5,795 supported nonempty cases, 12 supported
empty-second-input cases and 884 pointwise comparisons, and verified
the graded numerators for two through five columns. These computations
check the identities in [§8](hook_resolution.md#8-verification-and-scope).
None of these commands checks the length bound. The later
`checks/check_hook_chain_cancellation.py` computes the Tor of the
conormal ring exactly for $n=2,3$ and finds it in homological degrees
0 through $n^2$, as [§7 of the hook resolution](hook_resolution.md#7-shortening-the-complex)
proves. No computation checks the length for
the cone itself. The command block above omits the redirection that
saved the build log read by `scripts/sorry_report.py`. Local checks of
links, heading targets, math delimiters and spacing passed.

## Hook polytope, lattice sum and walls on 14 December 2026

**Lean proofs on `codex/macdonald-flow-polytope`, kept local.** The
[hook comparison](hook_triangulation.md) gives the arguments and the
source labels in Mickler, *Macdonald Littlewood–Richardson coefficients
via congruences*, unpublished manuscript
`hidden_structure_2/wall_factorization.tex`, version of 5 September
2026 (Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`, commit
`340f07f6`). Here k counts the ones in $(2,1^k)$. The new modules in
`StanleyConj/` use prefix `Hook21Flow` and namespace
`MacdonaldFlow.Hook`. They are imported by the umbrella.

- `Polytope`, `Geometry` and `Tangent` give the bounded region,
  orthant times Mickler's cone at zero, unit slice and dimensions.
- `Triangulation`, `Staircase`, `Cancellation`, `Meszaros`, `Series` and
  `Forest` give the integral open-face partition, the sign-reversing
  involution, the component count and Mickler's expansion in the
  Mészáros variables. The name follows Mickler's draft *One
  decomposition and two kernels* (`hidden_structure_2/two_kernels.tex`,
  August 2026). The September manuscript calls them the variables
  $x_e$ (`def:kernel`). These modules include the analytic series
  theorem and a field identity for rational specialization.
- `Charts`, `Wall`, `Pivot` and `Mixed` give the wall coefficient,
  the cleared lattice product of `thm:gwallsub` including intersections,
  the pivot completion and the reference hook product of `def:Un` and
  `eq:UnvsUall`. The manuscript leaves the proof of `thm:gwallsub` as
  TODO, with computer checks for n = 3, …, 6 (`rem:gwallchecks`).
- `Weights`, `Input` and `Pairing` compute both hook words, including the
  column correction at zero through flow. `Cone` identifies the same
  numerator with the monomial times the K-polynomial of the actual
  union tangent cone in the ambient presentation for a nonempty second
  input and positive ordinary Littlewood–Richardson coefficient.

`lake build` passed with 10,466 jobs. Targeted kernel replay passed for
all 17 new modules and the umbrella. `bash scripts/audit.sh` and
`bash tools/check_layers.sh` passed. The strict run of
`python3 -B scripts/sorry_report.py --strict` on the saved build log reported the existing 14 cited and
three mixed admissions, with no new or unclassified admission.
`python3 -B checks/check_hook_triangulation.py` reproduced the counts
in [§7](hook_triangulation.md#7-exact-finite-check).
Local checks of relative links, math delimiters, braces, inline lengths
and display spacing passed.

The 33 declaration checks below used `#print axioms` and `#sorry_deps`.
The only result with a transitive admission was `exists_presentation_faces`,
through the cited inputs
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`. The 32 other results
use only `propext`, `Classical.choice` and `Quot.sound`.

```sh
{
  sed '/^-- congruences.tex/,$d' tools/SorryDeps.lean
  for name in \
    mem_polytope_assemble \
    mem_flows_assemble \
    positive_tangent \
    region_affine_dimension \
    mickler2026_rootPolytope_dimension \
    mickler2026_cone_dimension \
    Triangulation.mickler2026_open_face_lattice_partition \
    staircase \
    Triangulation.repeated_sum_zero \
    Triangulation.sum_eq_faces \
    Triangulation.bounded_eq_faces \
    Triangulation.mickler2026_triangulation_expansion \
    Triangulation.mickler2026_master_sum \
    Triangulation.mickler2026_triangulation_hasSum \
    Triangulation.mickler2026_lattice_factor_expansion \
    Triangulation.mickler2026_wall_factorization \
    mickler2026_lattice_wall_factorization \
    input_hook \
    signedWeight_hook \
    growing_eq_lr_add_one \
    macPair_eq_faces \
    macPair_eq_latticeFactor \
    pivot_dictionary \
    macPair_eq_active \
    faceNumerator_eq_cleared \
    exists_presentation_faces \
    Triangulation.mickler2026_face_independent \
    Triangulation.mickler2026_face_components \
    Triangulation.mickler2026_master_eq_forest_sum \
    Triangulation.mickler2026_lattice_sum_eq_forest_sum \
    mickler2026_mixed_lattice_product \
    macPair_eq_mixed_active \
    bounded_hook_wall
  do
    printf '#print axioms MacdonaldFlow.Hook.%s\n#sorry_deps MacdonaldFlow.Hook.%s\n' "$name" "$name"
  done
} | lake env lean --stdin

export PATH=$HOME/.elan/bin:$PATH
export LEAN_NUM_THREADS=1
export LEAN_PATH=$(lake env printenv LEAN_PATH)
for module in StanleyConj/Hook21Flow*.lean StanleyConj.lean; do
  mod=${module%.lean}
  REPLAY_MODULE=${mod/\//.} lean -j1 scripts/Replay.lean || exit 1
  echo "replay $mod passed"
done
```

## Cancellation in the hook resolution on 14 December 2026

**Branch and inputs.** Local work on `codex/macdonald-flow-polytope`
after `b08898b`. The new [proof note](hook_chain_cancellation.md)
uses the repeated-edge matching of the
[hook comparison](hook_triangulation.md) and the written
[hook resolution](hook_resolution.md). The latter and the
[one-vertex resolution](one_vertex_resolution.md) are the inputs
for the differential and geometry.

**Result.** For triangulations with a maximizing cost, including every
staircase triangulation, the matched pairs of generators in the
conormal resolution split off simultaneously. A maximizing cost is the
form of regularity defined in
[§2 of the note](hook_chain_cancellation.md#2-why-all-chosen-entries-can-be-used-at-once).
The proof applies to all supported hooks by the two extensions, the
three-column regular section and the smooth constructions. It applies
to the original form labels, with the strict-degree corrections
treated separately. Simple deletion fails already at three columns.
The comparison with physical Stanley diagrams still requires the
exterior factor, observer factor and residual unit.

**Lean scope.** `StanleyConj/Hook21FlowMatching.lean` proves
invertibility from the support and unit conditions and verifies
the cost for the staircase. `StanleyConj/Hook21FlowRetraction.lean`
proves the corrected square-zero identity and homotopy retraction on
the total module. `Hook21FlowStaircase` now exposes
`MacdonaldFlow.Hook.entries_of_prefix` for reuse. The umbrella imports
both new modules. The geometric verification of the matrix hypotheses
for the conormal complex and the application to the actual union cone
are written proofs.

**Checks.** `lake build` passed with 10,468 jobs. Kernel replay passed
for the three affected modules and the umbrella. `bash scripts/audit.sh`,
`bash tools/check_layers.sh` and `python3 -B scripts/sorry_report.py --strict`
on the saved build log passed with no new admission. The declarations
below have only `propext`, `Classical.choice` and `Quot.sound` and no
transitive admissions. The proof does not use Claim K.

```sh
{
  sed '/^-- congruences.tex/,$d' tools/SorryDeps.lean
  for name in \
    staircase_maximizes \
    Upper.deletes \
    Triangulation.Maximizes.strict \
    Triangulation.Maximizes.matched_det \
    Triangulation.Maximizes.matched_isUnit \
    Cancellation.reduced_apply \
    Cancellation.retract \
    Triangulation.Maximizes.matched_retraction
  do
    printf '#print axioms MacdonaldFlow.Hook.%s\n#sorry_deps MacdonaldFlow.Hook.%s\n' "$name" "$name"
  done
} | lake env lean --stdin
```

`python3 -B checks/check_hook_chain_cancellation.py` tested every
feasible total and form degree at two and three columns over the
rationals. In the conormal complex the 40 and 112,052 cancellations
preserved all homology ranks. The three-column check also verified
the correction of [§5](hook_chain_cancellation.md#5-why-deleting-rows-and-columns-fails).
At four and five columns the check used face counts only.

**Next step.** For triangulations without a maximizing cost, test
invertibility of the matched blocks by total margins and form degree.
For the staircase, determine which further cancellations explain
the gap between the retained generators and minimal Tor.

## Documentation of the hook modules on 14 December 2026

The docstrings of the 19 `Hook21Flow*` modules and the notes of
`185642a`, `b08898b` and `07dd1d7` were read against the Lean statements
and against `wall_factorization.tex` at blob `01e14a87…`. Only comments,
docstrings and notes changed.

- **Statements.** Each docstring states the claim of its Lean statement
  with its hypotheses. The pairing theorems now list the Macdonald
  family, $\nu\subseteq\lambda$ and $|\lambda|=|\nu|+k+2$. At the wall
  $M_b=1$ the left side of `mickler2026_lattice_wall_factorization` is
  the bounded sum with weight $\Sigma_n$, which equals $\Delta\cdot𝔤_n$
  off the walls. `Hook21FlowCone` names its two Haiman admissions.
- **Definitions that differ from the manuscript.** Lean's
  `Triangulation` consists of hereditary faces with unique nonnegative
  coordinates. It replaces `def:triangulation`, and Lean does not prove
  the translation. Lean defines the wall residue $R_b$ as a coefficient
  of a face polynomial instead of a limit. Both proofs are ours.
- **Attribution.** The manuscript leaves the proof of `thm:gwallsub`
  as TODO, with computer checks for $n=3,\dots,6$ (`rem:gwallchecks`).
  The proof in Lean is ours. The root polytope of $K_{n,n}$ is credited
  to Kálmán and Postnikov (Proc. LMS 114 (2017)), as in the manuscript.
  The name "Mészáros variables" follows Mickler's draft
  `two_kernels.tex` (August 2026), which relates them to the subdivision
  algebra of Mészáros (Trans. Amer. Math. Soc. 363 (2011)) with parameter
  η. The September manuscript calls them the variables $x_e$
  (`def:kernel`). The manuscript's
  `def:Un` is called the reference hook product $\mathsf U_n$.
- **Notes.** In `hook_triangulation.md` the nodes use the column
  lengths $`\lambda'_{a_j+1}`$ and $`\nu'_{a_j+1}`$, as in `Xnode` and `Znode`.
  The n = 3 step of [§7 of the hook resolution](hook_resolution.md#7-shortening-the-complex)
  now bounds projective dimension from the exact sequences (10) of the
  one-vertex note. The two-term complexes are called identity pairs
  throughout, as in the namespace `MacdonaldFlow.FreeTerms.Pair`
  (for example `MacdonaldFlow.FreeTerms.Pair.resolution`).

The names `mickler2026_*` are unchanged pending Ryan's decision. They
lack the manuscript label that AGENTS.md asks for, and
`mickler2026_rootPolytope_*` names a result of Kálmán and Postnikov.

## Jack degeneration on 14 December 2026

At Ryan's request, the Jack half of the polytope comparison was
formalized in the new module
[`Hook21FlowJack`](../../../StanleyConj/Hook21FlowJack.lean), imported by
the umbrella `StanleyConj.lean`.

- `MacdonaldFlow.Hook.Triangulation.jackFaceSum_eq`: the cleared Jack
  face sum $J_D$ at the rank-one Jack hooks $t_{ij}=z_i+x_j$ is the same
  for every triangulation D.
- `MacdonaldFlow.Hook.Triangulation.jack_wall_factorization`: if
  $t_b=0$, then $J_D$ is the product of −β, the lower hooks $t_e-\beta$
  at the other boxes of the double star $W_b$ and the upper hooks $t_e$
  outside $W_b$. This is the Jack form of `thm:gwallsub`.
- `MacdonaldFlow.Hook.jackFaceSum_eq_latticeFactor` and
  `MacdonaldFlow.Hook.one_add_jackVariable`: $J_D$ is $\prod_e t_e$
  times the Jack lattice factor, `def:gfrak` at η = 0 in the variables
  $x^J_e=-\beta/t_e$ of the volume case of `def:kernel`.
- `MacdonaldFlow.Hook.Triangulation.jack_meszaros_wall_factorization`:
  if β ≠ 0, $t_b=0$ and $t_e\ne0$ for e ≠ b, the coefficient of $x^J_b$
  in the Jack lattice factor is the product of $1+x^J_e$ over the other
  boxes of the double star of b. This is the Jack form of
  `thm:wallfacttri`.
- `MacdonaldFlow.Hook.Triangulation.jackTreeSum_eq` and
  `MacdonaldFlow.Hook.Triangulation.jackVolumeSum_eq`: over an infinite
  field, each coefficient of $J_D$ in β, and the volume sum $\phi_n^D$
  of `thm:volume` for a triangulation, are the same for every
  triangulation.
- `MacdonaldFlow.Hook.Triangulation.faceCount_eq`, in the new module
  [`Hook21FlowFaceCounts`](../../../StanleyConj/Hook21FlowFaceCounts.lean):
  for all v and j, the number of faces with j boxes and #V(G) = v is the
  same for every triangulation. The proof compares coefficients in the
  Bernstein basis.

Both theorems are proved for every field, by taking the coefficient of
$\varepsilon^{n^2}$ in `Triangulation.bounded_eq_faces` and
`cleared_wall` for $Z_i=1-z_i\varepsilon$, $X_j=(1+x_j\varepsilon)^{-1}$
and $B=1+\beta\varepsilon$ over Laurent series. The next section
formalizes the volume integrals of `thm:volume`.

The module docstrings of `Hook21FlowPolytope`, `Tangent`,
`Triangulation`, `Forest`, `Staircase` and `Meszaros`, and §1 of
[the hook comparison](hook_triangulation.md#1-which-polytope-occurs), now
cite Kálmán and Postnikov (Proc. Lond. Math. Soc. 114 (2017)) by
statement, in the numbering of arXiv:1602.04449v1, checked against the
arXiv HTML on 14 December 2026: Definition 3.1, Example 3.2, the forest
correspondence of §3, Lemma 3.3, Lemma 3.4, Proposition 3.6, Theorem
3.10, Theorem 5.1 and Theorem 1.1. Ryan decided to keep the names
`mickler2026_*` without manuscript labels.

**Verification.**

- `~/.elan/bin/lake build`: "Build completed successfully (10470 jobs)",
  with no warnings in `Hook21FlowJack` or `Hook21FlowFaceCounts`.
- `bash scripts/audit.sh`: exit 0. `bash tools/check_layers.sh`:
  "family files: 211, general files: 603, offending imports: 0".
- `python3 scripts/sorry_report.py --strict`: "17 declarations with
  sorry: 14 cited, 3 published with our part, 0 ours, 0 unclassified".
- The output of `scripts/Highlights.lean` matches
  `scripts/highlights.expected`.
- Kernel replay with `scripts/Replay.lean` of
  `StanleyConj.Hook21FlowJack` (job 0 of `python3 scripts/replay.py 0 8`)
  and `StanleyConj.Hook21FlowFaceCounts` (job 4): exit 0 for both.
- `#print axioms` for the results above: `propext`, `Classical.choice`
  and `Quot.sound` only.

The guide `HIGHLIGHTS.md` has a new section, *The hook flow polytope*,
after *Geometric symmetries*. It describes the two directions that the
matrix of hooks led to, the root polytope after Kálmán and Postnikov,
the Macdonald results and the Jack degeneration. A three-way merge of
`HIGHLIGHTS.md` with `origin/main` at `72e6502` (`git merge-file`
against the merge base `0a9672a`) has no conflicts.
`scripts/check_markdown_math.py` reads a pushed commit and has not run.

**Next step.** Take the Jack limit of `macPair_eq_faces` with
`JackLimit.macPair_limit` to write the Jack pairing of the hook family
as a Jack face sum at the physical Jack hooks.

## Volume theorem and subdivision relations on 14 December 2026

Ryan asked for the subdivision-algebra relations and the volume theorem.
Two new modules prove them without admissions.

- [`Hook21FlowSubdivisionAlgebra`](../../../StanleyConj/Hook21FlowSubdivisionAlgebra.lean):
  `MacdonaldFlow.Hook.mickler2026_laplace_four_term_iff` (`eq:fourterm`
  of the draft *One decomposition and two kernels*, commit `7c8c884`),
  `mickler2026_jack_triangle_relation` and
  `mickler2026_jack_four_term_relation` (`eq:mezb`, `eq:mez`), and
  `mickler2026_lattice_triangle_relation` and
  `mickler2026_lattice_four_term_relation` (`eq:mezbeta`, `eq:mezeta`).
  The deformed triangle relation is Mészáros's subdivision-algebra
  relation with parameter η, as the draft's §`sec:literature` states;
  that identification was not checked against Mészáros's papers.
- [`Hook21FlowVolume`](../../../StanleyConj/Hook21FlowVolume.lean):
  `MacdonaldFlow.Hook.Triangulation.integral_of_boundary` (the faces of
  a triangulation are unimodular, the signed form of Kálmán–Postnikov
  Lemma 3.3), `map_volume_eq_of_integral` (an integral linear
  equivalence with integral inverse preserves Lebesgue measure),
  `hookVolume`, `doubleStar_lattice` and `hookVolume_cube` (the
  normalized volume, defined through the double star at (0,0)),
  `Triangulation.map_rootMap_eq` (every face with 2n − 1 boxes gives the
  normalized volume), `Triangulation.mickler2026_open_cell_integral`
  (`lem:evalvol`), `Triangulation.hookVolume_openCell` (smaller faces
  have volume zero), `Triangulation.hookCone_eq` and
  `Triangulation.openCell_pairwiseDisjoint` (the open cells partition
  the cone), `Triangulation.mickler2026_cone_integral` and
  `Triangulation.mickler2026_volume_expansion` (`thm:volume` for a
  triangulation, for n > 0 and real hooks $t_e>0$).

The volume theorem covers triangulations only, where every sign $s_F$
is 1. The manuscript's signed fractional subdivision is not formalized.
Lean defines the normalized volume through the double star and proves
that the double star coordinates are a lattice chart and that the image
of the unit cube has volume one. The statement that this image is a
fundamental domain of the lattice is not formalized.

**Verification.**

- `~/.elan/bin/lake build`: "Build completed successfully (10472 jobs)".
- `bash scripts/audit.sh`: exit 0, "No absolute local paths".
  `bash tools/check_layers.sh`: "family files: 213, general files: 603,
  offending imports: 0".
- `python3 scripts/sorry_report.py --strict`: "17 declarations with
  sorry: 14 cited, 3 published with our part, 0 ours, 0 unclassified".
- The output of `scripts/Highlights.lean` matches
  `scripts/highlights.expected`.
- Kernel replay with `scripts/Replay.lean` of
  `StanleyConj.Hook21FlowSubdivisionAlgebra` (job 2 of
  `python3 scripts/replay.py 2 8`) and `StanleyConj.Hook21FlowVolume`
  (job 5): exit 0 for both.
- `#print axioms` for the fourteen main results of the two modules:
  `propext`, `Classical.choice` and `Quot.sound` only.

The guide section *The hook flow polytope* now states the relations and
the volume theorem and has two new rows in its table. The local math
lint of the changed Markdown reports nothing, the link check finds 2050
links and no problems, and a three-way merge of `HIGHLIGHTS.md` with
`origin/main` at `72e6502` has no conflicts.

**Next step.** The lattice evaluation on an open face, `lem:trievallat`
(cf. `lem:evallat`), was already proved as
`Triangulation.mickler2026_open_face_kernel` in `Hook21FlowSeries`, so
both evaluations of the manuscript are now formalized for
triangulations. The remaining Jack item is the Jack limit of
`macPair_eq_faces`.

### Equivariant Macdonald coefficient for every triple

**16 December 2026.** The [equivariant coefficient note](../../geometric_symmetries/equivariant_macdonald.md)
records the Lean definition, the signed monomial and proof dependencies.
On `codex/macdonald-flow-polytope` the new modules are
`GenGeometricWeylK`, `UnionMacEquivariantCone` and `UnionMacEquivariant`.
They give the comparison in the actual tangent space, geometric
Weyl invariance with repeated weights, and physical specialization
for all triples. The latter uses exactly Haiman's Theorems 1 and 2
through `UnionCorr.unionMacAll`. With Claim K explicit it has no
admissions. The Weyl and ambient results have none.

`lake build`, kernel replay of the three modules, `tools/check_layers.sh`
and `python3 scripts/sorry_report.py --strict` on the saved build log
passed. `#print axioms` and `#sorry_deps` checked the dependency split.

### The full stabilizer class and restriction

**16 December 2026.** On `codex/macdonald-flow-polytope` the fifteen
`UnionMacTor` modules prove the [representation ring interpretation](../../geometric_symmetries/equivariant_macdonald.md#2-the-class-before-choosing-a-torus).
In `UnionCorr.ConeTor`, the finite-dimensional algebraic representations
`torRepresentation` give the class `torEuler`. Theorems
`restrict_geometricKCharacter` and `restrict_macdonaldClass` identify
the integral restriction and the restriction multiplied by the signed
monomial for all triples. The proof
uses an explicit equivariant free resolution of the residue field.
It works for every compatible diagonal subgroup, without a maximality
hypothesis or Claim K.

`lake build` passed all 10,486 jobs. Kernel replay with
`scripts/Replay.lean` passed for each of the fifteen new modules.
`tools/check_layers.sh` found no offending imports and
`python3 scripts/sorry_report.py --strict` on the build log found
no unclassified declarations. Checks with `#print axioms` and
`#sorry_deps` found no admissions in any of the 23 checked declarations,
including the resolution, algebraicity and restriction theorems.
The open marked Schubert construction would require actual graded
spaces realizing the refined coefficients. The result here gives
an alternating class.

## Blockers and pending checks

- The four-column calculation is paused at Ryan's request
  (13 December 2026).
- Kernel replay was run locally for each new module and, at two earlier
  stages, for the first of the eight shards. On PR #41 at `7c4527b`, CI
  ran all eight kernel replay jobs, and each passed.
- Some citations in the docstrings have not been checked against their
  sources: Stanley, *Enumerative Combinatorics*, §4.6.2, p. 569
  (`IntegralCirculation`); Fulkerson (1959), pp. 445–446, cited through
  a secondary note (`MacdonaldFlowPolytope`); the page numbers of
  Macdonald, Chapter VI (`MacVerticalPieriCell`, `MacHPieri`); the
  published version of Gruson–Sam–Weyman in *Commutative Algebra*
  (Springer, 2013), pp. 419–469; Gangopadhyay–Rasul–Sebastian,
  arXiv:2209.09003v2, Theorem 3.8 (`MacdonaldFlowGeneratorFramedBound`);
  and the equation numbers of the notes on the unpushed branch
  `codex/bdd-circular-lattice` (14 December 2026).

## The flow polytope in the guide on 14 December 2026

At Ryan's request the guide presents the flow polytope of a triple as a
result in its own right. This change was made after PR #41 merged
and was merged as PR #42. `HIGHLIGHTS.md` has a new section,
*The flow polytope of a triple*, after *Stanley's conjectures*, with a
contents entry. It defines $𝒫_{n,R,s}$, states the cut description and
the formula $`G_T=E_s\,𝒩_s(T)`$ for every triple, explains how the
first-column expansion gives the weights, states the ambient theorem
and the flow resolution conjecture, and lists nine declarations. A
paragraph in *How the geometry was found* tells when the polytope was
found, *The hook flow polytope* links to the new section as the case
R = s = 1, and *What remains open or unformalized* lists the flow
resolution conjecture. Section 2 of
[three computations](three_computations.md#2-where-the-polytope-comes-from)
has a new paragraph, *Precedents*, which summarizes the comparison with
earlier formulas in `bdd_flow_precedents.md` (commit `18994f9`). No Lean
changed. On commit `a88b28d`, which has the same guide section,
`python3 scripts/check_markdown_math.py` exits 0 after checking 8804
expressions in 46 files. In GitHub's **Preview** the four changed pages
render all their formulas (935, 188, 95 and 25) with no rendering
errors.

A later PR, from the branch `highlights-flow-pairing`, adds
`MacdonaldFlow.macPair_eq_flowPairing` to `scripts/Highlights.lean`, so
CI checks that the formula for every triple has no admissions. The
output gains four lines, which show the axioms `propext`,
`Classical.choice` and `Quot.sound` and no `sorry` below.
`scripts/highlights.expected` was regenerated from
`lake env lean scripts/Highlights.lean`. No Lean in the library changed.

Before this change, `python3 scripts/check_markdown_math.py 9ae6b52`
reported 44 expressions in 14 files that GitHub rendered differently:
row breaks `\\` at the end of a line in `aligned` and `cases` blocks, and
lines on which an underscore next to a prime or subscript was read as
emphasis. Commit `7c4527b` moves each row break to the start of the next
row and uses the protected inline form on those lines. On `7c4527b` the
check exits 0 after checking 8747 expressions in 46 files. In GitHub's
**Preview** each of the 14 changed pages renders as many formulas as its
source has, 4495 in all, with no rendering errors, and each of the 19
formulas with row breaks has as many rows as its source.

## Next step

Prove [`MacdonaldFlow.Cone.GradedResolutionTheorem`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean)
and [`MacdonaldFlow.Cone.FreeDiagramFormula`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean),
the explicit hypotheses of
[`MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean),
to obtain the general flow resolution by [stabilization](stabilization.md).
The following questions remain open in the other parts of the effort.

- **Hook resolution in Lean.** Realize the labelling in
  [`MacdonaldFlow.Cone.HasFlowResolution`](../../../StanleyConj/MacdonaldFlowCone.lean)
  for the [hook construction](hook_resolution.md) and verify exactness
  for the actual cone ideal.
- **Maps between word complexes.** The algebraic expansion determines
  only a sum of characters, and a resolution of the union tangent cone
  needs maps between the complexes of different words. Vary the
  commuting pair and compare the pushforwards from the flag schemes on
  the transverse slice with the graph of cyclic modules in §7 of the
  [skew module flags note](skew_module_flags.md). The two-chain example
  in §6 of that note shows that nonreduced structure must be kept.
- **Second column of height two.** Find the analogue of the two
  extensions of the hook resolution. Determine the scheme filtration
  before assigning complexes to the two elementary words. A match of
  alternating characters alone does not give the extension maps.
- **Capacity two.** Compute the maps on homology when a mark is removed
  in the capacity-two formula of the
  [survey](flow_polytopes_and_positivity.md), starting with at most
  three columns, and compare them with the maps of a resolution of the
  actual tangent cone.
- **Four tall columns.** If work resumes, decide whether degree four
  requires further minimal generators. Determine the ordinary initial
  ideal at the collision of two roots, including the products with the
  extra scalar. The three-column proof uses dominance of the secant
  parametrization and ordinary homogeneity of the hook equations, which
  need separate arguments in higher rank.
- **Other shapes.** The construction with relative boards needs the
  scheme relations. Recovering them from the bounded flow weights, and
  constructing the prescribed maps without stabilization, are open.
