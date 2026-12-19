# Component twists in the flow formula

**Lean result, 19 December 2026.** For nonempty inputs with positive
Littlewood–Richardson coefficient,
`MacdonaldFlow.Component.exists_component_polytope_sum` constructs
tangent coordinates and one component grading of the union cone.
Its GSG character equals the endpoint times the signed sum over the
original forward lattice points for every Macdonald family. The grading
includes a choice of action on the ambient normal directions. The
theorem does not assert this formula for every lift of the action.

## What Lean proves

All names below are in `MacdonaldFlow.Component`. Import
[MacdonaldFlowSliceTransport](../../../StanleyConj/MacdonaldFlowSliceTransport.lean).
The [theorem and proof](equivariant_polytope_sum.md) define the kernel
and endpoint. The [margin kernel](margin_kernel.md) gives further
written deductions.

- [GapCharacters](../../../StanleyConj/MacdonaldFlowGapCharacters.lean)
  restricts `UnionCorr.equivariantMacPair` to Laurent polynomials over
  the Macdonald field. The base map retains the two plane weights and
  the second map records the exponents of successive component ratios.
  `gap_ext` proves interpolation by independence of characters of the
  monoid of nonnegative gaps. `character_weyl` acts on both maps.
- [ComponentKernel](../../../StanleyConj/MacdonaldFlowComponentKernel.lean)
  uses the existing lattice points and signed weights. It proves
  `numerator_by_margins`, `Inserted.atGap_numerator`, `Inserted.size`
  and `Inserted.not_excessOverlap`.
- [ComponentGaps](../../../StanleyConj/MacdonaldFlowComponentGaps.lean)
  indexes cuts after growing columns with a later growing column
  and no skew edge crossing the cut. `labels_homogeneous` proves
  homogeneity of the framed graph in every component direction.
  `Inserted.graphIdeal` identifies its ideal after translation by
  the library's window reindexing theorem.
- [GapInsertion](../../../StanleyConj/MacdonaldFlowGapInsertion.lean)
  constructs both inserted partitions by extending the same initial
  rows. `inserted_expand` accounts for every growing column.
  `supported_expand` uses the row-addition inequality to preserve
  positivity. `presentation_expand` gives a flow presentation at each gap.
- [ComponentEndpoint](../../../StanleyConj/MacdonaldFlowComponentEndpoint.lean)
  defines the four normal characters by level ranges and weight spaces
  of commuting matrices. `bottom_physical_ne_zero` and `bottom_ne_zero`
  justify division, including at overlaps.
- [SliceComparison](../../../StanleyConj/MacdonaldFlowSliceComparison.lean)
  proves `StableComparison.refined` and `StableComparison.eval`. An
  equivariant isomorphism of quotient rings after adjoining free
  variables and a multiset equality of ambient weights imply the Euler
  comparison. No equality of K-polynomials is assumed.
- [Equivariant](../../../StanleyConj/MacdonaldFlowEquivariant.lean)
  combines the comparison and the physical ambient theorem at each
  inserted diagram. Interpolation first gives `polytope_sum_cleared`.
  Division gives `polytope_sum` and `component_polytope_sum`.
  `polytope_sum_weyl` computes the same expression on the geometric
  Weyl orbit of the pair of maps.
  `restrict_macdonaldClass_polytope_sum` uses the same alternating
  multiplicities of Koszul Tor groups for the restriction of
  `UnionCorr.ConeTor.macdonaldClass` and for the Laurent sum.
  `physical_polytope_sum` and `noGap_polytope_sum` use the ordinary
  endpoint directly.

## Component grading and comparison of rings

The following eight modules construct the action and compare the schemes.
The next section proves both character tests.

- [FramedGrading](../../../StanleyConj/MacdonaldFlowFramedGrading.lean).
  The joint lattice has basis `TBasis ⊕ Gap ν lam`. The restriction
  `plane` retains the physical weights and degree. The projection
  `ratios` records the component characters. A matrix variable has
  the label of its source minus the label of its target. For
  `frame_homogeneous`, successively take homogeneous parts for the
  physical grading and each gap separately. The resulting monomial
  support is exactly the joint weight space. For every insertion,
  `Inserted.frame_transport` identifies the specialized framed
  tangent cone with the translated one by reindexing cells.
- [FrameWindow](../../../StanleyConj/MacdonaldFlowFrameWindow.lean).
  Apply `UnionCorr.WGA.windowGermTCw` with the nested input first.
  The maps in `union_window` compare the union with free frame variables
  to the graph with smooth variables. Those in `inserted_window`
  compare any inserted presentation with the original graph at
  specialized weights.
- [Pivot](../../../StanleyConj/MacdonaldFlowPivot.lean).
  In `cancel_frame`, supplement the union variables by pullbacks of
  selected graph or smooth variables. These form a basis because the
  linear equations of the extended ideal involve no free variables.
  The selected characters restrict to the physical frame character.
  Setting these variables to zero recovers the original union ring.
  Differentiation in the new free variables gives translation directions
  dual to the selected variables.
- [UnionGrading](../../../StanleyConj/MacdonaldFlowUnionGrading.lean).
  For ν contained in λ, matching sizes and `OnUnion μ ν lam`,
  `exists_union_grading` constructs tangent coordinates A and a
  `UnionCorr.ConeGrading A (TBasis ⊕ Gap ν lam)` satisfying `FromWindow`.
  Choose a basis of the ambient linear equations and supplement it by
  pullbacks of homogeneous section generators. The initial choice on
  all linear equations is trivial in the component directions. This
  choice may need to change to realize the prescribed endpoint.
- [FrameSplit](../../../StanleyConj/MacdonaldFlowFrameSplit.lean).
  Project each translation direction to the weight of its dual
  coordinate. The ideal remains stable under the projected derivatives,
  and the identity matrix of pairings is unchanged. Polynomial
  translation gives the inverse maps in `split_section`. Thus
  `FromWindow.split` restores the free factors equivariantly at every
  gap, including when some weights coincide.
- [WindowTransport](../../../StanleyConj/MacdonaldFlowWindowTransport.lean).
  `exists_window_split` supplies the grading and splitting.
  Under Schur support, `WindowSplit.transport_maps` gives graded maps
  inverse modulo the ideals for every gap vector and every inserted
  presentation. Adjoin the selected coordinates and the inserted
  smooth variables on the union side, and the inserted frame and
  original smooth variables on the presentation side. Apply
  `quotient_maps` to get an equivariant quotient isomorphism.
  `NormalLift.split` preserves this result under any change of the
  component weights of coordinates zero in the quotient.
- [JointBalance](../../../StanleyConj/MacdonaldFlowJointBalance.lean).
  `WindowSplit.sliceTransport_of_joint` reduces the whole family of
  comparisons to one joint multiset equality at the original diagram.
  The proof specializes the vertical entries and direct slots by
  reindexing. The inserted smooth character cancels by
  `MacdonaldFlow.Cone.Generators.balance`.
- [NormalAssignment](../../../StanleyConj/MacdonaldFlowNormalAssignment.lean).
  `WindowSplit.exists_jointBalance_iff` gives the exact two tests for
  a lift satisfying that equality in the chosen splitting.
  `WindowSplit.exists_sliceTransport` proves the original transport
  from the tests. `WindowSplit.exists_component_polytope_sum` applies
  it to the GSG coefficient under the usual Macdonald hypotheses.

## Character calculation and slice transport

[Centralizer](../../../StanleyConj/MacdonaldFlowCentralizer.lean)
proves `centralizer_le_mixed`. A nonzero entry of a simultaneous
centralizer matrix propagates along the two shifts to an endpoint.
These endpoints inject into the mixed hooks with the twisted dual
plane weights. Reading the bottom of each vertical chain instead
detects a map into the top part of the target chain.

[ChainCharacter](../../../StanleyConj/MacdonaldFlowChainCharacter.lean)
uses these latter entries in `centralizer_le_vertical`. Thus both
multiset differences defining the nested and orbit corrections are
exact. In each pair of columns, telescope the matrix rectangle along
the longer side. The low levels and the reversed dual levels give
its two boundaries (`trace_levels`). Splitting the direct levels at
the shorter height gives the high and missing corrections
(`direct_levels`).

[PhysicalBalance](../../../StanleyConj/MacdonaldFlowPhysicalBalance.lean)
combines these identities in `WindowSplit.target_eq`. Forgetting the
component weights restores the mixed hooks and the frame character.
The window character identity then gives `WindowSplit.physicalBalance`
for every splitting with ν contained in λ.

[CommutatorRank](../../../StanleyConj/MacdonaldFlowCommutatorRank.lean)
proves `differential_bound`. Pair the linearized commutator with the
transpose of a coefficient matrix by trace. Testing each matrix unit
of the complementary weight shows that an element in the adjoint
kernel commutes with both shifts. The other entries vanish by weight.
This gives the centralizer upper bound on the adjoint kernel and
rank-nullity bounds the dimension of the solution space.

[SelectedDirections](../../../StanleyConj/MacdonaldFlowSelectedDirections.lean)
combines the coefficient functionals from `grading_of_section_selected`
with the free translations. Each joint weight projection still annihilates
the linear equations. The resulting directions satisfy the chart and
commutator equations. This argument uses the basis selection because
counting nonzero variables in an arbitrary presentation can overcount
independent classes.

[SliceTransport](../../../StanleyConj/MacdonaldFlowSliceTransport.lean)
proves `WindowSplit.generatorBound` for a free section with that
selection. The theorem `exists_balanced_split` obtains both character
tests for a single splitting given containment, matching sizes and
membership in the union. Assign the remaining joint weights to the
vanishing coordinates within each physical weight space.
Under Schur support, `exists_sliceTransport` gives the grading and
transport for every gap vector. With nonempty inputs,
`exists_component_polytope_sum` applies the GSG formula above.

## Verification

The final module is `StanleyConj.MacdonaldFlowSliceTransport`.
Run `lake build StanleyConj.MacdonaldFlowSliceTransport` and `lake build`.
To replay the final proof, run

```sh
REPLAY_MODULE=StanleyConj.MacdonaldFlowSliceTransport LEAN_NUM_THREADS=1 lake env lean -j1 scripts/Replay.lean
```

Both builds passed. Kernel replay passed for the six modules from
`MacdonaldFlowCentralizer` through `MacdonaldFlowSliceTransport` listed
above and for `MacdonaldFlowUnionGrading` and `MacdonaldFlowFrameSplit`.
The repository audit, layer check, strict report on the full build log
and Highlights comparison also passed. The inventory has 18 classified
declarations and zero unclassified declarations.

The checks with `#print axioms` and `#sorry_deps` found no transitive
admissions for `WindowSplit.physicalBalance`, `WindowSplit.generatorBound`
or `differential_bound`. The only admission for `exists_balanced_split`
is the existing cited input
`UnionCorr.WGA.gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds`
through the window theorem. This is the chart translation of Gangopadhyay,
Rasul and Sebastian, arXiv:2209.09003v2, Theorem 3.8, documented in
[WGANested](../../../StanleyConj/WGANested.lean).
The two final results `exists_sliceTransport` and
`exists_component_polytope_sum` use that input and the two cited
Haiman results below. There are no new admissions.

For the earlier component formula, `lake build StanleyConj.MacdonaldFlowEquivariant`
and the full `lake build` passed. Kernel replay via `scripts/Replay.lean`
passed for each of the first seven modules. `bash tools/check_layers.sh`
found zero offending imports. `python3 scripts/sorry_report.py --strict`
reported 18 classified declarations, none new. The output of
`lake env lean scripts/Highlights.lean` matched `scripts/highlights.expected`.
Checked the main declarations with `#print axioms` and `#sorry_deps`.

The signed formulas use the library's Claim K. The only transitive
admissions found by `#sorry_deps` on the earlier formulas are the two cited
inputs `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
and `UnionCorr.haiman2001_theorem_2_monomial_fibre`.
The interpolation, Weyl invariance of the character, denominator proof,
kernel specialization, refined comparison and Tor coefficient equality
have none. Existing theorem statements and the proof snapshot are unchanged.

## Five independent cone checks

Run `sage -python -B checks/check_flow_component_twists.py` from the repository root.
The five Laurent polynomial comparisons below passed in Sage 10.9.
The [script](../../../checks/check_flow_component_twists.py) uses the
written local models of the union germ.

## The comparison

Write $u:=t^{-1}$, $β:=qu$, $k:=|μ|$, and $a(μ)$ for the sum of the arms.
Scale the basis cells of each edge-connected component of the skew
module $W:=I_ν/I_λ$ by one character. These scalings commute with both
multiplication matrices. A common scalar has no effect. Write $w_i$ for
the character at growing column i. Twist the nodes by
$`Z_i\mapsto w_i Z_i`$ and $`X_i\mapsto X_i/w_i`$.
The factor for a flow with margins r and c is then

$$ \prod_i w_i^{r_i-c_i}. $$

Take the component action on the transverse slice, the trivial extra
action on the first Hilbert chart and on the nested-pair normal
coordinates C, and extend trivially over the smooth factor. This specifies
one grading. The normal directions to the nested pair vanish on the cone,
so the choice of action there matters for the ambient K-polynomial.
For the slice construction see `git show 98eda0f:notes/bdd_module.md`,
Theorem 1, Proposition 4 and Lemma 7. The module presentation is invariant
under changes of frame, and invariant transverse complements exist by
the weight-space decomposition. The equivariant tangent cone computation
uses the initial forms in these local models.

Let $K_s(w)$ denote the K-polynomial in the flow ambient space of
[the ambient theorem](../../inprogress/macdonald_flow_polytope/ambient_theorem.md),
§3 (6). We tested

$$ 𝒩_s(w)=q^{a(μ)}t^{k(k+1)/2}K_s(w). $$

For the product of Hilbert tangent spaces let $K_V(w)$ denote the
K-polynomial and $D_T$ the signed monomial of Claim K. Write
$`𝖾(U):=\prod_{x\in U}(1-x)`$, counting multiplicity. In these cases
every column has height at least s, so the set of missing levels
$J_s$ is empty. The high-level normals $P_s$ are empty or have only
diagonal weights. The extra zero coordinates are
$`U(w):=β I(w)^*`$, where I is the image of commutation with
horizontal multiplication on the vertical centralizer. Equations (7)
and (8) of the ambient note then give the test

```math
D_T K_V(w)=E_s(T)\,\frac{𝖾(U(1))}{𝖾(U(w))}\,𝒩_s(w).
```

The script computes the physical endpoint $E_s(T)$ separately from
the hooks and column interactions of `f8eca6e:notes/bdd_triple_kernel.md`,
§2 (3)–(4). It computes C by solving the simultaneous centralizer
equations and subtracting its twisted dual from the mixed hooks.
Both the corrected and the unchanged endpoint are checked by cross
multiplication. All denominators cleared in the comparison are nonzero.

| μ | ν | λ | Components | Terms in K_s | Terms in K_V | Unchanged endpoint works |
|---|---|---|---|---:|---:|---|
| (3) | (2,1) | (3,2,1) | three cells | 708 | 708 | yes |
| (3) | (1) | (3,1) | horizontal domino and cell | 316 | 100 | no |
| (3,1) | (2,1) | (4,2,1) | horizontal domino and two cells | 6370 | 1534 | no |
| (2,2) | (2,2) | (3,3,1,1) | vertical lengths 2,2 | 337 | 743 | yes |
| (2,2,1) | (1,1) | (2,2,1,1,1) | vertical lengths 3,2 | 464 | 564 | yes |

All five ambient differences and all five corrected differences are
zero. In the second row, with twist w on the domino, the four weights
of $U(w)$ are $u, q^{-1}u^2/w, q^2w, qu$. This gives a concrete
failure of the unchanged endpoint for the specified action on C.
These tests concern component scalings. Separate column scalings need
not fix a horizontal adjacency.

## Independent calculations

**Flow side.** Use the weights of `fd31fdf:notes/bdd_kernel_flows.md`,
§1 (1)–(2), clearing the block denominator $2(1-z)^2(1+z)$ with
$z:=1/β$. For first input (3) or (3,1) let m be its height. The
first-column recursion of `8ee4644:notes/bdd_first_column.md`, §2 (3),
for remainder (2) has one nonempty skip with coefficient $q^2-1$.
The dual input, after extracting the common scalar
$`(q^2-1)(q-1)\prod_{i=1}^{m-1}(t^i-1)`$, is

$$ (q^2t^m-1)e_2-(qt^{m+1}-1)e_1+t^{m+2}-1. $$

Count direct masks by their margins. For each feasible total margin,
subtract the mask and split each remaining boundary amount between
the two vertices. Conservation fixes the internal flow. Grouping by
separately sorted residual margins is valid by source and sink permutation
symmetry. For the last two inputs use the four terms of §5 (13) at
`fd31fdf`, including the common scalar. The two-level enumeration
uses all 194,878 flows of the two-column network, keeping both source
totals for the unequal heights.

**Row input.** In the chart with basis $1,x,x^2$, the cyclic graph has
horizontal matrix A arbitrary, vertical matrix $B=g(A)$ with g of degree
less than three, and monic polynomial equal to the characteristic
polynomial of A. This graph is smooth and the distinct-spectrum locus
is dense. In the transverse commuting slice the linear equations have
weights $q,q^2,q^3$ and $`u\,\mathrm{End}_x(W)`$. In the flow ambient
the latter list becomes $`u\,\mathrm{End}(W)`$ by restoring the dual
orbit directions.

**Input (3,1).** Exchange the axes. The transposed input is (2,1,1)
with three vertical chains of heights 2,1,1. By the local calculation in
[the hook resolution](../../inprogress/macdonald_flow_polytope/hook_resolution.md),
§§1, 2 and 5, the cone in the transposed ambient has the Plücker
cone of Gr(3,6) and linear normal weights $u,q,q^2$, up to smooth
factors. Returning to the slice restores a high level of weight u.
The script verifies all 35 incomparable quadratic straightenings
and computes the Plücker numerator by a sum over chains in the poset
of triples. The initial pivot has weight $u^2/q^2$. Replacing target
j by source i multiplies it by the weight of the bottom-to-top
coefficient divided by the pivot. In original coordinates the restored
high level plus the dual orbit directions have character
$`u\,\mathrm{End}(W)`$ less the nine bottom-to-top coefficients.
The script also verifies the ambient change with the orbit computed
directly from the chain maps.

**Two-column inputs.** Use `bdf12e8:notes/bdd_two_column_germ.md`,
Theorems 1 and 4. In its notation the potential is
$`\lambda_P(\det M/V)`$ for a two by two matrix over the length-two
algebra. The pairing $`\lambda_P(ab)`$ is perfect. On the open set
where V is a unit, exchange M with its cotangent variable A using
this pairing and the trace. Then $`A=\mathrm{adj}(M)/V`$, hence
$`M=V\,\mathrm{adj}(A)`$. The partially transformed potential is
$`-\lambda_P(V\det A)`$. The change of cotangent basis depends on
P and changes its conjugate variables by terms at least quadratic.
The transformed graph extends polynomially across V noninvertible,
so it is the closure. Its potential has order at least three at zero.
The linear normals are the entries of M, the conjugates of P and V,
and the eliminated coefficients of the monic remainder polynomial.
Their weights are computed from §5 of that note. In the unequal
case one extra high level of weight q belongs to the original ambient.

## General component formula

[The theorem and proof](equivariant_polytope_sum.md) use x for a
forward lattice point and give the endpoint, kernel and signed weights.
Both Sage scripts passed again on 19 December 2026. This note
and its checks are independent of the facets and codegree PR.

[The margin kernel](margin_kernel.md) gives a written argument for the
component identity by gap interpolation, the two Newton polytopes and
the exposed coefficients. It uses the written ambient theorem including
its geometric inputs. The additional file
[check_flow_margin_kernel.py](../../../checks/check_flow_margin_kernel.py)
passed on all three diagrams with first input (2,2) using
`sage -python -B checks/check_flow_margin_kernel.py`. These checks
recover the slice by division. An independent singular cone computation
for the L and singleton would test the identification directly.
The component action on C is trivial. The normal assignment realizes
this choice in the ambient lift.

## Hook specialization

Take the first input $μ=(2,1^k)$ and suppose $λ/ν$ is a vertical
strip of size $k+2$ in $n ≥ 3$ columns (`Zeta.LShaped`).
`MacdonaldFlow.Hook.exists_equivariant_mixed_active` gives one
grading of the union tangent cone with physical restriction equal to the
plane grading and with slice transport. For every triangulation D, its
component character satisfies

```math
u(M)\,K_T = E\,H_k\,(q/t)^{n-1}\,A_D(M).
```

Here E is [the general endpoint](equivariant_polytope_sum.md)
(`Component.endpoint`) and $`H_k=(q-1)\prod_{i=1}^k(t^i-1)`$.
Mickler's box variables specialize as follows. Write $b_i$ for the
zero-based column index, $V_i$ and $L_i$ for its lengths in ν and λ,
and $a_i$ for the indicator vector of the gaps to its left. Write χ
for the gap characters.

```math
ζ_{ij}=M_{ij}=Z_i X_j χ^{a_i-a_j},
\qquad Z_i=\frac{q^{b_i+1}}{t^{V_i+1}},
\qquad X_j=\frac{t^{L_j}}{q^{b_j}}.
```

For a lattice point x with margins m, choose any integral table T
with boundary m. The kernel is

```math
K(x,χ)=\prod_{i,j} ζ_{ij}^{T_{ij}}.
```

Indeed, collecting powers of the twisted row and column nodes leaves
only the row and column sums. `kernel_eq_chart` allows negative entries
when the margins lie in the cone. Taking T supported on any spanning
tree gives the chart formula and proves independence of the tree.

Set $B=t/q$, $η=1-B$ and $p=q^2t^k$. The mixed unit u converts the
all-upper product to the mixed reference product U. In the rational
master sum, v(G) counts the occupied vertices of a face G.

```math
\begin{aligned}
u(M)&=\frac{(-1)^{\binom{n}{2}}}{\prod_{i < j}M_{ij}},
& U&=u(M)\prod_{i,j}(1-M_{ij}),\\
Φ_D&=\sum_{G\in D}η^{v(G)-|G|}\prod_{e\in G}\frac{η M_e}{1-M_e},
& g_D&=\frac{Φ_D-B^n}{η}.
\end{aligned}
```

The empty face contributes 1. The pivot completion gives the active factor

```math
A_D(M)=-U\left[g_D(1-Bp)+B^n(1-p)-(B^n+B^{n-1})(1-Bp)\right].
```

The two hook words give the bounded numerator. The triangulation
expansion and pivot identity give `numerator_eq_mixed_active`.
Here `vertical_regular` excludes a unit box weight by setting the gap
characters to 1 and applying the vertical strip condition. Substituting
in `Component.exists_component_polytope_sum` proves the character
identity. For any Schur-supported hook with nonempty ν,
`exists_equivariant_faces` gives the cleared face sum even on a wall.

This comparison is in the fraction field of component characters.
It uses the rational expression for the master sum. It does not require
analytic convergence or identify the GSG endpoint separately with the
exterior factor, observer factor and residual unit of a physical diagram.

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via
congruences*, `hidden_structure_2/wall_factorization.tex`, 5 September 2026,
blob `01e14a87271fab179fea2e302f5acce9b64ee76a`, `lem:Miszeta`,
`def:trichartkernel`, `lem:trichartindep`, `def:master`, `def:gfrak`,
`eq:UnvsUall` and `eq:stanleydef`. The comparison with the component
grading is ours. The Lean proofs are in
[Hook21FlowEquivariant](../../../StanleyConj/Hook21FlowEquivariant.lean)
and [Hook21FlowComponentFormula](../../../StanleyConj/Hook21FlowComponentFormula.lean)
in namespace `MacdonaldFlow.Hook`.

The targeted and full Lake builds and kernel replay of both hook modules
passed. The layer check, audit, strict admission inventory and Highlights
snapshot comparison passed. Both `#print axioms` and `#sorry_deps` show
no admissions for `kernel_eq_chart`, `vertical_regular` or
`numerator_eq_mixed_active`. Both existence results use exactly the three
cited inputs listed above for `exists_component_polytope_sum`.
