# Component twists in the flow formula

**Lean status, 19 December 2026.** Branch `codex/component-flow-gsg`
from `c20a00a`. The goal is to prove the [component formula](equivariant_polytope_sum.md)
for the equivariant Macdonald coefficient of the geometric symmetry
group (GSG). The theorem for nontrivial component ratios is conditional
on `MacdonaldFlow.Component.SliceTransport`. The physical specialization
and the case with no separating cut need no transport. No new admissions.

## What Lean proves

All names below are in `MacdonaldFlow.Component`. Import
[MacdonaldFlowEquivariant](../../../StanleyConj/MacdonaldFlowEquivariant.lean).
This effort owns these seven new modules, this folder and the two
scripts linked below. Shared changes are the umbrella imports, the
notes index and the guide's equivariant Macdonald section.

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

## Remaining geometric step

Construct a compatible `UnionCorr.ConeGrading` and lattice projection
and prove `SliceTransport` for them. At each canonical insertion this
requires a graded isomorphism after adjoining free variables, with the
ambient lists balanced by J + U and C + P. The written proof uses a
common transverse slice. The existing `UnionCorr.WGA.windowGermTCw`
gives a stable isomorphism for the plane and degree grading. It does
not supply the extra component action on tangent coordinates or its
compatibility with the chosen nested normals. The next step is to
transport the framed graph grading through the transverse decomposition,
separating the free coordinates and the equations of the nested pair.
The construction of the component labels and the identification of the
framed ideals are available independently of this open step.

## Verification

On 19 December 2026, `lake build StanleyConj.MacdonaldFlowEquivariant`
and the full `lake build` passed. Kernel replay via `scripts/Replay.lean`
passed for each of the seven new modules. `bash tools/check_layers.sh`
found zero offending imports. `python3 scripts/sorry_report.py --strict`
reported 18 classified declarations, none new. The output of
`lake env lean scripts/Highlights.lean` matched `scripts/highlights.expected`.
Checked the main declarations with `#print axioms` and `#sorry_deps`.

The signed formulas use the library's Claim K. The only transitive
admissions found by `#sorry_deps` on the main formulas are the two cited
inputs `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
and `UnionCorr.haiman2001_theorem_2_monomial_fibre`.
The interpolation, Weyl invariance of the character, denominator proof,
kernel specialization, refined comparison and Tor coefficient equality
have none. No existing declaration or proof snapshot was changed.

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
[the ambient theorem](../macdonald_flow_polytope/ambient_theorem.md),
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
[the hook resolution](../macdonald_flow_polytope/hook_resolution.md),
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
The extension of the component action to C is still a choice.
