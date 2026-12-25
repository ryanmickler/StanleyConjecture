# Affine calculations for the K-theoretic Grojnowski union theorem

The [main note](k_theoretic_union_theorem.md) states the theorem, identifies the two
admitted theorems of Haiman and follows the Lean proof from the local calculation to
multiplicativity. This note records the intermediate results, their hypotheses and their
references. The manuscript is `union_correspondence_note.tex`, Appendices C and F, commit
`a0b4982` (9 December 2026).

Theorem F.1 of that note proves that the kernel of the restriction functor from $H_N$ to
$H_r\times H_s$ is the structure sheaf of the union correspondence. Its proof has seven
steps, and the Lean proof uses local versions of them. The sections below refer to the
steps by number.

| Step of Theorem F.1 | What it proves |
| --- | --- |
| 1. Derived fibres | The derived fibre of the kernel at $(I_1,I_2,I)$ is dual to the $S_r\times S_s$-invariant Ext groups from the fibre of the ordered cover over $I$ to the product of the fibres over $I_1$ and $I_2$. The kernel is locally a complex of free modules of length at most $2N$. |
| 2. Support | These groups vanish unless the cycle of $I$ is the sum of the cycles of $I_1$ and $I_2$. By Briançon's theorem this locus has dimension $2N$, and its part where the two supports meet has dimension at most $2N-1$. |
| 3. Cohen–Macaulay | By the acyclicity lemma of Peskine and Szpiro the complex is a sheaf, and by the Auslander–Buchsbaum formula it is Cohen–Macaulay with support of pure dimension $2N$. |
| 4. Fibres | An equivariant homomorphism between the two fibre algebras is determined by the image of 1. The fibre of the kernel is one-dimensional when the product of the input fibres lies in the output fibre and zero otherwise, so the kernel is a quotient of the structure sheaf. |
| 5. Support is the union correspondence | Where the input supports are disjoint, the containment of fibres holds exactly when $I=I_1\cap I_2$. With Step 3 the support is the union correspondence. |
| 6. Reducedness | At reduced points the kernel is the structure sheaf of a graph, and the Cohen–Macaulay property excludes embedded components. |
| 7. A generator | The section 1 vanishes nowhere on the union correspondence, so the kernel is its structure sheaf. |

| Question | Section |
| --- | --- |
| When can the ordered family be split over a base ring? | [Ordered charts](#ordered-charts) |
| Which fibres meet, and what changes at collisions? | [Cycles and homology](#cycles-and-homology) |
| How does the complex recover the full union ideal? | [Ordered resolution](#ordered-resolution) |
| How do the input and output parameter conventions differ? | [Character calculation](#character-calculation) |
| Why can we take finite differences without assuming exactness on jets? | [Finite jets](#finite-jets) |
| Where are the empty-input and non-nested cases used? | [Other reductions and checks](#other-reductions-and-checks) |

## Ordered charts

The disjoint part uses Haiman, *Hilbert schemes, polygraphs, and the Macdonald
positivity conjecture*, [arXiv:math/0010246v2, Lemma 3.3.1, pp. 9–10](https://arxiv.org/pdf/math/0010246v2#page=9).
The isospectral Hilbert scheme of the plane is the **reduced** fibre product in Definition 3.2.4.
Over an open set of ordered points with no coincidence between the two blocks, Lemma 3.3.1
identifies the inverse image of that open set in the isospectral Hilbert scheme with its inverse
image in the product of the two smaller isospectral Hilbert schemes. The isomorphism is over the
space of ordered points. In Haiman's proof it comes from splitting and taking the disjoint union
of the corresponding universal families.

### The monomial basis and ordered spectrum

- In [`UnionChartFamily.lean`](../../StanleyConj/UnionChartFamily.lean), `chartFamilyEquiv` identifies maps from the commutator chart ring
  with plane quotient ideals whose prescribed monomials are a basis, over any commutative complex
  algebra. `chartFamilyEquiv_eq_map` proves specialization of the universal ideal. The proof
  uses the relations for multiplication of each basis monomial by the two plane coordinates.
- In [`UnionIsospectralSplit.lean`](../../StanleyConj/UnionIsospectralSplit.lean), the two restrictions are obtained by adjoining one equation
  each, and `splitQuotientAlgEquiv` proves the Chinese remainder isomorphism of the quotient
  algebras. Extending coefficients commutes with each of the two restrictions
  (`map_clusterIdeal`) and with their disjoint union (`map_inf_of_isCoprime`).
- In [`UnionIsospectralProduct.lean`](../../StanleyConj/UnionIsospectralProduct.lean), `orderedSpectrumProductOfDisjoint` proves a product
  equivalence over local algebras over an infinite field. The input is a finite free plane
  quotient and ordered points prescribing the characteristic polynomial of multiplication
  by every plane polynomial. Points in distinct blocks must be distinct in the residue
  field. A linear coordinate separates them by units. Cayley–Hamilton supplies the equation
  for splitting the family. A Bézout projector gives the characteristic polynomials of
  multiplication on each summand. The inverse map is intersection of the two factor ideals.
  `orderedSpectrumProductEquiv_eq` proves that the equivalence is independent of the
  separating coordinate.
- In [`UnionIsospectralChart.lean`](../../StanleyConj/UnionIsospectralChart.lean), `OrderedSpectrumChart` imposes characteristic-polynomial
  coefficient equations on the monomial-basis chart with the ordered coordinates adjoined.
  The universal quotient satisfies the ordered-spectrum conditions. This construction does
  not take the reduction of the chart ring.

### Reduced chart comparison

[`UnionIsospectralCycle.lean`](../../StanleyConj/UnionIsospectralCycle.lean) proves that over an algebraically closed field the
characteristic polynomial of multiplication by a plane polynomial is determined by the
support points, each with multiplicity the dimension of its local factor.
In characteristic zero the sums of evaluations of plane polynomials determine this
multiset, including multiplicities. `charpoly_eq_iff_trace_eq` therefore identifies the
characteristic-polynomial test with the trace test over an algebraically closed field of
characteristic zero.

The ideal `traceIdeal` imposes one equation per plane monomial. The trace of
multiplication equals the sum of the monomial's values at the ordered points.
`orderedSpectrumChart_radical_eq_traceIdeal_radical` proves that this ideal and the
characteristic-polynomial ideal have the same radical on each universal complex chart.
The proof uses the closed points of the finite-type ambient chart. The isomorphism
`reducedSpectrumTraceEquiv` is over the ambient ring, so it preserves the chart coefficients
and the ordered coordinates. After any specialisation of that ring the images of the two
radicals are equal. Neither image is required to be radical.

[`UnionMultisymmetric.lean`](../../StanleyConj/UnionMultisymmetric.lean) proves generation of the symmetric-power coordinate ring by the
multisymmetric power sums. Compare Vaccarino, [*The ring of multisymmetric functions*,
Theorem 1](https://arxiv.org/abs/math/0405490v2), in characteristic zero. The Lean proof uses
all exponents and does not need the degree bound.

[`UnionHilbertChow.lean`](../../StanleyConj/UnionHilbertChow.lean) constructs `chartChowHom` on reduced finite-type complex chart bases.
At a closed point, the multiplication traces are the power sums of the support cycle.
Nullstellensatz implies that these traces satisfy all relations among the generators on the
reduced base. This implements the closed-point description in Haiman's Proposition 3.2.3,
using the multiplicity calculation following equation (18). Compare Vaccarino,
[*Symmetric products, linear representations and the commuting scheme*, Theorem 1 and
Lemma 7](https://arxiv.org/abs/math/0602660), for the characteristic-polynomial construction
on the commuting-matrix scheme. `chartChowHom_map` proves base-change compatibility on
reduced bases, and `chartChowHom_overlap` proves agreement on presentations of the same
quotient in two monomial bases after relabeling the ordered points.

`comap_chartChowFibreIdeal_radical` identifies the spectrum radical on the original ordered
chart with the radical of the Hilbert–Chow fibre-product equations on the reduced base chart.
The latter equations are Haiman's equation (19), with signs reversed. The kernel of the
coefficient-reduction map is nilpotent elementwise, which is why reducing the base chart first
gives the same result. `specialize_chartChowFibreIdeal_radical` compares the images of these
ideals under base change, so it also compares the scheme-theoretic fibre ideals of the reduced
total spaces.

### Fibres and containment (Theorem F.1, Steps 4 and 5)

- `existsUnique_disjointFactors_of_radical` in [`UnionIsospectralSplit.lean`](../../StanleyConj/UnionIsospectralSplit.lean) proves that if the support of a
  quotient is the union of two prescribed disjoint supports, there is a unique ordered
  decomposition with those supports, including when the quotient is not reduced.
- `existsUnique_planeDisjointLift` in [`UnionDisjointLift.lean`](../../StanleyConj/UnionDisjointLift.lean) shows that across a surjective base
  change with nil kernel, a given lift of the union determines the unique lift of a specified
  disjoint decomposition. `finite_projective_of_disjoint` proves that the summands of a
  finite projective quotient are finite projective. These are the affine infinitesimal
  lifting and projectivity assertions for the disjoint-union map.
- `hasOrderedSpectrum_inf_on_open_iff` in [`UnionIsospectralProduct.lean`](../../StanleyConj/UnionIsospectralProduct.lean) concerns a disjoint
  decomposition of a plane quotient and a polynomial that is zero on the first factor
  and one on the second. Impose the open condition that labels in the first block avoid the
  value one and labels in the second block avoid the value zero. For any local base ring
  with the quotient and this decomposition, the ordered-spectrum condition for the union
  on that open is equivalent to the two factor conditions. The proof applies to
  nonreduced local bases. An equation of the family vanishes at each label modulo
  nilpotents. The value in the base ring can be nonzero.
- `exists_equivariant_quotientHom_ne_zero_iff_le` in [`UnionFKSupport.lean`](../../StanleyConj/UnionFKSupport.lean) proves the
  quotient-module calculation in Step 4, assuming the target quotient is nonzero and
  its invariants are the constants. In the containment case the quotient map generates
  the homomorphisms with a unique scalar coefficient.
  `fibreIdeal_le_productIdeal_iff_eq_inf` proves the containment criterion in Step 5,
  assuming the localized equality of fibre ideals, equal lengths and recovery of the
  input ideals from their respective fibres.

### Disjoint union on affine charts

[`UnionDisjointChart.lean`](../../StanleyConj/UnionDisjointChart.lean) gives a principal open on the product of two monomial-basis
charts. Its determinant tests whether the output monomials are a basis in the direct
product of the quotient algebras. If they span, a plane polynomial lifts `(0, 1)`,
so the factor ideals are comaximal. Chinese remaindering then identifies the quotient
by the intersection with that product. The determinant specializes with the coefficients,
and `disjointUnionChartHom` is the morphism to the chart of the union on this open.

[`UnionIsospectralDisjointChart.lean`](../../StanleyConj/UnionIsospectralDisjointChart.lean) proves `spectrumIdeal_disjoint_eq_sup` on a common
chart base for the union and its two factors, with the ordered labels on the open
specified by the selector. The union spectrum ideal is the sum of the factor spectrum
ideals before reduction. The proof applies to nonreduced bases and uses the finite free
factor bases to extend the splitting calculation beyond local rings. This is the affine
equation comparison for the splitting and union in Haiman's Lemma 3.3.1.

`map_spectrumIdeal_radical_away` identifies restriction of a reduced spectrum chart to
a principal open with the reduction of the specialized chart on that open. The equality
`productIdeal_radical` gives the product of the two reduced total spaces, and
`radical_map_productIdeal_away` gives its restriction to a principal open. For the
reduced-product step, compare Stacks Project [tag 034N](https://stacks.math.columbia.edu/tag/034N)
and [tag 035Z](https://stacks.math.columbia.edu/tag/035Z).

### Disjoint union and the affine fibre comparison

[`UnionDisjointEtale.lean`](../../StanleyConj/UnionDisjointEtale.lean) proves that the determinant-chart map is étale. The square-zero
lifting proof uses `existsUnique_planeDisjointLift` for the factor ideals and
`monomialBasisOf_of_squareZero` for their prescribed bases. The latter uses Nakayama
and the projective splitting of the coefficient map, as in Stacks Project
[tag 00DV](https://stacks.math.columbia.edu/tag/00DV) and
[tag 0BC6](https://stacks.math.columbia.edu/tag/0BC6). The lifting criterion is
[tag 00UQ](https://stacks.math.columbia.edu/tag/00UQ).

[`UnionEtaleReduction.lean`](../../StanleyConj/UnionEtaleReduction.lean) proves that étale pullback over a Noetherian base commutes with
reduction, and that adjoining ordered coordinates preserves étaleness. The reducedness
proof uses the finite family of minimal-prime residue fields of a reduced Noetherian ring,
flat base change, and reducedness of étale algebras over fields. Compare Stacks Project
[tag 03PA](https://stacks.math.columbia.edu/tag/03PA) and
[tag 03IQ](https://stacks.math.columbia.edu/tag/03IQ).
`pullback_orderedSpectrum_radical_disjointUnionChart` applies this to the universal
ordered output chart and identifies its pullback with the radical of the spectrum
equations on the common chart.

[`UnionOrderedDisjointChart.lean`](../../StanleyConj/UnionOrderedDisjointChart.lean) gives `orderedChartProductEquiv`, identifying the tensor
product of the two ordered factor chart rings with the polynomial ring in both ordered
blocks over the product Hilbert chart. `map_orderedSpectrum_disjoint_eq_product_away`
compares the ideal of the pulled-back reduced output chart with the ideal of the product
of the reduced factor charts on a common principal open. The first localization inverts
the determinant for the output basis and disjointness. The second inverts the product of
the selector evaluations for the two ordered blocks. This is the ideal comparison on
these affine opens in Haiman's Lemma 3.3.1.

`specialize_orderedSpectrum_disjoint_eq_product` specializes the Hilbert chart coefficients
at a prescribed pair of disjoint subschemes and leaves the ordered plane coordinates as
variables. `orderedSpectrumFibreIdeal_disjoint_eq_product` expresses the resulting ideal
equality in terms of the scheme-theoretic fibre ideals of the union and the two factors.
`orderedSpectrumFibreIdeal_eq_chartChowFibre` identifies the fibre ideal with that of
Haiman's reduced Hilbert–Chow fibre product. Each specialization takes the radical on
the total space first, preserving the scheme structure needed in Theorem F.1, Step 5.

`orderedSpectrumFibre_isNilpotent_eval_of_mem_radical` proves that a plane polynomial
vanishing on the support of a subscheme has nilpotent evaluations in its isospectral
fibre. `isUnit_orderedSpectrumFibre_product_selector` uses this to show that a selector
for two supports becomes a unit on the product of the two input fibres. Thus the input
product lies in the selector open even when the fibre rings have nilpotents.

`orderedSpectrumFibreIdeal_le_product_iff` combines the unit with the local ideal
equality. For two input Hilbert points whose supports satisfy the selector, containment
of their product of fibres in the output fibre is equivalent to containment in the
product of the two fibres of the prescribed splitting.

### Finiteness and recovery of the input ideals

`eval_mem_spectrumIdeal_radical_of_mem_pointIdeal` gives the equations for the inclusion
in the product of copies of the tautological family, as in [Haiman, §3.7, eq. (37)](https://arxiv.org/pdf/math/0010246v2#page=17).
[`UnionIsospectralFibre.lean`](../../StanleyConj/UnionIsospectralFibre.lean) specializes this inclusion to the fixed fibres. It proves
finiteness, nonemptiness when the label count equals the colength, and the tensor-product
description of the product fibre rings. Contraction to the coordinates of one label
lies between the plane ideal and its radical, so it recovers every reduced input ideal.

For the affine containment criterion, one can compare the colengths of the plane
ideals directly. Each split factor ideal is contained in the contraction of the
corresponding input fibre ideal. When that contraction recovers the input plane ideal,
equality of colengths implies equality of the ideals. This gives
`orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_recovery` for a prescribed splitting
with matching input supports, allowing different charts for the input and split factors.
For the reverse implication, `exists_disjointUnionChart_of_eq_inf` constructs a point of
the determinant open directly from a disjoint pair and its union. This gives
`orderedSpectrumFibreIdeal_le_product_of_eq_inf` for all such inputs. The specialization
`orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_reduced` uses the proved recovery
for reduced inputs.

### Constructing the splitting from containment

`orderedSpectrumFibreIdeal_le_ker_iff` identifies the closed points of each fixed fibre
with the ordered enumerations of its cycle. If the two input fibres are contained in
the output fibre as a product, choose enumerations for the inputs. Their concatenation
gives an ordered spectrum of the output. `HasOrderedSpectrum.exists_split_with_radicals`
splits this output into two ideals with the prescribed supports and colengths, following
[Haiman, Lemma 3.3.1](https://arxiv.org/pdf/math/0010246v2#page=9).

[`UnionChartCover.lean`](../../StanleyConj/UnionChartCover.lean) proves that any finite plane quotient over a field has a
Young-diagram monomial basis. In lexicographic order, a monomial is selected when its
class is outside the span of the earlier classes. Multiplication by a monomial shows
that the selected set is closed under taking divisors. This is the chart-cover step of
[Haiman, 1998, Proposition 2.1](https://math.berkeley.edu/~mhaiman/ftp/hilb-qtcat/discrete-math.pdf#page=7).
`exists_disjointUnionChart_of_fibre_containment` puts the split factors in these charts.

`orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_input_recovery` now states the
affine criterion at the original triple of Hilbert points. It constructs the splitting
from containment. `orderedSpectrumFibreIdeal_le_product_iff_eq_inf_for_reduced_inputs`
discharges the contraction assumptions for reduced input ideals.

### Contraction on charts with dense distinct points

[`UnionFibreAlternant.lean`](../../StanleyConj/UnionFibreAlternant.lean) implements the alternating pairing of
[Haiman, Proposition 3.7.2](https://arxiv.org/pdf/math/0010246v2#page=17) in the chosen chart
basis. Its coefficient map commutes with specialization. On a distinct-point
configuration, multiplying the coefficient by the determinant of the basis evaluations
gives the signed sum over all permutations. An element of the reduced total-space ideal
therefore has zero coefficient on the distinct-point locus. If that locus is dense,
the coefficient also vanishes after specializing at any Hilbert point. Completing the
class of a plane polynomial in one labelled slot by chart monomials detects its basis
coefficients. Thus `comap_orderedSpectrumFibreIdeal_eq_of_dense_distinct` proves recovery
of the possibly nonreduced plane ideal by contraction to a single label.

Every chart contains a distinct-point configuration by
`exists_distinct_orderedSpectrum_chart`. The trace determinant in the chart basis is
the square of the determinant of the basis evaluations. This gives a nonempty principal
open of distinct points, and `chartDistinctPointsDense_of_isDomain` proves its density
when the reduced chart ring is a domain. The affine Step 5 criterion with this hypothesis
is `orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_isDomain_charts`.

### Distinct-point density and the affine support criterion

`chartDistinctPointsDense` in [`UnionChartDensity.lean`](../../StanleyConj/UnionChartDensity.lean) proves density in every complex
monomial-basis chart. This is the chart consequence of Fogarty's theorem recorded in
[Haiman, Proposition 3.2.2](https://arxiv.org/pdf/math/0010246v2#page=8).

[`UnionCyclicEndomorphism.lean`](../../StanleyConj/UnionCyclicEndomorphism.lean) decomposes the finite torsion polynomial module of
one matrix and shifts its cyclic blocks to pairwise distinct eigenvalues. The Chinese
remainder theorem gives a cyclic endomorphism in its centralizer. The first pencil
deforms the other matrix toward that endomorphism. There is a cyclic vector outside
the roots of a nonzero determinant polynomial. At such a pair the fixed matrix is a
polynomial in the cyclic one. The second pencil moves the cyclic matrix toward a
diagonal matrix with distinct eigenvalues, and the determinant of its power traces
detects distinct first coordinates. Normalizing by the prescribed monomial columns
keeps both pencils in the chart near the initial pair. The resulting complex-topological
density implies the vanishing condition on functions in `ChartDistinctPointsDense`.
The commuting-variety density statement appears in
[Haiman, 1994, Proposition 6.1.1](https://math.berkeley.edu/~mhaiman/ftp/diagonal/diagonal.pdf#page=33).
The cyclic-block argument uses the centralizer description discussed in
[Basili, §2](https://arxiv.org/pdf/math/0301215#page=3).

`comap_orderedSpectrumFibreIdeal_eq_of_card` now recovers the full plane ideal from
any one label. `orderedSpectrumFibreIdeal_le_product_iff_eq_inf` proves the affine
containment criterion of Step 5 for disjoint inputs in arbitrary charts, including
nonreduced and empty inputs. In the empty case the corresponding plane quotient
has dimension zero.

## Cycles and homology

### Invariant functions on the fixed fibres

[`UnionIsospectralInvariants.lean`](../../StanleyConj/UnionIsospectralInvariants.lean) proves that renaming labels preserves the
scheme-theoretic fibre ideal. The trace equations make every multisymmetric
power sum scalar after specialization. Averaging a polynomial lift of an
invariant function gives an invariant polynomial lift, and the power sums generate
that invariant algebra. This proves `orderedSpectrumFibre_eq_scalar_of_fixed`.
Averaging in both tensor factors proves the constant-invariant condition used in
Step 4 for the product of the two fibres.
[Haiman, 1994, Propositions 1.2.1 and 6.2.1](https://math.berkeley.edu/~mhaiman/ftp/diagonal/diagonal.pdf#page=33).

### Where the two fibres meet

In [`UnionFibreExt.lean`](../../StanleyConj/UnionFibreExt.lean), the cycle of a complex chart point is a multiset of
plane points. Summing any polynomial over it gives the trace of multiplication
on the plane quotient. These traces distinguish multiplicities, including when
the two inputs share support. The closed points of the ordered fibre are the
enumerations of this cycle. This is the description in
[Haiman, Proposition 3.2.3 and Definition 3.2.4](https://arxiv.org/pdf/math/0010246v2#page=9).

`orderedFibre_sup_ne_top_iff_cycle_add` proves that the output fibre meets the
product of the input fibres exactly when their cycles add. A common point
gives the trace identity by summing over the two blocks. Conversely, concatenate
enumerations of the two input cycles. For mismatched cycles the fibre ideals
are comaximal. An element of either ideal kills every ambient module Ext group
by acting on its source or its target. Writing one as a sum of such elements
proves `subsingleton_orderedFibreExt_of_cycle_ne` in every degree.

[`UnionFibreAmplitude.lean`](../../StanleyConj/UnionFibreAmplitude.lean) proves the other Ext vanishing in Step 1. For
`N = r + s`, the ordered plane has `2N` coordinates. Finite-length modules
over its coordinate ring have projective dimension at most `2N`. To see
this, filter by simple modules and resolve a point by imposing its coordinate
differences successively. Applying the bound to the actual output fibre gives
`subsingleton_orderedFibreExt_above_dimension`, including at collisions.
The only size hypothesis on the source module in this argument is finite
length. Haiman's flatness of the ordered cover enters the separate
identification of the universal clusters.
[Stacks Project, Tag 062F](https://stacks.math.columbia.edu/tag/062F) and
[Haiman, Theorem 1 with §3.10](https://arxiv.org/pdf/math/0010246v2#page=19).

[`UnionCycleLocus.lean`](../../StanleyConj/UnionCycleLocus.lean) writes this cycle condition in the polynomial ring of
the triple chart. For each plane polynomial take its output trace minus the
sum of its input traces. Their common zeros on the chart are exactly the
cycle-addition locus. Each equation belongs to `unionIdeal` by the Chinese
remainder decomposition on the disjoint graph. This proves the closed-locus
part of Step 2. The all-degree annihilator calculation below also places the
homology of the affine dual complex on this locus scheme-theoretically.

[`UnionCycleStrata.lean`](../../StanleyConj/UnionCycleStrata.lean) enumerates the union of the supports of two complex
chart points and records their multiplicities `aᵢ, bᵢ`. The output cycle
equals the sum exactly when its multiplicities on these points are
`aᵢ + bᵢ`. Over any local complex test algebra with specified sections
having distinct residues, `cycleStratumFamiliesEquiv` splits a triple with
these spectra into the support configuration and three products of punctual
families at the origin. The inverse takes intersections after translating
the punctual ideals back to their sections. This iterates the disjoint
splitting in [Haiman, Lemma 3.3.1](https://arxiv.org/pdf/math/0010246v2#page=9).

On the stratum where the combined multiplicity at each section is at most
one, `groupedSpectrum_simple_union` identifies the output ideal with the
intersection of the input ideals over the local test algebra. A length-one
family with prescribed section has ideal equal to the kernel of evaluation
at that section, including over a base with nilpotents.

For positive length `d`, Briançon gives dimension `d - 1` for the reduced
punctual Hilbert scheme of the plane. Using these numbers and two coordinates
for each support point, `cycleStratum_parameterCount_add_shared` proves that
the sum of the parameters is `2N - c`, where `c` counts points shared by
the inputs. `punctualChartFamilyEquiv` represents the punctual families
over every complex algebra, and `reducedPunctualChartChowEquiv` identifies
the reduction with the reduced Hilbert–Chow fibre over the origin.
The length-zero and length-one charts have dimension at most zero.
For every positive length `d`, `ringKrullDim_punctualChart_le_pred` proves
the upper bound `d - 1`. For a generic family `I` over a field, set
`J = I : x`. The image of `I` on the line `x = 0` has a generator
`y^b`. Lifting the generator recovers `I = xJ + (y^b + xg)`. The class of
`g` solves the equation `xg = -y^b` in the quotient by `J`. A particular
solution descends to the field of definition of `J`. A general solution
requires at most the nullity of multiplication by `x` there in new scalars.
Rank–nullity telescopes these bounds through the residuals. The resulting
field of definition uses at most the colength of `J` generators, and this
colength is strictly smaller than `d`. This proves the dimension inequality
used here. The more detailed punctual cell dimension formulas appear in
[Conca–Valla, Corollary 3.1](https://arxiv.org/html/0708.3576#S3).

`cycleAddition_pointClosure_dimension` now gives the bound
`2N - c` for the closure of a geometric point in the triple Hilbert chart.
Its three families descend to the field generated by the moving support
and punctual parameters, so transcendence degree bounds the dimension
of their closure. Applying this argument above every prime gives
`ringKrullDim_tripleChartCycleAddition_le`, a bound of `2N` on the entire
trace-equation scheme. The support inclusion then gives the same upper bound
for every homology module of the affine restriction kernel, in
`supportDim_tripleChartDualKoszulHomology_le`. Haiman uses the punctual dimension theorem
to compute the codimension of the locus in the Hilbert scheme whose cycle
has a point of multiplicity at least a prescribed integer.
[Briançon, Corollaire V.3.3](https://doi.org/10.1007/BF01390164) and
[Haiman, Lemma 3.3.4](https://arxiv.org/pdf/math/0010246v2#page=11).

The intersection of the two universal input families is finite over the
triple chart. Its image is cut out by `inputCollisionIdeal`. Lying over
gives a geometric point with a shared support point above every prime in
this image. There the shared-support count is at least one. Consequently
`ringKrullDim_cycleAddition_collision_le` bounds the dimension of the
closed collision locus inside cycle addition by `2N - 1`.
For positive `N`, `inputCollisionIdeal_not_le_of_full_dimension` puts the
generic point of every component of dimension `2N` on the disjoint-input open.

### Acyclicity at a point of the homology support

[`UnionKernelAcyclicity.lean`](../../StanleyConj/UnionKernelAcyclicity.lean) proves the local algebra in Step 3. Let a finite
flat complex over a Noetherian local ring have terms in degrees `0,…,n`.
Suppose its positive homology has finite length and the maximal ideal contains
a ring regular sequence of length `d ≥ n`. Then
`kernel_acyclicity_of_flat_terms` gives exactness in every positive degree.
When degree-zero homology is nonzero, it also gives a regular sequence on that
module of length `d - n`. The proof uses the long exact Ext sequences for the
successive quotients by incoming boundaries.
[Peskine–Szpiro, Chapter I, Lemma 1.8](https://numdam.org/articles/10.1007/BF02685877/)
and [Stacks Project, Tag 00N0](https://stacks.math.columbia.edu/tag/00N0).

Appendix F uses the two conclusions at different points. At a minimal point
of the support of positive homology, finite length follows from minimality,
and the required ring depth is `2N`. Once exactness has been proved everywhere,
the positive homology at a closed point is zero. Taking `d = 4N` and `n = 2N`
there gives the lower bound `2N` on the depth of the surviving module.
For the affine dual complex, the local-support calculation below proves the
finite-length assertion at a minimal prime. On a regular localization of the
triple chart with both ordered algebras free, the height bound on the cycle
locus gives the required regular sequence even at collisions.
[`localizedTripleKernel_exact_of_regular`](../../StanleyConj/UnionChartCodimension.lean)
then proves exactness in positive degrees. At a matching monomial triple
with nonempty inputs, [`monomialLocalDerivedFibreIso`](../../StanleyConj/UnionFKLocalRestriction.lean)
identifies the homology of the specialized complex with the derived fibre
of the local union ring in each degree.

### The equivariant Hom, its unit, and the disjoint graph

[`UnionFibreHom.lean`](../../StanleyConj/UnionFibreHom.lean) realizes the two block permutations on the actual
quotient rings. The image of one under an equivariant module map is invariant,
so it is scalar. If that scalar is nonzero it is a unit, which forces every
output relation to vanish on the product fibre. In the containment case
restriction generates the Hom. The normalized trace of the image of one is
a linear functional on the whole space of complex-linear maps. On the
equivariant module maps it recovers that scalar, and its value on restriction
is one. These are `finrank_orderedFibreHom` and
`orderedFibreHomAtOne_restriction`. For the single-group analogue, BKR
calculate the equivariant Hom between two clusters by evaluating at one.
[Bridgeland–King–Reid, §6, equation (5) and Step 3](https://arxiv.org/pdf/math/9908027#page=17).

[`UnionFibreIncidence.lean`](../../StanleyConj/UnionFibreIncidence.lean) connects this calculation to the reduced
correspondence used in the theorem. The chart intertwiner sends the output
unit to the units of both inputs, even when it is singular. Consequently
the output ideal is contained in both input ideals at every point of the
correspondence of compatible lengths. For disjoint inputs their intersection
has the output colength. Thus the ideals agree and the point lies on the
disjoint graph. Together with the ordered-fibre comparison this proves
`mem_unionZeroLocus_iff_fibre_containment_of_disjoint`, the disjoint-input
case of Theorem F.1(iii). The ordered factorization used here allows
repetitions within either block.
[Haiman, Lemma 3.3.1](https://arxiv.org/pdf/math/0010246v2#page=9).

## Ordered resolution

The ordered cover has degree `n!` in length `n`. For the geometric
description, see [Haiman, §3.7, Propositions 3.7.2–3.7.4](https://arxiv.org/pdf/math/0010246v2#page=17)
and [§5.1, p. 57](https://arxiv.org/pdf/math/0010246v2#page=57), where Theorem 1 gives a flat
family of degree `n!`.
Lean proves finiteness. The [flatness input](../../StanleyConj/UnionProcesiFreeOpen.lean)
and base change give flatness of both ordered algebras on the triple chart.
At every prime, `exists_ordered_free_open` puts them on one principal
neighborhood where both are free.

The local calculation below uses normalized trace to generate zeroth
homology. The manuscript also treats the global direct image in Step 7,
using [Haiman, Theorem 2.1, equations (18)–(20)](https://arxiv.org/pdf/math/0201148#page=7)
at `ℓ = 0`. The fixed-point proof needs only the local generator.
For the global skyscraper-class formula see [Haiman, survey,
Proposition 5.4.6 and equation (95)](https://math.berkeley.edu/~mhaiman/ftp/cdm/cdm.pdf#page=49).

### The ordered complex and its generator

The affine complex uses the Koszul
resolution of the diagonal of the ordered plane. In [`UnionKoszulComplex.lean`](../../StanleyConj/UnionKoszulComplex.lean),
`coordinateKoszulComplex` acts on alternating forms valued in base-linear maps
between two polynomial modules. The differential alternately omits each direction
and applies its coordinate commutator. Pairs of omitted directions cancel because
the commutators commute. This constructs every differential over a commutative base.
[Stacks Project, Tag 0621](https://stacks.math.columbia.edu/tag/0621).

On a triple of chart points, `orderedFibreInvariantKoszulComplex` takes the
invariant cochains under the two blocks of permutations. Each permutation acts
on the directions, the output fibre ring, and the product fibre ring.
The terms are finite dimensional and vanish above degree `2N`, including at
collisions. The cohomology in degree zero is the equivariant Hom computed above.
Dualizing the terms gives `orderedFibreDualKoszulComplex`. Its zeroth homology
is the dual of the Hom, since the image of the first transposed differential is
the annihilator of the cocycles. The class of the normalized trace functional on
zero-cochains pairs to one with restriction on the containment locus.
`orderedFibreDualH0_trace_spans` consequently proves it generates zeroth homology
at every such point, including points where the input supports meet.

Over the tensor product of the three chart rings, `tripleChartDualKoszulComplex`
constructs the same dual complex for the universal families. Every triple of
families over an affine complex base has an evaluation map from this ring.
The coordinate algebras of the ordered output and the two-input product are
finite over the base. Their polynomial quotient presentations commute with
arbitrary specialization, including restriction to a collision fibre. The
radical defining the isospectral scheme is taken on the total space before
this pullback. [Haiman, Definition 3.2.4](https://arxiv.org/pdf/math/0010246v2#page=9).

`orderedHomSpecialize_coordinate` proves that specialization of a base-linear
map commutes with its coordinate commutators. When the output algebra is free
on the source chart, the entire coefficient Hom specializes by tensor product.
When the input product algebra is free, the normalized trace on invariant
zero-forms specializes as a functional. At a complex point its rank normalization
recovers the trace representative in the fibre calculation above.
[Stacks Project, Tag 0BVH](https://stacks.math.columbia.edu/tag/0BVH).

On an affine family where the product ideal contains the output ideal,
restriction of functions is a closed equivariant map. Evaluation on this map
annihilates the dual boundaries. If the input product is free of positive
rank, `orderedFamilyTraceClass_restriction` gives a pairing of one in the
base ring. Thus the trace class generates a split copy of that ring in
zeroth dual homology, including over nonreduced bases.

On a free chart for the ordered output, `isBaseChange_orderedInvariantCochainSpecialize`
proves that invariant cochains commute with arbitrary scalar extension in every
degree. In an exterior basis the coefficients extend individually. Simultaneous
block permutations act on the directions and the Hom, and their finite average
splits off the invariant summand. The signed sum of coordinate commutators respects
this splitting and commutes with specialization. When the input product algebra
is free as well, each dual term is finite projective and the dual boundaries also
specialize. Haiman's flatness theorem supplies the geometric free opens for the
prescribed label counts.
[Haiman, Theorem 1 with §3.10](https://arxiv.org/pdf/math/0010246v2#page=19).

The zeroth homology comparison needs only the first boundary because its target is
the last term of a nonnegative chain complex. Tensor right exactness therefore gives
`orderedDualH0BaseChange` on these free charts, even for nonflat specializations.
`orderedDualH0BaseChange_trace` sends the unit tensor of the trace class to the
specialized trace class. Over a complex point the fibre dimension is one on
containment and zero elsewhere, including at collisions.
[Stacks Project, Lemma 10.12.10](https://stacks.math.columbia.edu/tag/00DF).

At a rational closed point of a Noetherian local chart with these free coefficient
algebras, Nakayama lifts the fibre calculation to the ambient local ring.
`orderedTraceClass_generates_at_local_complex_point` proves that normalized trace
generates the entire zeroth homology. Scheme-theoretic containment of the families
over the local base is unnecessary. `orderedDualH0QuotientEquiv` identifies the
module with the quotient of the local ring by its annihilator, with the class of
one mapping to trace. Its closed-point support is the containment locus.
[Stacks Project, Tag 00DV](https://stacks.math.columbia.edu/tag/00DV).

On a finite-type free chart, `orderedTraceClass_generates_on_affine` upgrades
the fibre calculation to a single generator over the whole chart. A proper span
would map to zero in a nonzero simple quotient, and that quotient is detected
at a complex point by the weak Nullstellensatz. Consequently the annihilator
commutes with arbitrary base change. On a family satisfying scheme-theoretic
containment, with positive input rank, `orderedDualH0EquivOfContainment`
identifies zeroth homology with the base ring itself. Evaluation on restriction
is the inverse to multiplication by trace.
[Stacks Project, Theorem 10.34.1](https://stacks.math.columbia.edu/tag/00FV).

### Support and exactness

`mem_radical_orderedDualH0_annihilator_iff` identifies the functions in the
radical of the annihilator as those vanishing at every complex containment
point. On a chart whose inputs have disjoint support at every closed point,
`radical_orderedDualH0_annihilator_eq_union_of_disjoint` identifies this ideal
with the radical of the pulled-back `unionIdeal`. This uses the disjoint-fibre
incidence theorem for the three Hilbert charts. The comparison across collisions on regular principal free opens is given below.
[Haiman, Lemma 3.3.1](https://arxiv.org/pdf/math/0010246v2#page=9).

The annihilator on the finite-type free chart has an explicit ideal presentation.
Map each output relation to the input product algebra and take its coefficients
in a free basis. These coefficients generate `orderedContainmentIdeal`. Taking
all linear functionals on the product gives the same definition without a basis.
The pullback to an affine test ring kills this ideal exactly when the two ordered
families satisfy scheme-theoretic containment. This applies to nilpotent test
rings and to coincident inputs.
[Stacks Project, §42.44, zero scheme of a section](https://stacks.math.columbia.edu/tag/0FA8).

`orderedDualH0_annihilator_eq_containmentIdeal` proves equality of these ideals
before taking radicals. Reflexivity of the first two invariant terms identifies
functionals on zeroth homology with equivariant maps. The image of one under such
a map is a base scalar, since averaging and the power-sum trace calculation both
hold over the full base ring. A functional taking normalized trace to one thus
gives a map taking one to one, which forces containment of the ordered ideals.
Testing this implication over the two quotient rings proves equality. The argument
extends the closed-point Hom calculation used for clusters in BKR.
[Vaccarino, Theorem 1](https://arxiv.org/abs/math/0405490) and
[BKR, §6, Step 3](https://arxiv.org/pdf/math/9908027#page=17).

The defect between an output trace and the sum of the input traces vanishes on
the scheme-theoretic intersection of the ordered families. When the ordered input
algebra is free of positive rank, `map_cycleAdditionIdeal_le_orderedContainmentIdeal`
places the entire cycle-addition ideal in the coefficient ideal. The ideal comparison below identifies it with the graph closure on regular principal free opens for two nonempty inputs.
[Haiman, Proposition 3.2.3 and equation (18)](https://arxiv.org/pdf/math/0010246v2#page=9).

There is also a support calculation for every homological degree over an
arbitrary affine complex base. Inserting a coordinate vector in an alternating
cochain gives a homotopy between the two actions of that coordinate on the
coefficient Hom. The identity extends to every polynomial by addition and
multiplication. Hence a scalar in the sum of the ordered ideals acts by a
null-homotopic map. Averaging over the block permutations and then dualizing
gives the same conclusion on the affine dual kernel. In particular
`map_cycleAdditionIdeal_le_orderedDualKernel_annihilator` puts the trace
equations in every homology annihilator. At a complex point off the cycle
locus the sum of the ordered ideals contains one, so the identity is
null-homotopic and the whole complex is exact.
[Stacks Project, Tag 0663, Koszul contraction](https://stacks.math.columbia.edu/tag/0663).

The homology modules are finite over a Noetherian chart, since each embeds in
a quotient of a finite term. At a minimal point of the union of their positive
supports, `finiteLength_orderedDualKernel_at_minimal_positive_support` proves
that all the localized positive homology modules have finite length. On a local
free chart with positive homology supported at the closed point,
`orderedDualKernel_exact_of_support_subset_closedPoint` gives positive-degree
exactness from an ambient regular sequence of length at least `2N`. One case
where the support condition is automatic is a closed point minimal over the
cycle-addition ideal. This uses the all-degree annihilator inclusion.
[Stacks Project, Lemma 10.62.3](https://stacks.math.columbia.edu/tag/00L5) and
[Peskine–Szpiro, I, Lemma 1.8](https://numdam.org/articles/10.1007/BF02685877/).

[`UnionKernelLocalization.lean`](../../StanleyConj/UnionKernelLocalization.lean) identifies localization of the affine dual
complex with the complex of the localized families when both ordered
algebras are free. Exactness of localization compares their homology in every
degree. Consequently, on a Noetherian free chart,
`orderedDualKernel_exact_of_cycle_depth` proves positive-degree exactness
everywhere from ambient regular sequences of length at least `2N` along the
cycle-addition locus. A prime of least height in the support of positive
homology would contradict the local acyclicity theorem.
[Stacks Project, Proposition 10.9.12](https://stacks.math.columbia.edu/tag/00CS).

### The dimension and regularity of the ambient chart

For the ambient dimension calculation, `ringKrullDim_chart_eq` proves that
each full monomial chart has dimension twice its length. Evaluation on the
universal ordered distinct-point configuration has kernel equal to the
nilradical by density, so each reduced chart is integral. Over the algebraically
closed ground field its triple product is again integral. The affine dimension
formula then converts the cycle and collision dimension bounds into lower bounds
on the heights of individual primes of the full triple chart.
[Haiman, Proposition 3.2.2 (Fogarty)](https://arxiv.org/pdf/math/0010246v2#page=8)
and [Stacks Project, Lemma 10.116.3](https://stacks.math.columbia.edu/tag/00P1).

`ringKrullDim_tripleChart_atMaximal` gives local dimension
$2(|\mu|+|\nu|+|\lambda|)$ at every closed point of every triple chart.
At an arbitrary complex point, the annihilator of the commutator
differential injects into the space of unit columns by the trace pairing.
An infinitesimal change of basis is determined by its variation of the cyclic
vector and its commutators on the interior columns. Together these give
`finrank_chart_tangent_le`. Restriction of the three blocks then bounds the
cotangent dimension by the displayed local dimension, proving
`regular_tripleChart_atMaximal`. At these closed points,
[the Lean proof](../../StanleyConj/WGASmoothAtRegular.lean) of
[Stacks Project, Lemma 10.140.2, (1) ⇒ (4)](https://stacks.math.columbia.edu/tag/00TS)
gives smooth principal neighborhoods. Étale coordinates at arbitrary primes then yield
[`regular_tripleChart_localization`](../../StanleyConj/UnionTripleChartSmooth.lean).
The triple chart has dimension $4N$ at matching sizes. A prime on the cycle
locus has height at least $2N$. The lower bound at a collision is $2N+1$
when $N>0$.

### Saturation at collisions

On a regular localization with free ordered algebras,
`associatedPrime_orderedDualH0_height_and_disjoint` uses local acyclicity
in the opposite direction as well. At a prime of height greater than `2N`
that supports zeroth homology, a parameter in the maximal ideal acts
injectively on that homology. Such a prime cannot be associated. The strict
collision height bound now gives `orderedDualH0_annihilator_colon_collision`.
Taking the colon by any power of the collision ideal leaves the annihilator
unchanged.

On a principal free open, clearing the denominator shows that every function
vanishing on the support of zeroth homology also vanishes on the disjoint graph
and belongs to its localized closure ideal. Conversely, the disjoint-fibre
containment criterion tests any union equation after multiplication by an
element of the collision ideal. Noetherianity and the saturation theorem then
put a power of the original equation in the annihilator. Hence
`radical_orderedDualH0_annihilator_eq_union` identifies the reduced support
with the union correspondence throughout the regular principal free open,
including shared input supports. Equivalently,
`radical_orderedContainmentIdeal_eq_union` computes the radical of the
coefficient ideal. For the scheme structure, the theorem
`orderedDualH0_annihilator_eq_union_of_local_equations` reduces it to checking
the union equations in the localized coefficient ideal at disjoint primes
of height `2N`. A failed equation would act nontrivially on some element
of zeroth homology and remain visible at an associated prime of that height.

### Scheme-theoretic comparison and projective resolution

For a free ordered input product with the prescribed number of labels, the
two input maps kill the nilradicals of their Hilbert charts. Indeed each
nilpotent chart constant belongs to the reduced ordered ideal, and the free
algebra of positive rank detects scalars. Every subsequent base change can
therefore use the alternating coefficient on the reduced input charts.
It vanishes on the extended ordered ideal even over a nonreduced test ring.
It kills the universal relations by density, and each target monomial is
a scalar times a source monomial. Multiplying by the labelled product of
the chart basis monomials gives a functional on the ordered algebra whose
value on one is one. Thus each label recovers its plane ideal inside the
product, even after adjoining the second ordered block.
[Haiman, Proposition 3.7.2, equations (38)–(39)](https://arxiv.org/pdf/math/0010246v2#page=17).

For two nonempty disjoint inputs, ordered containment now forces plane
incidence over the full test ring. The Chinese remainder map is a surjection
between finite free modules of the same rank, so the output ideal equals
the intersection. The determinant open represents this disjoint union.
All union equations vanish there after reduction, and the input map
factors through the reduced pair chart. Consequently the equations vanish
in the test ring itself. Taking the test ring to be the localized quotient
by the homology annihilator supplies the local equations needed by the
associated-prime criterion. Thus `orderedDualH0_annihilator_eq_union`
and `orderedContainmentIdeal_eq_union` identify both defining ideals with
the union ideal on the entire regular principal free open.
[Haiman, Lemma 3.3.1](https://arxiv.org/pdf/math/0010246v2#page=9).

Normalized trace gives the isomorphism from the union coordinate ring to
zeroth homology, with one mapping to trace. Positive-degree exactness and
finite projectivity of the terms then give a projective resolution
`orderedDualKernelUnionResolution` of the affine union ring. The
resolution uses the actual dual block-invariant Koszul differential on
each free chart. For every affine base change from such an open,
`orderedDualKernelBaseChangeIso` identifies its termwise scalar extension
with the dual complex of the specialized ordered algebras. It follows that
`unionLeftDerivedBaseChangeIso` computes all Tor groups of the union ring
with a fixed-point residue field, including at collisions.

On a monomial resolution chart, `kernelEquations` contracts the annihilator of
zeroth homology to the ambient polynomial coordinates. A principal denominator
lifts to a polynomial with nonzero constant term at the monomial triple.
Clearing it preserves the lowest forms, so `tangentCone_kernelEquations` proves
equality of the full tangent-cone ideals. In particular the union numerator
can be computed from the annihilator of this same complex.
The equality also holds modulo every power of the coordinate maximal ideal.
Indeed, modulo terms of total degree at least $k$, the denominator is the sum
of its nonzero constant and a nilpotent. Thus the finite jet ideals have the
geometric weight grading on every choice of chart, and their successive
weight dimensions give the Hilbert function of the kernel tangent cone.
For a graded polynomial module, Knutson and Miller identify the Hilbert
numerator with the alternating sum of the weights in a graded free
resolution. Here the local resolution need not be graded by total
degree. The [jet argument](#finite-jets) compares its
transported Tor action with polynomial weights via the powers of the
point ideal. [Knutson–Miller, Definition 1.2.2 and the discussion following it](https://arxiv.org/pdf/math/0110058#page=9).

### Base change and position ideals

A test algebra in which the principal chart denominator
is a unit has identical images of the kernel equations and the union ideal.
For a position ideal $P$ on a slice this applies to every quotient by $P^j$,
including nonflat thickenings. Zeroth homology of the specialized complex
is the pulled-back union ring, with one corresponding to normalized trace.
The same linear isomorphism identifies all powers of the position ideal
acting on those two modules. Strictness of the filtered resolution and normality of
the position normal cone require further arguments.
See [base change of the defining ideals](../../StanleyConj/UnionFKDerivedRestriction.lean)
and [the filtered module in degree zero](../../StanleyConj/UnionFKSpecializedUnion.lean).

## Character calculation

The torus acts on the ambient local ring at the monomial triple and on
each jet for the maximal-ideal filtration.
The map to each jet and the jet truncations commute with these actions.
On the block-invariant Koszul cochains the torus translates the coefficient
map and acts by its inverse on the coordinate arguments. On a base-linear
functional it acts on the value as well. The resulting dual action commutes
with every boundary and fixes the normalized trace representative. On a free
output chart the dual specialization map commutes with these actions. When
both ordered algebras are free this map induces scalar extension in every
degree. At the complex monomial fibre the dual action equals the chain
operator used in the Tor character, including its inverse-character convention.
At the ambient local ring, Lean constructs a projective resolution of the
local union ring and identifies every left-derived scalar extension to
the residue field with the corresponding homology of the fixed complex. The normalized
augmentation is equivariant on representatives. If a cochain represents
a scalar multiple of trace, its translate represents the translated scalar
times trace. Evaluating these local dual terms at the closed point then
gives the fixed complex with its specified action.
[Local action](../../StanleyConj/UnionFixedLocalTorus.lean),
[jet actions](../../StanleyConj/UnionFKJetTorus.lean),
[dual action and fixed-fibre comparison](../../StanleyConj/UnionRelativeDualTorus.lean),
[equivariant base change](../../StanleyConj/UnionRelativeTorusBaseChange.lean),
and [specialization at the monomial triple](../../StanleyConj/UnionFKLocalRestriction.lean).

The relative cochain and dual actions, their boundary and trace identities,
and equivariant dual specialization on a given free base have no `sorry`
dependencies. Specializing over the ambient local ring uses Haiman’s
flatness. The projective resolution and the isomorphism on derived fibres
also use the Stacks smoothness criterion for the ambient chart.

### The torus character of the fixed complex

The [trace on fixed homology](../../StanleyConj/UnionFKDerivedRestriction.lean)
is independent of the resolution chart. The block average here and the jet
computation both use [`fixedDualHomology_eulerTrace_eq_terms`](../../StanleyConj/UnionFixedKernelCharacter.lean).
This is Hopf's trace formula through degree `2N` for the fixed dual complex.

The ordered fibre at a monomial ideal can have nilpotents. To prove its
bigrading, we first use conjugation of the two multiplication matrices to
show that scaling a Hilbert chart point and its ordered cycle preserves the
spectrum equations. The Nullstellensatz then identifies the ideal of these
pairs with the pulled-back radical on the total space. Setting the border
entries to zero preserves each homogeneous piece. Thus
`orderedSpectrumFibreIdeal_homogeneous` gives the bigrading of the
scheme-theoretic fibre, and the same argument applies to the two input
blocks. Haiman uses this grading to define the Frobenius series of the
Procesi fibre. In the paper's variables the two degrees count the powers of
the two labelled plane coordinates.
[Haiman, §3.9, equations (55)–(56) and Theorem 2](https://arxiv.org/pdf/math/0010246v2#page=22).

Let $r$ and $s$ be the input label counts, $N=r+s$, and $G=S_r\times S_s$.
Write $C^j$ for all alternating coordinate cochains with coefficients in
the linear maps from the ordered output algebra to the input product.
For a plane scaling $z$, let $T_j(z)$ be its action on $C^j$, and let
$B_j(g)$ be block permutation. The action commutes with the differential
and preserves the invariant subspace. For the dual of the invariant
complex, $L$, the theorem `fixedDualHomology_eulerTrace_eq_block_average`
proves

```math
\sum_{j=0}^{2N}(-1)^j\mathrm{tr}(z\mid H_j(L)) = \frac{1}{|G|}\sum_{g\in G}\sum_{j=0}^{2N}(-1)^j \mathrm{tr}\bigl(T_j(z^{-1}) B_j(g)\mid C^j\bigr).
```

Projection by averaging gives the trace on invariants. Duality accounts
for the inverse parameter, and the Hopf trace formula cancels the
boundary traces in adjacent degrees. The functional given by normalized
trace at one and its class in zeroth homology are fixed. These results
hold for the fixed complex without a regularity or freeness hypothesis.
Every matching monomial triple with two nonempty inputs lies in such a free open
by `nonempty_unionResolutionChart`. On it, `unionMonomialFibreIso` identifies each Tor group of the union ring with
the corresponding homology group. Transporting the action along this
isomorphism preserves its trace in every degree. Relabelling by the boxes of the input
diagrams preserves the Frobenius characteristics. Thus the alternating Tor trace on
every such open equals `fixedUnionEulerValue` for every torus element. The equivariant
specialization identifies the actions on the terms of the complex. At the
dual parameter the jet formula computes the corresponding geometric
restriction.
[Wendl, *Topology I–III*, Theorem 40.5](https://www2.mathematik.hu-berlin.de/~wendl/Sommer2025/Topologie3/lecturenotes.pdf#page=318).


### The product of the two fibre Frobenius series

Write $\chi_\rho(z,h)$ for the trace of plane scaling $z$ and label permutation
$h$ on the ordered fibre algebra at $I_\rho$. For $g=(g_1,g_2)$ write
$h=g_1\sqcup g_2$. On the $2N$ coordinate directions let $D(z,h^{-1})$
scale each plane direction and permute the labels by $h^{-1}$.
The theorem `fixedDualHomology_eulerTrace_eq_fibreCharacters` gives

```math
\frac{1}{|G|}\sum_{g\in G} \det(1-D(z,h^{-1}))\,\chi_\lambda(z,h^{-1})\, \chi_\mu(z^{-1},g_1)\,\chi_\nu(z^{-1},g_2)
```

for the Euler trace of the fixed dual complex. The two inversions have different
origins. The dual complex inverts the torus action on the input fibres. The
coefficient Hom pulls back the output fibre by the inverse permutation.
The identity $`\sum_j(-1)^j\mathrm{tr}(\wedge^j D)=\det(1-D)`$ follows in
Lean by evaluating the characteristic polynomial at one.

The determinant times the output character depends only on the cycle partition
of $h$, including its fixed points. Assign that value to the power sum of the
cycle partition and extend linearly to obtain `outputFibreFunctional`.
Haiman's equation (53) writes each fibre Frobenius characteristic as a
permutation average. Since the cycles of $g_1\sqcup g_2$ are the cycles of
the two inputs together, the preceding display becomes the value of the output
functional on the ordinary product of the two input Frobenius characteristics.
This identity, `fixedDualHomology_eulerTrace_eq_frobeniusProduct`, holds for the
fixed complex without the regular-open hypotheses.
[Haiman, §3.9, equations (53)–(56)](https://arxiv.org/pdf/math/0010246v2#page=22).

### Computing the output functional by the Hall pairing

For a cycle partition $\rho$, write $D_a(\rho)=\prod_{k\in\rho}(1-a^k)$, with
parts repeated according to their multiplicity. The alternating trace on the two
plane directions is $D_x(\rho)D_y(\rho)$. For one cycle of length $k$, splitting
the last column of the matrix of $1-xg$ gives triangular determinants $1$ and
$-x^k$. Disjoint cycles give diagonal blocks, independently in each coordinate.
Thus the computation includes fixed labels and holds at every torus parameter,
even if a factor vanishes. Lean also computes the one-box fixed-complex Euler
trace as $(1-q)(1-t^{-1})$, equal to the geometric diagonal twist
$(q/t)(1-q^{-1})(1-t)$. Both the character identity and the Euler-restriction
identity hold in degrees zero and one.

Let $F_\kappa(z)$ denote the ordered-fibre Frobenius characteristic at $z$ on
one label per box. In degree $N$, multiplying its coefficient of $p_\rho$
by $z_\rho=\prod_k k^{m_k}m_k!$ recovers the trace of a permutation of that
type. This follows from Frobenius averaging and the size of the conjugacy class.
Consequently, for $z=(x,y)$ and $|\mu|+|\nu|=|\lambda|$, the fixed-complex
Euler trace is exactly

```math
\left\langle F_\mu(z^{-1})F_\nu(z^{-1}),\, F_\lambda(z)[(1-x)(1-y)X]\right\rangle_{\rm Hall}.
```

Here each substitution $X\mapsto (1-a)X$ acts on $p_k$ by $1-a^k$.
The checked statements are `orderedKoszulDet_eq_cycleFactors`,
`fibreFrobenius_coeff_mul_zee` and `fixedUnionEulerValue_eq_hallForm`.
The Hall-pairing formula uses the actual fibre series and is unconditional.
[Haiman, §3.9, (53) and (59)–(61)](https://arxiv.org/pdf/math/0010246v2#page=22).

At $z=(q,t^{-1})$, assume Haiman's fibre identity at a generic parameter
and its inverse. The input plethysm divides $p_k$ by $1-t^{-k}$,
while the output plethysm divides by $1-t^k$. The two Koszul factors then
leave the Macdonald scalar-product weight $(1-q^k)/(1-t^k)$.
With $n_\kappa=\mathrm{normK}(\kappa)$ and $L(\lambda)$ the sum of leg
lengths, the trace is the image under the chosen field embedding of

$$ n_\mu n_\nu t^{-L(\lambda)} \langle J_\mu J_\nu,J_\lambda\rangle_{q,t}. $$

`fixedUnionEulerValue_eq_macPair_of_fibre` proves this without an assumption
about tangent cones. At each matching-size triple,
`eulerRestriction_iff_coefK_eq_shiftedLR` identifies the Euler-restriction
comparison with equality of the normalized product coefficients. Applying the fibre
formula at both embeddings gives the [pointwise comparison](../../StanleyConj/UnionFKDerivedRestriction.lean)
`coefK_eq_shiftedLR_of_tor_restriction`. The diagonal calculation supplies
the unit cases. The [finite-jet argument](#finite-jets) supplies the Tor
comparison at every matching triple with nonempty inputs.
[Haiman, (3), (55)–(56) and Theorem 2](https://arxiv.org/pdf/math/0010246v2#page=22).

## Finite jets

Fix a torus element. Let $I$ be the maximal ideal of the ambient local
ring $R$ at the point. Write $w_i$ for the character
value of the border coordinate indexed by $i$, $J_{M}(n)$ for the trace
on $M/I^nM$, and $E$ for forward shift in $n$. Use the same operator for
every module, including the ambient ring and its union quotient.

$$ D=\prod_i(E-w_i). $$

For a preserved submodule $N$ of a finite module $M$, taking jets gives
the following exact trace identity. Here $e(n)$ is the trace on
$(N\cap I^nM)/I^nN$.

$$ J_M(n)=J_N(n)+J_{M/N}(n)-e(n). $$

Artin–Rees makes the upper filtration stable. For any such quotient of
filtrations with finite-dimensional pieces, multiplication by the
coordinate indexed by $i$ gives the trace of the cokernel minus $w_i$ times
the trace of the kernel after applying $E-w_i$. Both new quotients are
killed by that coordinate. Induction gives $De(n)=0$ for all sufficiently large
$n$. This keeps the coordinate characters in the induction on degree-one
generators of the Stacks Project, [Proposition 10.58.7](https://stacks.math.columbia.edu/tag/00K1).
The stability input is [Artin–Rees, Lemma 10.51.2](https://stacks.math.columbia.edu/tag/00IN).
Lean proves the [trace recurrence](../../StanleyConj/UnionFilteredHilbert.lean)
and the [defect and additivity formulas](../../StanleyConj/UnionFilteredExact.lean).

The boundary characters of a finite resolution now cancel after applying
$D$. For a finite free term $P$, choose any basis over $R$. Cyclicity of
trace reduces the jet trace to its diagonal contributions. The difference
between a diagonal coefficient and its value at the point raises the
filtration when composed with the base action. It gives a nilpotent
operator on each jet. Hence $J_{P}(n)=J_{P}(1)J_{R}(n)$ for every $n$.
See the [free-module computation](../../StanleyConj/UnionFilteredFree.lean)
and the [resolution formula](../../StanleyConj/UnionFilteredResolution.lean).

**Converting jets to numerators.** Every denominator used in the localization
has nonzero constant term, so it is invertible modulo the degree cutoff.
The [polynomial jet presentation](../../StanleyConj/UnionFilteredPresentation.lean)
therefore has kernel equal to the defining ideal plus all monomials of
degree at least $n$. The [triple chart presentation](../../StanleyConj/UnionFKChartPresentation.lean)
identifies the ambient equations before localization. The [trace of the
weight projections](../../StanleyConj/UnionFilteredWeights.lean) and the
[sum of the layers](../../StanleyConj/UnionFilteredLayers.lean) give
[`jetTraces_eq_conePrefix`](../../StanleyConj/UnionFilteredCone.lean).
Expanding $D$ by subsets gives the sum of the weighted numerator
coefficients in degrees below $n+d$, where $d$ counts the border
coordinates. Finite support makes this the full numerator for large $n$.
Compare [the difference formula](../../StanleyConj/UnionFilteredNumerator.lean)
and [its dual-parameter evaluation](../../StanleyConj/UnionFKJetNumerator.lean) with
[Knutson–Miller, Definition 1.2.2 and the subsequent Hilbert series formula](https://arxiv.org/pdf/math/0110058#page=9).

The [ordered resolution calculation](../../StanleyConj/UnionFKJetEuler.lean)
and the two numerator identities each hold for all sufficiently large $n$.
Choose a single $n$ beyond all three cutoffs. Substitution proves
`UnionResolutionChart.torEuler_mul_kTS`. The ambient numerator is nonzero,
so division proves `UnionResolutionChart.torEuler_eq_corrRestrK`.

Graham and Kreiman give a geometric interpretation of this calculation. For a
torus-stable closed subscheme $X$ of a representation $A$ containing the
origin, Proposition 3.1(2) identifies the structure-sheaf classes of $X$
and its tangent cone in $G_{T}(A)$ by a Rees degeneration. Proposition 3.2(1)
gives the factor $\lambda_{-1}((A/V)^*)$ when the cone lies in a stable
subspace $V$ and the quotient has only nonzero weights. Here the intended
choices are the ambient border-coordinate space $A_{T}$ and the chart tangent
space $V_{T}$. The chart equations give cone containment by
`chartIdealT_le_unionIdeal` and `tangentConeIdeal_mono`.
`wT_ne_zero` checks the ambient coordinate weights, and `tangentSpaceKPoly`
computes the tangent-space numerator. The jet calculation proves the product
formula directly in the project’s `kEval` convention. [Cone containment](../../StanleyConj/SmoothOneHook.lean),
[chart weights](../../StanleyConj/GenTangentConeDefs.lean),
[tangent numerator](../../StanleyConj/TangentSpaceProof.lean), and
[Graham–Kreiman, *Cominuscule points and Schubert varieties*, §3.1, Propositions 3.1–3.2](https://arxiv.org/pdf/1701.05956#page=7).

## Other reductions and checks

### Empty inputs and nested diagrams

At a monomial chart origin, the monomial for a box belongs to the plane ideal
precisely when the box is outside the Young diagram. Specializing the incidence
inclusion proves `diagrams_le_of_onUnion` and the vanishing of `corrRestrK`
if either input fails to fit in the output.

[`UnionFKNested.lean`](../../StanleyConj/UnionFKNested.lean) proves the corresponding vanishing for the Macdonald
coefficient independently. Taking the leading homogeneous part of the shifted
product recovers the integral Macdonald product. By extra vanishing, the
shifted coefficient is zero when an input lies outside the output. Orthogonality
then gives zero for the required pairing. Therefore
`union_correspondence_k_product_iff_nested` reduces the theorem to
matching-size triples satisfying both diagram inclusions. The off-union theorem
further restricts these triples to points of the union. In scalar form,
`coefK_eq_shiftedLR` gives `FKProofs.coefK μ ν lam = d μ ν lam` for
every matching size, where `d` is the shifted product coefficient.
[Okounkov, Proposition 4.6](https://arxiv.org/pdf/q-alg/9605013v2) and
[Ben Dali–D'Adderio, Theorem 4.1](https://arxiv.org/pdf/2404.03904v2#page=13).

For an empty input, [`UnionFKDiagonal.lean`](../../StanleyConj/UnionFKDiagonal.lean) proves the full unit calculation of
Appendix C and Theorem F.2. The graph is the diagonal, since each chart point
is determined by its plane ideal. Its tangent cone is the diagonal copy of the
chart tangent space. Cancelling one copy of the tangent weights against the two
ambient copies leaves a single Euler product. In the project's variables this
product is `(q/t)^|ρ| E_ρ`, which cancels the normalization of the coefficient.
Thus `coefK_empty_left` and `coefK_empty_right` are Kronecker deltas for
every choice of input and output. In the convolution itself this gives
`corrProdK_empty_left` and `corrProdK_empty_right` on arbitrary fixed-point
functions. The empty fixed-point class maps to the symmetric-function unit
by `toSymK_fixedClassK_empty`. This proves the empty-input case before the
use of the ordered resolution for nonempty inputs.
[Haiman, survey, Lemma 5.4.5](https://math.berkeley.edu/~mhaiman/ftp/cdm/cdm.pdf#page=48).

### Testing only points on the union

The geometric trace comparison in the [main proof](k_theoretic_union_theorem.md#one-character-two-computations)
holds for every resolution chart at matching sizes with nonempty inputs.
To deduce multiplicativity, `union_correspondence_k_product_iff_tor_restriction`
requires the comparison only when both input diagrams lie inside the output.
By [off-union vanishing](../../StanleyConj/UnionFKOffUnion.lean), one can restrict
the test further to the incidence locus. The numerator version,
`union_correspondence_k_product_iff_onUnion_kernel_numerator`, follows
from `UnionResolutionChart.torEuler_eq_corrRestrK_iff_mul_kTS` and
`UnionResolutionChart.tangentCone_kernelEquations`.

### The alternative calculation on a basis

To recover $F_{K}$, take $z=(q,t^{-1})$ through a field embedding of
$ℚ(q,t)$ into $ℂ$. The input parameter is then $(q^{-1},t)$.
Assuming Haiman's fibre identification, the input with label $\kappa$ has
Frobenius characteristic $\pi(n_\kappa J_\kappa)$. Assuming the Euler trace
computes $K^\vee_T$, the geometric empty-input diagonal gives the value of the
same functional on every such basis element in degree $N$. It vanishes for
$\kappa\ne\lambda$ and gives $(q/t)^N E_\lambda$ for $\kappa=\lambda$. Applying
it to the normalized Macdonald product therefore extracts precisely its
$\lambda$ coefficient with the factor in Appendix C, Proposition C.2(ii).
The checked implication is
`union_correspondence_k_product_of_fibre_character_and_euler_restriction`.
Lean also verifies the normalization used in Haiman's §3.9. The invariant
functions on the ordered fibre are the constants, so the normalized average
of the joint traces is one at every torus parameter. Thus substituting
$p_k=1$ for all $k$ in `fibreFrobenius` gives one. The empty fibre has
Frobenius characteristic one, and both sides of the tangent-cone comparison
are one in total degree zero. On the one-box diagram every permutation has
one singleton cycle. The invariant trace gives its Frobenius series $p_1$, and
the integral Macdonald hook cancels the plethystic denominator, giving
$\widetilde H_{(1)}=p_1$.

### The two-box calculation

For a two-box chart family over any affine base factoring through the reduced
chart, the linear power sums express the second label's coordinates in terms
of the first. Contraction to the first label therefore identifies the whole ordered
algebra with the tautological plane algebra. At the monomial point its basis is
$1,x$ for the row and $1,y$ for the column. The swap negates the nonconstant
basis vector. Thus the Frobenius series is
$((1+w)p_1^2+(1-w)p_2)/2$, where $w=q^{-1}$ for the row and $w=t$ for the
column at the input parameter. Both identifications with the modified functions
are proved in `monomialFibreMacdonaldCharacter_two`. Multiplying the ordinary
integral forms gives the two top-degree shifted coefficients
$(1-t)/(1-qt)$ and $(1-q)/(1-qt)$ in `shiftedLR_one_box_square`.
[Haiman, §3.9, (53)–(56) and Theorem 2](https://arxiv.org/pdf/math/0010246v2#page=22).

The second label is determined by its sum with the first in this calculation.
The general character calculation uses Haiman’s fibre theorem in higher degrees.

## Chart interfaces

These results about the charts are used outside the proof of the theorem, in particular by
the proof of [Statement (S)](../stanley_8_5/smoothness_and_8_5.md). Import the linked module
with prefix `StanleyConj.` and open `UnionCorr.Isospectral`. At commit
`707a9712774da8c59750a129c4dd7b901c84f464`, `#sorry_deps` found only the standard Lean
axioms for all six.

| Declaration | Statement |
| --- | --- |
| [`chartDistinctPointsDense μ`](../../StanleyConj/UnionChartDensity.lean) | For a chart function, vanishing at all complex points with an injective ordered spectrum implies vanishing at every complex point. |
| [`ker_genericConfigurationChart_eq_nilradical μ`](../../StanleyConj/UnionChartComponent.lean) | The kernel of generic evaluation is the nilradical of the chart ring. This alone gives equality only after reduction. |
| [`isUnit_map_pairChartDet_iff e f`](../../StanleyConj/UnionDisjointChart.lean) | Over any commutative ring the determinant is invertible exactly when the input ideals are comaximal and their intersection has the output monomial basis. |
| [`disjointUnionChart_etale`](../../StanleyConj/UnionDisjointEtale.lean) | The map from the output chart ring to the determinant localization of the pair chart is étale. |
| [`mem_unionZeroLocus_iff_eq_inf_of_disjoint e h₁ h₂ h hc`](../../StanleyConj/UnionFibreIncidence.lean) | For three complex chart points with comaximal inputs, membership in the zero locus of the union ideal is equivalent to the output ideal being the intersection. |
| [`unionIdeal_le_ker_of_disjoint_family`](../../StanleyConj/UnionDisjointEquations.lean) | The graph equations imply all union equations over an affine complex base when the inputs are comaximal and factor through the reduced charts. |

Here `e : Cell lam ≃ Cell μ ⊕ Cell ν` specifies the splitting. The definitions
`IsChartPoint`, `pointIdeal`, `evalPair` and `cellMono` allow an arbitrary commutative
coefficient ring. Write `cellMono (R := ℂ)` when the expected type does not determine the
coefficient ring.

## Commutative algebra from the Stacks Project

The commutative algebra of the charts uses lemmas of the Stacks Project, *Commutative
Algebra* (version ed88ff78, 14 July 2026), from the Lean library
[Axiom Math Stacks](https://github.com/AxiomMath/Stacks/tree/012108f61d7f92a6ffc35ec3f263b6da5d438125)
(release v4.34.0-rc2, built on the same Lean and Mathlib as this library). The declarations
used come from its `StacksFrontier` modules, where Axiom Math records kernel checking
separately from human review. No Stacks lemma is admitted. Each module documents the
translation from the tag to its Lean application.

| Module | Tags | Used for |
| --- | --- | --- |
| [`UnionAffineCodimension`](../../StanleyConj/UnionAffineCodimension.lean) | 00P0, 00P1 | dimension and codimension on the affine charts |
| [`UnionTripleChartSmooth`](../../StanleyConj/UnionTripleChartSmooth.lean) | 00TT, 07NF | smoothness of the triple chart |
| [`UnionKernelLocalSupport`](../../StanleyConj/UnionKernelLocalSupport.lean) | 00L5 | support of the local kernel |
| [`UnionIsospectralDisjointChart`](../../StanleyConj/UnionIsospectralDisjointChart.lean) | 034N | tensor products on the disjoint chart |
| [`UnionKernelRegularity`](../../StanleyConj/UnionKernelRegularity.lean) | 00NQ | regular sequences in the ambient local ring |
| [`UnionKernelAcyclicity`](../../StanleyConj/UnionKernelAcyclicity.lean) | 00LW, 00N0 | depth and Ext vanishing in the acyclicity argument |
| [`WGASmoothAtRegular`](../../StanleyConj/WGASmoothAtRegular.lean) | 00TS, (1) ⇒ (4) | a smooth principal neighborhood of a regular closed point of the ambient chart |

`UnionKernelAcyclicity` needs Ext vanishing for the zeroth homology, which goes beyond the
statement of 00N0 in the library, so the module keeps its own local proof of that step.

**Stacks 00TS.** Lemma 10.140.2 of the Stacks Project (tag 00TS) gives equivalent criteria
for smoothness at a maximal ideal of a finite type algebra over an algebraically closed
field. Lean uses the implication (1) ⇒ (4): if the maximal ideal of the local ring at a
closed point has a set of generators whose size is the dimension, then some principal open
containing the point is smooth over the base field
(`UnionCorr.WGA.stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local_holds`).
The proof shows that the local ring is regular (`regularLocalRing_of_parameters`) and applies
the Axiom Math proof of the lemma.

### The window germ theorem

The geometric proof of Conjecture 8.3 for $\nu=(2,1^k)$ uses the window germ theorem of our
unpublished note `window_germ_algebraic.tex` (Theorem 1.2). For a triple with $\mu\subseteq\lambda$
and $|\lambda|=|\mu|+|\nu|$, it identifies the tangent cone of $𝔏$ at $I_T$ with the product
of an affine space and the tangent cone of a smaller variety. Its Lean proof and the chart
lemmas of the union theorem use the commutative algebra of the Stacks Project, as formalized
in [Axiom Math’s Stacks](https://github.com/AxiomMath/Stacks/tree/012108f61d7f92a6ffc35ec3f263b6da5d438125).
Lemmas 4.1 and 4.2 below are lemmas of the window germ note. All of the applications below
have Lean proofs without admissions.

* For [Lemma 4.1](../../StanleyConj/WGADimLowerBound.lean), the lower bound on
  the local dimension comes from an affine domain over $ℂ$.
  Each maximal ideal has height equal to the transcendence degree of the
  domain ([00OS](https://stacks.math.columbia.edu/tag/00OS) and
  [00P0](https://stacks.math.columbia.edu/tag/00P0)). The number of
  generators of the maximal ideal of the local ring gives an upper bound
  by [00KQ](https://stacks.math.columbia.edu/tag/00KQ).
* In a regular local ring, a regular system of parameters is a regular
  sequence. The quotient by its first $c$ elements is a regular local
  domain of dimension $d-c$, where $d$ is the original dimension
  ([00NQ](https://stacks.math.columbia.edu/tag/00NQ) and
  [00NP](https://stacks.math.columbia.edu/tag/00NP)).
  Our [proof](../../StanleyConj/WGARegularLocal.lean) identifies the ideal of
  each initial segment of the ordered list with the span of the
  corresponding indexed parameters.
* For a flat local map of Noetherian local rings, a sequence regular on the
  closed fibre cuts out a flat quotient ([00MG](https://stacks.math.columbia.edu/tag/00MG)).
  [Lemma 4.2(iii)](../../StanleyConj/WGAFlatT1.lean) uses this flatness to transfer
  the nonzerodivisor condition.
* At a closed point of a finite type algebra over an algebraically closed
  field, regularity gives a [smooth principal neighbourhood](../../StanleyConj/WGASmoothAtRegular.lean)
  by [00TS, (1) ⇒ (4)](https://stacks.math.columbia.edu/tag/00TS).

For a finitely presented $R$-algebra $S$ and a maximal ideal $𝔭$
of $R$, the isomorphism $R/𝔭 \simeq \kappa(𝔭)$ identifies the
two presentations of the closed fibre used in
[the smoothness criterion](../../StanleyConj/WGAFlatStacks.lean):

$$ S/𝔭 S \simeq \kappa(𝔭) \otimes_R S. $$

At a prime of $S$ over $𝔭$, flatness over $R$ and smoothness
of the fibre at the corresponding point give smoothness over $R$
by [00TF](https://stacks.math.columbia.edu/tag/00TF). A smooth algebra
over a reduced ring is reduced ([033B](https://stacks.math.columbia.edu/tag/033B)),
which gives [Lemma 4.2(ii)](../../StanleyConj/WGAFlatT2.lean).

Two points deserve review: the comparison of closed fibres in the application of 00TF, and the
order of the parameters in the application of 00NQ.

