# The circular complex of a hook input

This note supports [the proof for hook inputs](refined_equivariant.md).
That proof computes the K-polynomial of the variety $Z_{a,b}$ of pairs of
$p\times p$ matrices with

```math
AB=BA=0,\qquad \mathrm{rank}\,A\le a,\qquad \mathrm{rank}\,B\le b,\qquad p:=a+b+1.
```

It uses a simplicial complex $\Delta$ on the $2p^2$ matrix entries, the
**circular complex**. We define $\Delta$, state the two theorems that the
proof needs, and outline how Lean proves them for all ranks
$a,b\ge0$. The last section lists the unpublished notes cited in the
Lean files and where each argument appears here.

1. **Intervals.** The faces of $\Delta$ are partitioned by closed Boolean
   intervals $[D(F),F]$, one for each facet $F$ (§§3–5,
   `circularIntervals_holds`).
2. **Initial ideal.** For one monomial order, a monomial is outside the
   initial ideal of $Z_{a,b}$ exactly when its support is a face of
   $\Delta$ (§6 and the main note, `chainOrder_squarefreeInitial_holds`).

Every facet has $d:=p^2-1$ sites, so an interval has $p^2+1$ sites
outside its facet. These are the $p^2+1$ matrix factors in each summand of
the expansion. The names of declarations are relative to
`SymFun.HookRibbon.Circular` unless a longer name is given.

## 1. Two examples

**Ranks (0, 1).** Here $p=2$ and $A=0$, and the only other equation is
$\det B=0$. Index rows and columns by 0 and 1. The initial ideal contains
the four entries of $A$ and the product $B_{00}B_{11}$. The facets are

```math
F_1=\{B_{01},B_{10},B_{00}\},\qquad F_2=\{B_{01},B_{10},B_{11}\}.
```

Take $D(F_1)=\varnothing$ and $`D(F_2)=\{B_{11}\}`$. The intervals
$[D(F_1),F_1]$ and $[D(F_2),F_2]$ partition the faces. Write $y_{ij}$ for
the character of $A_{ij}$ and $z_0,z_1$ for the characters of $B_{00}$ and
$B_{11}$. The two intervals contribute five factors each, and the sum is

```math
\prod_{i,j}(1-y_{ij})\bigl((1-z_1)+z_1(1-z_0)\bigr)
=\prod_{i,j}(1-y_{ij})\,(1-z_0z_1).
```

This is the K-polynomial of five equations of characters $y_{ij}$ and
$z_0z_1$, as expected. Exchanging the two facets gives the other
partition.

**Ranks (1, 1).** Here $p=3$. There are 42 facets with 8 sites each. The
numbers of lower endpoints with 0, 1, 2, 3, 4 sites are

$$ 1,\quad 10,\quad 20,\quad 10,\quad 1. $$

These numbers depend only on the face counts of $\Delta$, not on the
choice of the partition. For ranks (1, 2) there are 572 facets with 15
sites each. The number of facets grows quickly, and the proof uses no
enumeration of them.

## 2. Faces, labels and facets

Arrange the matrix entries on two lines. Each line has the vertices

$$ X_0,Y_0,X_1,Y_1,\ldots,X_{p-1},Y_{p-1} $$

in this order. The second line is the first one reversed, with the two
types of vertex exchanged. The **sites** of a line are the arrows
$X_i\to Y_j$ with $i\le j$ and $Y_i\to X_j$ with $i < j$, so each line has
$p^2$ sites. The first line contains $A_{ji}$ for $i\le j$ as
$X_i\to Y_j$ and $B_{ji}$ for $i < j$ as $Y_i\to X_j$. The second
line contains the other entries.

A **chain** is a set of arrows of one type whose sources and targets
increase together. A set of sites is a face of a line with ranks
$(r_0,r_1)$ when the following hold.

- A chain of arrows $X\to Y$ has at most $r_0$ arrows, and a chain of
  arrows $Y\to X$ has at most $r_1$ arrows.
- Take a nonempty chain of each type, of lengths $k$ and $h$. Put
  $t:=0$ if the first chain is of type $X\to Y$ and $t:=1$ otherwise. Let
  $i$ and $j$ be the first and last source of the first chain, $u$ the
  first source of the second chain and $v$ its last target. Then

$$ k+h\le \max(j,v)-\min(i,u+1-t)+1. $$

The first line has ranks $(a,b)$ and the second has ranks $(b,a)$. A
**support** is a face of a line with the largest possible size, which is
$\binom p2+r_0$.

Each support determines a matching of the vertices, its **label**. Mark a
source when deleting its arrows lowers the longest chain among the arrows of
its type that start there or later. Read the vertices in order. A
marked vertex opens an arc. An unmarked vertex closes the most recent open
arc, if there is one.

A **facet** of $\Delta$ is a pair of supports, one on each line, whose two
labels, drawn on the same vertices, contain no closed curve. An arc that
occurs in both labels counts as a closed curve. A facet has
$\binom p2+a+\binom p2+b=p^2-1$ sites. The definitions are in
[HookRibbonCircular](../../StanleyConj/HookRibbonCircular.lean).

## 3. The tour and the intervals

**The paths of a facet.** A line has two triangles of sites, one for each
type of arrow. Complete each triangle to a $p\times p$ grid. A list of $p$
auxiliary entries, the **blanks**, followed by the $p$ sources passes
through the grid. Each step of the grid compares two adjacent positions of
the list. At a site of the support the two entries stay in place, and we
call the step a **contact**. At every other step the two entries are
exchanged. Read the grid of arrows $X\to Y$ forwards, and then the grid
of arrows $Y\to X$ backwards with the list reversed. Following one entry
through both grids gives a path. The paths between two sources are the arcs
of the label. On each line $p-1$ of the paths join two blanks, and
their ends do not depend on the support.

**The tour.** Whenever a path reaches a vertex, continue at the same vertex
on the other line. Because the labels contain no closed curve, two open
paths remain in addition to the $2(p-1)$ paths with fixed ends. Visit first
the fixed paths of the first $r_0$ blanks of each line, then the two open
paths, and then the other fixed paths. This visits every path
once ([facetCircuits_holds](../../StanleyConj/HookRibbonToursCircuits.lean)).

At each contact of $F$ two paths are in adjacent positions. The contact is
**positive** if the tour visits the earlier position first and
**negative** otherwise. The set $D(F)$ consists of the negative contacts.

**Theorem.** For every face $S$ of $\Delta$ there is exactly one facet $F$
with $D(F)\subseteq S\subseteq F$.

Order the facets by comparing their tours step by step. In this order
$D(F)$ is the set of sites whose removal from $F$ gives a subset of an
earlier facet, so the theorem says that the order is a shelling
([circularTour_shelling and circular_unique_completion](../../StanleyConj/HookRibbonIntervalPartitions.lean)).

The proof uses a local criterion
([Shelling.isShelling_of_local](../../StanleyConj/HookRibbonShelling.lean)).
A **ridge** is a face with one site fewer than a facet. Direct the exchange
between two facets that share a ridge towards the earlier one. The order is
a shelling if two conditions hold.

- **Connectivity.** Any two facets containing a face $S$ are joined by
  exchanges through facets that contain $S$ (§4).
- **One sink.** For a face $S$ two sites short of a facet, at most one
  facet $F$ satisfies $D(F)\subseteq S\subseteq F$ (§5).

Indeed, from a facet containing $S$, each exchange that keeps $S$ leads to
an earlier facet, so the process ends at a facet with
$D(F)\subseteq S\subseteq F$. The second condition shows that two different
first exchanges can be continued to a common facet. By induction and
connectivity the end depends only on $S$.

## 4. Connectivity over a face

Fix the sites of $S$. The supports of one line that contain the sites of $S$
there and have a given label correspond to the shortest subwords, with a
prescribed result, of one word of adjacent exchanges. Any two of these are
joined by exchanges of one site
([Words.reduced_connected](../../StanleyConj/HookRibbonWords.lean)).
It remains to change the labels.

Place on a circle one point for each pair $X_i,Y_i$ and one auxiliary
point. A label corresponds to a noncrossing partition of these $p+1$
points. The labels of the supports that contain the prescribed sites of one
line are described by a **positroid family**. This is the set of noncrossing
partitions into $k$ blocks in which at most $R(I)$ blocks meet each cyclic
interval $I$, where $R$ is the rank function of a positroid of rank $k$.

Two partitions are **complementary** if the graph with one vertex for
each block of either partition and one edge for each point is a tree. Two
labels have no closed curve in their overlay exactly when their partitions,
with the auxiliary point removed, are complementary. Two statements
about circles then give connectivity.

- **One side fixed** ([Circle.theorem_S1](../../StanleyConj/HookRibbonConnectedS1.lean)).
  The members of a positroid family that are complementary to a given
  noncrossing partition are joined by exchanges within the family. The
  proof is an induction on the number of points. It deletes a point that is a
  block of the given partition, or contracts two adjacent points of one of its
  blocks.
- **Common complements**
  ([Circle.Positroid.commonPartner](../../StanleyConj/HookRibbonCommonComplement.lean)).
  Suppose two partitions $\sigma_1$ and $\sigma_2$ each have a complement
  in the same positroid family. Then they have a common one.

Given two compatible pairs of labels, choose a common complement of their
first members. Changing one side at a time, through the common complement,
joins the two pairs
([circularConnected_holds](../../StanleyConj/HookRibbonCommonConnectivity.lean)).

**The proof for common complements.** Let the circle have $m$ points and
let the family have rank $k$. By
[common_complement_iff](../../StanleyConj/HookRibbonCommonComplement.lean),
partitions $\sigma_1,\sigma_2$ into $m+1-k$ blocks have a common complement
if and only if each $\sigma_i$ satisfies

$$ R(X)+c_i(X)\ge |X|+1\qquad(\varnothing\ne X), $$

where $c_i(X)$ is the number of blocks of $\sigma_i$ that meet $X$. The two
conditions are separate. To prove that they suffice, use induction on $m$
and then on the sum of the ranks of all cyclic intervals. If a point is
independent of the others, or two adjacent points have joint rank one, delete
a point. Otherwise take a shortest dependent cyclic interval. It gives three
ways to lower the rank function. Each way strictly lowers the sum, and
each $\sigma_i$ rules out at most one of them. So one of the three keeps
both conditions, and a common complement for the smaller rank function
is also one for $R$.

## 5. Faces two sites short of a facet

Let $S$ be a face with $d-2$ sites. The pairs of sites that complete $S$ to
a facet are the edges of a graph, whose vertices are the possible single
sites. A vertex has at most two neighbours. So the graph, which is
connected by §4, is a path or a cycle.

**Ridges.** If a ridge lies in two facets, the added site is a positive
contact in one of them and negative in the other. The proof compares the
two paths at each added site and shows that a path common to both sites has
the earlier position at one site and the later position at the other
([ridgeEntries_holds](../../StanleyConj/HookRibbonToursRidgeEntries.lean)).

**Paths.** Suppose that the graph is a path. Its edges are the facets
that contain $S$, and consecutive edges share a ridge. At an end of the path
$S$ lies in a ridge that belongs to one facet only. The set of positive
contacts of a facet lies in no such ridge
([interiorContacts_holds](../../StanleyConj/HookRibbonToursInteriority.lean)).
So no facet of the path has two negative added sites, and the added site
that meets an end of the path is positive. By the rule for ridges, each
pair of consecutive facets has one exchange that leads to the earlier
facet. A path of facets has one more facet than exchanges, and no facet
starts two of them. Hence exactly one facet starts none. This is the
only facet with $D(F)\subseteq S\subseteq F$.

**Cycles.** A cycle of completing pairs needs a separate argument
([largeLinkSigns_holds](../../StanleyConj/HookRibbonShortestLine.lean)).
If the two added sites lie on different lines, or exchange disjoint sets of
paths, each side has at most three choices. The two sets of choices are
drawn in disjoint disks, and comparing the order of the visits in the two
disks leaves one positive pair. Otherwise the added sites exchange paths
in one connected group. Only the paths whose arcs cross in this group
matter, and there are between four and six of them. Renumber their ends and
keep the order in which the rest of the tour returns to them. This gives
a finite test on two permutations of at most six elements and a starting
point ([smallTest_holds](../../StanleyConj/HookRibbonSmallTest.lean)). The
Lean kernel checks this table. The bound of six holds for all $p$, so
the table covers all ranks.

## 6. The count for the prefix complex

The initial ideal is identified by counting. The upper bound on the number
of standard monomials comes from a second complex $\Gamma$ on the
same sites, the **prefix complex** of the
[main note](refined_equivariant.md#why-these-faces-compute-the-k-polynomial).
Its count has to be an exact dimension. The proof has two parts.

**Arrays.** Take exponents of the entries of $A$ and of $B^{\mathsf T}$, written as
two squares of nonnegative integers. A local rule at each cell replaces
each square by two chains of partitions, one along its last row and one
along its last column, which have the same last partition. Consecutive
partitions in a chain interlace. The length of the partition at
position $k$ is the height of the first $k$ rows or columns, that is, the
length of the longest strictly increasing chain of nonzero entries in them.
The rule is reversible and preserves the degree
([HookRibbonPrefixSignature](../../StanleyConj/HookRibbonPrefixSignature.lean)).

Join the partitions of $A$ and those of $B$, taken with negative signs in
reverse order, into integer sequences of length $k$. The conditions that
define $\Gamma$ say exactly that this is possible for every $k < p$. So the
monomials supported on $\Gamma$ correspond to pairs of interlacing
triangular arrays with a common top row

$$ (\rho_1,\ldots,\rho_a,0,-\sigma_b,\ldots,-\sigma_1). $$

**Independent functions.** Parametrize points of $Z_{a,b}$ by two
invertible matrices $G,H$ and diagonal matrices $D_A,D_B$ with disjoint
supports of sizes $a$ and $b$,

```math
A=G\,D_A\,H,\qquad B=H^{-1}D_B\,G^{-1}.
```

Each pair of arrays gives a product of minors of $A$ and $B$. After the
substitution these products have distinct leading terms, so they
are linearly independent functions on $Z_{a,b}$. Together with the upper
bound this proves that the number of prefix monomials of degree at most $n$
equals the dimension of the polynomials of degree at most $n$ on
$Z_{a,b}$ ([filteredHilbert_Zideal](../../StanleyConj/HookRibbonPrefixSignatureTransfer.lean)).
The same count holds for the ideal obtained by setting $U=V=0$ in the
equations of the hook germ, which is contained in the ideal of $Z_{a,b}$.
Hence the two ideals are equal
([pivotFibre_holds](../../StanleyConj/HookRibbonPrefixSignatureTransfer.lean)).

The comparison of $\Gamma$ with $\Delta$, which completes the second theorem,
is in the main note, in the two sections on
[the top face counts](refined_equivariant.md#why-the-top-face-counts-agree) and
[every degree](refined_equivariant.md#from-the-top-counts-to-every-degree).

## 7. Unpublished sources

The Lean files cite working notes of this project by title or file name,
section and commit. The notes are unpublished. The proofs in Lean are
complete apart from the admitted inputs listed in the main note, and do not
rely on the working notes. The scripts `check_facet_sum.py`,
`check_mixed_hook_shells.py` and `check_mixed_hook_tours.py` named there are
also unpublished. The table gives the place where each argument is explained
in this repository. “Main note” is
[refined_equivariant.md](refined_equivariant.md).

| Working note | Argument | Explained in | Lean modules |
| --- | --- | --- | --- |
| GPT Astra 6.3, *Integral mixed differences for every hook by a shelling of the circular complex*, `mixed_hook_tours.md` | the tour, the shelling and the expansion | §§3 and 5 | `HookRibbonTour*`, `HookRibbonLargeLink*`, `HookRibbonSmallTest*` |
| GPT Astra 6.3, `mixed_hook_shells.md` and `mixed_hook_choices.md` | from a shelling to an expansion, and the local criterion | §3 and main note | `HookRibbonShelling`, `HookRibbonFaceNumerator` |
| `shelling.md`, *The circle model* | connectivity with one side fixed | §4 | `HookRibbonConnected*` |
| *A common complement from two rank tests*, `common_complement.md`, and `rank_descent.md` | common complements | §4 | `HookRibbonCommon*`, `HookRibbonTighten*` |
| *A Boolean interval partition of the residual circular complex*, `residual_tour.md` and `residual_intervals/progress.md` | the same theorem for matrices of size $a+b$, and the word argument for links | §5 and main note | `HookRibbonResidual*`, `HookRibbonTour*`, `HookRibbonIntervalPartitions` |
| *Exact prefix and circular counts*, `prefix_count.md` | the prefix count and the comparison of top counts | §6 and main note | `HookRibbonPrefixSignature*`, `HookRibbonOffBlock*`, `HookRibbonFacetComparison` |
| *Finite transfer for the circular initial ideal*, `hook-transfer/progress.md` | equality of the counts in every degree | main note | `HookRibbonFiniteTransfer*`, `HookRibbonFiniteMatching` |
| *The union germ and both limit dimensions for an arbitrary hook*, `bdd_hook_germ.md` | the hook germ | main note | `HookRibbonGerm*`, `HookRibbonBlock*`, `HookRibbonRank` |
| `bdd_circular_facets.md`, `bdd_circular_chains.md`, `bdd_circular_heights.md` | supports, labels, the two initial ideals | §§2 and 6 | `HookRibbonCircular`, `HookRibbonInitial*` |
| `bdd_circular_subwords.md`, `bdd_circular_intervals.md`, `bdd_circular_ridges.md` | supports as words, changes of label, ridges | §§3–5 | `HookRibbonWords`, `HookRibbonConnected*`, `HookRibbonRidge*` |
| `bdd_circular_loops.md`, `bdd_circular_positroids.md` | closed curves, positroids | §4 and main note | `HookRibbonLoopParity`, `HookRibbonCommonRank` |
| `bdd_hook_ribbons.md`, `bdd_hook_fan.md`, `bdd_hook_circular.md` | the active factor | [hook_inputs.md](hook_inputs.md) | `HookRibbonFactor`, `Hook21BddRibbon*` |
| *Individual Schubert contributions for a hook input*, `bottom_positions.md`, `marker_row.md`, `marker_moments.md`, `column_lowering.md`, `axis_hook_endpoint.md` | vanishing outside Schur support | main note | `MacdonaldSchubert*`, `MacdonaldColumn*` |

The tour and the form of the expansion are due to GPT Astra 6.3.
