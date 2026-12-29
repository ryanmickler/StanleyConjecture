# Lattice flags, conormals and the flow polytope

**13 December 2026.** This note gives a geometric construction behind
the signed sums over the flow polytope. It works at the level of the
fibres used in the
[flow resolution conjecture](one_vertex_resolution.md#9-the-flow-resolution-conjecture):
a fibre is the set of lattice points with a fixed set of occupied
direct slots and fixed total margins. There are three results.

1. **Theorem 1 (§§1–2).** For every word $w$ in the elementary
   symmetric functions, the cleared numerator $N_{n,s}[w]$ equals an
   explicit signed monomial times the equivariant Euler characteristic
   at the origin of a complex $𝒞_w$ on pairs of matrices over the
   truncated polynomial ring $ℂ[y]/(y^s)$. The construction uses a
   tower of Grassmannians of lattices. Each direct slot of the flow
   polytope labels the exterior generator of one graph equation.
   **Theorem 2 (§3)** shows that the margin inequalities of the flow
   polytope bound the weights of the homology of $𝒞_w$ at the origin,
   before the alternating sum is taken. This gives a geometric reason
   for the cancellation of the terms outside the polytope.
2. **Theorem 3 (§4).** The factors of both wall products are the
   linear parts of the same equations $AB=BA=0$ at two different kinds
   of point, at every level.
3. **Lemma and Theorems 4–5 (§§5–6).** For each nonempty skew shape
   $\lambda/\nu$, take as first input the partition $\mu$ whose first
   column has one cell for each occupied row of $\lambda/\nu$ and whose
   other columns have as heights, in decreasing order, the numbers of
   rows in which two adjacent columns of $\lambda/\nu$ both grow. Then
   $c^\lambda_{\mu\nu}=1$, and at the physical point only one word
   contributes and only one flag is fixed. For this family the note
   computes the full normal representation of the union tangent cone
   in both ambient spaces. The complex there reduces to a Koszul
   complex.

**Status.** Theorems 1–5 and the Lemma are written proofs. They have
not been formalized in Lean. They use the following Lean results: the
integral cut criterion
[`MacdonaldFlow.exists_integral_return_iff_cuts`](../../../StanleyConj/MacdonaldFlowCuts.lean),
the bounds
[`MacdonaldFlow.otherPieriTerms_bounds`](../../../StanleyConj/MacdonaldFlowInput.lean)
and
[`MacdonaldFlow.horizontalCoeff_support`](../../../StanleyConj/MacdonaldFlowInput.lean)
for the first-column expansion, and the smoothness statement (S) of
[Smoothness and Stanley's product](../../stanley_8_5/smoothness_and_8_5.md#4-smoothness-and-stanleys-product),
[`UnionCorr.StanleySmooth.statementS_holds`](../../../StanleyConj/SmoothHornFinal.lean).
Section 4 compares the factors of Theorem 3 with the Lean wall
factorizations
[`MacdonaldFlow.Wall.upper_factorization`](../../../StanleyConj/MacdonaldFlowWalls.lean)
and
[`MacdonaldFlow.Wall.lower_factorization`](../../../StanleyConj/MacdonaldFlowWalls.lean),
and recovers
[`MacdonaldFlow.Wall.paired_vanishing`](../../../StanleyConj/MacdonaldFlowWalls.lean)
geometrically. The characters of §§5–6 are exact computations with
[`checks/check_flow_lattice_flags.py`](../../../checks/check_flow_lattice_flags.py) for
all 14,316 pairs of shapes through output size 13. The comparison of
fibres in §7 is an exact computation with the same script for the
square of §7. The script was run again on 14 December 2026 and gave the
recorded output.

For an arbitrary supported triple, the comparison with the actual
union tangent cone still uses the [ambient theorem](ambient_theorem.md),
(4). Equality of K-polynomials alone does not identify complexes on
different spaces. The stronger comparison is made only for the family
of §5. The note makes no claim that the complexes are minimal or that
their generators are labelled by flows. The obstruction in
[the stabilization note](stabilization.md), §6, still applies.

**Sources on unpushed branches.** These notes of the project can be
read with `git show <commit>:notes/<file>`.

| File | Title | Commit | Branch |
|---|---|---|---|
| `bdd_triple_kernel.md` | *A lattice sum for every integral Macdonald pairing* | `f8eca6e` | `codex/bdd-circular-lattice` |
| `bdd_kernel_flows.md` | *Flow polytopes for arbitrary inputs and a positive formula for two shifts* | `fd31fdf` | `codex/bdd-circular-lattice` |
| `bdd_first_column.md` | *The first column as a polynomial parameter* | `8ee4644` | `codex/bdd-circular-lattice` |
| `bdd_route_walls.md` | *Wall factorization on a single route triangulation* | `b0e09dd` | `codex/bdd-circular-lattice` |
| `bdd_module.md` | *The union germ from the module of a skew diagram* | `98eda0f` | `codex/stanley-83` |

## 1. The geometric space of a word

Fix integers $n\ge1$, the number of columns, and $s\ge0$, the
capacity. Fix a word $w=e_{d_1}\cdots e_{d_l}$ in the elementary
symmetric functions with $l\le s$ and $1\le d_a\le n$. A larger index
gives the zero operator. Use independent characters $X_j$, $Z_i$
($1\le i,j\le n$), $u$ and $\beta$, and put $z:=\beta^{-1}$. Define

$$ v_{ijp}:=Z_i X_j u^p,\qquad \Delta:=\prod_{i,j}\prod_{p=0}^{s-1}(1-v_{ijp}),\qquad \Omega(v):=\frac{1-zv}{1-v}. $$

The levels are $0\le p < s$. The triples $(i,j,p)$ are lattice
sites. The physical columns and cells enter only in §5.

The **cleared numerator** $N_{n,s}[w]$ is the polynomial in the $Z_i$
and $X_j$ of `bdd_triple_kernel.md`, §1, (1), for the input $w$. The
**unbounded kernel** is the series $ℋ_n[w]:=N_{n,s}[w]/\Delta$. It does
not depend on $s$, and `bdd_triple_kernel.md`, §3, Theorem 2, (5),
gives it as a sum over partitions. By `bdd_kernel_flows.md`, commit
`fd31fdf`, §1, Theorem 1, the coefficient of $Z^\rho X^\sigma$ in
$ℋ_n[w]$ is the sum of the products of edge and block weights over
integral flows with sink margins $\rho$ and source margins $\sigma$.
These flows have no direct edges. Multiplication by $\Delta$ introduces
the direct edges of the bounded numerator. Put

$$ r:=\sum_a d_a,\quad b:=\sum_a d_a(n-d_a),\quad m:=nr+b,\quad e:=\sum_a\left(nd_a-\binom{d_a+1}{2}\right). $$

Below, $b$ is the dimension of the base $Y$, $m$ is the dimension of
the space $E$, and $e$ is the exponent of $\beta$ in Theorem 1.

**The tower.** Let $L_0:=ℂ[[y]]^n$, with generators $e_j$ of weight
$X_j$ and with $y$ of weight $u$. The base $Y$ is the variety of
descending flags of lattices

$$ L_0\supset L_1\supset\cdots\supset L_l,\qquad yL_{a-1}\subset L_a,\qquad \dim_{ℂ}(L_{a-1}/L_a)=d_a. $$

Each step chooses a quotient of dimension $d_a$ of
$L_{a-1}/yL_{a-1}$. This vector space has dimension $n$ because
$L_{a-1}$ is free of rank $n$ over the power series ring. Thus $Y$ is
an iterated Grassmannian bundle, smooth and projective of dimension
$b$. All the lattices contain $y^sL_0$, so the construction is finite
dimensional. For the two-step tower of Grassmannians compare Cautis,
Kamnitzer and Licata,
[*Categorical geometric skew Howe duality*, arXiv:0902.1795v2, §2.2, p. 4](https://arxiv.org/pdf/0902.1795v2#page=4).
Dualizing their increasing lattices gives the descending convention
used here. Here any number of steps is allowed, and a bundle of
matrices is added.

**The incidence space.** Write $Q:=L_0/L_l$ and $R_s:=ℂ[y]/(y^s)$, and
let $U$ be an $n$-dimensional space with basis weights $Z_i^{-1}$. Set

```math
E:=\mathrm{Tot}\,\mathrm{Hom}_{ℂ}(Q,U),\qquad V:=\mathrm{Hom}_{ℂ}(L_0/y^sL_0,U).
```

Here $E$ is the total space of the vector bundle over $Y$ whose fibre
at a flag is $`\mathrm{Hom}_ℂ(Q,U)`$. The map $`\pi:E\to V`$ composes with
the projection $`L_0/y^sL_0\to Q`$ and forgets the flag. It is proper,
since $`E`$ is a closed subbundle of $`Y\times V`$. The coordinate of $`V`$
that evaluates row $`i`$ of a map on $`y^pe_j`$ has weight $`v_{ijp}`$. The
same coordinate is the coefficient of $y^{s-1-p}$ in a matrix $A$ over
$R_s$. Indeed a linear map to $U$ has a unique lift to an
$R_s$-linear map to $U\otimes R_s$ with prescribed top coefficient on
every vector, and the coefficient in degree $s-1-p$ is obtained by
applying the original map after multiplication by $y^p$. The two maps
vanish on the same lattices, since lattices are stable under $y$. For
$s=0$ both matrix spaces are zero and the empty tower is a point.

### The fixed flags and their weights

At a torus-fixed flag write the current lattice generators as
$y^{a_j}e_j$ and put $Y_j:=u^{a_j}X_j$. Initially every $a_j=0$. At
step $a$ select a set $I$ of $d_a$ generators to form the quotient. A
pivot chart replaces each selected generator by $y$ times itself and
each unselected generator $k$ by itself plus a linear combination of
the old selected ones. Its coordinate functions have weights $Y_k/Y_j$
for $j\in I$ and $k\notin I$. The exponents $a_j$ then increase by one
for $j\in I$. All these weights are nontrivial, and the fixed flags
are exactly the sequences of such subsets. The fibre coordinates of
$E$ at the fixed flag have weights $v_{ijp}$ for $p < a_j$, with the
final exponents $a_j$.

Write $D:=\prod_iZ_iX_i$. The determinant of the cotangent bundle of
$E$ is a trivial line bundle with character

$$ \delta:=D^r u^{\sum_{a < c}d_ad_c}. $$

Indeed, let $S$ be the selected quotient of rank $d$ and $W$ the
current $n$-dimensional space. The determinant of the cotangent
bundle of the Grassmannian is $(\det W)^d(\det S)^{-n}$. The new
factor of the determinant of the fibre cotangent bundle is
$(\det S)^n(\prod_iZ_i)^d$. At the next step the kernel of
$L_a/yL_a\to L_{a-1}/L_a$ is $uS$, so $\det W$ changes by $u^d$.
Multiplying these factors gives the formula globally.

## 2. A complex and its K-polynomial

On $V\times V^\vee$, give the variable $B_{ji,p}$ paired with
$A_{ij,p}$ the weight $\beta/v_{ijp}$. Here the subscript $p$ of $A$
labels the level, and $B_{ji,p}$ is the coefficient of $y^p$ in a
matrix $B$ over $R_s$. The pairing of $A$ and $B$ is the coefficient
of $y^{s-1}$ in the trace of $AB$. With these weights the pairing has
weight $\beta$.

On $E\times V^\vee$ take the Koszul complex of the derivatives, along
$E$, of the pairing of $\pi$ with $B$ (the critical equations). Push it
forward along $\pi\times1$ by the derived direct image, and call the
result $𝒞_w$. Equivalently, introduce an independent matrix $A$, add
the Koszul complex on the graph equations $A-\pi$, and take derived
global sections over $E$. The graph equations are monic in separate
variables. Write $K(𝒞_w)$ for the alternating character of the derived
fibre of $𝒞_w$ at the origin.

**Theorem 1.** In independent variables the cleared numerator
satisfies

```math
N_{n,s}[w]=\Delta\,ℋ_n[w]=\frac{\beta^e\delta}{(-\beta)^m}\,K(𝒞_w). \qquad\text{(1)}
```

Moreover, fix a feasible set of occupied direct slots (a direct mask)
and the margins. The corresponding summands of $K(𝒞_w)$, before the
cancellations inside the bound described in §3, give the signed sum of
the flow weights on that fibre, after the same normalization. No
regularity of the critical equations is required.

**Proof.** A generator of the critical Koszul complex that
differentiates a coordinate of weight $v$ has weight $\beta/v$. Its
term of degree $j$ on $E$ is therefore

```math
\beta^j\bigwedge^jT_E=\frac{\beta^j}{\delta}\,\Omega_E^{m-j},
```

where $\Omega_E^p$ denotes the bundle of $p$-forms. For the Euler
characteristic, multiplying by $\delta/(-\beta)^m$ replaces this
complex by the sum of the bundles of $p$-forms with coefficients
$(-z)^p$. The graph equations contribute $\Delta$. Compute the graded
Euler characteristic of the forms by projecting the bundle to $Y$. At
a fixed flag the factors are

```math
\prod_{\text{steps}}\prod_{j\in I,\,k\notin I}\Omega(Y_k/Y_j)\quad\cdot\quad\prod_{i,j}\prod_{p < a_j}\Omega(v_{ijp}). \qquad\text{(2)}
```

The denominators of the first product are the cotangent factors for
localization on $Y$. Those of the second product come from the
symmetric powers of the fibre coordinates, and the numerators come
from the exterior powers. Apply Fehér, Rimányi and Weber,
[*Motivic Chern classes and K-theoretic stable envelopes*, arXiv:1802.01503v4, Proposition 7.5, p. 26](https://arxiv.org/pdf/1802.01503v4#page=26),
with compact base $Y$ and zero auxiliary representation, separately in
each fibre degree. Their one-step calculation is (29) in §8.4. The
grading scales all $Z_i$ simultaneously. Each coefficient is finite,
and the summation is performed before the nodes are specialized.

The identity

```math
\frac{1-\beta\,Y_j/Y_k}{1-Y_j/Y_k}=\beta\,\Omega(Y_k/Y_j)
```

accounts for $d_a(n-d_a)$ powers of $\beta$ at step $a$. The scalar of
the difference operator supplies $\binom{d_a}{2}$ more. Thus
multiplying the sum of (2) by $\beta^e$ gives exactly the operator word
of `bdd_triple_kernel.md`, §3, (5)–(6). This proves (1).

For the finer statement, mark the generators of the graph equations
individually by the direct slots. Choosing a subset $P$ of them gives
the factor

$$ \prod_{(i,j,p)\in P}(-v_{ijp}). $$

Fix the two margins of the flow through the intermediate vertices in
the Euler characteristic of the forms. Theorem 1 of
`bdd_kernel_flows.md`, §1, identifies that coefficient, after
normalization, with the sum over all intermediate routings. Restoring
a feasible mask places every such routing in the bounded model, since
the condition on return tables involves only the total margins. This
is the erasure argument of [the stabilization note](stabilization.md),
§2. The equality holds for the fibre as a whole. A single routing can
have poles. ∎

Consequently the integral combination of words for any first input
gives a complex, by finite sums, twists by characters and shifts of
parity. For integrality of the coefficients of the elementary words
see `bdd_first_column.md`, §§1–4. Those scalars alone specify no maps
between the complexes of different words.

## 3. Why the bounds hold before taking an alternating character

Write $𝖣:=V^\vee$ for the space spanned by the labels of the
coordinates of $A$, and let $𝖥$ be the bundle on $Y$ of fibre
coordinates of $E$. At a fixed flag the weights of $𝖥$ are the
selected levels. Write $𝖪:=\ker(𝖣\to𝖥)$. Throughout this section the
common determinant character of §2 is removed. The exponents of the
$Z_i$ and of the $X_j$ in the weight of a generator are its row and
column margins.

**Theorem 2.** After the common shift in (1), every weight of the
derived fibre of $𝒞_w$ at the origin has margins in the projection of
the flow polytope. One can keep the free terms at all feasible margins
with their exterior labels and cancel all the others. The result is a
finite equivariant free complex representing the same derived direct
image. Its homology need not be concentrated in one degree.

**Proof.** Set $A=B=0$. The critical differential vanishes. In each
form degree $p$ the remaining complex is the Koszul complex of the
evaluation coordinates of $\pi$ with coefficients in $\Omega_E^p$. On
a chart of the bundle these equations are the fibre coordinates and
redundant linear combinations of them, and they cut out the zero
section. Their homology sheaves in degree $i$ on $Y$ are

```math
\bigwedge^p(\Omega_Y\oplus𝖥)\otimes\bigwedge^i𝖪. \qquad\text{(3)}
```

The kernel of the evaluation map gives the redundant generators, and
the zero section splits the cotangent sequence. The spectral sequence
of these homology sheaves reduces the claim to a bound on the weights
of their cohomology.

**Charge bound on the tower.** Give $Z_i$ and $X_j$ arbitrary integral
charges $c_i$ and $d_j$, and give $u$ charge zero. In this paragraph
$d_j$ denotes a charge, not a size in the word. In every cohomological
degree the charge is at most

```math
s\sum_{i,j}\max(0,c_i+d_j). \qquad\text{(4)}
```

First perturb the charges by small rational amounts so that the
charges of the $X_j$ are distinct, and clear denominators. On a pivot
chart order the current basis by charge. Use the echelon cells in
which the coordinates of **positive** charge are set to zero and those
of negative charge are free. For one Grassmannian these are the usual
Schubert cells for this ordering. Their filtration follows from the
ranks of the images of the successive initial coordinate spans in the
quotient. At each step the lattice basis on the preceding chart is
equivariant and gives the next Grassmannian chart over it. Refine the
filtration of the base by the cells of the fibres above each stratum.
This gives a finite filtration by locally closed affine cells, ordered
so that the unions of initial segments are closed. Each cell lies in a
pivot chart as the coordinate subspace just described. In particular
the choices of chart need only hold over the preceding cell.

A cell is closed in the open complement of the earlier cells. To
compute cohomology supported on it, excise to its chart in that open
set. The whole cell lies in the chart, so removing the earlier cells
disjoint from it does not change cohomology with this support. For
the structure sheaf, the local cohomology there consists of polynomials
in the negative coordinates times strictly negative powers of every
positive coordinate, by tensoring the localization complexes of one
variable. For a vector bundle, tensor this module with the bundle on
the affine chart and filter by total pole order. The successive
quotients depend only on the restriction of the bundle to the cell,
since multiplication by a normal coordinate lowers the pole order. On
the cell the bundle has an equivariant frame with the weights of its
fibre at the fixed point. Indeed all coordinates of the cell have
strictly negative charge. Lift a weight basis at the origin to
homogeneous sections and argue by downward induction on the charge in
this finitely generated graded module. The resulting surjection of
bundles of equal rank is an isomorphism.

Each differential of a positive coordinate of the base can occur at
most once, and its charge is cancelled by the required negative power
of that coordinate. The other charges of the base are nonpositive. The
two exterior factors of fibre type in (3) together select a subset of
the $n^2s$ coordinate labels, since their weights partition $𝖣$. This
proves (4) on each cell, hence globally by the localization sequences.
Remove the perturbation by continuity.

Arbitrary charges give the support function of the image of the cube
$[0,s]^{n^2}$ under the margin map. Equivalently, negative individual
charges give nonnegativity, opposite constant charges give equal
totals, and the charges $c=1_I$ and $d=-1_J$ give

```math
r(I)-c(J)\le s\,|I|\,(n-|J|),
```

where $r(I)$ and $c(J)$ are the sums of the row margins over $I$ and
of the column margins over $J$. These are the cut conditions for a
return table. The integral version follows from the integral cut
criterion
[`MacdonaldFlow.exists_integral_return_iff_cuts`](../../../StanleyConj/MacdonaldFlowCuts.lean).
In particular the bound holds for homology, even at weights where
cancellation between degrees could hide a violation.

**Free terms and cancellation.** Take the Čech complex on $E$. In each
weight, split its differentials over the ground field into cohomology
and contractible pairs. The other differentials lower the total Koszul
degree, so eliminating those pairs in the total complex uses finite
sums. Before the next cancellation, the remaining free terms are the
cohomology of the forms times the exterior generators of the graph
equations. There are finitely many terms for each margin. Indeed, in
the filtration of the $p$-forms by bundle degree the pieces on $Y$ are

$$ \bigwedge^a\Omega_Y\otimes\bigwedge^{p-a}𝖥\otimes\mathrm{Sym}^j𝖥. $$

The total degree in the $Z_i$ is $p-a+j$. Each such bundle has finite
cohomology, and the same cell calculation with negative individual
charges gives nonnegative margins of the flow through the
intermediate vertices. The two totals of these margins are equal by
the common scalar action.

Over the origin the differential preserves the total margins and the
critical Koszul degree. Each block at infeasible margins is acyclic by
(3)–(4). Contract those blocks, choosing splittings in each weight. The
same elimination over the polynomial ring is finite on each generator.
Indeed every perturbation that uses a $B$ variable decreases the
critical degree. With that degree fixed, every term that uses an $A$
variable strictly decreases the total sink margin of the target
generator. The contracting maps preserve both quantities. Thus the
lexicographic pair of these two nonnegative integers decreases, and
the usual geometric series for eliminating pairs terminates.
Equivalently, for the contraction $h$ of the excluded summands and the
perturbation $d$, the inverse of $1+hd$ is the locally finite sum of
the terms $(-hd)^j$. This leaves the stated free complex. ∎

In particular the signs and shifts in a fibre can be obtained from the
cohomology of forms, without choosing generators from the Laurent
polynomial after it is summed. On the initial complex, the
differential of the graph equations replaces one exterior generator by
its coordinate minus its evaluation. The evaluation moves the
contribution of that generator from the direct slot to the margins of
the flow through the intermediate vertices. After elimination a
differential can represent several such operations.

## 4. Both kinds of wall from one pair of equations

The **upper wall** of a site $(i,j,p)$ is the subtorus on which
$v_{ijp}=1$, and its **lower wall** is the subtorus on which
$v_{ijp}=\beta$. The **double star** of the site consists of the
sites in row $i$ or column $j$. The wall factorization of
`bdd_route_walls.md`, §4, Theorem 5, forces one factor for each site
of the double star, at the levels given below.

**Theorem 3.** The homology of $𝒞_w$ is supported on the locus
$AB=BA=0$ of pairs of matrices over $R_s$. At a point fixed by either
kind of wall, the differentials of these two matrix products supply
the factors of the whole double star forced by the wall
factorization.

**Proof.** Change the basis of the source lattice and of the target
by invertible matrices over $R_s$. The action on the source lifts to
the flags. The action on the target also lifts, since the lifted
matrix vanishes on the final lattice. The two actions are algebraic on $E$
in the finite truncation. Differentiating the pairing along them at a
critical point gives the top coefficient of the trace of $BA$ and of
$AB$, respectively, against arbitrary matrices over $R_s$. This trace
pairing is perfect, which proves the support assertion. The ordinary
support suffices here, because a coherent module supported on a closed
subscheme can be filtered by powers of its ideal.

On a subtorus the equivariant class at the origin can be evaluated at
any fixed point of the affine representation. For instance, evaluate
a finite equivariant free complex there. Its alternating character
does not depend on the values of the differentials. At a chosen point,
take independent linear parts among the local equations. The
corresponding semi-invariant equations are part of a regular system of
parameters, and the K-polynomial is divisible by the Euler product of
their weights. Indeed, after the filtration by powers of the ideal,
one pushes forward modules from this smooth local complete
intersection, whose derived self-intersection at the point has the
Koszul exterior factors. The same argument can be carried out in the
completed graded local coordinates.

* On the upper wall $v_{ijp}=1$, the point with $A_{ij}=y^{s-1-p}$,
  all other entries zero, and $B=0$ is fixed. The linear equations set to zero the
  coefficients of the variation of $B$ through degree $p$ in row $j$
  and column $i$. Thus they contribute $1-\beta/v_{klh}$ for every
  site in row $i$ or column $j$ through level $p$, counted once.
  Reversing the monomial replaces this factor by $1-v_{klh}/\beta$, up
  to a unit.
* On the lower wall $v_{ijp}=\beta$, the point with $B_{ji}=y^p$ and
  $A=0$ is fixed. The same equations now set to zero the levels of $A$
  from $p$ through $s-1$ in the double star. The factors are
  $1-v_{klh}$.

These are exactly the factors of `bdd_route_walls.md`, §4, Theorem 5
and (14), which are also proved by the recurrence on words in
[`MacdonaldFlow.Wall.upper_factorization`](../../../StanleyConj/MacdonaldFlowWalls.lean)
and
[`MacdonaldFlow.Wall.lower_factorization`](../../../StanleyConj/MacdonaldFlowWalls.lean).
Consider an upper pivot and a lower pivot that share a row or a
column, with the lower level at most the upper level. Setting both
entries nonzero violates one of the two products, so the class
vanishes there. This gives a geometric proof of the paired vanishing
[`MacdonaldFlow.Wall.paired_vanishing`](../../../StanleyConj/MacdonaldFlowWalls.lean). ∎

For several upper pivots in distinct rows and columns, the linear
equations give the union of the corresponding sets of levels, each
site once. The same holds separately for lower pivots. At mixed walls
the two lists must not be multiplied independently, since the
linearized equations then contain both variations. Section 6 describes
the common sites in the family where the flag is unique.

For comparison, Mickler, *Macdonald Littlewood-Richardson coefficients
via congruences* (unpublished manuscript,
`hidden_structure_2/wall_factorization_2.tex` in the companion research
repository, version of 7 December 2026, blob
`0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`),
`thm:wallfacttri` and `rem:wallgeometry`, obtains the simple wall from
the projected star of a triangulation. Here the double star specifies
linear equations on a dual matrix. The proof gives the common factors
and leaves the residual polynomial to the calculation with words.

## 5. One flag for each skew shape with a specified first input

Take nonempty partitions $\nu\subsetneq\lambda$. Number the columns
from zero and put $`V_i:=\nu'_{i+1}`$, $`L_i:=\lambda'_{i+1}`$ and
$h_i:=L_i-V_i$. The growing columns are those with $h_i > 0$. Let
$k:=|\lambda|-|\nu|$ and let $h$ be the number of rows of $\lambda$
that contain a cell of $\lambda/\nu$. Define

$$ o_0:=0,\qquad o_j:=\max(0,L_j-V_{j-1})\quad(j > 0). $$

Thus $o_j$ counts the rows in which both columns $j-1$ and $j$ grow.
In each row the cells of $\lambda/\nu$ form an interval, which has one
fewer pair of adjacent cells than cells. Hence
$r:=\sum_jo_j=k-h$. **The choice of first input.** Let $\mu$ be the
partition whose first column has height $h$ and whose other columns
have heights the positive $o_j$, in decreasing order. Set $s:=\max_jo_j$, with $s=0$ when there are no overlaps. Let
$\tau$ be $\mu$ with its first column removed. Its row lengths are

```math
d_a:=\#\{j:o_j\ge a\},\qquad 1\le a\le s.
```

**Lemma.** The ordinary Littlewood–Richardson coefficient
$c^\lambda_{\mu\nu}$ equals one.

**Proof.** Expand the dual Jacobi–Trudi determinant for $\mu$ along
its first row. The leading term is $e_hs_\tau$. Every other term has a
factor $e_{h+i}$ with $i > 0$, and vertical Pieri cannot add that many
cells on the way from $\nu$ to $\lambda$. With $e_h$ there is exactly
one choice, the leftmost new cell in every occupied row. This gives a
partition, since in a block of rows of equal length in $\nu$ the
occupied rows form an initial segment. The remaining column lengths
are the $o_j$.

In the ordinary Jacobi–Trudi determinant for $\tau$, consider the
ordered horizontal strips of sizes $d_a-a+\sigma(a)$ for a permutation
$\sigma$. The first $t$ strips can add at most

$$ \sum_j\min(t,o_j)=\sum_{a\le t}d_a $$

cells. But $\sum_{a\le t}\sigma(a)\ge\sum_{a\le t}a$, so equality
holds for every $t$ and $\sigma$ is the identity. There is one chain,
which fills each column from the top as soon as possible. Its
intermediate column heights are the minimum of the final height and
the height after the vertical strip plus $t$, hence weakly decreasing.
This proves the Lemma. ∎

The proof uses Macdonald, *Symmetric Functions and Hall Polynomials*,
2nd edition (1995), I (3.4)–(3.5) and I (5.16)–(5.17). The repository
uses the same conventions in [`Schur`](../../../StanleyConj/Schur.lean)
and [`SchurPieri`](../../../StanleyConj/SchurPieri.lean).

### The physical point

Substitute $u=t^{-1}$, $\beta=qu$, and the physical nodes
$X_j=q^{-j}u^{-L_j}$ and $Z_i=q^{1+i}u^{V_i+1}$ of the
[ambient theorem](ambient_theorem.md#1-the-two-formulas-and-the-result).
In the matrix over $R_s$ set

$$ (A_0)_{j-1,j}=y^{s-o_j}\quad(o_j > 0),\qquad B_0=0, $$

with all other entries zero. The level $o_j-1$ at this position has
weight one, so this is a torus-fixed point. As an $R_s$-linear map, its
image has dimension $r$ and consists of chains of lengths $o_j$.

**Theorem 4.** For this choice of $\mu$, among the words with nonzero
coefficient in the input, only the word indexed by $\tau$ meets
$A_0$. The map from its incidence space $E$ is an isomorphism over the
open orbit of matrices that contains $A_0$ in its image. The only
fixed flag there selects the columns with $o_j\ge a$ at step $a$. Near
$(A_0,0)$ the complex resolves the smooth conormal bundle of that
orbit, twisted by $\beta$.

**Proof.** The first-column recursion of `bdd_first_column.md`, §2,
(3), gives words of total size at most $r$. In Lean,
[`MacdonaldFlow.otherPieriTerms_bounds`](../../../StanleyConj/MacdonaldFlowInput.lean)
shows that each nonleading term $\rho$ of this recursion has the size
of $\mu$ and more rows than $\mu$, hence fewer cells outside its first
column.
A map that factors through the final quotient has image of dimension at
most the size of its word. Thus only the words of top degree can meet
the point.

In top degree the dual input is a scalar times $P_{\tau'}(t,q)$. The
elementary words indexed by $\kappa$ in it satisfy
$\kappa\trianglerighteq\tau$, by monic triangularity and the
unitriangular change of basis to elementary functions. Explicitly, the
leading monomial of $e_\kappa$ has partition $\kappa'$ and coefficient
one. This is the dominance bound established in the proof of
[`MacdonaldFlow.horizontalCoeff_support`](../../../StanleyConj/MacdonaldFlowInput.lean),
whose statement records the consequence that $\kappa$ has at most as
many rows as $\tau$. Order each word by decreasing part size.

At $A_0$ the final lattice must be the full inverse image of the
kernel, by dimension. At step $t$ the lattice contains $y^tL_0$ and the
final lattice, so

```math
\sum_{a\le t}\kappa_a\le\dim(\mathrm{im}\,A_0/y^t\,\mathrm{im}\,A_0)=\sum_{a\le t}d_a.
```

Thus $\kappa=\tau$, with equality throughout. Every intermediate
lattice is forced to equal $L_l+y^tL_0$. This gives the flag stated in
the theorem. In particular no sum over competing fixed flags is
required.

For the assertion about the open orbit, let $A$ be a matrix in the
image of this tower. The rank of $y^tA$ is at most
$r-\sum_{a\le t}d_a$, since that space is generated by the image of
$L_t/L_l$. At $A_0$ every bound is attained. The locus where all bounds
are attained is open and is a single orbit. Indeed, choosing an entry
of smallest order in $y$, rescaling by a unit and eliminating its row
and column reduces the matrix inductively to diagonal powers of $y$,
whose exponents are determined by the ranks. On that locus the kernels
and their sums with $y^tL_0$ have constant ranks, so the inverse flag
is regular. The incidence variety is smooth and reduced, and the two
inverse morphisms agree on points, hence as morphisms. The images of
the other words, which are closed, miss $A_0$.

On this open set the critical equations require $B$ to annihilate the
tangent space of the orbit. These are independent linear conditions on
$B$, varying in a vector bundle. Their Koszul complex is exact in
positive degrees, and the graph projection identifies its image in
degree zero with the conormal bundle. ∎

## 6. The normal representation of the union cone

Write direct sums of characters additively, and put
$\overline{W}:=\beta W^\vee$ for a representation $W$. Write $𝖾(W)$
for the product of the factors $1-w$ over the weights $w$ of $W$, with
multiplicity. Let $D_s$ be the multiset of weights of the coordinates
of $A$ over $R_s$ (the direct slots). Put

$$ O:=\sum_{i,j}\sum_{0\le p < \max(o_{i+1},o_j)}v_{ijp}, $$

where $i$ and $j$ range over growing columns and a missing overlap is
zero. This is the character of the directions of the orbit at $A_0$.
Indeed, the left and right products with a variation of basis give
exactly those coefficients, independently for each entry. The
conormal bundle at $(A_0,0)$ has normal character

```math
D_s-O+\overline O \qquad\text{(5)}
```

in the space of pairs of matrices. The equations on $A$ remove the
complement of the orbit, and the equations on $B$ are its dual twisted
by $\beta$. In particular the equations on $B$ form the union of the
upper double stars of §4.

For a cell of $\mu$ with arm $a$ and leg $l$, use the following
physical hook weight, and let $P_\mu$ be their sum over the cells of
$\mu$:

$$ P_\mu:=\sum_{\text{first column}}q^{-a}u^{l+1}+\sum_{\text{other cells}}q^{a+1}u^{-l}. $$

**Theorem 5.** In the ambient space $𝒱_s$ of the
[ambient theorem](ambient_theorem.md), (6), the scheme-theoretic
tangent cone of the union correspondence is linear, with normal
character

```math
N_s=P_\mu+D_s-O+\overline O. \qquad\text{(6)}
```

In particular its minimal resolution is a Koszul complex with these
generator weights. The passage to the actual union cone uses the
smoothness theorem and the ambient K-polynomial, in addition to the
construction of the complex of words.

**The exact Euler product.** Write $a(\mu)$ for the total arm length
and $C_\mu:=q^{a(\mu)}t^{k(k+1)/2}$. The leading coefficient of the
word $\tau$ is

$$ \prod_{\text{first column}}(q^at^{l+1}-1)\prod_{\text{other cells}}(q^{a+1}t^l-1). $$

Indeed the factor from the first column is the discarded hook product,
and the second factor is the reversed hook product of the transpose of
the remainder in the swapped parameters. This follows from
`bdd_first_column.md`, §1, (1)–(2), and the top term in (3), using the
leading elementary coefficient one. The coefficient equals $𝖾(P_\mu)$
times the signed monomial

$$ (-1)^rq^{\sum_{\text{first column}}a}t^{h(h+1)/2}. $$

In (1) we have $D=\beta^nu^{-k}$, and the normalization becomes

$$ (-1)^r\beta^{\sum_a\binom{d_a}{2}}u^{-kr+\sum_{a < c}d_ad_c}. $$

The signs cancel. The exponent of $\beta$ supplies the remaining arms.
The two sums of binomial terms and of pair terms add to $\binom r2$, so
the total monomial is exactly $C_\mu$. Evaluating the free complex at
the fixed point of §5 now gives

```math
𝒩_s(T)=C_\mu\,𝖾(P_\mu+D_s-O+\overline O). \qquad\text{(7)}
```

By the [ambient theorem](ambient_theorem.md), §§1–4, comparing its
equation (4) with (7) shows that this is $C_\mu$ times the
K-polynomial of the actual cone in $𝒱_s$. No factor of a direct
coordinate of trivial weight was divided out. Restoring the endpoint
factor gives the Macdonald pairing, as in (3) of that note.

### Why the Euler identity determines the normal weights here

By the Lemma of §5 and Statement (S),
[`UnionCorr.StanleySmooth.statementS_holds`](../../../StanleyConj/SmoothHornFinal.lean)
(see [Smoothness and Stanley's product](../../stanley_8_5/smoothness_and_8_5.md#4-smoothness-and-stanleys-product)),
the union correspondence is smooth at the monomial triple, and its
tangent cone is a linear Lagrangian subspace of the tangent space
$V_T$ of the product of Hilbert schemes. For the Lagrangian assertion
one can also restrict to the smooth locus the product of the
symplectic forms, with the sign of the output factor reversed. This
form vanishes on the dense graph of disjoint unions, hence at the
smooth monomial point. In the coordinate convention its character is
$\beta$. Thus the actual normal character $N$ satisfies

$$ N+\overline N=V_{T}. $$

Use the notation of the [ambient theorem](ambient_theorem.md),
§§2–3, (5)–(7). Thus $W:=I_\nu/I_\lambda$ with multiplication maps
$A_x$ and $B_y$, $H$ is the space of $y$-linear endomorphisms of $W$
in the coefficient convention, and $I$ is the image of the commutator
in $qH$. The discarded high levels have character $P_s=qH-qH_s$, the
added slots have character $J_s=D_s-qH_s$, and $C$ is the normal space
of the nested pair. The change of ambient space removes and adds
actual normal directions. Accordingly the prediction (6) gives, in
$V_T$,

```math
N':=C+P_s+P_\mu+D_s-O+\overline O-J_s-\overline I=C+P_\mu+qH-O+\overline{O-I}. \qquad\text{(8)}
```

By Proposition 4 of `bdd_module.md` and the splitting in §3 of the
ambient theorem,

$$ V_{T}=C+\overline C+T_\mu+(qH-I)+\overline{qH-I}. $$

Since $P_\mu+\overline{P_\mu}=T_\mu$, this gives
$N'+\overline{N'}=V_T$. All variables of the tangent spaces of the
Hilbert schemes have nontrivial weights, and the same holds in (7).
Indeed $v_{ijp}=1$ requires $j=i+1$ and $p=o_j-1$, so its slot belongs
to $O$. A weight $v_{ijp}=\beta$ requires $i=j$ and $p=h_i$, outside
$O$. The factors from the change of ambient space are nonzero by §3 of
the ambient theorem. So the products can be compared in the field of
fractions of the Laurent polynomial ring, which gives
$𝖾(N')=𝖾(N)$.

It remains to show that this forces $N'=N$. Write $D':=N'-N$. The
equality of Euler products gives $D'+(D')^\vee=0$. Indeed, on each
primitive line of the weight lattice orient the monomials in one
direction by inversion, discarding units. For the largest multiple
present, the order of vanishing at a primitive root of unity of that
order, in the primitive character, detects the combined multiplicity
from the two signs. Different lines do not share a prime divisor, as
follows by extending the primitive character to a basis of the
lattice. Descend through the multiples. But also
$D'+\beta(D')^\vee=0$, so $(1-\beta)(D')^\vee=0$ in the Laurent
polynomial ring. Thus $D'=0$. This proves (8), and hence (6), as
actual characters. ∎

### Description using only the skew module

Inside $qH$ let $U$ be the sum of the two subspaces of $y$-linear
variations $f$ satisfying, respectively,

```math
f(\ker A_x)=0,\qquad \mathrm{im}\,f\subseteq\mathrm{im}\,A_x.
```

This $U$ is unrelated to the space $U$ of §1. The commutator image $I$
is contained in $U$, since one composition vanishes on the kernel and the
other has image in the required space. In the original ambient space,
(8) becomes the direct sum

```math
N=C+P_\mu+(qH/U)+\overline{U/I}. \qquad\text{(9)}
```

Indeed the chain map from chain $i$ to chain $j$ at level $p$ sends the
initial generator to $y^{h_j-1-p}$ times the target generator. It
exists for $p < \min(h_i,h_j)$. The kernel on chain $i$ starts at
exponent $o_{i+1}$, and the image in chain $j$ has length $o_j$. Hence
the two conditions select exactly $p < o_{i+1}$ or $p < o_j$. This
description also holds for linear combinations, by testing the
successive basis vectors in each chain. Thus $O$ consists of $U$ and
the sites $G$ of $O$ that lie in $J_s$.

These extra sites occur in complementary pairs. For a site with
$h_j\le p < o_{i+1}$ the partner is

$$ (j,i+1,h_j+o_{i+1}-1-p). $$

The new level lies in the same interval. Its short chain is now the
source, and direct substitution shows that the two weights multiply to
$\beta$. This is a bijection between the sites with short target and
those with short source. Together they exhaust $G$ and they do not
overlap, since $o_{i+1}\le h_i$ and $o_j\le h_j$. Consequently
$G=\overline G$. Substituting $O=U+G$ in (8) proves (9).

In the ambient space $𝒱_s$ of (6), an equivalent disjoint listing is
$P_\mu+(D_s-J_s-U)+J_s+\overline U$. In particular, concatenating all
the factors of $B$ from the upper double stars with all the factors of
$A$ from the lower double stars counts the common sites twice when $G$
is nonempty. The correction is a whole multiset, even if several sites
have equal specialized weights.

**Scope of the geometric comparison.** In the matrix model the
conormal bundle is smooth at the chosen point, and its tangent cone
has the linear Koszul resolution of (5). Tensor with the Koszul complex
for the hook lines $P_\mu$. By (6) this list agrees, after choices of
equivariant bases, with the normal equations of the actual linear
union cone in $𝒱_s$. To compare resolutions over different polynomial
rings, take the Koszul complex on the common normal variables and
extend by the free tangent variables on each side. This identifies the
minimal resolutions in that sense. It gives neither a canonical map
between the two ambient varieties nor a flag resolution of a general
singular union germ. For $s=0$ the word is empty, and only the hook
lines of the first column remain in (6).

## 7. Exact checks

Run

```sh
python3 -B checks/check_flow_lattice_flags.py --size 13
```

The [checker](../../../checks/check_flow_lattice_flags.py) uses column lengths
and integer characters. It tests 14,316 pairs with nonempty initial
and skew shapes through output size 13. Of these, 2,609 have capacity
at least two and 1,881 have nonempty $G$. It computes the Schur
coefficient independently by expanding the dual Jacobi–Trudi
determinant and applying vertical Pieri. It compares the single
selection path with (5) and (7), allowing only exact inversion of
binomials. It computes $I$ by solving the simultaneous centralizer
equations on the skew cells, computes $U$ by applying the two subspace
tests, checks the pairing on $G$, and verifies (8)–(9) and the
Lagrangian identity. In the cyclic cases it checks the normal
representation against the linear graph calculation. These are checks
of characters. The proof that these characters are the actual normal
characters uses smoothness, as in §6.

For $T=((2,2),(2);(2,2,2))$ the flag selects column 1 twice, in
zero-based indices, and the pivot is a unit over $ℂ[y]/(y^2)$. The
normals for $A$ have weights $q^2/u$ and $q^2$. The normals for $B$
have weights $u$ and $u^2$, each twice, and $\beta$ and $\beta u$. The
four remaining hook weights are $u^2/q$, $u/q$, $q/u$ and $q$.
Together these reproduce (13) of the
[ambient theorem](ambient_theorem.md#7-a-two-by-two-square-on-a-wall).
After passage to the cone, the complex at this point has a Koszul
model on twelve linear equations.

There is also a separate comparison **before** the restriction to the
physical point. The script expands the fixed-flag terms (2) in
$X_0/X_1$ at zero, keeping the two degrees in the $Z_i$ separately,
and restores the four input coefficients of `bdd_kernel_flows.md`, §5,
(13). It matches all 85 Laurent polynomials, one for each pair of
margins of the flow through the intermediate vertices, obtained by
exact division in the
[edge enumeration](../../../checks/check_flow_tangent_cone.py). That
enumeration covers 194,878 flows in 4,624 fibres. The checker also
verifies one degree above the bound separately for every word and every
sink margin that occurs in the test. This comparison uses neither a
numerical evaluation nor a choice of differentials on the union cone.
