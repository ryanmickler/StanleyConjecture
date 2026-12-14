# Lattice flags, conormals and the flow polytope

**13 December 2026. Written proofs and exact checks.** The directed
flows admit a geometric interpretation at the level of the fibres
used in [the resolution question](macdonald_flow_resolution.md), §9.
There are three results.

1. For **every elementary word**, the cleared numerator is the
   character of a complex on two matrices over a truncated polynomial
   ring, up to a specified signed character. The construction uses a
   tower of Grassmannians. The margin inequalities bound the actual
   homology at the origin. The direct mask is the exterior label of
   a graph equation. This gives a geometric reason for the cancellations
   outside the polytope.
2. Both wall products come from the linear parts of the same equations
   $AB=BA=0$ at two different types of point. This works at every level.
3. For **each nonempty skew shape**, take as first input the partition
   whose first column counts the occupied rows and whose remaining
   columns are the sorted adjacent overlaps. There is just one
   contributing word and one flag at the physical point. We compute
   the full normal representation of the union cone in both ambient
   spaces. The geometric complex there reduces to a Koszul complex.

For arbitrary supported triples the comparison with the actual union
cone still uses the [ambient theorem](macdonald_flow_tangent_cone.md),
(4). Equality of K-polynomials alone gives no identification of
the complexes on different spaces. We make the stronger comparison
for the family in §5. No assertion of minimality with flow labels
is made. The obstruction in [the stabilization note](macdonald_flow_stabilization.md),
§6, still applies.

## 1. The geometric space of a word

Fix n columns, a capacity s and a word $w=e_{d_1}\cdots e_{d_l}$
in elementary functions, with $l\le s$ and $1\le d_a\le n$.
A larger index gives the zero operator. Use independent characters
$X_j,Z_i,u,\beta$, and put $z:=\beta^{-1}$. Define

$$ v_{ijp}:=Z_i X_j u^p,\qquad \Delta:=\prod_{i,j}\prod_{p=0}^{s-1}(1-v_{ijp}),\qquad \Omega(v):=\frac{1-zv}{1-v}. $$

The levels are $0\le p < s$. The sites are lattice positions.
The physical columns and cells enter in §5. Let

$$ r:=\sum_a d_a,\quad b:=\sum_a d_a(n-d_a),\quad m:=nr+b,\quad e:=\sum_a\left(nd_a-\binom{d_a+1}{2}\right). $$

Use the lattice $L_0:=\mathbb C[[y]]^n$ with generator weights
$X_j$ and y of weight u. The base Y consists of descending flags

$$ L_0\supset L_1\supset\cdots\supset L_l,\qquad yL_{a-1}\subset L_a,\qquad \dim_{\mathbb C}(L_{a-1}/L_a)=d_a. $$

Each step chooses a quotient of $L_{a-1}/yL_{a-1}$ of dimension
$d_a$. This vector space has dimension n by freeness over the
power series ring. Thus Y is smooth projective of dimension b.
All the lattices contain $y^s L_0$, so the construction is finite
dimensional. For the two-step Grassmannian tower compare Cautis,
Kamnitzer and Licata, [*Categorical geometric skew Howe duality*,
arXiv:0902.1795v2, §2.2, p. 4](https://arxiv.org/pdf/0902.1795v2#page=4).
Dualizing their increasing lattices gives this descending convention.
Here we allow any number of steps and add a bundle of matrices.

Write $Q:=L_0/L_l$, $R_s:=\mathbb C[y]/(y^s)$ and let U be
n-dimensional with basis weights $Z_i^{-1}$. Set

$$ E:=\mathrm{Tot}\mathrm{Hom}_{\mathbb C}(Q,U),\qquad V:=\mathrm{Hom}_{\mathbb C}(L_0/y^s L_0,U). $$

The map $\pi:E\to V$ forgets the flag. It is proper, since E
is a closed subbundle in $Y\times V$. A coordinate of V evaluating
an entry on $y^p e_j$ in row i has weight $v_{ijp}$. The same
coordinate is the coefficient of $y^{s-1-p}$ in a matrix A over
$R_s$. Indeed a linear map to U has a unique lift to an
$R_s$-linear map to $U\otimes R_s$ by prescribing its top
coefficient on every vector. The coefficient in degree $s-1-p$
is obtained by applying the original map after $y^p$.
Vanishing on the lattice is equivalent for the two maps, since
the lattice is stable under y. At $s=0$ take both matrix spaces
to be zero and the empty tower to be a point.

### The fixed flags and their weights

At a fixed flag write the current lattice generators as
$y^{a_j}e_j$ and $Y_j:=u^{a_j} X_j$. Initially every $a_j=0$.
Select a set I of $d_a$ quotients at step a. A pivot chart
replaces the selected generators by y times themselves and each
unselected generator k by itself plus a linear combination of
the old selected ones. Its coordinate functions have weights
$Y_k/Y_j$ for $j\in I$ and $k\notin I$. The new counts increment
on I. All these weights are nontrivial, and the fixed flags are
exactly the histories of subsets. The fibre coordinates of E
have weights $v_{ijp}$ for $p < a_j$ at the end.

Write $D:=\prod_i Z_i X_i$. The determinant of the cotangent
bundle of E is a trivial line with character

$$ \delta:=D^r u^{\sum_{a < c}d_a d_c}. $$

Indeed, if S denotes the selected rank d quotient and W the current
n-dimensional space, the Grassmannian cotangent determinant is
$(\det W)^d(\det S)^{-n}$. The new factor of the fibre cotangent
determinant is $(\det S)^n(\prod_i Z_i)^d$. At the next step
the kernel of $L_a/yL_a\to L_{a-1}/L_a$ is $uS$, so the determinant
of W changes by $u^d$. Multiplication gives the formula globally.

## 2. A complex and its K-polynomial

On $V\times V^\vee$ give the variable $B_{ji,p}$ paired with
$A_{ij,p}$ weight $\beta/v_{ijp}$. Here the subscript p of A
labels the level, and $B_{ji,p}$ is the coefficient of $y^p$.
The pairing is the coefficient of $y^{s-1}$ in the trace of AB.
The twist gives this polynomial weight $\beta$.

On $E\times V^\vee$ take the Koszul complex of the differential
in E of the pairing with $\pi$. Push it forward along
$\pi\times 1$ with derived direct image. Call the result
$\mathcal C_w$. Equivalently, introduce an independent A,
include the Koszul complex on $A-\pi$, and take derived global
sections in E. The graph equations are monic in separate variables.
Writing $K(\mathcal C_w)$ for the alternating character of its
derived fibre at the origin gives the next result.

**Theorem 1.** In independent variables the cleared numerator satisfies

$$ N_{n,s}[w]=\Delta\,\mathcal H_n[w]=\frac{\beta^e\delta}{(-\beta)^m}\,K(\mathcal C_w). \tag{1} $$

For every feasible direct mask and margins, the corresponding
summands before the cancellations inside the bound in §3 give
the signed sum of the flow weights on that fibre, after the same
normalization. No regularity of the critical equations is required.

**Proof.** A generator of the critical Koszul complex differentiating
a coordinate of weight v has weight $\beta/v$. Its degree j term
on E is therefore

$$ \beta^j\bigwedge^j T_E=\frac{\beta^j}{\delta}\,\Omega_E^{m-j}. $$

Here $\Omega_E^p$ denotes the bundle of p-forms. For the Euler
character, multiplying by $\delta/(-\beta)^m$ replaces the complex
of terms by the sum of the p-forms with coefficients $(-z)^p$.
The graph supplies $\Delta$. Compute the graded Euler characteristic
of these forms by the bundle projection to Y. The factors at a fixed
flag are

$$ \prod_{\text{steps}}\prod_{j\in I,\,k\notin I}\Omega(Y_k/Y_j)\quad\cdot\quad\prod_{i,j}\prod_{p < a_j}\Omega(v_{ijp}). \tag{2} $$

The denominators of the first product are the cotangent factors for
localization on Y. Those of the second are symmetric powers of the
fibre coordinates. The numerators are the exterior powers. Apply
Fehér, Rimányi and Weber, [*Motivic Chern classes and K-theoretic
stable envelopes*, arXiv:1802.01503v4, Proposition 7.5, p. 26](https://arxiv.org/pdf/1802.01503v4#page=26)
with compact base Y and zero auxiliary representation, separately
in each fibre degree. Their one-step calculation is (29), §8.4.
The grading scales all Z simultaneously. Each coefficient is finite
and we perform the summation before specializing nodes.

The identity

$$ \frac{1-\beta\,Y_j/Y_k}{1-Y_j/Y_k}=\beta\,\Omega(Y_k/Y_j) $$

accounts for $d_a(n-d_a)$ powers of $\beta$ per step. The scalar
of the difference operator supplies $\binom{d_a}{2}$ more. Thus
multiplying the sum of (2) by $\beta^e$ gives exactly the operator
word of *A lattice sum for every integral Macdonald pairing*,
`f8eca6e:notes/bdd_triple_kernel.md`, §3, (5)–(6). This proves (1).

For the finer statement, mark the graph generators individually
by the direct slots. Choosing a subset P gives the factor

$$ \prod_{(i,j,p)\in P}(-v_{ijp}). $$

Fix the two through margins in the Euler characteristic of the
forms. Theorem 1 of *Flow polytopes for arbitrary inputs and a
positive formula for two shifts*, `fd31fdf:notes/bdd_kernel_flows.md`,
§1, identifies that coefficient after normalization with the sum
over all intermediate routings. Restoring a feasible mask puts
every such routing in the bounded model, since the return condition
only uses the total margins. This is the erasure argument of
[the stabilization proof](macdonald_flow_stabilization.md), §2.
The equality is on the fibre as a whole. A single routing can
have poles. ∎

Consequently the integral combination for any first input gives
a complex by finite sums, character twists and parity shifts. For
integrality of the elementary coefficients use
`8ee4644:notes/bdd_first_column.md`, §§1–4. Those scalars alone
specify no maps between word complexes.

## 3. Why the bounds hold before taking an alternating character

Write $\mathsf D:=V^\vee$ for the A-coordinate labels and let
$\mathsf F$ be the fibre coordinate bundle of E on Y. Its weights
at a fixed flag are the selected levels. Write
$\mathsf K:=\ker(\mathsf D\to\mathsf F)$. We remove the common
determinant character in §2 throughout this section. The row and
column exponents of a generator will be called its margins.

**Theorem 2.** Every weight of the derived fibre of $\mathcal C_w$
at zero, after the common shift in (1), has margins in the projection
of the flow polytope. One can keep the free terms at all feasible
margins with the exterior labels and cancel all the others. The
result is a finite equivariant free complex representing the same
derived direct image. Its homology need not be concentrated in one
degree.

**Proof.** Put $A=B=0$. The critical differential vanishes. On
each form degree p the remaining complex is the Koszul complex of
the evaluation coordinates of $\pi$ with coefficients in
$\Omega_E^p$. On a bundle chart these equations are the fibre
coordinates and redundant linear combinations of them. They cut
out the zero section. Their homology sheaves in degree i on Y are

$$ \bigwedge^p(\Omega_Y\oplus\mathsf F)\otimes\bigwedge^i\mathsf K. \tag{3} $$

The kernel of the evaluation map gives precisely the redundant
generators, and the zero section splits the cotangent sequence.
The spectral sequence of these homology sheaves reduces the claim
to a weight bound for their cohomology.

**Charge bound on the flag tower.** Give $Z_i,X_j$ arbitrary
integral charges $c_i,d_j$ and u charge zero. In this paragraph
$d_j$ denotes a charge, independently of the word sizes. For
every cohomological degree the upper bound is

$$ s\sum_{i,j}\max(0,c_i+d_j). \tag{4} $$

First perturb the charges by small rational amounts to separate
the X charges, and clear denominators. On a pivot chart order
the current basis by charge. Use the echelon cells with **positive**
coordinate charges set to zero, and the negative ones free.
For one Grassmannian these are the ordinary Schubert cells for
this ordering. Their filtration follows directly from the ranks
of the images of the successive initial coordinate spans in the
quotient. At each step the lattice basis on the preceding chart
is equivariant and gives the next Grassmannian chart over it.
Refine the filtration of the base by the fibre cells above each
stratum. This gives a finite filtration by locally closed affine
cells ordered by closed unions. Each cell lies in a pivot chart
as the coordinate subspace just described. In particular the
chart choices need only hold over the preceding cell.

For clarity, a cell is closed in the open complement of the
earlier cells. To compute cohomology supported there, excise to
its chart in that open set. The whole cell is present, so removing
any earlier cells disjoint from it does not change cohomology
with this support. Local cohomology there for the structure sheaf
uses polynomials in the negative coordinates and strictly negative
powers of every positive coordinate, by tensoring the one-variable
localization complexes. For a vector bundle tensor with this module
on the affine chart. Filter by total pole order. The successive
quotients only see the bundle on the cell, since multiplication by
a normal coordinate lowers the order. On the cell the bundle has
an equivariant frame of the weights of its fibre at the fixed point.
Indeed all cell coordinates have strictly negative charge. Lift a
weight basis at the origin to homogeneous sections and use induction
downward in charge on this finitely generated graded module. The
resulting surjection of bundles of equal rank is an isomorphism.

Each positive coordinate differential of the base can occur
at most once. Its charge is cancelled by the required negative
power. The other base charges are nonpositive. The two fibre
exterior factors in (3) together select a subset of the $n^2s$
coordinate labels, since their weights partition $\mathsf D$.
This proves (4) on each cell, hence globally by the localization
sequences. Remove the perturbation by continuity.

Arbitrary charges give the support function of the image of the
cube $[0,s]^{n^2}$ under the margin map. Equivalently, the negative
individual charges give nonnegativity, opposite constant charges
give equal totals, and charges $1_I,-1_J$ give

$$ r(I)-c(J)\le s\,|I|(n-|J|). $$

These are the cuts for a return table. Integrality follows
from the integral flow criterion in
[MacdonaldFlowCuts](../StanleyConj/MacdonaldFlowCuts.lean).
In particular the bound holds for homology, even at weights
where cancellation between degrees might hide a violation.

**Free terms and cancellation.** Take the Čech complex in E
and split its differentials into cohomology and contractible
pairs over the ground field in each weight. The other differentials
lower total Koszul degree, so eliminating those pairs in the total
complex uses finite sums. The free terms left before the next
cancellation are the cohomology of the forms times the graph
exterior generators. There are only finitely many terms per
margin. Indeed, in the bundle degree filtration of the p-forms
the pieces on Y are

$$ \bigwedge^a\Omega_Y\otimes\bigwedge^{p-a}\mathsf F\otimes\mathrm{Sym}^j\mathsf F. $$

The total Z degree is $p-a+j$. Each such bundle has finite
cohomology and the same cell calculation with negative individual
charges gives nonnegative through margins. The two through totals
are equal by the common scalar action.

Over the origin, the differential preserves total margins and
critical Koszul degree. Each infeasible block is acyclic by (3)–(4).
Contract those blocks, choosing splittings in each weight. The
same elimination over the polynomial ring is finite on each
generator. Indeed every perturbation using a B variable decreases
critical degree. With that degree fixed, every term using an A
variable strictly decreases the total sink margin of the target
generator. The contracting maps preserve both quantities.
Thus the lexicographic pair of nonnegative integers decreases,
and the usual geometric series for eliminating pairs terminates.
Equivalently, for contraction h of the excluded summands and
perturbation d, the inverse of $1+hd$ is the locally finite
sum of $(-hd)^j$. This leaves the stated free complex. ∎

In particular the signs and shifts in a fibre can be obtained
from cohomology of forms, without choosing generators from the
already summed Laurent polynomial. The graph differential on
the initial complex replaces one exterior generator by its
coordinate minus its evaluation. The evaluation transfers its
endpoint pair into the through margins. After elimination a
differential can represent several such operations.

## 4. Both kinds of wall from one pair of equations

**Theorem 3.** The homology of $\mathcal C_w$ is supported on
$AB=BA=0$ over $R_s$. At a fixed point on either wall, the
differentials of these two matrix products supply the whole
forced double star.

**Proof.** Change the basis of the source lattice and the target
by invertible matrices over $R_s$. The source action lifts to
the flags. The target action also lifts, since the lifted matrix
kills the final lattice. The two actions are algebraic on E in
the finite truncation. Differentiating the pairing along them
at a critical point gives the top coefficient of the trace
against arbitrary matrices over $R_s$ of BA and AB, respectively.
This trace pairing is perfect, proving the support assertion.
The ordinary support suffices here. One can filter a coherent
module supported on a closed subscheme by powers of its ideal.

On a subtorus the equivariant class at the origin can be evaluated
at any fixed point of the affine representation. For instance,
evaluate a finite equivariant free complex there. Its alternating
character is independent of the values of the differentials.
At a chosen point, take independent linear parts among the local
equations. The corresponding semi-invariant equations are part of
a regular system of parameters. The K-polynomial is divisible by
the Euler product of their weights. Indeed after the ideal
filtration one is pushing modules from this smooth local complete
intersection, whose derived self-intersection at the point has
the Koszul exterior factors. This argument can equivalently be
performed in the completed graded local coordinates.

* On $v_{ijp}=1$, set $A_{ij}=y^{s-1-p}$ with all other entries
  zero and take $B=0$. The linear equations set the coefficients
  through degree p in row j and column i of the B variation to
  zero. Thus they contribute $1-\beta/v_{klh}$ for every site
  in row i or column j through level p, counted once. Reversing
  the monomial replaces this by $1-v_{klh}/\beta$ up to a unit.
* On $v_{ijp}=\beta$, set $B_{ji}=y^p$ and $A=0$. The same
  equations now set the A levels from p through $s-1$ in the
  double star to zero. The factors are $1-v_{klh}$.

These are precisely the factors of `b0e09dd:notes/bdd_route_walls.md`,
§4, Theorem 5 and (14), also proved by the word recurrence in
[MacdonaldFlowWalls](../StanleyConj/MacdonaldFlowWalls.lean).
For an upper pivot and a lower pivot sharing a row or column
with lower level at most upper level, setting both entries
nonzero violates one of the two products. The class therefore
vanishes there. This recovers paired vanishing geometrically. ∎

For several upper pivots in distinct rows and columns, the
linear equations give the union of the corresponding sets of
levels, each site once. The same holds separately for lower
pivots. One must not multiply the two lists independently at
mixed walls. The linearized equations then contain both
variations. Section 6 explains the common sites in the family
where the flag is unique.

For comparison, Mickler, *Macdonald Littlewood-Richardson
coefficients via congruences*, `hidden_structure_2/wall_factorization_2.tex`,
blob `0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`,
`thm:wallfacttri` and `rem:wallgeometry`, obtains the simple
wall from the projected star of a triangulation. Here the
double star specifies linear equations on a dual matrix.
The proof gives the common factors and leaves determination
of the residual polynomial to the word calculation.

## 5. One flag for each skew shape with a specified first input

Take nonempty $\nu\subsetneq\lambda$. Use zero-based physical
columns i, $V_i:=\nu'_{i+1}$, $L_i:=\lambda'_{i+1}$,
$h_i:=L_i-V_i$. The growing columns have $h_i>0$. Let
$k:=|\lambda|-|\nu|$ and let h be the number of occupied rows.
Define

$$ o_0:=0,\qquad o_j:=\max(0,L_j-V_{j-1})\quad(j>0). $$

Thus $o_j$ counts rows in which both columns $j-1,j$ grow.
Each finite row interval has one fewer adjacent pair than cells.
Put $r:=\sum_j o_j=k-h$. **Choose $\mu$** to have first column
of height h followed by the positive $o_j$ in decreasing order.
Set $s:=\max o_j$ with value zero for no overlaps. Let $\tau$
be $\mu$ with its first column removed. Its row lengths are

$$ d_a:=\#\{j:o_j\ge a\},\qquad 1\le a\le s. $$

**Lemma.** The ordinary Littlewood–Richardson coefficient of
$(\mu,\nu;\lambda)$ equals one.

**Proof.** Expand the dual Jacobi–Trudi determinant for $\mu$
along the first row. The leading term is $e_h s_\tau$.
Every other term has a factor $e_{h+i}$ with $i>0$. Vertical
Pieri cannot add that many cells on the way from $\nu$ to
$\lambda$. With $e_h$ there is exactly one choice, the leftmost
new cell in every occupied row. This gives a partition, since
in a block of equal initial row lengths the occupied rows form
a prefix. The remaining column lengths are the $o_j$.

In the ordinary Jacobi–Trudi determinant for $\tau$, consider
the ordered horizontal strips of sizes $d_a-a+\sigma(a)$.
The first t strips can add at most

$$ \sum_j\min(t,o_j)=\sum_{a\le t}d_a. $$

But $\sum_{a\le t}\sigma(a)\ge\sum_{a\le t}a$. Thus equality
holds for every t and the permutation is the identity. There
is one chain, filling each column from the top as soon as possible.
Its intermediate column heights are the minimum of the final
height and the height after the vertical strip plus t, hence
weakly decreasing. This proves the assertion. ∎

This uses Macdonald, *Symmetric Functions and Hall Polynomials*,
2nd edition (1995), I (3.4)–(3.5) and I (5.16)–(5.17).
The repository uses the same conventions in
[Schur](../StanleyConj/Schur.lean) and
[SchurPieri](../StanleyConj/SchurPieri.lean).

### The physical point

Substitute $u=t^{-1}$, $\beta=qu$,
$X_j=q^{-j}u^{-L_j}$ and $Z_i=q^{1+i}u^{V_i+1}$.
In the jet matrix set

$$ (A_0)_{j-1,j}=y^{s-o_j}\quad(o_j>0),\qquad B_0=0, $$

with all other entries zero. The level $o_j-1$ at this position
has weight one. This is a torus fixed point. Its image as an
$R_s$-linear map has dimension r and chains of lengths $o_j$.

**Theorem 4.** For this choice of $\mu$ only the word indexed
by $\tau$ meets $A_0$ among the nonzero input terms. The map from
its incidence space E is an isomorphism over the open matrix
orbit containing $A_0$ in its image. The only fixed flag there
selects the columns with $o_j\ge a$ at step a. The complex near
$(A_0,0)$ resolves the smooth conormal bundle of that orbit with
the $\beta$ twist.

**Proof.** The first-column recursion of
`8ee4644:notes/bdd_first_column.md`, §2, (3), gives words of total
size at most r. In [MacdonaldFlowInput](../StanleyConj/MacdonaldFlowInput.lean)
every nonleading step decreases that bound. A map factoring through
the final quotient has image dimension at most the size of its
word. Thus only the top degree can meet the point.

In top degree the dual input is a scalar times $P_{\tau'}(t,q)$.
The elementary words indexed by $\kappa$ in it satisfy
$\kappa\trianglerighteq\tau$ by monic triangularity and the unitriangular
elementary basis change. Explicitly the leading monomial of
$e_\kappa$ has partition $\kappa'$ and coefficient one. This
is the dominance bound in `horizontalCoeff_support` and its proof.
Order each word by decreasing part size.

At $A_0$ the final lattice has to be the full inverse image
of the kernel, by dimension. At step t the lattice contains
$y^t L_0$ and the final lattice, so

$$ \sum_{a\le t}\kappa_a\le\dim(\mathrm{im}\,A_0/y^t\mathrm{im}\,A_0)=\sum_{a\le t}d_a. $$

Thus $\kappa=\tau$, with equality throughout. Every intermediate
lattice is forced to equal $L_l+y^t L_0$. This gives the flag
asserted above. In particular no sum over competing fixed flags
is required.

To check the open-orbit assertion, for any matrix in the image
of this tower the rank of $y^t A$ is at most
$r-\sum_{a\le t}d_a$, since that space is generated by the image
of $L_t/L_l$. At $A_0$ every bound is attained. The locus of
simultaneous attainment is open and is a single orbit. Indeed
choosing an entry of smallest y-order, rescaling by a unit and
eliminating its row and column reduces the matrix inductively to
diagonal powers of y. The ranks determine the exponents. On that
locus the kernels and the sums with $y^t L_0$ have constant ranks,
so the inverse flag is regular. The incidence variety is smooth
and reduced, and the two inverse morphisms agree on points, hence
as morphisms. The proper images of the other words miss $A_0$.

On this open set the critical equations require B to annihilate
the tangent space to the orbit. These are independent linear
conditions on B varying in a vector bundle. Their Koszul complex
is exact in positive degrees, and the graph projection identifies
its degree-zero image with the conormal bundle. ∎

## 6. The normal representation of the union cone

Use additive notation for direct sums of characters, with
$\overline{W}:=\beta W^\vee$. Write $\mathsf e(W)$ for the product
of $1-w$ over its weights with multiplicity. Let $D_s$ be the
multiset of the jet coordinates of A. Put

$$ O:=\sum_{i,j}\sum_{0\le p < \max(o_{i+1},o_j)}v_{ijp}, $$

where i and j range over growing columns and missing overlaps are
zero. This is the character of the orbit directions at $A_0$.
The left and right matrix products with a variation of basis
give exactly those coefficients, independently for each entry.
The conormal bundle at $(A_0,0)$ has normal character in the
two-matrix space

$$ D_s-O+\overline O. \tag{5} $$

The A equations remove the complement of the orbit and the B
equations are its twisted dual. In particular the B equations
are the upper star union of §4.

Use the sum of the following physical hook weights, one per
cell of $\mu$, writing a and l for arm and leg,

$$ P_\mu:=\sum_{\text{first column}}q^{-a}u^{l+1}+\sum_{\text{other cells}}q^{a+1}u^{-l}. $$

**Theorem 5.** In the prescribed ambient space $\mathcal V_s$
the scheme-theoretic union tangent cone is linear with normal
character

$$ \boxed{N_s=P_\mu+D_s-O+\overline O.} \tag{6} $$

In particular its minimal resolution is Koszul with these
generator weights. Passing to the actual union cone uses the
smoothness theorem and the ambient K-polynomial, beyond the
construction of the word complex.

**First compute the exact Euler product.** Write $a(\mu)$ for total
arm and $C_\mu:=q^{a(\mu)}t^{k(k+1)/2}$. The leading coefficient
of the word $\tau$ is

$$ \prod_{\text{first column}}(q^a t^{l+1}-1)\prod_{\text{other cells}}(q^{a+1}t^l-1). $$

Indeed the first-column factor is the discarded hook product
and the second is the reversed hook product of the transpose of
the remainder in swapped parameters. This follows from
`8ee4644:notes/bdd_first_column.md`, §1, (1)–(2) and the
top term in (3), using the leading elementary coefficient one.
It equals $\mathsf e(P_\mu)$ times the signed monomial

$$ (-1)^r q^{\sum_{\text{first column}}a}t^{h(h+1)/2}. $$

In (1) we have $D=\beta^n u^{-k}$, and the normalization becomes

$$ (-1)^r\beta^{\sum_a\binom{d_a}{2}}u^{-kr+\sum_{a < c}d_a d_c}. $$

The signs cancel. The exponent of $\beta$ supplies the remaining
arms. The two sums of binomial and pair terms add to $\binom r2$,
so the total monomial is exactly $C_\mu$. Evaluating the free
complex at the fixed point of §5 now gives

$$ \mathcal N_s(T)=C_\mu\,\mathsf e(P_\mu+D_s-O+\overline O). \tag{7} $$

By the [ambient theorem](macdonald_flow_tangent_cone.md), §§1–4,
(4) and (7), this is $C_\mu$ times the K-polynomial of the actual
cone in $\mathcal V_s$. No factor at a trivial direct coordinate
was divided out. Reinstating the endpoint factor gives the Macdonald
pairing as in (3) of that note.

### Why the Euler identity determines the normal weights here

By the lemma in §5 and [the smoothness theorem](stanley_8_5/smoothness_and_8_5.md),
§4, at `696deac`, the original cone is a linear Lagrangian
subspace of the ambient product of Hilbert tangent spaces
$V_{T}$. The Lean smoothness statement is
[UnionCorr.StanleySmooth.statementS_holds](../StanleyConj/SmoothHornFinal.lean).
For the Lagrangian assertion one can also restrict the product
two-form with the output sign reversed to the smooth locus.
It vanishes on the dense distinct-point graph and hence at the
smooth monomial point. Its character in the coordinate convention
is $\beta$. Thus the actual normal character N satisfies

$$ N+\overline N=V_{T}. $$

Use the notation of `879bab1:notes/macdonald_flow_tangent_cone.md`,
§§2–3, (5)–(7). Let $W:=I_\nu/I_\lambda$ with multiplication
maps $A_x,B_y$. Let H be its y-linear endomorphism space in the
coefficient convention and I the commutator image in $qH$.
The discarded high levels have character $P_s=qH-qH_s$, the
added slots are $J_s=D_s-qH_s$ and C denotes the nested normal.
The change of ambient space removes and adds actual normal
directions. Accordingly the prediction (6) gives in $V_{T}$

$$ N':=C+P_s+P_\mu+D_s-O+\overline O-J_s-\overline I=C+P_\mu+qH-O+\overline{O-I}. \tag{8} $$

By Proposition 4 of `98eda0f:notes/bdd_module.md` and the
splitting in the ambient note, §3,

$$ V_{T}=C+\overline C+T_\mu+(qH-I)+\overline{qH-I}. $$

Since $P_\mu+\overline{P_\mu}=T_\mu$, this gives
$N'+\overline{N'}=V_{T}$. All the variables of the Hilbert
tangent spaces have nontrivial weights. The same holds in (7).
Indeed $v_{ijp}=1$ requires $j=i+1$ and $p=o_j-1$, so its slot
belongs to O. A weight $v_{ijp}=\beta$ requires $i=j$ and
$p=h_i$, outside O. The change-of-ambient factors are nonzero
by §3 of the ambient note. We may compare the products in
the Laurent fraction field, obtaining $\mathsf e(N')=\mathsf e(N)$.

Here is the uniqueness argument. Write $D'=N'-N$. The equality
of Euler products gives $D'+(D')^\vee=0$. Indeed on each primitive
lattice line orient the monomials in one direction by inversion,
discarding units. For the largest multiple present, the order
at a primitive root of that order in the primitive character
detects its combined multiplicity from the two signs. Different
lines do not contain the same prime divisor, as is seen by
extending the primitive character to a lattice basis. Descend
through the multiples. But also $D'+\beta(D')^\vee=0$, so
$(1-\beta)(D')^\vee=0$ in the Laurent polynomial ring. Thus
$D'=0$. This proves (8) and hence (6) as actual characters. ∎

### Description using only the skew module

Inside $qH$ let U denote the sum of the two subspaces of y-linear
variations f satisfying, respectively,

$$ f(\ker A_x)=0,\qquad \mathrm{im}\,f\subseteq\mathrm{im}\,A_x. $$

This notation for U is local to this description. The commutator
image I is contained in the sum, since one composition kills the
kernel and the other has image in the required space.
In the original ambient product (8) becomes the direct sum

$$ \boxed{N=C+P_\mu+(qH/U)+\overline{U/I}.} \tag{9} $$

Indeed the chain map from i to j at level p sends the initial
generator to $y^{h_j-1-p}$ times the target generator. It exists
for $p < \min(h_i,h_j)$. The kernel on chain i starts at exponent
$o_{i+1}$ and the image in chain j has length $o_j$. Hence the
two conditions pick exactly $p < o_{i+1}$ or $p < o_j$. This
description also works for linear combinations by testing the
successive basis vectors in each chain. Thus O consists of U
and the sites G of O in $J_s$.

These extra sites occur in complementary pairs. For a site with
$h_j\le p < o_{i+1}$ the partner is

$$ (j,i+1,h_j+o_{i+1}-1-p). $$

The new level is in the same interval. Its short chain is now
the source, and direct substitution shows that the two weights
multiply to $\beta$. This bijects the sites with short target
and those with short source. They exhaust G and cannot overlap,
since $o_{i+1}\le h_i$ and $o_j\le h_j$. Consequently
$G=\overline G$. Substituting $O=U+G$ in (8) proves (9).

In the jet ambient (6) an equivalent disjoint listing is
$P_\mu+(D_s-J_s-U)+J_s+\overline U$. In particular simply
concatenating all the B factors from the upper stars with
all the A factors from the lower stars counts the common
sites twice when G is nonempty. The correction is a whole
multiset, even if several sites have equal specialized weights.

**Scope of the geometric comparison.** In the jet model the
conormal bundle is smooth at the chosen point and its tangent
cone has the linear Koszul resolution of (5). Tensor with the
Koszul complex for the hook lines $P_\mu$. By (6) this list
identifies, after choices of equivariant bases, with the normal
equations for the actual linear union cone in $\mathcal V_s$.
To compare resolutions over different polynomial rings take the
Koszul complex on the common normal variables and extend by
the free tangent variables on each side. This identifies the
minimal resolutions in that sense. It gives neither a canonical
map between the two ambient varieties nor a flag resolution of
a general singular union germ. For $s=0$ the word is empty,
and just the first-column hook lines remain in (6).

## 7. Exact checks

Run `python3 -B tools/check_flow_jets.py --size 13`. The
[checker](../tools/check_flow_jets.py) uses column lengths and
integer characters. It tests 14,316 pairs with nonempty initial
and skew shapes through output size 13. Of these, 2,609 have
capacity at least two and 1,881 have nonempty G. It computes
the Schur coefficient independently by expanding dual
Jacobi–Trudi and vertical Pieri. It compares the single
selection path with (5) and (7), allowing only exact inversion
of binomials. It computes I by solving the simultaneous
centralizer equations on the skew cells and U by applying the
two subspace tests, checks the pairing on G and verifies (8)–(9)
and the Lagrangian identity. In the cyclic cases it checks the
normal representation against the linear graph calculation.
These are character checks. The proof that these characters
give the actual normals uses smoothness as in §6.

For $T=((2,2),(2);(2,2,2))$ the flag selects column 1 twice
in zero-based indices and the pivot is a unit over
$\mathbb C[y]/(y^2)$. The A normals have weights $q^2/u,q^2$.
The B normals have weights $u,u^2$ each twice, and $\beta,\beta u$.
The four remaining hook weights are $u^2/q,u/q,q/u,q$.
Together these reproduce (13) of the [ambient note](macdonald_flow_tangent_cone.md).
The complex at this point has a Koszul model on twelve linear
equations after passage to the cone.

There is also a separate comparison **before** the physical
restriction. The script expands the fixed-flag terms (2) in
$X_0/X_1$ at zero, keeping the two Z degrees separately, and
restores the four input coefficients of
`fd31fdf:notes/bdd_kernel_flows.md`, §5, (13). It matches all
85 through-margin Laurent polynomials obtained by exact division
in the [edge enumeration](../tools/check_flow_tangent_cone.py).
That enumeration covers 194,878 flows in 4,624 fibres. The
checker also verifies one degree above the bound separately
for every word and every sink margin occurring in the test.
This comparison uses neither a numerical evaluation nor a choice
of differentials on the union cone. The general arguments here
are written proofs. They have not been formalized in Lean.
