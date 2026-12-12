# Mixed Stanley hook counts from a rigid honeycomb

**12 December 2026.** This is a written proof and an
[exact Python algorithm](../scripts/stanley_honeycomb_hooks.py).
The input is a rigid integral hive, equivalently the unique LR tableau
with its inner shape. The algorithm uses no interpolation, additional
LR coefficients or symmetric function pairings. Lean proves the
[binary rule for every multiplicity-one triple](stanley_honeycomb_formula.md#lean-proof-status).
The simultaneous interval formula below has a written proof.

For a single hook or a complete labeling of the boxes, the
[short formula for the diagram](stanley_honeycomb_formula.md) uses just
the root decomposition, intersections and a signed matrix read from
the shapes. The [worked examples](stanley_honeycomb_examples.md) show
the binary rule at fixed densities. The interval version below describes
variation with density.

## The interval rule

Let $T=(\mu,\nu;\lambda)$ have Schur coefficient one. Write $r$ for the
number of rows of $\lambda$. Decompose the rigid honeycomb into its
distinct primitive components with root densities $m_1,\ldots,m_h$.
Keep the boundary rows of each component in their original positions
when adding components. Write $m$ for the vector of densities.

**Theorem.** Fix a leg $0\le\ell<r$. The primitive components determine
$3(r-\ell)$ triples of nonnegative integer vectors $(b,p,c)$ with
$b\le p\le c$ coordinatewise. For each triple, put

$$ L=b\cdot m,\qquad P=p\cdot m,\qquad R=c\cdot m. $$

Give one lower hook to every arm in $[L,P)$ and one upper hook to every
arm in $[P,R)$. Add the contributions with multiplicity. In particular,

$$ \boxed{n_L(a,\ell)=\#\{L\le a<P\},\qquad n_U(a,\ell)=\#\{P\le a<R\}.} $$

The same triples work for **every** choice of nonnegative integral
densities on these components. Zero densities are allowed, with the
original row padding. Empty intervals contribute nothing. For the
empty hive all counts are zero. An immediate consequence is that
horizontal stretching by $N>0$ replaces each arm $a$ by the $N$
consecutive arms starting at $Na$, with the same states and legs.

The two endpoint lists come from row differences. The cuts $p$ describe
how the components meet in spaces of row coefficients. They require
a calculation on the support, detailed in §2. Once the lists are known,
one query uses only dot products and comparisons. No matching is needed
if one uses the equivalent difference of counts

$$ n_L(a,\ell)=\#\{P>a\}-\#\{L>a\},\qquad n_U(a,\ell)=\#\{R>a\}-\#\{P>a\}. $$

The three multisets are canonical. A matching between them need not be.
An interval need not represent boxes of a single row. Pool the boxes of
each arm and leg across the three partitions, assign these **effective**
counts in any order, then reverse the output states to record $D_T$.
The [one-hook and uniqueness argument](stanley_tableau_splits.md#4-why-the-pivot-signs-are-reversed)
gives $G_T=[D_T]$ for the common Jack and Macdonald diagram.

## 1. Which honeycomb and which roots

Use the triangular grid of side $r$ with weight $w=\lambda_1$. In the
notation of Bercovici, Collins, Dykema, Li and Timotin,
[*Intersections of Schubert varieties and eigenvalue inequalities in an arbitrary finite factor*, v1, §2, p. 8](https://arxiv.org/pdf/0805.4817v1#page=8),
the three boundary lists, indexed from one, are

$$ \alpha_i=w-\mu_i,\qquad \beta_i=w-\nu_i,\qquad \gamma_i=\lambda_{r+1-i}. $$

Indeed the three Schubert partitions are the two inputs and the rotated
complement of the output in the rectangle. A subset $I$ gives parts
$w+i-I(i)$. The authors record the integral count and rigidity at
multiplicity one. Alternatively the fixed-boundary polytope is rational,
so a second real solution would give a second integral solution after
stretching, contrary to [Knutson, Tao and Woodward, *The honeycomb model of GL(n) tensor products II*, v2, §6.1](https://arxiv.org/pdf/math/0107011v2#page=26).

Take one edge from each equivalence class of root edges.
[Bercovici, Collins, Dykema, Li and Timotin, v1, Theorem 3.5 and Corollary 3.6, pp. 18–20](https://arxiv.org/pdf/0805.4817v1#page=18)
construct the primitive extremal measure of density one on each such
root and express the original measure as their sum weighted by the
root densities. This is the published input about roots.

Here is the identification with the
[horizontal atoms](stanley_tableau_splits.md#2-why-the-atoms-and-axis-counts-are-canonical).
Weight and boundary add. Every summand satisfies $\gamma_r\le w$ with
its own weight. Equality in the original measure forces equality for
each summand. Thus each weight is its output width and there is no
nonzero summand with empty output. A decomposition into integral measures
therefore gives a decomposition into positive triples. Conversely choose
an integral measure for each summand of a positive splitting on the same
grid. The sum has the original boundary and weight, hence equals the
original measure by rigidity. The same addition and uniqueness argument
works for integral LR triangles. A primitive extremal measure cannot
split integrally, so its triangle is an atom. The multiplicities in the
two decompositions agree.

The implementation uses the equivalent hive coordinates of
[Pak and Vallejo, *Combinatorics and geometry of Littlewood-Richardson cones*, 13 November 2003, Lemma 3.1 and Theorem 4.1, pp. 6–7](https://www.math.ucla.edu/~pak/papers/liri91.pdf#page=6).
In row $j$ of the hive store $h_{0j},\ldots,h_{jj}$, starting with
$h_{00}=0$. Take successive differences of the list

$$ 0,\quad h_{0j}-h_{0,j-1},\quad\ldots,\quad h_{j-1,j}-h_{j-1,j-1},\quad h_{jj}-h_{j-1,j-1}. $$

This inverts their linear map and gives row $j$ of the LR triangle.
Find a primitive ray by [making further inequalities tight](stanley_tableau_splits.md#how-to-find-a-split).
Subtract the largest multiple allowed by the entries and slacks. This
extracts the whole root density in one operation. Repeat until zero.

Every nonnegative integral combination of these components still has
Schur coefficient one. It is a summand of some stretch of the original
triangle. Two fillings of that summand would give two different fillings
after adding the fixed complement. This observation will let us vary
the densities freely in §4.

## 2. Computing the cuts

Rows and columns now start at zero. Fix an integer $s$ and a common
output height bound $r$. Use $s=-\ell$ to answer the question. The
recursion also uses positive $s$. Work over the rationals. The coordinate
space $V_s$ has one axis $e_u$ for each shape and source row $i\ge0$
such that the target row $t=i-s$ satisfies $0\le t<r$. Here $u$ denotes
the pair of shape and source row. On that shape write $d_i$ for its
width in row $i$, extended by zero. Use the same coordinates for every
component, including those with fewer than $r$ rows.

For each component $j$, define two integers on each axis using its widths,

$$ b_{uj}=d_i-d_t,\qquad c_{uj}=d_i-d_{t+1}. $$

At $s=-\ell$ these give the start vectors $b_u$ and end vectors $c_u$.
Compute a decreasing sequence of subspaces $F^j_k$ of $V_s$ for every
component as follows.

**A single box.** One input and the output coincide. Use two vectors
of coefficients, each with a 1 on both nonempty shapes. The first goes
from the outside corner $(1,0)$ to $(0,0)$, the second from $(0,1)$ to
$(0,0)$. All remaining entries are zero.

**A larger primitive component.** Transpose it, split into primitive
components, and apply this same construction to the sum as described
below. Exchange row and column in both source and target of the resulting
vectors. The [termination argument](stanley_tableau_splits.md#2-why-the-atoms-and-axis-counts-are-canonical)
shows that the transposed sum has at least two terms counting repetitions.
Every child therefore has smaller output size. The
[transposition algorithm](stanley_tableau_splits.md#how-to-find-a-split)
uses only the given triangle.

**From corner vectors to subspaces.** A vector of weight $(k,s)$ records
arrows from outside corners $(d_i,i)$ to inside boxes $(d_i-k,t)$.
Copy each coefficient down the run of equal source widths, increasing
both row indices together. Stop when the target leaves the shape.
Record each resulting coefficient on its axis $e_u$. For each $k$ take

$$ B^j_k=\operatorname{span}\{e_u:b_{uj}\ge k\},\qquad F^j_k=B^j_k+\operatorname{span}\{\text{extended vectors of weight }(k,s)\}. $$

A jump is an index $k$ with $F^j_k\ne F^j_{k+1}$.
Section 3 proves nesting. Thus one may accumulate these vectors and axes
in descending order of $k$. Every space is zero for large $k$ and full
for sufficiently negative $k$.

**Joint jumps.** For a tuple $p$ of jump indices, one per component, set

$$ U_p=\bigcap_j F^j_{p_j},\qquad f(p)=\dim U_p-\dim\left(\sum_{q\ge p,\ q\ne p}U_q\right). $$

Take $f(p)$ copies of $p$ as cuts. Section 4 proves that the component
flags have a common adapted basis. In that basis $U_p$ consists of
the span of vectors with jumps at least $p$ in every coordinate.
Consequently $f(p)$ counts the basis vectors with **exactly** those
jumps. One can process the flags one at a time. Extend each previously
attained tuple by the jumps of the new flag and intersect the spaces.
Visit the tuples in descending lexicographic order. Keep an intersection
only when it increases the rank of the running span, with multiplicity
equal to that increase. Every strictly larger tuple has already appeared
and incomparable tuples cannot account for a vector of exact jump $p$.
At each stage at most $\dim V_s$ tuples are retained.

**From a sum back to corner vectors.** Only internal steps need this
operation. For densities $m$ take

$$ F_k(m)=\sum_{p\cdot m\ge k} U_p. $$

Use the widths of the sum. Project onto the coordinates satisfying
both $d_i-d_t<k\le d_i$ and the outside corner condition
$(i=0\text{ or }d_i<d_{i-1})$. Place those coefficients on
the arrows above and take a basis of the image. Treat each weight
separately. Only second weights present among the children can occur,
by the dimension argument in §3.

At the outermost step just use the three lists of endpoints and cuts.
Section 5 proves that two ordinary bipartite matchings under coordinatewise
inequality give the claimed intervals.

## 3. Why a sum gives intersections of flags

We prove the calculation using the tangent of the reduced union
correspondence over the complex numbers. All the spaces constructed in
§2 have rational bases. We use [Statement (S), the product of germs at
separated supports and the description of the fixed locus](stanley_tableau_splits.md#2-why-the-atoms-and-axis-counts-are-canonical).
No tangent space has to be supplied as input.

**The row filtration.** For a triple $A$, let $W^A_{k,s}$ be its tangent
space of weight $(k,s)$ at the monomial point. Use the definition of
$F^A_k$ in §2 with the actual tangents for the corner vectors. A row
relation $x^{d_i}y^i$ has correction a scalar times $x^{d_i-k}y^t$.
This is a standard monomial exactly when

$$ d_i-d_t<k\le d_i. $$

A nonminimal relation is a power of $y$ times the first relation in a
constant-width run. This proves the copying rule, including zero when
no earlier target row exists. Minimal relations generate the ideal, so
the corner coefficients determine a tangent. Write $D^A_k$ for the
span of axes with $d_i\ge k$. We have

$$ B^A_k\subseteq F^A_k\subseteq D^A_k,\qquad F^A_k/B^A_k\simeq W^A_{k,s}. $$

In particular projection back to the active minimal relations recovers
the full space of corner vectors.

For nesting, make the same local change of plane coordinates on all
three ideals. Use $x\mapsto x(1+zx)$, fixing $y$, or use
$y\mapsto y(1+zx)$, fixing $x$. These are analytic isomorphisms near
the origin. They preserve the monomial ideals and the reduced union
germ, since they transport disjoint unions and hence their closure.
After dividing by the unit on the source relation, the correction
acquires a factor $(1+zx)^{-k}$ or $(1+zx)^{-s}$ respectively.
Differentiating the action on tangent vectors at $z=0$ gives multiplication
by $x$ times $-k$ or $-s$. If either scalar is nonzero, this puts the
same coefficient vector in $F^A_{k-1}$, since terms lost on reduction
belong to $B^A_{k-1}$. When both indices vanish, $B^A_0=V_0$ and
$B^A_{-1}=V_0$. This proves nesting in all cases.

**Two summands.** If $A+B$ is a horizontal sum on our support, then

$$ \boxed{F^{A+B}_k=\sum_{u+v=k}\left(F^A_u\cap F^B_v\right).} \tag{1} $$

Here $u,v$ denote integers. Take a vector $z$ in one intersection.
Separate the two triples at abscissas 0 and $\tau\ne0$. In a fixed
shape write $a_i,b_i$ for their widths. The row relation and its
proposed first-order correction are

$$ x^{a_i}(x-\tau)^{b_i}y^i,\qquad z_i\,x^{a_i-u}(x-\tau)^{b_i-v}y^t. $$

Omit zero entries. Both exponents are nonnegative by the inclusions in
$D$. At the first center divide by the unit $(x-\tau)^{b_i}$. The
resulting correction is $z_i\,x^{a_i-u}(x-\tau)^{-v}y^t$.
The coefficient of order $j$ in the expansion of the unit factor is
the same on every row and shape. Its contribution is a scalar times
the projection of $z$ at weight $(u-j,s)$. This is a legitimate tangent
by nesting, and terms on the corresponding $B$ axes vanish in the
quotient. Only finitely many orders contribute. The same argument at
the other center uses the unit $x^{-u}$. Thus the corrections agree
with a pair of genuine local tangents. By the product of germs they
give a tangent at the separated point.

In each target row take the remainder modulo the monic polynomial
$x^{a_t}(x-\tau)^{b_t}$. Its coefficients are regular at $\tau=0$.
The lower terms of each source relation already belong to the standard
basis, so these coefficients give the derivatives of the normal forms
of the leading monomials. At zero they give precisely the active entries
of $z$, with the rest in $B^{A+B}_k$. The limit is tangent because
the family lies in the smooth locus near zero and the row coordinates
are injective on the tangent there. This proves inclusion from right to
left in (1).

**Dimension.** Two finite decreasing filtrations on a vector space
admit a common adapted basis. For each pair of levels choose a complement
in their intersection to the sum of the two intersections with one
index raised by one. These complements span by descending induction.
Their dimensions sum to the full dimension by telescoping, since the
two smaller intersections meet in the one with both indices raised.

Call the right side of (1) the convolution $F^A*F^B$. In such a basis
each jump of the convolution is the sum of the two jumps. Thus the
degree, defined as the sum of the jumps with multiplicity, is additive.
Equivalently

$$ \deg F=\sum_{k\in\mathbb Z}\left(\dim F_k-\mathbf 1_{k\le0}\dim V_s\right). $$

The $B$ filtrations also have additive degree since their row differences
add. Finally the family of separated points and its limit are fixed
by scaling $y$. On this smooth neighborhood the tangent bundle pulled
back to the parameter line splits into $y$-weight subbundles of locally
constant ranks. At separated points these ranks add by the product of
germs. Hence

$$ \sum_k\dim W^{A+B}_{k,s}=\sum_k\dim W^A_{k,s}+\sum_k\dim W^B_{k,s}. $$

Since each sum is $\deg F-\deg B$ for its triple, both sides of (1)
have equal degree. Inclusion at every level now gives equality at every
level. The zero triple has all jumps zero and acts as the identity.

## 4. Why all root components have a common basis

Arbitrary families of three or more flags can fail to have a common
adapted basis. Here the extra information is (1) for **all** nonnegative
integral combinations, including those with repeated components.

**Lemma.** Suppose finite integer filtrations $F(z)$ of a fixed space
$V$ are indexed by $z\in\mathbb N^h$, with all jumps of $F(0)$ zero
and $F(z+w)=F(z)*F(w)$. There is one basis adapted to them all.
The jump of each basis vector is a linear form in $z$.

**Proof.** Induct on the dimension, starting with zero. Choose $z_0$
maximizing the number of distinct jumps. For any $z$ take a common basis
for the pair $F(z_0),F(z)$. If the paired jumps are $q,p$, the jumps
of $F(Nz_0+z)$ are $Nq+p$. For large $N$ different $q$ blocks are
strictly ordered and cannot overlap. Two different $p$ values in one
block would increase the number of distinct jumps. Therefore $p$ is
constant on each block and $F(Nz_0+z)$ has exactly the same chain of
subspaces as $F(z_0)$.

Choose a nonzero vector $v$ in the top nonzero subspace of $F(z_0)$.
Let $d(z)$ be the largest index with $v$ in that level of $F(z)$.
The whole top block has this one jump relative to $F(z)$. If its
original jump is $q_0$, its jump after adding $z$ to $Nz_0$ is
$Nq_0+d(z)$. Now add $w$. The unchanged chain and the two-flag rule
give $Nq_0+d(z)+d(w)$ for large $N$. Comparing with adding $z+w$
at once proves $d(z+w)=d(z)+d(w)$.

Pass to the quotient by the line through $v$, with the image filtrations.
The image of a convolution is contained in the convolution of the
images. Taking the quotient subtracts $d(z)$ from each degree. The
additivity just proved forces equality at every level. Induction gives
a common adapted basis on the quotient.

It remains to lift that basis. Write $\epsilon_j$ for the unit vectors
of $\mathbb N^h$ and set

$$ S_j=F(\epsilon_j)_{d(\epsilon_j)+1}. $$

Each $S_j$ maps injectively to the quotient. Moreover $v$ cannot belong
to $S_i+S_j$. In a common basis for these two flags, every nonzero
coordinate of $v$ has both jumps at least the respective $d$ values.
Membership in the sum would make at least one jump strictly larger
on every such coordinate. This contradicts additivity of $d$ for the
pair. Hence lifts of the same quotient vector in any two of the $S_j$
agree. Lift each quotient basis vector into an $S_j$ whenever possible,
and arbitrarily otherwise. Together with $v$ these lifts split all
generator flags. Levels above $d(\epsilon_j)$ lie in $S_j$, and levels
at or below it contain the line. Convolution now gives the entire
family with the claimed linear jumps. This proves the lemma.

Apply the lemma to (1) using §1. Its basis gives exactly the spaces
$U_p$, multiplicities $f(p)$ and formula for $F_k(m)$ in §2. The
single-box vectors are the two simultaneous translations. Transposing
exchanges the two plane coordinates. This proves the recursive
construction of every filtration from its leaves.

## 5. Why the cuts fit between the endpoints

Set $s=-\ell$. In a fixed shape the relation in row $i$ multiplied
by $y$ equals the relation in row $i+1$ multiplied by
$x^{d_i-d_{i+1}}$. Consequently a vector in $F_k$ satisfies

$$ z_i=z_{i+1}\quad\text{whenever}\quad k>d_i-d_{i+\ell+1}, $$

with zero just beyond the last coordinate. Indeed under this inequality
neither entry is a free $B$ coordinate. When $k\le d_i$ the equality
is the coefficient of the standard monomial in the relation, interpreting
a missing correction as zero. When $k>d_i$ both entries vanish.

Let $C_k$ consist of all vectors satisfying these equalities. The common
coordinates $z_i-z_{i+1}$ on each shape make $C$ a coordinate filtration
with jumps $c_u$. Thus for every component we have
$B_k\subseteq F_k\subseteq C_k$ at every level. The three families
have respective common bases with jump lists $b,p,c$.

Express the common basis of $B$ in that of $F$. A nonzero matrix entry
requires $b\le p$ in every component, by inclusion. The matrix is
invertible, so some determinant term gives a perfect matching under
that inequality. Applying the same argument to $F$ and $C$ gives a
matching with $p\le c$. This proves the simultaneous interval bounds.

At $k=a+1$ the difference $\dim F_k-\dim B_k$ is the tangent
multiplicity of $(a+1,-\ell)$ and hence the effective lower count.
The difference $\dim C_k-\dim B_k$ counts **all** boxes of this type.
Indeed a box of arm $a$ in row $i$ has leg $\ell$ exactly when

$$ d_i-d_{i+\ell}\le a<d_i-d_{i+\ell+1}. $$

Subtracting gives the effective upper count. This proves the theorem.

## Running and checking the rule

Run `python3 scripts/stanley_honeycomb_hooks.py < hive.json` with the
hive rows in §1, or pass `--tableau` for the
[tableau format](stanley_tableau_splits.md#running-the-calculation).
The input is assumed to have Schur coefficient one. Pass `--leg 2` to
print the coefficient triples and their evaluations just for leg two,
without expanding the arms. For a single pair use the following calls
with `scripts` on the Python path.

```python
from stanley_honeycomb_hooks import Honeycomb, hook_count

model = Honeycomb.from_hive(hive)
triples = model.intervals(leg)
upper, lower = hook_count(triples, model.densities, arm)
```

`model.boundaries` identifies the primitive components in density order.
One can reuse `triples` at any other integral densities in that order.

The [test](../scripts/check_stanley_honeycomb_hooks.py) ran with
`sage -python -B scripts/check_stanley_honeycomb_hooks.py 10` on all
5,241 unique tableaux through output size ten including the empty
triple. It compared every homogeneous corner space and both hook counts
with the [interpolation method](stanley_tableau_splits.md). It also
checked the componentwise interval inequalities, reversal of root order
and specialization to each primitive ray. For every input with multiple
roots it compared the reused intervals against fresh calculations at
alternating densities 1 and 2 and at alternating densities 0 and 2. The two implementations share
the triangle arithmetic, transposition and sparse elimination.
