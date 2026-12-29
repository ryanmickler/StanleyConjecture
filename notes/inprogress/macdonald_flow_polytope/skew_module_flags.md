# The flow polytope, Macdonald operators and flags of the skew module

**13 December 2026.** Let $T=(\mu,\nu;\lambda)$ be a triple with
$\nu\subseteq\lambda$ and $|\lambda|-|\nu|=|\mu|>0$, and let W be the
skew module of λ/ν, defined in §1. The integral Macdonald pairing
$G_T=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$ is a combination of
coefficients of products of Macdonald difference operators, one product
for each elementary word in an expansion of the first input. This note
compares three ways to compute those coefficients: the algebraic
expansion in shifts, the combinatorial sum over Pieri chains, and the
geometry of flags of submodules of W. The results and their status are
as follows.

1. **Theorem 1** (§2). For every skew diagram and every elementary word,
   the zero scheme of the graph and critical equations of the
   [lattice construction](lattice_flags.md), at the physical pair of
   matrices defined in §2, is isomorphic to a scheme of flags of
   submodules of W. Written proof.
2. **Theorem 2** (§3). The torus-fixed points of this flag scheme
   correspond to the shift histories with nonzero coefficient, and these
   are the Pieri chains from λ to ν. Written proof. The correspondence
   between Pieri chains and fixed flags, as finite combinatorial data, is
   proved in Lean as
   [`MacdonaldFlow.SkewFlag.pieriEquivFixedFlag`](../../../StanleyConj/MacdonaldFlowFlags.lean).
3. **Theorems 3 and 4** (§§4–5). For words of total size $|\mu|$, the
   derived fibre of the complex of the lattice construction at the
   physical pair is identified, up to explicit exterior factors, with a
   Koszul complex on the cotangent bundle of a partial flag variety.
   Written proofs.
4. **Squares** (§5). The frame factor (6) of this Koszul complex has
   exactly c exterior generators of trivial weight, where c is the number of 2 × 2 squares
   in the skew diagram. The underlying count is proved in Lean as
   [`MacdonaldFlow.SkewFlag.card_betaEntries`](../../../StanleyConj/MacdonaldFlowFlags.lean).
   The computation of the weights is written.
5. **Theorem 5** (§5). The Taylor coefficient of order c at the value
   −1 of the homological variable of these complexes gives the integral
   Macdonald pairing of every triple, formula (9). For fixed ν and λ the
   same family of flag complexes serves every first input. Conversely
   the pairings determine these coefficients for all words of full size.
   Written proof, which uses the shift extraction theorem of a note on an
   unpushed branch (§5). Formula (9) is checked in exact rational
   arithmetic at two values of $(q,t)$ for all triples with
   $|\lambda|\le9$ (§7).
6. **Exact checks** (§7) of the fixed points and module conditions of
   Theorems 1 and 2, the tangent spaces, the
   square count and formulas (2), (8) and (10), with the commands and
   ranges.

A free resolution of the union tangent cone built from these flag
complexes is open. Section 7 states the comparison that remains. See
[three ways to compute a Macdonald pairing](three_computations.md) for an
overview, and the [hook resolution](hook_resolution.md) for the family
of first inputs whose flow polytope has one intermediate vertex.

## 1. Three descriptions of the same computation

Fix partitions $T=(\mu,\nu;\lambda)$ with $\nu\subseteq\lambda$ and
$k:=|\lambda|-|\nu|=|\mu|>0$. Use French notation: the longest row is at
the bottom, rows are numbered upwards and columns to the right, both
starting at zero. A *physical* cell is a cell of a partition, as opposed
to a lattice site of the flow polytope. For a partition ρ let $I_\rho$
be the monomial ideal of ℂ[x,y] whose standard monomials
$x^jy^i$ are the cells $(i, j)$ of ρ. The skew module is

$$ W:=I_\nu/I_\lambda. $$

Its basis consists of the k cells of λ/ν. Multiplication by x moves a
cell one step right and multiplication by y moves it one step up. The
result is zero if it leaves the skew diagram. The two maps commute.

| Question | Algebraic | Combinatorial | Geometric |
|---|---|---|---|
| What indexes a summand? | An elementary word in the expansion of the first input | The sizes of successive horizontal strips | The dimensions of successive flag quotients |
| What indexes a term of the shift operator? | A sequence of subsets of the shifted variables (§3) | A binary record of the columns that lose a cell at each step | A torus-fixed flag of lattices (§3) |
| When is the term nonzero at the physical nodes? | No factor of (2) vanishes | Every intermediate shape is a partition and the last remainder is a vertical strip | The flag is a flag of submodules satisfying (1) |
| What does the sum over flows compute? | A coefficient with prescribed margins | A direct mask and all compatible internal routings | An exterior summand of the graph equations and a character of differential forms |
| What can force the ordinary Euler characteristic to vanish? | A trivial factor in the change of frame (§5) | A 2 × 2 square in the skew diagram | An exterior generator of weight one among the frame generators (§5) |

There are two different ways to sum. At the origin of the matrix space,
expand the exterior algebra of the graph equations and group the
internal flows by their margins; this gives the sum over the flow
polytope. At the physical pair, sum over the fixed flags. A single
internal routing can have a pole on specializing the parameters, as at
$t=-q$ in the [square example](one_vertex_resolution.md#9-the-flow-resolution-conjecture).
Substitution of the physical nodes alone is regular in each summand of
the cleared numerator. No bijection between routings and flags is asserted. In the Lean Pieri sum of
[MacdonaldFlowPieri](../../../StanleyConj/MacdonaldFlowPieri.lean), a
chain is recorded by the binary record of the columns used at each
horizontal step, placed on diagonal direct edges
(`MacdonaldFlow.recordFlow`). A general flow with the same margins can
use many internal routings. The flow polytope and its size parameter R
are defined in [three computations, §2](three_computations.md#2-where-the-polytope-comes-from).
For every word given by a partition κ with $|\kappa|\le R$ and at most s
parts, Lean proves that the sum over the lattice points f of the flow
polytope of the edge and block weight of the word times the node
monomial $Z^{r(f)}X^{c(f)}$ equals the sum of the terms (2) over its
histories, at the physical nodes
([`MacdonaldFlow.clearedWordIdentity`](../../../StanleyConj/MacdonaldFlowKernelClearing.lean)).

**Notation.** Put $u:=t^{-1}$ and $\beta:=qu$. For a physical column j
let $`V_j:=\nu'_{j+1}`$ and $`L_j:=\lambda'_{j+1}`$ be its heights in ν and λ,
and $h_j:=L_j-V_j$. Only the n *growing* columns, those with $h_j>0$,
enter below. They keep their physical indices j in all exponents. The
overlaps are $o_0:=0$ and $o_j:=\max(0,L_j-V_{j-1})$ for $j>0$; thus
$o_j$ counts the rows in which both columns $j-1$ and j gain a cell. The
weights at the physical nodes are

$$ X_j:=q^{-j}u^{-L_j},\qquad Z_i:=q^{1+i}u^{1+V_i},\qquad v_{ijp}:=Z_i X_j u^p. $$

**Words and the two expansions.** The pairing is obtained by substituting
Macdonald difference operators for the elementary symmetric functions in
a polynomial attached to μ, extracting the coefficient of one shift, and
multiplying by endpoint factors (§5, Theorem 5). An elementary word
$d=(d_1,\ldots,d_\ell)$ specifies a product of elementary operators,
read backwards from the output. Let $r:=\sum_a d_a$. The steps are
positive, of size at most n, and $r\le k$. Larger steps or totals
contribute nothing. The empty word is allowed. Both versions in §§1–5 of
the note `bdd_triple_kernel.md` (*A lattice sum for every integral
Macdonald pairing*, unpushed branch `codex/bdd-circular-lattice`, commit
`f8eca6e`) are used.

- **The first-column expansion** removes the first column of μ. Its
  capacity is $s=\mu'_2$ and its words have $\ell\le s$. The remaining
  vertical strip has size $k-r$. An overlap $o_j>s$ makes the pairing
  zero, by §5 of that note.
- **The full input** is the expansion of $(-1)^kJ_{\mu'}(t,q)$, the
  integral Macdonald polynomial of the transpose with the two parameters
  exchanged, in products of elementary functions. Here $r=k$ and one can
  take $s=\mu'_1$, since every elementary product in this expansion has
  at most $\mu'_1$ factors. A growing column with $h_j>s$ makes every
  word zero.

For the flag comparison take $s\ge\ell$ and $s\ge\max_j o_j$. In §§4–5
take $s\ge\max_j h_j$ as well. These constructions use the cleared
numerator of a single word, formula (2), before the endpoint factors are
applied. Compare Mickler, *Macdonald Littlewood–Richardson coefficients
via congruences*, working copy `hidden_structure_2/wall_factorization_2.tex`
of the companion research repository, version of 7 December 2026, Git blob
`0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`: §3.3 (`subsec:kernels`) and
§4 (`sec:triangulations`) in the PDF compiled from that blob. The
triangulation average there (`subsec:triaverage`) is not used here.

## 2. The critical scheme of an arbitrary word

Use the [lattice construction](lattice_flags.md#1-the-geometric-space-of-a-word),
§§1–2. Write $R_s:=ℂ[[y]]/(y^s)$. In $M_0:=ℂ[[y]]^n$ give the generators
$e_j$ the weights $X_j$, and give y the weight u. The smooth projective
tower Y consists of lattices

```math
M_0\supset M_1\supset\cdots\supset M_\ell,\qquad
yM_{a-1}\subset M_a,\qquad
\dim(M_{a-1}/M_a)=d_a.
```

The bundle E over Y consists of the $n\times n$ matrices A over $R_s$
that kill $M_\ell$. An arbitrary linear map from $M_0/M_\ell$ to
$ℂ^n$ is the top coefficient of a unique such matrix. The graph map
from E to the space of matrices forgets the flag. The critical
equations of the complex $𝒞_d$ of the
[lattice construction, §2](lattice_flags.md#2-a-complex-and-its-k-polynomial)
(written $𝒞_w$ there, for $w=e_{d_1}\cdots e_{d_\ell}$) are the
derivatives on E, with B held fixed, of

```math
f_B(A):=[y^{s-1}]\,\mathrm{tr}(AB).
```

The *physical pair* $(A_0, B_0)$ is given by the following lifts to
ℂ[[y]], with every unspecified entry zero.

```math
(\widetilde A_0)_{j-1,j}:=y^{s-o_j}\quad(o_j>0),\qquad
\widetilde B_0:=\mathrm{diag}(y^{h_i}).
```

The lifts matter when $h_i\ge s$, in which case the corresponding entry
of $B_0$ itself is zero. Both matrices are fixed. An A coordinate at
level p is its coefficient of $y^{s-1-p}$, and it has weight
$v_{ijp}$. The paired B coordinate is the coefficient of $y^p$, of
weight $\beta/v_{ijp}$.

**Theorem 1.** Specialize the graph equations to $A_0$ and the critical
equations to $B_0$. The subscheme of E that they cut out, with its
ordinary scheme structure, is isomorphic to the closed scheme of flags
in W given by

```math
0=H_0\subset H_1\subset\cdots\subset H_\ell\subset W,\qquad
\dim(H_a/H_{a-1})=d_a,\qquad
xH_a\subset H_a,\qquad yH_a\subset H_{a-1},\qquad xW\subset H_\ell.
\qquad\text{(1)}
```

The condition on y applies for $a>0$. Each $H_a$ is a submodule. The
last quotient $W/H_\ell$ has dimension $k-r$ and is killed by x. For a
word of full size, $H_\ell=W$.

**Proof.** Let $M_B:=\widetilde B_0 M_0$ be the image of
$\widetilde B_0$, let $M:=M_0/M_B$, and put

$$ C:=y^{-s}\widetilde B_0\widetilde A_0. $$

This matrix has entries in ℂ[[y]]. Its only possibly nonzero entries,
from column j to row $i=j-1$, are $y^{h_i-o_j}=y^{L_i-L_j}$. Since
$h_j\ge o_j$, $C M_B\subset M_B$. In M identify $y^p e_j$ with the
functional dual to the cell in column j and row $L_j-1-p$. The weights
differ from those of the ordinary dual basis by the common factor
$u^{-1}$. On M the operators C and y are the transposes of x and y on W.

Check the equations over an arbitrary commutative ℂ-algebra as base,
locally where the flag quotients have chosen bases, with its power
series ring in place of ℂ[[y]]. Elementary modifications give free
lattices on these charts. The graph equations require $A_0$ to kill
$M_\ell$, equivalently $C M_\ell\subset M_B$ after cancelling the
diagonal powers of y. Differentiation in the fibre of E tests every
top-coefficient functional on $M_0/M_\ell$ against each column of
$\widetilde B_0$. This imposes precisely $M_B\subset M_\ell$.

At step a vary the current lattice and all later ones by $1+\epsilon\Xi$,
where $\epsilon^2=0$ and Ξ is any power series endomorphism of
$M_{a-1}$. These variations span the tangent bundle of Y locally.
Reduction modulo y gives every variation of the chosen Grassmannian
quotient. Subtract the change at the first step and repeat for the
remaining steps. In the original basis Ξ can have negative powers of y.

For a lift to E, differentiation along the moving lattice gives
$\dot A=-A_0\Xi$ on $M_\ell$ modulo $y^s$. Since $M_B\subset M_\ell$,
the resulting derivative does not depend on the lift. Write
$\mathrm{Res}$ for the coefficient of $y^{-1}$. Then

```math
\dot f_{B_0}=-\mathrm{Res}\,\mathrm{tr}
  (y^{-s}\widetilde A_0 \Xi\widetilde B_0)
  =-\mathrm{Res}\,\mathrm{tr}(C \Xi).
```

In a basis of $M_{a-1}$ the residue vanishes for all Ξ precisely when
C has no negative powers of y. Testing the individual matrix units times
all nonnegative powers of y gives exactly $C M_{a-1}\subset M_{a-1}$.
The last lattice already satisfies the stronger graph condition. These
tests are equalities over the base, including nilpotents.

Take $H_a$ to be the annihilator in W of $M_a/M_B$. The quotients
$M_0/M_a$ are locally free, so the annihilators are subbundles and
commute with base change. The inclusions give (1). Conversely the
preimages of the annihilators of a flag (1) satisfy the lattice
conditions and all the equations just checked. These maps are inverse
on families. For $s=0$ the only word is the empty word, every overlap
vanishes and x acts by zero. Both schemes are then points. ∎

## 3. Fixed flags are exactly the nonzero paths

A *history* chooses at step a a subset $I_a$ of size $d_a$ of the
growing columns. Let $a_j(\tau)$ count the selections of j in the first
τ steps, and write $a_j:=a_j(\ell)$. Columns that do not grow have
count zero. Immediately before a step, with τ the number of completed
steps, use the shifted nodes $Y_j:=u^{a_j(\tau)}X_j$. Put
$g(z):=(1-\beta z)/(1-z)$. The contribution of a history to the cleared
numerator is

```math
\prod_{\text{steps }I}\left(\beta^{\binom{|I|}{2}}
 \prod_{j\in I,\,l\notin I}g(Y_j/Y_l)\right)
 \prod_{i,j}\left(
 \prod_{0\le p < a_j}(1-v_{ijp}/\beta)
 \prod_{a_j\le p < s}(1-v_{ijp})\right).
\qquad\text{(2)}
```

Here i, j and l range over the growing columns. This is the expansion
(6) of the difference operators in §3 of `bdd_triple_kernel.md` (commit
`f8eca6e`), before histories with equal total shift are gathered.

**Theorem 2.** A history contributes a nonzero term to (2) if and only
if, for every τ, the column heights $L_j-a_j(\tau)$ define a partition
between ν and λ, and the final partition differs from ν by a vertical
strip. The histories with these properties are in bijection with the
torus-fixed points of the scheme (1).

**Proof.** All denominators in (2) are nonzero because distinct columns
have different exponents of q. The two final products impose precisely
$o_j\le a_j\le h_j$. The upper bound comes from the diagonal factor at
level $h_j$, where $v_{jjh_j}=\beta$. The lower bound comes from the
adjacent site $(j-1, j)$ at level $o_j-1$ when the overlap is positive,
where the weight is one. These bounds are exactly the conditions for the
final partition to differ from ν by a vertical strip, since the lower
bound says $L_j-a_j\le V_{j-1}$ for $j>0$.

The matrix of a step in the pivot chart of Y has coordinate weights
$Y_l/Y_j$ for selected j and unselected l. A step factor vanishes when
this weight is β. That requires $l=j-1$ and the height of the left column
immediately before the removal to be one less than the height of the
right column. The removal therefore repairs a violated partition
inequality. If some partition inequality fails, a later step must repair
it, because the endpoint is a partition. The two columns at the
violation both grow. With a fixed left column the right one never rises,
and with a fixed right column the left one cannot finish in legal order
after crossing. This proves the criterion for nonvanishing. See also the
argument in reverse order in §2 of the note `bdd_shifts.md` on the same
unpushed branch (commit `e8b6749`).

The k cell weights of W are distinct, so a torus-stable subspace is
spanned by a subset of cells. Closure under x and y is closure under
moving right and up within the skew diagram. The complement of such a
subset in λ is then a partition containing ν. The condition on y in (1)
says that the cells of $H_a/H_{a-1}$, which are removed from the
partition at step a, include at most one in each column. The final
condition on x says that the remaining cells include at most one in each
row. Taking complements gives the bijection in both
directions. ∎

**Tangent spaces at the fixed flags.** At a fixed flag label each cell c
by the step $\sigma(c)$ at which it enters the flag, with
$\sigma(c)=\ell+1$ for the cells of the remainder $W\setminus H_\ell$.
On the flag chart use a variable $\xi_{c'c}$ for each pair of cells with
$\sigma(c) < \sigma(c')$. A variable for any other pair is zero. Write
the conditions (1) in the moving basis and differentiate.

- The entries of $[x,\xi]$ vanish for $\sigma(c')>\sigma(c)$, and also
  when both labels are $\ell+1$.
- The entries of $[y,\xi]$ vanish for $\sigma(c)\le\ell$ and
  $\sigma(c')\ge\sigma(c)$.

For example an entry of $[x,\xi]$ equates the variable from c to the left
neighbour of $c'$ with the variable from the right neighbour of c to $c'$.
Every relation is a difference of two variables or sets one variable to
zero. Thus each equivalence class of variables that does not contain
zero gives one tangent parameter, whose coordinate weight is the
monomial weight of c divided by that of $c'$. This graph of linear
equalities computes the whole tangent character.

## 4. The complex for a full word

From here on $r=k$. Use homological grading, with Koszul generators in
degree one and sheaf cohomology in negative degrees. For a finite
multiset Φ of characters let $𝖾(Φ)$ be the product of $1-w$ over its
elements w, with multiplicity, and write $\overline{Φ}:=\beta Φ^\vee$
for the multiset of the $\beta/w$. The character of a chart variable is
always its coordinate weight. Write $\Lambda^\bullet Φ$ for the exterior
algebra on generators of weights Φ with zero differential, so that its
Euler characteristic is $𝖾(Φ)$.

Let $X_M$ and $Y_M$ be the commuting matrices C and y on M from §2. Set
$b_{jp}:=y^p e_j$ for $0\le p < h_j$; these classes form a basis of M.
Write $m_{jp}:=u^p X_j$ for the weight of $b_{jp}$. Consider the matrices
Θ on M of the following form, where the last column $R_j$ in each chain
is arbitrary.

```math
\Theta b_{jp}=b_{j,p+1}\quad(p+1 < h_j),\qquad
\Theta b_{j,h_j-1}=R_j.
```

Write S for this affine space of matrices and R for the collection of
last columns. Write 𝖱 for their coordinate characters. These are
$u^{h_i}X_i/(u^pX_j)=\beta/v_{ijp}$ for $0\le p < h_j$. Let
$𝖣_{\mathrm{hi}}$ consist of the weights $v_{ijp}$ with $h_j\le p < s$,
called high. No weight in 𝖱 or $𝖣_{\mathrm{hi}}$ is trivial.

Let $Y^\circ$ be the variety of pairs $(\Theta,F)$ with Θ in S and
$M=F_0\supset\cdots\supset F_\ell=0$ a flag with quotient dimensions d
such that $\Theta F_{a-1}\subset F_a$. Put

```math
ℒ_d:=
R\Gamma\left(Y^\circ,
  K\left(R,\ d_{Y^\circ}\mathrm{tr}(X_M \Theta)\right)\right).
\qquad\text{(3)}
```

Here K denotes the Koszul complex on the indicated equations: the
entries of R and all components of the differential along $Y^\circ$ of
the function $\mathrm{tr}(X_M\Theta)$. A derivative in a chart coordinate
of weight w has weight $\beta/w$.

**Theorem 3.** The derived fibre at the physical pair of the complex
$𝒞_d$ of the [lattice construction, §2](lattice_flags.md#2-a-complex-and-its-k-polynomial)
is

```math
𝒞_d|^{𝐋}_{(A_0,B_0)}
 \simeq \Lambda^\bullet𝖣_{\mathrm{hi}}\otimes ℒ_d.
\qquad\text{(4)}
```

In particular the factor $ℒ_d$ does not depend on the capacity s.

**Proof.** On the ordinary support the last lattice contains $M_B$ and
has the same colength k, so it equals $M_B$. On a neighbourhood of the
whole support the classes of the $b_{jp}$ form a basis of
$M_0/M_\ell$. Restriction to this neighbourhood preserves derived
sections, because the complex is acyclic off the support.

In this basis multiplication by y is a matrix Θ as above, and the
intermediate lattices give F. Conversely, send the original generators
to the $b_{j0}$ and let y act by Θ. This is a surjection because the
chain vectors form the prescribed basis. It factors through the
truncation modulo $y^s$, since $\Theta^\ell=0$. Pulling the flag back
gives the lattices. These inverse constructions identify the open chart
with $Y^\circ$, which is therefore smooth.

Trivialize E there by the values $\kappa_{i,jp}$ of the top-coefficient
functionals on that basis, and write $\kappa_i$ for the functional of
row i. The graph equations at low levels set all κ equal to the
constants specified by $A_0$. They are monic in separate variables, so
these constants can be substituted in the remaining Koszul equations.
Before substitution the pairing with $B_0$ is

```math
f_{B_0}=\sum_i \kappa_i(\Theta^{h_i}b_{i0})=\sum_i \kappa_i(R_i).
```

Its derivatives along the fibre give all entries of R. At the physical
constants, $\kappa_i$ reads the coefficient of $b_{j,o_j-1}$ for $j=i+1$
with $o_j>0$, and is zero otherwise. This is precisely the last row in
chain i of $X_M$. The other columns of Θ make no contribution to the
trace, since $X_M$ changes the chain. Thus the derivatives along the
base are those in (3). Each remaining graph equation at a high level is
a linear combination of the entries of R with regular coefficients,
since $\Theta^p b_{j0}=\Theta^{p-h_j}R_j$ for $p\ge h_j$ and all target
values at high levels vanish. Subtract these combinations by invertible
triangular changes of Koszul generators. The resulting zero equations
give the exterior factor in (4). This also works for $h_j=s$, where
$R_j$ vanishes identically and its Koszul generators are still
retained. ∎

## 5. An intrinsic flag complex and the square coefficient

Let $𝒵_d$ be the variety of pairs $(F,\Theta)$ of a descending flag F on
M as in §4 and an endomorphism Θ of M that strictly lowers F, meaning
$\Theta F_{a-1}\subset F_a$. This is the cotangent bundle of the partial
flag variety, with its fibre scaled by u. Indeed the tangent space of the
flag variety is the quotient of all endomorphisms by those preserving
the flag, and its annihilator under the trace pairing consists of the
strictly lowering endomorphisms. Define

```math
ℬ_d(X_M,Y_M):=
R\Gamma\left(𝒵_d,
  K\left(\Theta-Y_M,\ d_{𝒵_d}\mathrm{tr}(X_M \Theta)\right)\right),
\qquad
P_d(z):=\sum_i z^i\mathrm{ch}\,H_i(ℬ_d).
\qquad\text{(5)}
```

This construction makes sense for any commuting pair whose second matrix
is nilpotent. Below it is used with the torus characters of the pair of §4. The complex
has proper support, because $\Theta=Y_M$ leaves a closed subscheme of the
projective flag variety. Thus $P_d$ is a Laurent polynomial in the
homological variable z with coefficients in the characters. Its value at
$z=-1$ is the equivariant Euler characteristic.

The conditions defining the support can be read off directly. Varying Θ
within the strictly lowering matrices tests whether $X_M$ preserves F.
Infinitesimal conjugations give the commutator with Θ. These variations
span the tangent bundle in flag charts. After setting $\Theta=Y_M$ the
commutator is already zero. The ordinary zero scheme is therefore (1),
written for the dual flag. For complete flags compare Gorsky and Neguț,
[*Hecke categories, idempotents, and commuting stacks*, Math. Z. 309,
44 (2025), §2.2, (17)–(18), pp. 6–7](https://doi.org/10.1007/s00209-024-03674-7).
They use an upper triangular first matrix and a strictly upper
triangular second matrix, modulo the Borel subgroup. Here the matrices
are fixed, partial flags are allowed, and the Koszul complex is the one
in (5). No equivalence of derived stacks is used.

### Change of frame

Let P be the group of invertible matrices on M that fix every $b_{j0}$.
Its coordinate directions at the identity have the character 𝖯, with
one weight $m_b/m_a$ for each matrix entry from a basis vector b to a
basis vector a such that b is not the first vector $b_{j0}$ of its chain.
Its dimension is $k^2-nk$.

**Theorem 4.** There is an equivariant isomorphism in the derived
category

```math
ℬ_d(X_M,Y_M)\simeq
 \Lambda^\bullet\overline{𝖯}\otimes ℒ_d.
\qquad\text{(6)}
```

**Proof.** On the open set of matrices Θ for which the vectors
$\Theta^p b_{j0}$ with $0\le p < h_j$ form a basis, let G be the matrix
with these vectors as columns. Then G lies in P and $G^{-1}\Theta G$
lies in S. Conversely any G in P and $\Theta_c$ in S give
$\Theta=G\Theta_c G^{-1}$, for which these vectors are exactly the
columns of G. These are inverse regular maps on the open set. Pulling
the flags back along G identifies the corresponding open subset of
$𝒵_d$ with $P\times Y^\circ$. It contains the support in (5), because
$\Theta=Y_M$ gives the original basis.

In the open set of matrices, the equations $\Theta-Y_M$ form a regular
sequence cutting out a point. The alternative coordinates $G-1$ and R
cut out the same point by a regular sequence. Use derived pullback to
$P\times Y^\circ$ and tensor with the critical Koszul complex. This
replaces the first list of equations by the second without assuming
regularity after pullback. Now eliminate $G-1$ on the product. At
$G=1$ the derivatives along the second factor are precisely the
derivatives in (3). The derivative along the frame in a direction Ξ is

```math
\mathrm{tr}(X_M[\Xi,\Theta_c])
  =\mathrm{tr}(X_M[\Xi,\Theta_c-Y_M]).
```

The equality uses $[X_M,Y_M]=0$. The right side is linear in R.
Subtracting these combinations gives the zero differential on the Koszul
generators of the frame derivatives. The entry of G from b to a has
weight $m_b/m_a$, since it is a coefficient of $\Theta^p b_{j0}$. The
corresponding derivative has weight $\beta m_a/m_b$. This proves (6). ∎

### Exactly one generator per square

Let c be the number of 2 × 2 squares contained in the physical skew
diagram. Under the identification of §2 between basis vectors and cells,
a frame entry of weight β has its target cell one step right and one
step up from its source cell, because the basis is dual. The two cells
between them lie in the skew diagram, since ν and λ are lower sets. The
source has a skew cell above it, so it is not the first vector of its
chain. Conversely each square gives one such entry. Consequently exactly
c generators in $\overline{𝖯}$ have weight one. Remove those c copies
from the multiset $\overline{𝖯}$ and call the remainder 𝖴. In particular
$𝖾(𝖴)\ne0$. Lean proves that these entries and the squares are
equinumerous (`MacdonaldFlow.SkewFlag.card_betaEntries`).

Formula (6) gives the following identity before taking Euler
characteristics.

```math
P_d(z)=(1+z)^c\prod_{w\in 𝖴}(1+zw)
 \sum_i z^i\mathrm{ch}\,H_i(ℒ_d).
\qquad\text{(7)}
```

For a Laurent polynomial f in z, write $[v^c]f(-1+v)$ for the
coefficient of $v^c$ in the expansion at $v=0$. Write $\chi(ℒ_d)$ for the
Euler characteristic of $ℒ_d$. Equation (7) identifies
$[v^c]P_d(-1+v)$ with $𝖾(𝖴)\chi(ℒ_d)$. This recovers the normalized
Euler characteristic even when the skew diagram has a square, where a
direct division of specialized characters would divide by zero.

### The pairing

Write $D_j$ for the elementary Macdonald difference operator with
parameters $(u,\beta)$ and shifts $T_i:X_i\mapsto uX_i$. (The shifts
$T_i$ are unrelated to the triple T.) Its coefficient for a subset I is
the factor of step I in (2). Put $D_d:=D_{d_1}\cdots D_{d_\ell}$ and
define the constants

```math
g_d:=\sum_{a < b}d_a d_b,\qquad D_{\mathrm{node}}:=\prod_i Z_i X_i,
\qquad V_{\mathrm{low}}:=\prod_{i,j}\prod_{0\le p < h_j} v_{ijp},
\qquad
\gamma:=\frac{(-1)^{k(n-1)}(D_{\mathrm{node}})^k\beta^{\binom{k}{2}}}{V_{\mathrm{low}}}.
```

Here $g_d$ is the dimension of the partial flag variety. The notation
$[T^h]$ extracts the coefficient of $T^h=\prod_iT_i^{h_i}$ after all
shifts are moved to the right, and the subscript X denotes the
subsequent evaluation at the physical nodes.

**Theorem 5.** For each word d of total size k,

```math
 [T^h]D_d\big|_X
 =\frac{\gamma\,q^{-g_d}}{𝖾(𝖱)\,𝖾(𝖴)}
    [v^c]P_d(-1+v).
\qquad\text{(8)}
```

Expand the full input in n variables as

```math
(-1)^kJ_{\mu'}(\,\cdot\,;t,q)=\sum_d a_{\mu d}(q,t)\prod_j e_{d_j}.
```

Then the integral Macdonald pairing is

```math
 \langle J_\mu J_\nu,J_\lambda\rangle_{q,t}
 =\frac{B}{A}\,
 \frac{\gamma}{𝖾(𝖱)\,𝖾(𝖴)}
 [v^c]\sum_d a_{\mu d}(q,t)\,q^{-g_d}P_d(-1+v).
\qquad\text{(9)}
```

Here B is the following product of reversed hooks. For a cell with arm a
and leg l the upper and lower factors are $q^{a+1}t^l-1$ and
$q^a t^{l+1}-1$. On growing columns take the upper factor for the cells
of ν and the lower factor for the cells of λ. On the other columns take
the lower factor for ν and the upper factor for λ. The interaction A is

```math
F_j(b):=\prod_{p=1}^b\frac{g(q^j t^p)}{\beta},\qquad
 A:=\prod_{i < j}\beta^{h_i}
      \frac{F_{j-i}(L_i-L_j)}{F_{j-i}(V_i-V_j)},
```

where i and j are the physical indices of growing columns. The scalars A
and B are distinct from the matrices of §2. They are the factors of
Theorem 1, (2), in §1 of `bdd_shifts.md` (commit `e8b6749`), and the
same factors as in the
[endpoint identity](ambient_theorem.md#4-the-exact-endpoint-identity).

**Proof.** For a word of full size, (2) forces $a_j=h_j$ for every j:
the diagonal factors give $a_j\le h_j$, and the totals agree. Write
$𝖣_{\mathrm{lo}}$ for the weights $v_{ijp}$ with $p < h_j$. The cleared
numerator is therefore

```math
 [T^h]D_d\big|_X\,
 𝖾(𝖣_{\mathrm{hi}})\prod_{w\in𝖣_{\mathrm{lo}}}(1-w/\beta).
```

For the geometric expression put $b:=nk-\sum_j d_j^2$ and
$\zeta:=\sum_j\binom{d_j}{2}$. The lattice tower has dimension b. The
normalization of the
[lattice construction, Theorem 1, (1)](lattice_flags.md#2-a-complex-and-its-k-polynomial),
uses the cotangent determinant $\delta=(D_{\mathrm{node}})^k u^{g_d}$.
The Euler characteristic of the derived fibre is the same at either fixed
point of the affine matrix space, since it is the evaluation of a finite
equivariant free complex. Formula (4) therefore gives a second expression
for the same numerator,

```math
 \frac{\beta^{b+\zeta}\delta}{(-\beta)^{nk+b}}\,
 𝖾(𝖣_{\mathrm{hi}})\chi(ℒ_d).
```

Cancel the common nonzero factor $𝖾(𝖣_{\mathrm{hi}})$ and use

```math
 𝖾(𝖱)=
 \frac{(-\beta)^{nk}}{V_{\mathrm{low}}}\prod_{w\in𝖣_{\mathrm{lo}}}(1-w/\beta).
```

Since $b\equiv k(n-1)\pmod 2$ and $\zeta+g_d=\binom{k}{2}$, the remaining
scalar is $\gamma q^{-g_d}$. Applying (7) gives (8).

For (9), Theorem 1, (2), of `bdd_shifts.md` states that the pairing is
$B/A$ times the coefficient $[T^h]$ of the operator obtained by
substituting $D_r$ for $e_r$ in $(-1)^kJ_{\mu'}(t,q)$, evaluated at the
physical nodes. That theorem has a written proof on the unpushed branch.
Lean proves the corresponding identity for the first-column expansion,
[`MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator`](../../../StanleyConj/MacdonaldFlowShiftCone.lean),
but not for the full input used here. Substituting (8) for each word
gives (9). If the sizes do not match or ν is not contained in λ, the
pairing is zero by homogeneity and the Pieri rule. For an empty first
input the pairing is given by orthogonality and the norm. ∎

**Change of basis for a fixed skew diagram.** Take one ordered word for
each partition of k with parts at most n. For fixed ν and λ, formula (9)
depends on μ only through the coefficients $a_{\mu d}$. Over ℚ(q,t) the
matrix of these coefficients, for the partitions μ with $\mu_1\le n$, is
invertible. Indeed the elementary products form a basis of the
homogeneous symmetric polynomials of degree k in n variables. The
polynomials $J_{\mu'}(t,q)$ with $\mu_1\le n$ form another basis, by
monomial triangularity and nonzero normalization, since these transposes
have at most n parts. All scalar factors in (9) are nonzero. Thus these
pairings determine $[v^c]P_d(-1+v)$ for every chosen word. Reordering d
leaves this coefficient unchanged by (8), because the operators commute,
as used in §1 of `bdd_shifts.md`, and $g_d$ is symmetric in the steps.
The argument does not determine the other coefficients of $P_d$.

**Order of vanishing.** Suppose a word d of full size admits a Pieri
chain. Then $P_d(z)$ vanishes to order exactly c at $z=-1$, where order
zero means $P_d(-1)\ne0$. By (7) the order is at least c, and by (8) it
equals c if $[T^h]D_d\rvert_X\ne0$. To see that this coefficient is
nonzero, choose $0 < q < t < 1$ generically. At an intermediate partition
each ratio of shifted nodes from an earlier column to a later one is at
most q, and the reverse ratio is at least $1/q$. In either case
$g(z)>0$, since $\beta=q/t$. All legal paths therefore have positive
operator coefficients, and illegal paths ending at h have a vanishing
step by Theorem 2. For the sum over the full input in (9), the order at
$z=-1$ is exactly c whenever the pairing is nonzero. This holds in
particular when the ordinary Littlewood–Richardson coefficient is
positive, by the specialization $q=t$ of the pairing.

The order agrees with the count of trivial weights in §4 of the note
`bdd_module.md` and with the reconstruction from a rook polynomial in
§9, Theorem 10, (17), of the note `bdd_fusion.md`. Both notes are on the
unpushed branch `codex/stanley-83` (commits `98eda0f` and `2c3b0a6`).
The rook reconstruction varies the physical gaps between columns. Here
the homological grading varies at the original pair. The argument
identifies the common integer c. It does not identify the two
deformations at higher orders. For Jack polynomials, first take the
coefficient in (9), restore all scalar factors and then take the
degeneration $q=1+\alpha\epsilon$, $t=1+\epsilon$. The coefficient of
$\epsilon^{2|\lambda|}$ is the norm-cleared Jack pairing
$g_{\mu\nu;\lambda}$. The [guide](../../../HIGHLIGHTS.md#the-conjectures)
states this with each $J_\rho$ divided by $(1-t)^{|\rho|}$, as in
Conjecture 3 of Ben Dali and D'Adderio. That division removes the factor
$\epsilon^{2|\lambda|}$, so the Jack pairing becomes the constant term.

## 6. What the individual flags contribute

At a fixed flag let 𝖡 be the multiset of the coordinate weights
$Y_l/Y_j$ of §3 on the base, one for each chart parameter. For a word of
full size this is the chart of $Y^\circ$ in §4. If 𝖩 is the coordinate
character of $𝒵_d$ at that point, the change of frame gives $𝖩=𝖯+𝖡$ as
multisets. The summand of $\chi(ℒ_d)$ at the flag is

```math
 𝖾(𝖱)\,\frac{𝖾(\overline{𝖡})}{𝖾(𝖡)}.
\qquad\text{(10)}
```

Indeed the equations in (3) have these two lists of weights. The compact
tower can be used for localization, because the complex is supported on
the closed flag fibre in its open chart. Equivalently, (10) follows for
the Euler sum directly from (2) and the normalization in the proof of
(8). A single term of (10) can have denominators. By (7), multiplying
the sum of the terms (10) by $𝖾(𝖴)$ gives the leading coefficient. The
individual summands of (10) do not give all the homology groups.

**Flags with zero tangent space.** Suppose every fixed flag for a word of
full size has zero tangent space, computed as in §3. Then the whole fibre
is a finite reduced set of fixed flags. Indeed each such point is
isolated and reduced by Nakayama's lemma. A generic one-parameter
subgroup separating all cell weights takes every flag to a coordinate
flag in its orbit closure, by projectivity, and a nonconstant orbit
cannot have an isolated limit. At each point the equations in (3)
therefore generate the maximal ideal of the smooth chart. Choose a basis
of its cotangent space among their linear parts and subtract multiples
of those parameters from the remaining equations. The local homology is
the exterior algebra on the kernel of the linearization on the equation
generators. The characters of its generators form the multiset

$$ 𝖱+\overline{𝖡}-𝖡, $$

which has nonnegative multiplicities because the linear parts span the
cotangent space. Consequently the full homological character can be
computed in this case: sum the exterior polynomials of these multisets
and multiply by the frame factor in (7). At a flag with nonzero tangent
space the Jacobian kernel has, in addition, the cotangent character of
§3, and the linearization alone need not determine the homology.

### A square and one nonzero derivative

For the triple $((2, 2), (2); (2, 2, 2))$ the skew diagram is a 2 × 2 square,
with two growing columns of height two. In two variables the full input
has only the word $(2, 2)$, since every other elementary product in its
triangular expansion has a step of size greater than two. Each step
selects both columns. The tower is a point, R vanishes there, and (3) is
the exterior algebra on the eight equation labels 𝖱. The frame has eight
directions, one of weight β. Hence

```math
 P_{(2,2)}(z)=(1+z)\prod_{w\in 𝖴}(1+zw)
                     \prod_{w\in𝖱}(1+zw),
```

and this product records all homology groups of (5). The Euler
characteristic $P_{(2,2)}(-1)$ is zero. Extracting the linear coefficient
at $z=-1$ and cancelling the factors in (8) gives the coefficient
$\beta^2$ of the full shift of both growing columns. By contrast, at
the physical point of this triple the complex of the lattice
construction for the first-column word treated in
[lattice construction, §7](lattice_flags.md#7-exact-checks), not for
the word (2,2), has a Koszul model on twelve linear equations after
passage to the cone.

### Two chains and an embedded point

Take the triple $((2, 1), (1); (3, 1))$. Write p and r for the two skew
cells in the bottom row, from left to right, and w for the skew cell
above the cell of ν. Then $xp=r$, $xr=xw=0$ and $yW=0$. Use the full
word $(1, 2)$. Its first submodule $H_1$ is a line stable under x. In
homogeneous coordinates write it as the span of $ar+bp+cw$. The wedge
product of this vector with its image under x gives the defining ideal

$$ (b^2,bc)=(b)\cap(b^2,c). $$

The two fixed points are the lines spanned by r and by w. The flag
scheme is a projective line with an embedded point at r. On the chart
$a=1$ both equations have zero linear part at r. On the chart $c=1$
they reduce to $b=0$ at w. The tangent dimensions are two and one. The
two Pieri chains give the two fixed points, and the Jacobian test
distinguishes them. The first-column word $(1)$ instead requires
$xW\subset H_1$, which forces the single reduced line r. This example
shows that the two expansions of the input give different flag schemes.

## 7. Checks and scope

The Lean module
[`StanleyConj.MacdonaldFlowFlags`](../../../StanleyConj/MacdonaldFlowFlags.lean)
proves
[`MacdonaldFlow.SkewFlag.pieriEquivFixedFlag`](../../../StanleyConj/MacdonaldFlowFlags.lean).
For $\nu\subseteq\lambda$, arbitrary step sizes d and an arbitrary size
of the terminal quotient, complementation in λ is an equivalence between
the Pieri chains, built from the strips `SymFun.hStrips` and
`SymFun.vStrips` of
[MWPairFormProof](../../../StanleyConj/MWPairFormProof.lean), and the
coordinate flags satisfying the combinatorial form of (1). It is an
equivalence of finite data and makes no assertion about reducedness of
the flag scheme. The same module proves
[`MacdonaldFlow.SkewFlag.card_betaEntries`](../../../StanleyConj/MacdonaldFlowFlags.lean),
which says that the frame entries with displacement one step up and one
step right are as many as the 2 × 2 squares. The proof sends each entry
to its source cell, the bottom left cell of a square. Both proofs have no
admitted inputs.

Run the [flag checker](../../../checks/check_flow_flags.py) and the
[pairing checker](../../../checks/check_flow_flag_pairing.py) from the
repository root.

~~~sh
python3 -B checks/check_flow_flags.py --size 10 --steps 3 --columns 4 --evaluate 8
python3 -B checks/check_flow_flag_pairing.py --size 9
~~~

The counts below were recorded with this note on 13 December 2026.
Runs of both commands on 14 December 2026 printed the same counts.

The first computation uses all 2,412 nonempty skew pairs with
$|\lambda|\le10$ and at most four growing columns. For each it takes
words with zero through $\min(3,k)$ nonempty steps, with capacity s the
larger of the number of steps and the largest overlap. It includes
histories of total size greater than k as rejection tests. On 1,747,946
histories it checks the zero factors of (2), the partition criterion of
Theorem 2 and the module conditions (1). At all 74,929 accepted
histories it compares the tangent character computed from (1) as in §3
with an independent linearization on the power series lattices. These
histories give 27,408 nonempty choices of shape and ordered word. Of
these, 14,862 have more than one fixed flag and 2,417 have exactly one
fixed flag with nonzero tangent space. There are 10,129 choices with
zero tangent space at every fixed flag, including both full and
first-column words. The script also confirms the tangent dimensions one
and two in the two-chain example of §6.

For the 17,364 fixed flags of words of full size it checks the splitting
$𝖩=𝖯+𝖡$ of the character of the cotangent bundle and the square count.
Of these flags 2,898 have a square, including 599 with more than one.
At $(q, u)=(2, 3)$ and $|\lambda|\le8$ it compares 14,261 normalized local
terms with (2), including 4,242 flags of full words for which the
independent frame calculation also gives (8).

The second computation checks all 9,284 triples with nonempty first
input, $\nu\subseteq\lambda$, matching sizes and $|\lambda|\le9$,
including the empty second input. It repeats the calculation at
$(q, t)=(2, 1/3)$ and $(2/5, 3/4)$. At each point 2,573 triples have
squares and 272 of these have nonzero pairing. There are 2,623 nonzero
values in total. On one side the script forms the integral Macdonald
polynomials by orthogonalizing elementary products in the power-sum
scalar product, multiplies and pairs. On the other it uses the
independently orthogonalized full input at exchanged parameters,
enumerates flags, evaluates the leading coefficient by (7) and (10), and
restores all factors in (9). Every comparison passed. This tests the
Euler characteristic formula and the normalization. It does not compute
the homology groups of (5).

### The precise link with the tangent cone

Suppose the ordinary Littlewood–Richardson coefficient of T is positive
and both inputs are nonempty. Write $\mathrm{TC}_T$ for the
scheme-theoretic tangent cone of the union correspondence at the
monomial triple, in the tangent space $V_T$ of the product of the three
Hilbert schemes. Let $a(\rho)$ be the total arm length of a partition and
$b(\rho)$ its total leg length plus its size. Then (1) of the
[ambient theorem](ambient_theorem.md#1-the-two-formulas-and-the-result)
gives

```math
\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}=(-1)^{|\lambda|}q^{a(\mu)+a(\nu)}t^{b(\lambda)}K_{V_T}(\mathrm{TC}_T),
```

where $K_{V_T}$ is the equivariant K-polynomial. This identification is
[Claim K](../../grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k).
The Lean declaration
[`UnionCorr.unionMacAll`](../../../StanleyConj/UnionFKTheorem.lean)
behind it depends on two cited published results of Haiman,
[`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`](../../../StanleyConj/UnionProcesiFreeOpen.lean)
and
[`UnionCorr.haiman2001_theorem_2_monomial_fibre`](../../../StanleyConj/UnionFKHaimanCited.lean).
Formula (9) computes the pairing independently of that identification.
The Lean results of this note do not use Claim K.

Equations (4) and (6) compare complexes word by word. Equation (9)
combines the words with signed input coefficients and gives no maps
between the complexes of distinct words. A free resolution of the union
tangent cone built from these flag complexes is open. The
[three-corner calculation](one_vertex_resolution.md#6-lifting-to-the-three-corner-tangent-cone),
§§6–7, and the [Plücker resolution](plucker_resolution.md) test
individual homological degrees separately.

The remaining geometric comparison can be posed on a common space. The
skew module description in §3 of the
[ambient theorem](ambient_theorem.md#3-changing-the-ambient-space-of-the-actual-cone)
uses the germ of the graph of a cyclic module with its annihilator, at
the point given by W and the ideal $I_\mu$. The construction (5) uses
the same commuting pair in the dual basis. To compare them, first vary
the two endomorphisms in (5) and push forward along the projection to
the flag variety. Then look for maps between the resulting complexes
that realize the expansion of the full input on a transverse slice. Such
a comparison has to account for the exterior factor $\Lambda^\bullet\overline{𝖯}$
of the frame before Euler characteristics are taken. The embedded point
in §6 shows that the flag fibres cannot be replaced by their reduced
fixed points in this step.
