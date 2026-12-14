# The flow polytope, Macdonald operators and flags of the skew module

**13 December 2026.** For any skew diagram and any elementary word,
the physical critical scheme in the lattice model is a scheme of flags
of submodules of the skew module. Its fixed points are the Pieri chains.
For words of the full size we also identify the **complex** at the physical
point up to explicit exterior factors. A coefficient at homological
variable −1 of a complex on a cotangent bundle then gives the Macdonald
pairing for every triple. The order to take is the number of two-by-two
squares in the skew diagram. For fixed second input and output,
the same family of flag complexes works for every first input.
Conversely, the pairings determine the extracted coefficients of
all the full words by a change of basis.

See the [illustrated guide](guide.md) for the three corners and the
[hook resolution](hook-resolution.md) for the family with one
intermediate vertex.

The scheme and complex comparisons are written proofs. Lean proves the
equivalence of the finite chain and flag data and the square count.
Section 7 gives exact tests and the remaining comparison with the union
tangent cone.

## 1. Three descriptions of the same computation

Fix partitions $T=(\mu,\nu;\lambda)$ with $\nu\subseteq\lambda$ and
$k:=|\lambda|-|\nu|=|\mu|>0$. Use French notation, with physical rows
numbered upwards and physical columns to the right, starting at zero.
Let $I_\rho$ be the monomial ideal with standard cells $\rho$ and set
$W:=I_\nu/I_\lambda$. Its basis consists of the k skew cells.
Multiplication by x moves a cell right and multiplication by y moves it
up. The result is zero outside the skew diagram. The two maps commute.

| Question | Algebraic | Combinatorial | Geometric |
|---|---|---|---|
| What specifies a summand? | An elementary word in the dual input | Sizes of successive horizontal strips | Dimensions of successive flag quotients |
| What specifies a term of the shift operator? | Successive subsets of shifted variables | A binary column record | A torus-fixed lattice flag |
| When is the term nonzero at the physical nodes? | No zero in the cleared product | Every intermediate shape is a diagram and the last remainder is vertical | A flag of submodules satisfying (1) |
| What does the finer flow sum compute? | A coefficient with specified margins | A direct mask and all compatible internal routings | An exterior summand of the graph equations and a character of differential forms |
| What can force the ordinary Euler characteristic to vanish? | A trivial factor in a change of frame | A two-by-two square | A weight-one exterior generator in the twisted dual frame |

There are two different ways to sum. At the origin expand the graph
exterior algebra and group the internal flows by their margins.
At the physical matrix pair use the fixed flags. A single internal
routing can have a pole. There is no assertion of a bijection between
routings and flags. The diagonal record in [the Lean Pieri sum](../../../StanleyConj/MacdonaldFlowPieri.lean)
records a chain even when many internal routings occur.

Use $u:=t^{-1}$ and $\beta:=qu$. For physical column j let
$V_j:=\nu'_{j+1}$, $L_j:=\lambda'_{j+1}$ and $h_j:=L_j-V_j$.
Retain the n growing columns with positive $h_j$, preserving the physical
indices in all exponents. Put $o_0:=0$ and
$o_j:=\max(0,L_j-V_{j-1})$ for positive j. These count adjacent
overlaps. Set

$$ X_j:=q^{-j}u^{-L_j},\qquad Z_i:=q^{1+i}u^{1+V_i},\qquad v_{ijp}:=Z_i X_j u^p. $$

A word $d=(d_1,\ldots,d_\ell)$ specifies the elementary operators in
the order read backwards from the output. Let $r:=\sum_a d_a$.
Take positive steps of size at most n and $r\le k$. Larger steps or
totals cannot contribute. The empty word is allowed. Use both versions
of *A lattice sum for every integral Macdonald pairing*,
`f8eca6e:notes/bdd_triple_kernel.md`, §§1–5.

- For the first-column expansion, take capacity $s=\mu'_2$ with
  $\ell\le s$. The remaining vertical strip has size $k-r$. An
  overlap greater than s makes the pairing zero by §5 of that note.
- For the full input, expand $(-1)^k J_{\mu'}(t,q)$ in elementary
  products. Here $r=k$ and one can use $s=\mu'_1$. A column of
  height greater than s makes every word zero.

For the flag comparison take $s\ge\ell$ and $s\ge\max_j o_j$.
In §§4–5 take $s\ge\max_j h_j$ as well. These constructions use
the cleared word numerator, before the endpoint factors. Compare
Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
`hidden_structure_2/wall_factorization_2.tex`, blob
`0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`, sections
`subsec:kernels` and `sec:triangulations`. We use no triangulation average.

## 2. The critical scheme of an arbitrary word

Use the [lattice construction](../../macdonald_flow_jets.md), §§1–2,
at `6eef56e`. Write $D:=\mathbb C[[y]]$ and $R_s:=D/(y^s)$.
In $M_0:=D^n$ give the generators $e_j$ weights $X_j$.
The smooth projective tower Y consists of lattices

~~~math
M_0\supset M_1\supset\cdots\supset M_\ell,\qquad
yM_{a-1}\subset M_a,\qquad
\dim(M_{a-1}/M_a)=d_a.
~~~

The bundle E over Y parametrizes matrices A over $R_s$ killing
$M_\ell$. An arbitrary linear map from $M_0/M_\ell$ to
$\mathbb C^n$ gives the top coefficient of a unique such matrix.
The graph map forgets the flag. The critical equations of the
[jet complex](../../macdonald_flow_jets.md) are the derivatives
on E, with B held fixed, of

~~~math
f_B(A):=[y^{s-1}]\,\mathrm{tr}(AB).
~~~

Use the following physical pair, with lifts to D and every unspecified
entry zero.

~~~math
(\widetilde A_0)_{j-1,j}:=y^{s-o_j}\quad(o_j>0),\qquad
\widetilde B_0:=\mathrm{diag}(y^{h_i}).
~~~

The lifts matter when $h_i\ge s$, in which case the corresponding
entry of $B_0$ itself is zero. Both matrices are fixed. An A coordinate
at level p is its coefficient of $y^{s-1-p}$ and has weight $v_{ijp}$.
The paired B coordinate is its coefficient of $y^p$ and has weight
$\beta/v_{ijp}$.

**Theorem 1.** The ordinary zero scheme of the specialized graph and
critical equations is isomorphic to the following closed scheme of
flags in W.

~~~math
0=H_0\subset H_1\subset\cdots\subset H_\ell\subset W,\qquad
\dim(H_a/H_{a-1})=d_a,\qquad
xH_a\subset H_a,\qquad yH_a\subset H_{a-1},\qquad xW\subset H_\ell.
\tag{1}
~~~

The lowering condition applies for positive a. Each $H_a$ is a
submodule. The last quotient has dimension $k-r$ and is killed by x.
For a full word $H_\ell=W$.

**Proof.** Let $H:=\widetilde B_0 M_0$, $M:=M_0/H$ and

$$ C:=y^{-s}\widetilde B_0\widetilde A_0. $$

This matrix is integral. Its only possible nonzero entry from j to
$i=j-1$ is $y^{h_i-o_j}=y^{L_i-L_j}$. Since $h_j\ge o_j$,
$C H\subset H$. In M identify $y^p e_j$ with the functional dual
to the cell in column j and row $L_j-1-p$. The weights differ
from those of the ordinary dual by the common twist $u^{-1}$.
On M the operators C and y are the transposes of x and y on W.

Check the equations over an arbitrary commutative complex base algebra,
locally where the flag quotients have chosen bases. Use its power series
ring in place of D. Elementary modifications give free lattices on
these charts. The graph requires $A_0$ to kill $M_\ell$, equivalently
$C M_\ell\subset H$ by cancelling the diagonal powers of y.
Differentiation in the fibre of E tests every top-coefficient
functional on $M_0/M_\ell$ against each column of $\widetilde B_0$.
This imposes precisely $H\subset M_\ell$.

At step a vary the current lattice and its entire tail by
$1+\epsilon U$, where $\epsilon^2=0$ and U is any power series
endomorphism of $M_{a-1}$. These variations span the tangent bundle
of Y locally. Reduction modulo y gives every variation of the chosen
Grassmannian quotient. Subtract the change at the first step and
repeat for the remaining steps. U can have negative powers in the
original basis.

For a lift to E, differentiation on the moving lattice gives
$\dot A=-A_0 U$ on $M_\ell$ modulo $y^s$. Since $H\subset M_\ell$
the resulting derivative is independent of the lift. Taking the
coefficient of $y^{-1}$, denoted by $\mathrm{Res}$, gives

~~~math
\dot f_{B_0}=-\mathrm{Res}\,\mathrm{tr}
  (y^{-s}\widetilde A_0 U\widetilde B_0)
  =-\mathrm{Res}\,\mathrm{tr}(C U).
~~~

In a basis of $M_{a-1}$ the residue vanishes for all U precisely
when C has no negative coefficients. Test the individual matrix
units times all nonnegative powers of y. This gives exactly
$C M_{a-1}\subset M_{a-1}$. The last lattice already satisfies
the stronger graph condition. These tests are equalities over the
base, including nilpotents.

Take $H_a$ to be the annihilator in W of $M_a/H$. The quotients
$M_0/M_a$ are locally free, so annihilators give subbundles and
commute with base change. The inclusions give (1). Conversely take
the preimages of the annihilators of a flag (1). They satisfy the
lattice conditions and all the equations just checked. These maps
are inverse on families. For $s=0$ the only word is empty, every
overlap vanishes and x acts by zero. Both schemes are points.

## 3. Fixed flags are exactly the nonzero paths

A step selects $I_a$ of size $d_a$ from the growing columns.
Let $a_j(t)$ count selections of j in the first t steps, and write
$a_j:=a_j(\ell)$. Give inactive columns count zero. Immediately
before a step use $Y_j:=u^{a_j(t)}X_j$, with t the number of completed
steps. Put $g(z):=(1-\beta z)/(1-z)$. The algebraic contribution of
a history to the cleared numerator is

~~~math
\prod_{\text{steps }I}\left(\beta^{\binom{|I|}{2}}
 \prod_{j\in I,\,k\notin I}g(Y_j/Y_k)\right)
 \prod_{i,j}\left(
 \prod_{0\le p < a_j}(1-v_{ijp}/\beta)
 \prod_{a_j\le p < s}(1-v_{ijp})\right).
\tag{2}
~~~

Here i,j in the last product range over the growing columns. This is
the difference operator expansion of `f8eca6e:notes/bdd_triple_kernel.md`,
§3, (6), before gathering equal total shifts.

**Theorem 2.** A history contributes a nonzero term in (2) if and
only if the intermediate heights $L_j-a_j(t)$ give partitions
between the input and output and the last remainder over the input
is vertical. The histories with these properties are in bijection
with the torus-fixed points of (1).

**Proof.** All denominators in (2) are nonzero because distinct
columns have different q exponents. The two final products impose
precisely $o_j\le a_j\le h_j$. The upper bound comes from the
diagonal factor at level $h_j$. The lower bound comes from the
adjacent site at level $o_j-1$ when the overlap is positive.
The bounds are exactly the endpoint conditions for the last
vertical strip, since $L_j-a_j\le V_{j-1}$ for $j>0$.

The matrix of a step in the pivot chart of Y has coordinate weights
$Y_k/Y_j$ for selected j and unselected k. A step factor vanishes
when this weight is $\beta$. That requires $k=j-1$ and the left
height immediately before removal to be one less than the right
height. The removal repairs an illegal inequality. If any partition
inequality fails, some later step must repair it because the endpoint
is a partition. The two columns at the violation are active. With
a fixed left column the right one never rises, and with a fixed
right column the left one cannot finish in legal order after crossing.
This proves the nonvanishing criterion. See also the reverse-order
argument of `e8b6749:notes/bdd_shifts.md`, §2.

The k cell weights of W are distinct. A torus-stable subspace is
therefore spanned by a subset of cells. Closure under x and y is
closure under moving right and up within the skew diagram. The
complement in the output is a Young diagram containing the input.
The y condition in (1) means that the newly removed cells include
at most one per column. The final x condition means that the
remainder has at most one per row. Complementation gives the
claimed bijection in both directions.

**Infinitesimal information.** At a fixed point label a cell c by
its first step $t(c)$, using $\ell+1$ for the remainder. On the flag
chart use variables $Z_{ba}$ for $t(a) < t(b)$. A missing variable
is zero. Write the conditions (1) in the moving basis and differentiate.

- Set the entries of $[x,Z]$ to zero for $t(b)>t(a)$ and also
  when both labels are $\ell+1$.
- Set the entries of $[y,Z]$ to zero for $t(a)\le\ell$ and
  $t(b)\ge t(a)$.

For example the x entry equates the variables from a to the left
neighbour of b and from the right neighbour of a to b. Every relation
is a difference of two variables or sets one variable to zero. Thus
each equivalence class avoiding zero gives one tangent parameter.
Its coordinate weight is the monomial weight of a divided by that of b.
This graph of linear equalities computes the whole tangent character.

## 4. The complex for a full word

From here $r=k$. Use homological grading with Koszul generators
in degree one and sheaf cohomology in negative degrees. For a
character space U, let $\mathsf e(U)$ denote the product of
$1-w$ over all its weights w with multiplicity. Write
$\overline U:=\beta U^\vee$. Characters of chart variables
are always coordinate weights. Write $\Lambda^\bullet U$ for
the exterior complex with zero differential, so its Euler
character is $\mathsf e(U)$.

Let $X_0,Y_0$ be the two commuting matrices C and y on M from §2.
Set $b_{jp}:=y^p e_j$ for $0\le p < h_j$ and
$m_{jp}:=u^p X_j$ for its weight. Consider matrices T on M of
the following form, where the last column in each chain is arbitrary.

~~~math
T b_{jp}=b_{j,p+1}\quad(p+1 < h_j),\qquad
T b_{j,h_j-1}=R_j.
~~~

Call this affine space S and the collection of last columns R.
Write $\mathsf R$ for their coordinate characters. They are
$u^{h_i}X_i/(u^pX_j)=\beta/v_{ijp}$ for $0\le p < h_j$.
Let $\mathsf D_{\mathrm{hi}}$ have the high weights $v_{ijp}$ with
$h_j\le p < s$. None of the weights in these two lists is trivial.

Let $Y^\circ$ be the variety of pairs $(T,F)$ with T in S and
$M=F_0\supset\cdots\supset F_\ell=0$ of quotient sizes d such that
$TF_{a-1}\subset F_a$. Put

~~~math
\mathcal L_d:=
R\Gamma\left(Y^\circ,
  K\left(R,\ d_{Y^\circ}\mathrm{tr}(X_0 T)\right)\right).
\tag{3}
~~~

Here K denotes the Koszul complex on the indicated equations, including
all components of the differential of the trace function. A derivative
in a chart coordinate of weight w has weight $\beta/w$.

**Theorem 3.** The derived fibre of the jet complex $\mathcal C_d$
of [the lattice note](../../macdonald_flow_jets.md), §2, at the
physical pair is

~~~math
\mathcal C_d|^{\mathbf L}_{(A_0,B_0)}
 \simeq \Lambda^\bullet\mathsf D_{\mathrm{hi}}\otimes\mathcal L_d.
\tag{4}
~~~

In particular the low part is independent of the jet capacity.

**Proof.** On the ordinary support the last lattice contains H
and has the same colength k. Hence it equals H. On a neighbourhood
of this entire support the classes of the $b_{jp}$ form a basis of
$M_0/M_\ell$. Restriction to the neighbourhood preserves derived
sections because the complex is acyclic off the support.

In this basis multiplication by y is the matrix T above, and the
intermediate lattices give F. Conversely send the original generators
to $b_{j0}$ and let y act by T. This is a surjection because the
chain vectors form the prescribed basis. It factors through the
truncation since $T^\ell=0$. Pull the flag back to get the lattices.
These inverse constructions identify the open chart with $Y^\circ$,
which is therefore smooth.

Trivialize E there by the values $c_{i,jp}$ of the top-coefficient
functionals on that basis. The graph equations at low levels set
all c equal to the specified constants from $A_0$. They are
monic in separate variables, so we can substitute those constants
in the remaining Koszul equations. Before substitution the pairing
with $B_0$ is

~~~math
f_{B_0}=\sum_i c_i(T^{h_i}b_{i0})=\sum_i c_i(R_i).
~~~

Its fibre derivatives give all entries of R. At the physical constants
$c_i$ reads the coefficient of $b_{j,o_j-1}$ for $j=i+1$ with
$o_j>0$, and otherwise it is zero. This is precisely the last row
in chain i of $X_0$. The other columns of T give no trace contribution
since $X_0$ changes column. Thus the base derivatives give those in
(3). Every high graph equation remaining is a linear combination
of R with regular coefficients, since $T^p b_{j0}=T^{p-h_j}R_j$
for $p\ge h_j$ and all high target values vanish. Subtract these
combinations by invertible triangular changes of Koszul generators.
The zero equations give the exterior complex in (4). This also
works for $h_j=s$, where $R_j$ vanishes identically and its
Koszul generators must still be retained.

## 5. An intrinsic flag complex and the square coefficient

Let $\mathcal Z_d$ consist of the same descending flags F on M
and all endomorphisms T strictly lowering F. This is the cotangent
bundle of the partial flag variety with its fibre scaled by u.
Indeed the flag tangent space is the quotient of all endomorphisms
by those preserving the flag. Its trace annihilator consists of the
strictly lowering endomorphisms. Define

~~~math
\mathcal B_d(X_0,Y_0):=
R\Gamma\left(\mathcal Z_d,
  K\left(T-Y_0,\ d_{\mathcal Z_d}\mathrm{tr}(X_0 T)\right)\right),
\qquad
P_d(z):=\sum_i z^i\mathrm{ch}\,H_i(\mathcal B_d).
\tag{5}
~~~

This construction makes sense for any commuting pair with nilpotent
second matrix. We use the torus characters for the pair of §4.
The complex has proper support because $T=Y_0$ leaves a closed
subscheme of the projective flag variety. Thus $P_d$ is a finite
Laurent polynomial in z. Its Euler specialization is at $z=-1$.

The support conditions have a direct interpretation. Varying T
within the strictly lowering matrices tests preservation of F by
$X_0$. Infinitesimal conjugations give the commutator with T. These
variations span the tangent bundle in flag charts. After setting
$T=Y_0$ the commutator is already zero. The ordinary zero scheme is
therefore (1) in dual form. For complete flags compare Gorsky and
Neguț, [*Hecke categories, idempotents, and commuting stacks*,
Math. Z. 309, 44 (2025), §2.2, (17)–(18), pp. 6–7](https://doi.org/10.1007/s00209-024-03674-7).
They use an upper triangular first matrix and a strictly upper
triangular second matrix, modulo the Borel. Here we fix the matrices,
allow partial flags and specify the Koszul complex in (5). No
equivalence of derived stacks is used.

### Change of frame

Let P be the group of invertible matrices fixing every $b_{j0}$.
Its coordinate directions at the identity have character $\mathsf P$
with one weight $m_b/m_a$ for each matrix entry from b to a with
b a noninitial chain vector. Its dimension is $k^2-nk$.

**Theorem 4.** There is an equivariant isomorphism of complexes in
the derived category

~~~math
\mathcal B_d(X_0,Y_0)\simeq
 \Lambda^\bullet\overline{\mathsf P}\otimes\mathcal L_d.
\tag{6}
~~~

**Proof.** On the open set of all matrices T where the vectors
$T^p b_{j0}$ for $0\le p < h_j$ are a basis, let G have these
vectors as columns. Then G is in P and $G^{-1}TG$ belongs to S.
Conversely any $G\in P$ and $T_c\in S$ give $T=G T_c G^{-1}$
with exactly this basis. These are inverse regular maps on the
open set. Pulling the flags along G identifies the corresponding
open of $\mathcal Z_d$ with $P\times Y^\circ$. It contains the
support in (5) because $T=Y_0$ gives the original basis.

In the ambient matrix open the equations $T-Y_0$ resolve a point
by a regular sequence. The alternative coordinates $G-1,R$ resolve
the same point by the same argument. Use derived pullback to
$P\times Y^\circ$ and tensor with the critical Koszul complex. This
replaces the first list by the second without assuming regularity
after pullback. Now eliminate $G-1$ on the product. At G equal to
the identity the derivatives in the second factor are precisely
the derivatives in (3). A frame derivative in direction U is

~~~math
\mathrm{tr}(X_0[U,T_c])
  =\mathrm{tr}(X_0[U,T_c-Y_0]).
~~~

The equality uses $[X_0,Y_0]=0$. The right side is linear in R.
Subtracting those combinations gives the zero differential on the
frame derivative generators. The entry from b to a of G has weight
$m_b/m_a$, since it is a coefficient of $T^p b_{j0}$.
The corresponding derivative has weight $\beta m_a/m_b$,
which proves (6).

### Exactly one generator per square

Let c be the number of two-by-two squares wholly in the physical skew
diagram. A frame entry of weight $\beta$ has its target cell one
step right and one step up from its source cell, since the basis is
dual. The two intervening cells lie in the skew diagram by the
lower set conditions. The source has a cell above it, so is allowed
as a noninitial vector. Conversely each such square gives one entry.
Consequently exactly c generators in $\overline{\mathsf P}$ have
weight one. Remove those c copies from the multiset and call what
remains U. In particular $\mathsf e(U)\ne0$.

Formula (6) gives the identity before taking Euler characteristics

~~~math
P_d(z)=(1+z)^c\prod_{w\in U}(1+zw)
 \sum_i z^i\mathrm{ch}\,H_i(\mathcal L_d).
\tag{7}
~~~

For a Laurent polynomial P let $[v^c]P(-1+v)$ denote the Taylor
coefficient at $v=0$. Equation (7) identifies this coefficient
with $\mathsf e(U)\chi(\mathcal L_d)$. It gives a way to recover
the normalized Euler characteristic even for a square. Dividing
specialized ordinary characters directly would divide by zero.

### The pairing

Write $D_j$ for the elementary Macdonald operator with parameters
$(u,\beta)$ and shift $T_i:X_i\mapsto uX_i$. Its step I has
coefficient given by the first product in (2). Put
$D_d:=D_{d_1}\cdots D_{d_\ell}$. Use the following constants.

~~~math
g_d:=\sum_{a < b}d_a d_b,\qquad D_{\mathrm{node}}:=\prod_i Z_i X_i,
\qquad V_{\mathrm{low}}:=\prod_{i,j}\prod_{0\le p < h_j} v_{ijp},
\qquad
\gamma:=\frac{(-1)^{k(n-1)}(D_{\mathrm{node}})^k\beta^{\binom{k}{2}}}{V_{\mathrm{low}}}.
~~~

Here $g_d$ is the dimension of the partial flag variety. The operator
notation $[T^h]$ extracts the indicated shift after moving shifts
to the right and before evaluating at the physical nodes.

**Theorem 5.** For each word of total size k,

~~~math
\boxed{
 [T^h]D_d\big|_X
 =\frac{\gamma\,q^{-g_d}}{\mathsf e(\mathsf R)\mathsf e(U)}
    [v^c]P_d(-1+v).
}
\tag{8}
~~~

Expand the dual input in n variables as

~~~math
(-1)^kJ_{\mu'}(\,\cdot\,;t,q)=\sum_d a_{\mu d}(q,t)\prod_j e_{d_j}.
~~~

Then for the norm-cleared pairing

~~~math
\boxed{
 \langle J_\mu J_\nu,J_\lambda\rangle_{q,t}
 =\frac{B}{A}\,
 \frac{\gamma}{\mathsf e(\mathsf R)\mathsf e(U)}
 [v^c]\sum_d a_{\mu d}(q,t)\,q^{-g_d}P_d(-1+v).
}
\tag{9}
~~~

Here B is the following reversed-hook product. At arm a and leg l the
upper and lower factors are $q^{a+1}t^l-1$ and $q^a t^{l+1}-1$.
On growing columns take the upper hook in the input $\nu$ and lower
in the output. On other columns take the lower hook in $\nu$ and
upper in the output. The interaction A is

~~~math
F_j(b):=\prod_{p=1}^b\frac{g(q^j t^p)}{\beta},\qquad
 A:=\prod_{i < j}\beta^{h_i}
      \frac{F_{j-i}(L_i-L_j)}{F_{j-i}(V_i-V_j)},
~~~

where i and j are the original indices of growing columns.
The symbols A and B in this endpoint factor are scalars, distinct
from the matrices in §2. These are the conventions of
`e8b6749:notes/bdd_shifts.md`, §1, Theorem 1, (2).

**Proof.** In the full-size case (2) forces $a_j=h_j$ for every j.
Indeed the diagonal factors imply $a_j\le h_j$ and the totals
agree. Write $\mathsf D_{\mathrm{lo}}$ for the low A weights. The cleared
numerator therefore equals

~~~math
 [T^h]D_d\big|_X\,
 \mathsf e(\mathsf D_{\mathrm{hi}})\prod_{w\in\mathsf D_{\mathrm{lo}}}(1-w/\beta).
~~~

For the geometric expression put $b:=nk-\sum_j d_j^2$ and
$\zeta:=\sum_j\binom{d_j}{2}$. The lattice tower has dimension b.
The normalization of [the lattice note](../../macdonald_flow_jets.md),
Theorem 1, (1), uses the cotangent determinant
$\delta=(D_{\mathrm{node}})^k u^{g_d}$. The Euler character of the
derived fibre is the same at either fixed point of the affine matrix
space, by evaluation of a finite equivariant free complex. Formula (4)
therefore gives the second expression for that same numerator

~~~math
 \frac{\beta^{b+\zeta}\delta}{(-\beta)^{nk+b}}\,
 \mathsf e(\mathsf D_{\mathrm{hi}})\chi(\mathcal L_d).
~~~

Cancel the common nonzero factor and use

~~~math
 \mathsf e(\mathsf R)=
 \frac{(-\beta)^{nk}}{V_{\mathrm{low}}}\prod_{w\in\mathsf D_{\mathrm{lo}}}(1-w/\beta).
~~~

Since $b\equiv k(n-1)\pmod 2$ and
$\zeta+g_d=\binom{k}{2}$, the remaining scalar is
$\gamma q^{-g_d}$. Apply (7) to obtain (8). The shift extraction
theorem cited above now gives (9). The unmatched-size and
noncontainment cases have pairing zero by homogeneity and Pieri.
The empty first input gives orthogonality and the norm.

**Change of basis for a fixed skew diagram.** Take one ordered word
per partition of k with parts at most n. For fixed $\nu,\lambda$
the only dependence on $\mu$ in (9) is in the coefficients
$a_{\mu d}$. Over $\mathbb Q(q,t)$ the matrix of these coefficients
with $\mu_1\le n$ is invertible. Indeed the elementary products form
a basis of the homogeneous symmetric polynomials of degree k in n
variables. The transposed integral polynomials form another basis by
monomial triangularity and nonzero normalization, since the allowed
transposes have at most n parts. All scalar factors in (9) are
nonzero. Thus these pairings determine $[v^c]P_d(-1+v)$ for every
chosen word. Reordering d leaves this coefficient unchanged by (8).
The operators commute, as used in `e8b6749:notes/bdd_shifts.md`, §1,
and $g_d$ is symmetric in the steps. This argument does not determine
the other coefficients of $P_d$.

**Order of vanishing.** If a full word admits a chain, $P_d(z)$
vanishes to exactly order c at $z=-1$, with order zero meaning
nonvanishing. To see this, choose
$0 < q < t < 1$ generically. At an intermediate partition each
ratio from an earlier column to a later one is at most q, and
the reverse ratio is at least $1/q$. In either direction
$g(z)>0$ since $\beta=q/t$. All legal paths therefore have
positive operator coefficients. Illegal paths ending at h have
a vanishing step. For the input sum the order is exactly c whenever
the pairing is nonzero, in particular on ordinary Schur support by
the specialization $q=t$ of the pairing.

The order agrees with the trivial-weight count in
`98eda0f:notes/bdd_module.md`, §4, and with the rook reconstruction
of `2c3b0a6:notes/bdd_fusion.md`, §9, Theorem 10, (17).
The latter varies the physical gaps. Here we vary the homological
grading at the original pair. This argument identifies the shared
integer c. It does not identify the two deformations in higher orders.
For Jack, first take the coefficient in (9), restore all scalar
factors and then take the Macdonald degeneration. The coefficient of
$\epsilon^{2|\lambda|}$ at $q=1+\alpha\epsilon$ and $t=1+\epsilon$
is the norm-cleared Jack pairing, as in
`f8eca6e:notes/bdd_triple_kernel.md`, §2.

## 6. What the individual flags contribute

At a fixed flag let B be the multiset of base coordinate weights
$Y_k/Y_j$ in §3, with one entry per available chart parameter.
For a full word this is the chart of $Y^\circ$ in §4. If J is the
coordinate character of $\mathcal Z_d$ at that point, the change of
frame shows $J=\mathsf P+B$ as multisets. The summand in
$\chi(\mathcal L_d)$ is

~~~math
 \mathsf e(\mathsf R)\,\frac{\mathsf e(\overline B)}{\mathsf e(B)}.
\tag{10}
~~~

Indeed the equations in (3) have those two lists of weights.
One may use the compact tower for localization because the complex
is supported on the closed flag fibre in its open chart. Equivalently,
(10) follows for the Euler sum directly from (2) and the determinant
normalization in (8). A single term of (10) can have denominators.
Equation (7) gives the leading coefficient by multiplying the sum of
(10) by $\mathsf e(U)$. It does not give all homology groups from the
individual summands of (10).

**A rigidity test.** If every fixed flag for a full word has zero
tangent space by §3, the whole fibre is a finite reduced set of fixed
flags. Indeed each such point is isolated and reduced by Nakayama's
lemma. A generic one-parameter subgroup separating all cell weights
takes every flag to a coordinate flag in its orbit closure by
projectivity. A nonconstant orbit cannot have an isolated limit.
At each point the equations in (3) thus generate the maximal ideal
of the smooth chart. Choose a basis of its cotangent space among
their linear parts and subtract multiples of those parameters from
the remaining equations. The local homology is the exterior algebra
on the kernel of the linearization on equation generators. Its
character of generators is the honest multiset

$$ \mathsf R+\overline B-B. $$

Consequently the full homological character is computable in this
case. Sum the exterior polynomials on these multisets and multiply
by the frame polynomial in (7). With nonzero tangent the corresponding
Jacobian kernel has the additional cotangent character from §3.
The linearization alone need not determine the homology.

### A square and one nonzero derivative

For $T=((2,2),(2);(2,2,2))$ the skew diagram is a square. There are
two growing columns of height two. In two variables the full dual
input has only the word $(2,2)$ since every other elementary product
in its triangular expansion has a step of size greater than two.
Each step must select both columns. The tower is a point, R vanishes
there, and (3) is the exterior algebra on the eight equation labels
$\mathsf R$. The frame has eight directions, one of weight $\beta$.
Hence

~~~math
 P_{(2,2)}(z)=(1+z)\prod_{w\in U}(1+zw)
                     \prod_{w\in\mathsf R}(1+zw).
~~~

The ordinary Euler value is zero. Extracting the linear coefficient
at −1 and cancelling the factors in (8) gives the two full shifts,
with coefficient $\beta^2$. These are the homology groups of (5).
The minimal resolution of the actual union cone in the ambient
space of the [lattice note](../../macdonald_flow_jets.md), §7, uses
twelve linear equations.

### Two chains and an embedded point

Take $T=((2,1),(1);(3,1))$. Write p and r for the two skew cells
in the bottom row in that order, and w for the cell above the
initial diagram. Then $xp=r$, $xr=xw=0$ and $yW=0$.
Use the full word $(1,2)$. Its first submodule is an x-stable line.
In homogeneous coordinates the line is spanned by $a r+b p+c w$.
Wedging this vector with its x image gives the defining ideal

$$ (b^2,bc)=(b)\cap(b^2,c). $$

The two fixed points are the lines r and w. The flag scheme is
a projective line with an embedded point at r.
On the chart $a=1$ both equations have zero linear part at r. On
the chart $c=1$ they reduce to $b=0$ at w. The tangent dimensions
are two and one. The two Pieri chains give the points and the
Jacobian test distinguishes them. The first-column word $(1)$
instead requires $xW\subset H_1$, forcing the single reduced line r.
This is one reason to distinguish the two input expansions at
the level of schemes.

## 7. Checks and scope

The Lean module [`StanleyConj.MacdonaldFlowFlags`](../../../StanleyConj/MacdonaldFlowFlags.lean)
proves `MacdonaldFlow.SkewFlag.pieriEquivFixedFlag` for arbitrary
step sizes and any terminal quotient size, using the existing
`hStrips` and `vStrips`. The same module proves
`MacdonaldFlow.SkewFlag.card_betaEntries` by matching diagonal
displacements with squares. Both proofs have no admitted inputs.

Run the [flag checker](../../../tools/check_flow_flags.py) and the
[scalar product checker](../../../tools/check_flow_flag_pairing.py)
from the root.

~~~sh
python3 -B tools/check_flow_flags.py --size 10 --steps 3 --columns 4 --evaluate 8
python3 -B tools/check_flow_flag_pairing.py --size 9
~~~

The first computation used all 2,412 nonempty skew pairs through
output size ten with at most four growing columns. It took zero
through the lesser of three and k nonempty steps, with capacity the
maximum of the step count and the overlaps. It included histories
of total size greater than k as rejection tests. It checked the
zero factors, the diagram criterion and the module conditions on
1,747,946 histories. At all 74,929 accepted histories it compared
the tangent character from (1) with an independent linearization
on the power series lattices. These give 27,408 nonempty choices
of shape and ordered word. Of these, 14,862 have multiple fixed
flags and 2,417 have exactly one fixed flag with nonzero tangent
space. There are 10,129 choices with zero tangent at every fixed
flag, including both full and first-column words.

For the 17,364 full-word flags it checked the character splitting
of the cotangent bundle and the square count. There were 2,898
with a square, including 599 with more than one. At $(q,u)=(2,3)$
and output size through eight it compared 14,261 normalized
local terms with (2), including 4,242 full flags for which the
independent frame calculation also gives (8).

The second computation checks all 9,284 triples with nonempty first
input, containment and matching sizes through output size nine,
including the empty second input. It repeats the calculation at
$(q,t)=(2,1/3)$ and $(2/5,3/4)$. At each point 2,573 triples
have squares and 272 of these have nonzero pairing. There are
2,623 nonzero values in total. On one side it forms the integral
Macdonald polynomials by orthogonalizing elementary products in
the power-sum scalar product, multiplies and pairs. On the other
it uses the independently orthogonalized dual input at swapped
parameters, enumerates flags, evaluates the leading coefficient
by (7) and (10), and restores all factors in (9). Every comparison
passed. This tests the Euler formula and normalization. It does
not compute all homology groups of (5).

### The precise link with the tangent cone

For an ordinary Schur-supported triple with both inputs nonempty
the [ambient theorem](../../macdonald_flow_tangent_cone.md), (1),
identifies the left side of (9) with the signed monomial

$$ (-1)^{|\lambda|}q^{a(\mu)+a(\nu)}t^{b(\lambda)} $$

times the equivariant K-polynomial of the scheme-theoretic union
tangent cone in the tangent space of the product of the three
Hilbert schemes. Here a is total arm length and b is total leg
length plus size. This identification uses Claim K. The Lean declaration
[`UnionCorr.unionMacAll`](../../../StanleyConj/UnionFKTheorem.lean)
depends on two cited published inputs from Haiman,
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
and `UnionCorr.haiman2001_theorem_2_monomial_fibre`. Equation (9)
computes the pairing independently of that identification. The new
Lean results in this note do not use Claim K.

Equations (4) and (6) compare complexes for each word. Equation (9)
assembles the words with signed input coefficients. It gives no
differentials between distinct words. A general free resolution
of the union tangent cone by these flag complexes remains open.
The [three-corner calculation](../../macdonald_flow_resolution.md),
§§6–7, and [the Plücker matrices](../../macdonald_flow_schreyer.md)
provide separate tests at the level of individual homological degrees.

The outstanding geometric comparison can be posed over a common
space. The [skew module description](../../macdonald_flow_tangent_cone.md),
§3, uses the germ of the graph of a cyclic module with its annihilator
at the pair W and the first ideal. The construction (5) uses the same
commuting pair in the dual basis. To compare them, first vary the two
endomorphisms in (5) and push forward along the flag projection.
Then seek maps between the resulting complexes that implement the
dual Macdonald expansion of the first input on a transverse slice.
A comparison should account for the explicit frame exterior factor
before taking Euler characters. The embedded point in §6 rules out
replacing every flag fibre by its reduced fixed points in this step.
