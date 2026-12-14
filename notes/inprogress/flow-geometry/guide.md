# Three ways to compute a Macdonald pairing

**14 December 2026.** A Macdonald difference operator, a sum over
lattice points and the K-polynomial of a tangent cone give three
descriptions of the same calculation. The normalization matters.
The lattice sum gives a **cleared numerator**. Recovering the pairing
and recovering the K-polynomial use different factors.

~~~text
                             ALGEBRAIC
                         Macdonald pairing
                                G_T
                              ↗     ↖
                            ↗         ↖
              Endpoint factors         Claim K
                        ↗                 ↖
                      ↗                     ↖
         COMBINATORIAL                         GEOMETRIC
       Signed lattice sum  ──────────────▶  K-polynomial of
          over P_T         Ambient theorem  the union tangent cone
~~~

We will follow the triple $T=((2,1),(2,1);(3,2,1))$ through this
diagram. Its polytope has 26,732 lattice points. The geometric
calculation uses the cone over the Grassmannian of three-dimensional
subspaces of a six-dimensional vector space.

| Algebraic | Combinatorial | Geometric |
|---|---|---|
| Elementary word | Blocks of intermediate vertices | Successive flag quotient dimensions |
| Clearing factor | Binary direct mask | Exterior powers of graph equations |
| Constant term | Conservation at a vertex | Matching character exponents |
| Monomial in the nodes | Row and column margins | Torus weight |
| Nonzero physical shift history | Pieri chain | Torus-fixed submodule flag |
| Cleared numerator | Signed sum over the polytope | K-polynomial after the ambient change |

The fixed flags arise after specialization. Many individual flows
can contribute to one coefficient before specialization.

## 1. What each side computes

Write $T=(\mu,\nu;\lambda)$, $k:=|\mu|$ and
$N:=|\lambda|=k+|\nu|$. Take nonempty inputs and $\nu\subseteq\lambda$.
The integral Macdonald pairing is

$$ G_T:=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}. $$

Use $u:=t^{-1}$, so the two plane weights are q and u.
Let $a(\rho)$ be the total arm length of a diagram and $b(\rho)$
its total leg length plus its size. Denote the signed flow numerator
at the physical nodes by $\mathcal N_s(T)$, with $s=\mu'_2$.
The column heights added are denoted by h. The two upper arrows
use the formulas

~~~math
\begin{aligned}
G_T &= (B/A)\,C_{h,s}\,\mathcal N_s(T),\\
G_T &= (-1)^N q^{a(\mu)+a(\nu)}t^{b(\lambda)}
       K_{V_T}(\mathrm{TC}_T).
\end{aligned}
~~~

Here B is the reversed-hook product, A the interaction between
growing columns and $C_{h,s}$ the endpoint correction. Their
definitions are in [the ambient calculation](../../macdonald_flow_tangent_cone.md#4-the-exact-endpoint-identity).
The second line uses Claim K. For the geometry assume **ordinary
Schur support**, meaning that the ordinary Littlewood–Richardson
coefficient is positive. Then the monomial triple belongs to the
union correspondence. We take its scheme-theoretic tangent cone
$\mathrm{TC}_T$ inside the tangent space $V_T$ of the product of
the three Hilbert schemes.

The [ambient theorem](../../macdonald_flow_tangent_cone.md#1-the-two-formulas-and-the-result)
identifies a second embedding of the same cone, in a representation
$\mathcal V_s$. The lower arrow has the particularly simple form

~~~math
\boxed{\mathcal N_s(T)=q^{a(\mu)}t^{k(k+1)/2}
               K_{\mathcal V_s}(\mathrm{TC}_T).}
~~~

Changing the ambient space removes some linear equations and adds
others. Section 3 explains their effect on the K-polynomial.
The algebraic pairing formula also applies when Schur support
fails. For the [Lean formulation of the three equalities](triangle.md),
the change of ambient space is proved for every supplied graded
presentation at matching sizes. On Schur support with positive k,
Lean also proves the endpoint identity from the ambient weights
alone. The [cleared shift sum](triangle.md#the-strip-shift-and-the-cone)
gives both the pairing and the cone formula in any such presentation.
The [edge calculation](triangle.md#from-edges-to-shifts) identifies
the physical numerator with the shift sum before restoring the
endpoint factor. For two nonempty inputs on Schur support,
[the presentation proof](triangle.md#constructing-the-presentation)
constructs the graded embedding. After adding a frame, the
relation $xy^s\in I_\mu$ bounds the needed degree-one generators
by the available direct slots and the other chart coordinates.

## 2. Where the polytope comes from

Start with the expansion that separates the first column of $\mu$.
The resulting network depends on three integers.

| Parameter | What to count | Three-corner example |
|---|---|---:|
| n | Columns that grow from $\nu$ to $\lambda$ | 3 |
| $R=k-\mu'_1$ | Cells outside the first column of $\mu$ | 1 |
| $s=\mu'_2$ | Height of the second column of $\mu$ | 1 |

A physical cell is a cell of a partition. A lattice site is an
ordered pair of growing columns and a level. For our example
the three new physical cells are isolated. In French notation
the longest row is at the bottom.

~~~text
       Physical diagram                 Lattice sites at level 0
       o = old, + = new                   sources
                                       X₁   X₂   X₃
           ┌───┐                       ┌────┬────┬────┐
           │ + │                    Z₁ │ 11 │ 12 │ 13 │
           ├───┼───┐                   ├────┼────┼────┤
           │ o │ + │                Z₂ │ 21 │ 22 │ 23 │
           ├───┼───┼───┐               ├────┼────┼────┤
           │ o │ o │ + │            Z₃ │ 31 │ 32 │ 33 │
           └───┴───┴───┘               └────┴────┴────┘

           3 new cells                    9 direct slots
~~~

There are n sources, n sinks and R ordered intermediate vertices.
Each source can send flow directly to any sink or through intermediate
vertices. At one vertex the two choices look like this.

~~~text
              Through the vertex                Direct

             X₁ ──╲       ╱──▶ Z₁            X₁ ──▶ Z₁, Z₂, Z₃
                   ╲     ╱
             X₂ ────▶ ● ────▶ Z₂            X₂ ──▶ Z₁, Z₂, Z₃
                   ╱     ╲
             X₃ ──╱       ╲──▶ Z₃            X₃ ──▶ Z₁, Z₂, Z₃
~~~

For several vertices, a word in elementary operators groups them
into successive blocks. Internal edges go forward in this order.
One edge type is allowed between any earlier and later vertex,
a second only between different blocks. A common network can
include both and give forbidden choices weight zero.

To obtain the polytope, put a nonnegative amount on each edge.
Require the following conditions.

1. At every intermediate vertex, flow in equals flow out.
2. For every source-sink pair there are s direct edges, one per
   level. Each has capacity one.
3. Let $c_j$ be the total leaving source j and $r_i$ the total
   arriving at sink i. These must be the column and row sums of
   a table with entries between zero and s.

The last condition makes the sum finite. Imagine returning the
flow from the sinks to the sources through the table. The resulting
circulation has total forward supply at most $n^2s$. Project away
the return edges. At an integer forward point an integer table
exists, but different witnesses give **one** point in the sum.
The [polytope construction](../../../StanleyConj/MacdonaldFlowPolytope.lean)
and [cut criterion](../../../StanleyConj/MacdonaldFlowCuts.lean)
formalize this projection and its integrality.

Each lattice point F contributes a signed edge and block weight
$W_\mu(F)$ times the monomial of its margins. Thus

~~~math
\mathcal N_s(T)=
\sum_{F\in\mathcal P_{n,R,s}\cap\mathbb Z^{\mathcal E}}
 W_\mu(F)\,Z^{r(F)} X^{c(F)}.
~~~

The symbols $X_j,Z_i$ are independent while we compute the
polynomial. To evaluate it at the physical diagram, use the
original zero-based column indices j and i, retaining gaps.
With $L_j:=\lambda'_{j+1}$ and $V_i:=\nu'_{i+1}$, set

$$ X_j=q^{-j}u^{-L_j},\qquad Z_i=q^{1+i}u^{1+V_i}. $$

The subscripts 1, 2, 3 in the network just enumerate the retained
columns. Evaluating an individual rational routing too soon can
encounter a pole. First sum and clear in the independent variables.

Two groupings of this sum have different algebraic interpretations.
For fixed through margins the direct masks give a cubical resolution.
For fixed totals one can replace a direct edge by a path through
a chosen vertex. This gives a generalized chessboard complex.
See [Flow polytopes and positivity](literature.md), §§5–7, for the
two different rings, the signed formula and its limits.

For a vertical strip with three growing columns of heights at
least two and first input $(2,2,1^{k-4})$ of size k, the
[capacity-two resolution](chessboard-resolution.md) identifies
the two levels with Plücker averages and divided differences.
The ordinary tangent cone requires 21 collision quadrics in
addition to the 35 Plücker equations and their 35 derivatives.

## 3. Where K-theory enters

Let Y be an invariant affine cone in a torus representation V
and S its ambient polynomial ring. Take an equivariant free
resolution of the coordinate ring of Y,

~~~math
0\longrightarrow F_m\longrightarrow\cdots\longrightarrow
 F_1\longrightarrow F_0\longrightarrow\mathbb C[Y]\longrightarrow0.
~~~

The K-polynomial takes the alternating sum of the characters of
the free generators. The residue field here is at the origin.

$$ K_V(Y)=\sum_i(-1)^i\mathrm{ch}(F_i\otimes_S\mathbb C). $$

For one regular equation of weight w there is one free generator
of weight 1 in degree zero and one of weight w in degree one.
The result is $1-w$. For two equations forming a regular sequence,
the Koszul resolution gives

~~~text
      degree 2             degree 1              degree 0

                            ┌─ w₁ ─┐
        w₁w₂ ──────────────▶│      │──────────────▶ 1
                            └─ w₂ ─┘

         plus                minus                 plus
~~~

The numerator is $1-w_1-w_2+w_1w_2$. In particular, adding
a new ambient coordinate of weight w and setting it to zero
multiplies the K-polynomial by $1-w$.

**The direct edges give exactly this expansion.** The clearing
factor in the Macdonald kernel is

~~~math
\Delta_{n,s}=\prod_{i,j}\prod_{p=0}^{s-1}(1-u^p Z_i X_j).
~~~

For a slot of weight $w=u^p Z_i X_j$ there are two choices.

| Direct edge | Exterior algebra | Signed contribution |
|---|---|---:|
| Empty | Omit the generator | 1 |
| Occupied | Include the generator | $-w$ |

In the [lattice flag construction](../../macdonald_flow_jets.md#2-a-complex-and-its-k-polynomial)
these are the Koszul generators of graph equations. A direct mask
P is the subset of these generators used by the term. It shifts
the homological degree by the number of occupied slots.

This also explains the **margin projection** of the polytope.
A subset of levels gives a table of counts between zero and s,
and every such table is obtained this way. Its row and column
sums give the exponent vector of the independent Z and X variables.
Conversely every allowed pair of margins has such a table.
Thus the margin polytope is the convex hull of the weights of this
exterior algebra, keeping just the row and column exponents.
The full flow polytope remembers additional choices within each
weight.

## 4. What the intermediate vertices compute

For an elementary word d, write its cleared kernel as

$$ N_{n,s}[d]=\Delta_{n,s} \mathcal H_n[d]. $$

The geometry behind the second factor is a tower of Grassmannians.
Starting with $L_0=\mathbb C[[y]]^n$, choose successive lattices

~~~math
L_0\supset L_1\supset\cdots\supset L_\ell,\qquad
yL_{a-1}\subset L_a,\qquad \dim(L_{a-1}/L_a)=d_a .
~~~

Each step chooses a quotient of dimension $d_a$ of an n-dimensional
space. Above the tower take the bundle of matrices that kill the
last lattice, and pair a matrix A with an opposite matrix B by
the top coefficient of the trace of AB modulo $y^s$. Take the
Koszul complexes of the graph equations and of the derivatives
of this pairing along the bundle. Theorem 1 of the
[lattice note](../../macdonald_flow_jets.md) computes the equivariant
Euler characteristic, including its determinant twist and sign.

One local factor explains the edge weights. Put $z:=t/q$.
A symmetric algebra in a coordinate of weight w contributes
$1/(1-w)$. An exterior generator with the twist z contributes
$1-zw$. Combining them gives

~~~math
\Omega(w)=\frac{1-zw}{1-w}
         =1+(1-z)w+(1-z)w^2+(1-z)w^3+\cdots.
~~~

These are the boundary-edge coefficients. Flow zero has weight 1.
Every positive amount has weight $1-z$. When multiplying the
expansions, the exponent of an intermediate variable is the
difference of its incoming and outgoing totals. Taking its
constant term imposes conservation.

**Two points with the same margin.** In the three-column example
send one unit from the first source to the second sink. There are
two forward points over this margin.

~~~text
           X₁ ─────────────────────▶ Z₂     one direct slot

           X₁ ─────────▶ ● ────────▶ Z₂     two boundary edges
~~~

Both have monomial $Z_2 X_1$. Consider just the normalized
one-vertex term $\Delta S_{3,1}$ of the
[hook calculation](../../macdonald_flow_resolution.md#2-how-this-computes-the-k-polynomial-of-the-tangent-cone).
The first path uses the constant coefficient of the through series
and the minus sign of the slot. The second has two occupied
endpoints and no slot. Their sum is

$$ -(1+z+z^2)+(1-z)=-2z-z^2. $$

This is a coefficient of one normalized term. The whole hook
input includes a further constant word and scalar factors. The
example shows how several lattice points can contribute to one
coefficient with cancellation.

## 5. Why the flags give another computation

The same complex for a word can be evaluated at two fixed points
of the matrix space. Use the physical torus for the comparison.

~~~text
                      Complex for a word d
                               │
                ┌──────────────┴──────────────┐
                │                             │
           At the origin              At the physical pair
                │                             │
       Graph exterior powers             Flags in the
       and differential forms             skew module
                │                             │
         Internal routings             Fixed flags and
         and direct masks               Pieri chains
                │                             │
                └──────────────┬──────────────┘
                               │
                    Same equivariant Euler
                      characteristic
~~~

A finite equivariant free complex has the same alternating
character of its generators at either fixed point. Its differentials
can change and its homology groups can change. This is the reason
one can use very different indexing sets on the two sides.

At the physical pair take the module $W:=I_\nu/I_\lambda$ with
basis the new cells. Multiplication by x moves right and multiplication
by y moves up. A step leaving the diagram gives zero. The
[critical scheme theorem](correspondence.md#2-the-critical-scheme-of-an-arbitrary-word)
identifies the ordinary zero scheme with the flags

~~~math
0=H_0\subset H_1\subset\cdots\subset H_\ell\subseteq W,
\qquad \dim(H_i/H_{i-1})=d_i,
\qquad x H_i\subseteq H_i,\quad y H_i\subseteq H_{i-1},
\quad x W\subseteq H_\ell .
~~~

The torus-fixed flags are coordinate submodules. Taking complements
gives exactly the Pieri chains. There is no asserted bijection
between individual routings and those chains. A scheme can even
have an embedded point at just one of its fixed flags, as in
[the two-chain example](correspondence.md#two-chains-and-an-embedded-point).

For the full elementary expansion, a related intrinsic complex
on the cotangent bundle of a partial flag variety explains the
role of squares. Each two-by-two square gives a weight-one exterior
generator. If c counts the squares and $P_d(z)$ records homology
with z now a **homological variable**, take the coefficient
$[v^c]P_d(-1+v)$ before restoring the factors in
[Theorem 5](correspondence.md#the-pairing). This separate formula
uses full words. The smaller first-column polytope above permits
a terminal vertical strip.

## 6. The three corners and the Grassmannian

For $T=((2,1),(2,1);(3,2,1))$ the two multiplications on W
vanish since the three cells are isolated. The first-column
input is a linear combination of the word $e_1$ and the empty
word. In the former the flag chooses an arbitrary line in W.
This is a projective plane with three coordinate fixed points.

On the geometric side the tangent cone is the affine Plücker
cone over $\mathrm{Gr}(3,6)$ times two free coordinates. In its
original ambient presentation two further coordinates of weights
q and u are set equal to zero. Thus

~~~math
\begin{aligned}
K_{V_T}(\mathrm{TC}_T)&=(1-q)(1-u) K_{\mathrm{Gr}(3,6)},\\
\mathcal N_1(T)&=q t^6 (1-q)(1-u) K_{\mathrm{Gr}(3,6)},\\
G_T&=q t^4\,\mathcal N_1(T).
\end{aligned}
~~~

Here the Grassmannian numerator uses all twenty Plücker coordinates.
The [independent calculation](../../macdonald_flow_tangent_cone.md#6-three-corners-and-the-plücker-cone)
gives the following comparison.

~~~text
     COMBINATORIAL                             GEOMETRIC

     26,732 forward points                     20 Plücker coordinates
                │                                         │
          Group by margins                         Straighten products
                │                                         │
        328 margin pairs                            Standard monomials
                │                                         │
          Sum signed weights                       Take K-numerator
                │                                         │
                └──────────────────┬──────────────────────┘
                                   │
                      865 matching Laurent terms
                        after the stated factors
~~~

The check retains three independent corner weights as well as q
and u. At $(q,t)=(2,3)$ it gives

$$ \mathcal N_1(T)=11118272/27,\qquad G_T=66709632. $$

To reproduce this comparison from the repository root, run

~~~sh
PYTHONPATH=tools python3 -B -c 'import check_flow_tangent_cone as c; c.check_example()'
~~~

The flow polytope has dimension 14, its margin image has dimension
five and the union tangent cone has dimension twelve. The agreement
is an identity of characters. It does not identify these spaces or
exhibit a toric degeneration.

## 7. When does the polytope give a resolution?

To pass from a signed character to a resolution, one needs free
generators in each homological degree and polynomial maps between
them. The maps must compose to zero and give exactness, with the
coordinate ring of the actual cone at the augmentation.

For the family $\mu=(2,1^{k-2})$ the
[hook resolution](hook-resolution.md) gives a written construction.
At four or more growing columns in a vertical strip, it uses a
filtration of the nonreduced cone ring. There are three pieces.

~~~text
             One-vertex resolution of the rank-one conormal
                                      │
                         Extend by the determinant layer
                                      │
                         Extend by the pivot ideal
                                      │
                     Resolve the matrix tangent cone
                                      │
                       Add the linear normal equations
                                      │
                         Resolve the union tangent cone
~~~

The two added layers have Koszul resolutions. Their maps recover
a square-zero class that would be lost by passing to the reduced
support. At three columns the two pivots instead give a regular
section. The two smooth cases use linear Koszul resolutions, with
extra identity pairs when necessary to retain the grading on flow
labels. Cancelling pairs shortens the resolution and can remove
labels.

For general inputs, [stabilization](../../macdonald_flow_stabilization.md)
explains why adding arbitrary identity pairs makes the labelling
condition much weaker. The outstanding question is how to construct
the differentials from the geometry of several intermediate
vertices. In particular the change of basis in the first input
gives signed characters but does not specify maps between different
words.

### Proof status and further reading

- **Algebraic and combinatorial.** The
  [polytope record](../../progress/macdonald_flow_polytope.md)
  lists the Lean proofs of integrality and the Pieri-weighted
  lattice sum. The [signed edge and block formula](../../../StanleyConj/MacdonaldFlowLatticeTriangle.lean)
  is proved in Lean for every triple without admissions. Both
  [wall restrictions](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean)
  apply without word hypotheses.
- **Fixed flags.** [The Lean module](../../../StanleyConj/MacdonaldFlowFlags.lean)
  proves the equivalence of the finite flag and chain data and
  the square count without admissions. The scheme and complex
  identifications are written proofs.
- **Geometry.** [The ambient theorem](../../../StanleyConj/MacdonaldFlowAmbient.lean)
  proves all three identities in one presentation for every supported
  triple with nonempty inputs. It uses [Claim K](../../grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k).
  The underlying Lean theorem
  `UnionCorr.unionMacAll` depends on two cited Haiman inputs,
  `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
  and `UnionCorr.haiman2001_theorem_2_monomial_fibre`. The hook
  resolution has a separate written proof and exact checks.
  See the [Plücker formalization](../../macdonald_flow_schreyer.md) for
  the precise Lean results in the three-corner case. A Lean proof
  of the whole hook resolution remains open.
