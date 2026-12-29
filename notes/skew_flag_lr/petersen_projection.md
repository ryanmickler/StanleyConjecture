# A correspondence from the Petersen cone to the ballot locus

**Written proof for the single triple (21,21;321).** On the Plücker
model there is a linear projection onto ballot lines with affine
seven-space fibres after projectivizing and discarding the two free
translations. We give a closed incidence extending its graph and
compute the multidegree of the **whole** cone using two complementary
planes over the two ballot words. The projection intertwines the
physical anti-diagonal action with the inverse action on ballot lines. The
computation uses an auxiliary change of basis that need not preserve that
action.

## 1. The map

By [the first Plücker chart](flag_incidence.md#two-plücker-charts), the
tangent cone is the product of a plane of translations and the affine
cone $`C`$ over $`G=\mathrm{Gr}(3,V)`$ with $`V=ℂ^6`$. The cone
$`C`$ spans the twenty Plücker coordinates. In the 24-dimensional ambient
tangent space two coordinates therefore vanish. Comparing the ambient
weights with those of the Plücker coordinates and the translations shows
that they have weights $`1,-1`$ on the anti-diagonal. Lean proves the
comparison with the cone after adding free variables, as
`SymFun.HookRibbon.Nodal.union_stabilized` in
[HookRibbonStabilized.lean](../../StanleyConj/HookRibbonStabilized.lean) at
residual ranks $`(1,1)`$, and identifies the cone as
`UnionCorr.S6.yPlucker` in
[S6Plucker.lean](../../StanleyConj/S6Plucker.lean). The free variables
cancel because the Plücker cone has no linear factor. The first theorem
assumes the window comparison `UnionCorr.WGA.WindowGermTCwAt`, which the
library proves from an admitted theorem of Gangopadhyay, Rasul and
Sebastian. The derivation in the incidence note does not use that theorem.

Label the six columns from zero, ordering cell weights as
$`y^2,xy,x^2`$ in each block. The Plücker
coordinate $`p_{ijk}`$ has weight $`w_i+w_j+w_k`$, where

```math
w=(-1,1,3,-3,-1,1).
```

Indeed the pivot 012 has weight 3 and replacing column $`j`$ by
$`3+i`$ changes the weight by $`-2+2(i-j)`$.

In the [skew-module model](reflection.md#1-the-petersen-triple),
$`W=(x,y)^2/(x,y)^3`$ has ordered basis $`x^2,xy,y^2`$ and both
multiplications vanish. The ballot locus $`B`$ is the projective
plane of lines in $`W`$ minus the point $`[1:0:0]`$. Define

```math
U=\{L\in G:(p_{015},p_{014})\ne(0,0)\},\qquad
\pi(L)=[p_{012}:p_{015}:p_{014}].
```

These Plücker coordinates are functions of weights $`3,1,-1`$, a common
shift of $`2,0,-2`$. The coordinates of a line in the basis
$`x^2,xy,y^2`$ have weights $`-2,0,2`$. Thus $`\pi`$ intertwines the
anti-diagonal action on $`G`$ with the inverse action on $`B`$. This is
not used below. On the original cone ignore translations
and apply the same formula wherever defined.

This projection is defined from the Plücker presentation. It is not the
limiting-flag correspondence of the [general incidence](flag_incidence.md).
For example, $`p_{012}`$ vanishes on the velocities constructed
[there](flag_incidence.md#4-all-separate-corners-with-arbitrary-second-input),
whatever the flag.

**Bundle calculation.** Let $`E`$ be spanned by $`e_0,e_1`$ and $`F`$
by $`e_2,e_3,e_4,e_5`$. Define a map $`f:F\to W`$ by sending $`e_2,e_5,e_4`$
to the listed basis and $`e_3`$ to zero. On $`U`$ projection of $`L`$
to $`E`$ is onto. The kernel is a line $`D=L\cap F`$. Wedging lifts of
$`e_0,e_1`$ with a generator of $`D`$ proves that its image in $`W`$
is $`\pi(L)`$.

Over a ballot line $`\ell`$, first lift it to $`D`$ by choosing a map
$`\ell\to ℂ e_3`$. Then choose a map $`E\to F/D`$ whose graph has
inverse image $`L`$ in $`V`$. These choices give one and six parameters.
On each of the charts where the second or third ballot coordinate
is one, eliminate that coordinate in $`F/D`$. This trivializes the
whole fibre as $`𝔸^7`$. Before projectivizing, the corresponding open
in the tangent cone has fibre $`ℂ^\times\times 𝔸^9`$, including
translations. The scalar must be removed for Euler counting.

In particular the inverse images of the ballot cells 121 and 112
are respectively $`𝔸^8`$ and $`𝔸^9`$. The section with zero maps
sends $`\ell`$ to the three-plane $`E\oplus\ell`$, where $`\ell`$ is
lifted to $`F`$ by $`x^2,xy,y^2\mapsto e_2,e_5,e_4`$.

**Boundary.** For a closed correspondence over $`B`$ retain the incidence

```math
\ell\in B,\qquad D\in ℙ(F),\qquad D\subseteq L,\qquad
D\subseteq f^{-1}(\ell).
```

Here $`L\in G`$, and the conditions are closed in
$`B\times ℙ(F)\times G`$. Over each $`\ell`$ the choices are a projective line
of possible $`D`$ followed by $`\mathrm{Gr}(2,V/D)`$. This is irreducible
and proper over $`B`$. The open graph is dense by the bundle calculation.
For a correspondence on the affine cone impose additionally
$`p\in\bigwedge^3 L`$ and allow arbitrary translations, including the
case $`p=0`$. The incidence permits multiple flags over a boundary
point. The Euler count of the open graph cannot by itself
compute a multidegree of the full cone.

## 2. Transverse lifts

The two physical fixed ballot lines are $`[0:1:0]`$ and $`[0:0:1]`$.
Their zero-section lifts share $`E`$. Instead take

```math
P=\langle e_0,e_1,e_5\rangle,\qquad
Q=\langle e_0+e_2,e_1+e_3,e_4\rangle .
```

They project to 121 and 112 respectively and $`V=P\oplus Q`$.
Replacing $`e_2,e_3`$ in the displayed sums by $`r e_2,r e_3`$ keeps
the image of $`Q`$ constant and at $`r=0`$ gives the zero-section lift.
This uses the affine freedom in the fibre. Complementarity is open,
and the calculation below works for **any** complementary lifts.

Use an auxiliary diagonal torus in a basis adapted to the splitting,
with the three vectors of $`P`$ in positions 015 and those of $`Q`$
in 234. Its weights $`v_i`$ sum to zero. Write $`u_S=\sum_{i\in S}v_i`$
for a triple, put $`x=u_{015}`$ and let $`a_1,\ldots,a_9`$ be the
weights of triples differing from 015 in one position. The other
ten weights are their negatives and $`-x`$ by complementation.

Allow also a common cone dilation of weight $`t`$. Let $`M(t)`$
be the multidegree of $`C`$ in its twenty coordinates at weights
$`t+u_S`$. It is homogeneous of degree ten, since $`G`$ has dimension
nine. As a polynomial in the formal diagonal weights it is independent
of the chosen basis because every change of basis preserves the cone.
This allows evaluation at the physical list **after** computing the
polynomial. We do not claim that $`Q`$ is physically fixed.

## 3. Compute the whole cone from the two lifts

The two chart identities are

```math
M(-x)=(-2x)\prod_{j=1}^9(-a_j-x),\qquad
M(x)=2x\prod_{j=1}^9(a_j+x).
```

At $`t=-x`$ the coordinate of $`P`$ has weight zero. Set that coordinate
equal to one. This preserves the specialized K-polynomial because
the coordinate minus one is regular both on the ambient ring and on
the integral cone. More explicitly, a multigraded free resolution
restricts to a free resolution by the two-term Tor test. The shifts
restrict to the specialized characters. In this slice the cone is
the graph of the complementary minors and determinant of a three by
three matrix of the nine neighbouring coordinates. Its ten equations
are a regular sequence, being monic in separate dependent variables.
Their weights are $`-a_j-x`$ and $`-2x`$. Taking the degree-ten term
of the product of Euler factors gives the first formula. Slicing at
$`Q`$ proves the second.

At $`x=0`$ the first formula shows that $`M(0)`$ vanishes. Permuting
the six basis vectors proves vanishing on every triple hyperplane.
On the trace-zero space two triple forms are proportional only for
identical or complementary triples, as seen by subtracting their
mean from the six indicator entries. There are ten distinct linear
factors. Homogeneity now gives a constant $`\kappa`$ with

```math
M(0)=\kappa\,x\prod_{j=1}^9 a_j.
```

To determine it, the even part of $`M(t)`$ differs from $`M(0)`$ by
a multiple of $`t^2`$. Hence

```math
M(0)\equiv\frac{M(-x)}2+\frac{M(x)}2
\equiv x\prod_j a_j+x\prod_j a_j\pmod{x^2}.
```

Cancel $`x`$ and restrict to its hyperplane. None of the nine
remaining factors vanishes identically there. Thus $`\kappa=1+1`$.
Geometrically the kernel of the character $`x`$ in the auxiliary
trace-zero torus fixes exactly the two coordinate axes in the cone.
Only the two opposite triples have weight zero on this kernel, and
on their span the Plücker equations impose the product of their
coordinates equal to zero. Equivalently, one axis nonzero forces the
other zero by the graph chart, and a Plücker quadric gives the product
scheme-theoretically. After projectivizing these two points map
bijectively to the two physical fixed ballot lines. The symmetric
average assigns one unit to each lift. This splitting is a choice of
interpolation, not a claim of canonical local multiplicities.
The projection $`\pi`$ enters only in labelling the two axes by ballot
words. The bundle structure is not used in the multidegree calculation.

At the physical weights, $`x=1`$ and the nine neighbouring weights
in lexicographic order are

```math
3,-3,-1,3,-3,-1,5,-1,1 .
```

Their product is $`-405`$. The two eliminated coordinates multiply
the multidegree by $`-1`$ and translations contribute no equation.
The ordinary hook products are $`3,3,45`$. Thus

```math
\frac{[\mathrm{TC}_T](1,-1,0)}{3\cdot3\cdot45}
=\frac{(-1)\cdot2\cdot(-405)}{405}
=1+1=\chi_c(U)=\chi_c(B).
```

This argument uses neither the ordered-cover comparison nor the LR
rule. The affine bundle and the complementary lifts depend on the
Plücker presentation. The [general incidence](flag_incidence.md)
shows that one open projection need not exist for other triples.
This correspondence has no Lean proof.

## 4. Exact checks

Run `python3 -B checks/lr_petersen_projection.py`. The
[script](../../checks/lr_petersen_projection.py) enumerates every
three-plane in six-space over the two indicated fields.

| Field size | Ballot lines | Planes per line | Planes outside the open |
|---:|---:|---:|---:|
| 2 | 6 | 128 | 627 |
| 3 | 12 | 2187 | 7636 |

It checks the transverse lifts along the displayed family. Independently
it computes the degree-ten term by summing products of omitted weights
over the 42 maximal chains of triples, the straightening calculation
of [check_flow_tangent_cone.py](../../checks/check_flow_tangent_cone.py).
Both chart identities and the product identity agreed for all 3,125
choices of the first five weights from $`-2,-1,0,1,2`$ with the sixth
determined by trace zero. The physical list gave ambient degree 810.
