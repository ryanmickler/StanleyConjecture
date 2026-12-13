# Why boundary cuts determine the Stanley diagram

Suppose $T=(\mu,\nu;\lambda)$ has Schur coefficient one. The
[worked examples](examples.md) label boxes using a
matrix of rational equations. Why should the rank of this matrix know
anything about a Jack or Macdonald pairing?

The link is a space of **linear relations among row coefficients**.
Smoothness identifies how many coefficients are independent. The
binary rule computes all their relations. The latter assertion also
determines which boxes increase the rank in a prescribed order.

This is a guide to the Lean proof at `9243ac408fbd3e4fdb5b22e01273cb990eb78333`.
The [formula note](canonical_diagram.md) gives the incidence
calculation in coordinates. The [interval note](interval_rule.md)
discusses how the answer varies as several densities change together.

## What the theorem says

Import [`StanleyConj.HoneycombCuts`](../../../StanleyConj/HoneycombCuts.lean).
All names in the snippet are in `UnionCorr.StanleySmooth.Honeycomb`.

```lean
import StanleyConj.HoneycombCuts

open UnionCorr.StanleySmooth.Honeycomb

example {T : Triple} (h : T.One) : Common T (stanleyDiagram T h) :=
  honeycomb_formula h

example {T : Triple} (t : Cuts T) (h : T.One) :
    t.diagram = stanleyDiagram T h :=
  t.diagram_eq h

example {T : Triple} (t : Cuts T) (h : T.One) : Common T t.diagram :=
  t.common h
```

Here `T.One` means $c^\lambda_{\mu\nu}=1$. The predicate
[`Common`](../../../StanleyConj/HoneycombDiagram.lean#L145) means weight zero
and equality to the norm-cleared pairing for each of the two hook
functions. In the Jack case the pairing is $g_{\mu\nu;\lambda}$.
Dividing it by $j_\lambda$ gives the coefficient $g^\lambda_{\mu\nu}$.

Three choices play different roles.

| Choice | What it can change |
| --- | --- |
| Tree of cuts, square padding or basis of equations | Nothing in the resulting ordered diagram |
| Order of the boxes within one class | Which boxes receive L, with the two counts fixed |
| Permutations of the effective letters within classes | All common diagrams are obtained this way |

The first line uses [`honeycomb_diagram_eq`](../../../StanleyConj/HoneycombProduct.lean#L120).
The last uses [`Cuts.common_iff`](../../../StanleyConj/HoneycombCuts.lean#L158).
Necessity uses the Macdonald identity. The claim concerns common diagrams
and gives no uniqueness theorem for the Jack pairing alone.

## Proof map

[Section 1](#1-why-the-recursion-has-an-input) proves that a tree exists.
The rest of the argument applies to **every** valid tree.

- [Section 2](#2-which-row-coefficients-matter) identifies the hook counts
  with ranks of row observations.
- [Section 3](#3-why-the-transpose-has-a-minus-sign) derives the signed
  transpose from the alternating form.
- [Sections 4–5](#4-what-has-to-be-proved-at-a-split) combine two tangents
  and prove one inclusion at a horizontal split.
  [Section 6](#6-why-inclusion-gives-equality) proves equality by summing
  dimensions over all hook classes.
- [Section 7](#7-from-row-spaces-to-a-canonical-representative) explains
  why the rank test gives the same diagram on every tree.

## 1. Why the recursion has an input

A [`Cuts` tree](../../../StanleyConj/HoneycombCuts.lean) records only sums of
row lengths, transpositions and diagonal leaves of size at most one.
A certified [`Tree`](../../../StanleyConj/HoneycombRows.lean) also records
multiplicity one and a padding bound at every node.

For existence, a boundary with output size greater than one admits a
proper horizontal split either immediately or after transposition.
With both inputs nonempty, the obstruction in one orientation gives
a separated fixed point. Its decomposition adds column lengths, which
become row sums after transposing. With an empty input, the other input
equals the output, and one can split off a column in a suitable
orientation. Each child has smaller output size. This is the induction
in [`splits_or_dual` and `tree_exists`](../../../StanleyConj/HoneycombTree.lean#L183).

For a supplied tree we can recover the auxiliary proofs. The leaves
have Schur coefficient one. Each horizontal sum of two positive
triples has coefficient at least as large as each summand, by
[Gutschwager, *Generalised Stretched Littlewood-Richardson Coefficients*,
v3, Lemma 3.1, p. 4](https://arxiv.org/pdf/0904.4778v3#page=4).
In Lean, [addition of Berenstein–Zelevinsky patterns](../../../StanleyConj/SchurLittlewoodRichardson.lean#L139)
proves the bound directly. First propagate the bound
$c\ge1$ upwards. Then propagate $c=1$ downwards from the root.
[`Cuts.certify`](../../../StanleyConj/HoneycombCuts.lean) supplies every
intermediate proof without querying a further LR coefficient.

## 2. Which row coefficients matter

In French notation a box $(r,k)$ stands for $x^k y^r$. Multiplication
by $x$ moves right and multiplication by $y$ moves up, starting from
the bottom left box $(0,0)$. Write $d_r$ for the width of row $r$.
A relation in the monomial ideal starts with
$x^{d_r}y^r$, the first missing monomial in that row.

Let $W_{T}(a,\ell)$ denote the weight $(a+1,-\ell)$ part of the tangent
of the reduced union correspondence at the monomial triple. The
[comparison with hooks](../../../StanleyConj/HoneycombTangent.lean#L68)
identifies its dimension with the effective lower count. The sign of
the leg and the shift of the arm both matter. A vector of this weight
can change the relation by a scalar multiple of

$$ x^{d_r-a-1}y^{r+\ell}. $$

This target is standard exactly when $a < d_r$ and
$d_r-d_{r+\ell}\le a$. The latter condition defines a kept row.
For a kept row of width at most $a$ the observation is zero.

Record these coefficients on the three sides. The map from the
weight space to the kept coordinates $E$ is injective. If all observed
coefficients vanish, the change in multiplication by $x$ is zero.
At positive first weight the change in multiplication by $y$ vanishes
on column zero. Linearized commutation then gives zero on every column.
See [`detect` and `rowDual_injective`](../../../StanleyConj/HoneycombObservation.lean).

Define $H_{T}^{\rm geom}$ to be the annihilator of these observations
**inside** $E$, using the bilinear dot product. Injectivity gives

$$ \dim E-\dim H_{T}^{\rm geom}=\dim W_{T}(a,\ell)=n_L(a,\ell). $$

Thus it suffices to identify our computed $H$ with this geometric
space after extending scalars to $\mathbb C$. At a one-box leaf the
nonempty input and output move together. At $(0,0)$ the observation
is a multiple of $(1,1)$ on those two coordinates. Its annihilator
has equation $x_0+z_0=0$ or $y_0+z_0=0$. The other weights in question
vanish. [`geometric_leaf`](../../../StanleyConj/HoneycombLeaf.lean) handles
the empty case too.

## 3. Why the transpose has a minus sign

The ambient tangent has the alternating form

$$ \omega_\mu+\omega_\nu-\omega_\lambda,\qquad \omega_\rho(v,w)=\mathrm{tr}(\dot X_v\dot Y_w-\dot Y_v\dot X_w). $$

Here $\dot X,\dot Y$ are the first variations of the two multiplication
matrices. The union tangent is Lagrangian, so membership is equivalent
to orthogonality against the whole union tangent.

For a kept row vector $u$ of $T$, the
[column construction](../../../StanleyConj/HoneycombColumn.lean) builds an
ambient vector on $T^t$. Its two useful properties are proved together
by [`incidence_lift`](../../../StanleyConj/HoneycombIncidence.lean).

1. Pairing this vector with a swapped tangent reads $u$ against the
   original row observations. Consequently it is a union tangent
   precisely when $u$ lies in $H_{T}^{\rm geom}$.
2. Its row observations paired with a transposed test vector $v$
   give $u^{\mathsf T}Mv$. Consequently the same membership test
   requires this expression to vanish for every transposed relation.

The change of monomial basis contributes commutators to the two
matrices. Their trace terms cancel. The term that remains includes
a box exactly when $j+a < d_i$ and $j < d_{i+\ell}$. Those are the two
weak hook inequalities. The output minus sign comes from the form.
The [matrix in Example 4](examples.md#4-three-equal-rows)
shows both output rows acting on one transposed coordinate.

This sign and the final reversal of letters on the output are different
operations. The first affects the equations between rows. The second
converts product letters to the library's convention for a physical
diagram.

## 4. What has to be proved at a split

Fix $\ell$ and a horizontal sum $T=V+W$. Write $H_{X}(b)$ for the
geometric relations of boundary $X$ at arm $b$, embedded by zeros
outside its kept rows in the full padded row space $R$. Define

$$ F_{X}(0)=R^*,\qquad F_{X}(k)=H_{X}(k-1)^\perp\quad(k\ge1). $$

A functional is a list of coefficients on padded rows. Its membership
in $F_{X}(k)$ for $k\ge1$ means that on the kept coordinates for arm $k-1$ a
tangent realizes this list. Other coordinates are unrestricted.
This is [`mem_flag_iff`](../../../StanleyConj/HoneycombFormula.lean).

The calculated relations are nested in the arm. The
[nesting proof](../../../StanleyConj/HoneycombNesting.lean) proves this
together with the effect of shifting rows when the leg decreases.
By induction the child spaces are already correct. Their flags
therefore decrease with the weight. If a coefficient list belongs to
$F_{V}(i)\cap F_{W}(j)$, all the lower first weights on each child are
available as well.

The geometric construction has one task, the inclusion

$$ F_{V}(i)\cap F_{W}(j)\subseteq F_{T}(i+j). $$

The split rule for $H$ will follow from this **one direction** and a
dimension bound. The indices $i,j$ are first weights. Their sum is
$a+1$, whereas the split formula for the relations distributes $a$.

## 5. How to combine two first-order corrections

### Why three directions give two lower hooks

In [Example 3](examples.md#3-two-equal-rows) write
$T=S+C$ and take $i=j=1$, $\ell=1$. Keep the six coordinates in the order
$(x_0,x_1,y_0,y_1,z_0,z_1)$. A list must annihilate the line $H_{S}(0,1)$
spanned by $(1,0,1,0,-1,0)$ and the two free directions $x_1,y_1$ of
$H_{C}(0,1)$. Thus the common functionals are

```math
F_{S}(1)\cap F_{C}(1)=\mathrm{span}\{x_0+z_0,\ y_0+z_0,\ z_1\}.
```

The endpoint choices $(i,j)=(2,0)$ and $(0,2)$ give just the span of
$z_1$ and the zero space, respectively. On the parent the width drop
in the last output row is 3, larger than the arm 1. The functional
$z_1$ vanishes on all kept rows. The two remaining restrictions are
independent. They are exactly the two equations of the mixed class in
the example. The collision argument produces both of them. Section 6
will rule out any extra independent equations.

### A row one can multiply out

Take the first functional $x_0+z_0$, with list $(1,0,0,0,1,0)$.

The bottom output row has widths 2 and 1. Put the two centers at 0 and
1 and work over the dual numbers, so $\varepsilon^2=0$.

![The two local relations multiply to the row equation at separate supports and specialize to the desired tangent arrow.](figures/proof.svg)

In the product the two terms in $\varepsilon x^2y$ cancel. Moving the second center
to $\tau$ gives the normalized parent row
$x^2(x-\tau)-\varepsilon xy$. Its value at zero sends $x^3$ to $xy$.
This multiplication illustrates one row. To obtain a tangent of the
union, the argument must work simultaneously on all three ideals.

### The general identity

In a row $r$ let the two widths be $p,q$. For a nonzero list entry
$u_r$, realizability forces $p\ge i$ and $q\ge j$. The required
relation is

```math
x^p(x-1)^q y^r-\varepsilon u_r\,x^{p-i}(x-1)^{q-j}y^{r+\ell}.
```

For a zero entry omit the second term. Since $x^i$ and $(x-1)^j$ are
coprime, choose $B_0,B_1$ once for the whole triple with

$$ B_0(x)(x-1)^j+B_1(x)x^i=1. $$

At zero use the correction with factor $x^{p-i}B_0(x)$. At one use
$(x-1)^{q-j}B_1(x)$, written in the local coordinate $x-1$.
[`local_polynomial`](../../../StanleyConj/HoneycombLocal.lean) realizes these
polynomial factors by successively using the lower weights. Exterior
terms disappear after multiplication by $\varepsilon$. Multiplication
by the complementary factors now gives precisely the displayed parent
relation in each child ideal. This is the
[Bézout calculation](../../../StanleyConj/HoneycombBezout.lean).
The example above uses $B_0=-1$ and $B_1=1$.

### Why it is a tangent on the reduced union

A dual number solution of a convenient set of equations need not
satisfy every equation of the reduced variety. The proof addresses
that distinction before taking a limit.

- [`join_tangents`](../../../StanleyConj/HoneycombJoin.lean) works over
  a reduced affine base for the two child tangents. It restricts to
  open sets where the proposed monomial bases are valid on the three
  unions. The parent graph equations hold on a dense open, hence also
  after specialization to the chosen dual point.
- [`shift_tangent`](../../../StanleyConj/HoneycombTranslate.lean) translates
  the second family before specialization. [`separate_tangents`](../../../StanleyConj/HoneycombPolynomial.lean)
  checks the bases by division by the monic row polynomials and identifies
  the parent ideals as the intersections of the child ideals.
- [Two divisions](../../../StanleyConj/HoneycombNormal.lean) give the normal
  form of any monomial. Divide in its original row, then divide the
  correction in row $r+\ell$. No further error occurs because
  $\varepsilon^2=0$. This controls both multiplication matrices.

### Why the desired coefficient reaches the origin

The correction has degree $p+q-(a+1)$ in $x$. On a kept row with
nonzero entry that degree is below the target width, so the correction
is already standard. The row observation at arm $a$ is $u_r$ and every
tested smaller arm sees zero.

Scale the abscissa towards zero. If a nonzero part of the full tangent
had smaller first weight, its lowest such part would give a tangent at
the monomial point. It would be invisible on all the relevant row
observations, contradicting injectivity. Thus one may rescale to
weight $a+1$ and specialize. The resulting tangent realizes the list.
See [`bound_of_rows` and `realized_of_filtered`](../../../StanleyConj/HoneycombLimit.lean).
This proves [`rowCollision_holds`](../../../StanleyConj/HoneycombProduct.lean).

## 6. Why inclusion gives equality

Let $J(a)$ denote the sum of the intersections computed at the split.

$$ J(a)=\sum_{b=0}^a \bigl(H_{V}(b)\cap H_{W}(a-b)\bigr). $$

Taking annihilators reverses inclusion. For any $x\in H_{T}(a)$ the
two endpoint tests give $x\in H_{V}(a)\cap H_{W}(a)$. The remaining
tests give

$$ x\in H_{V}(b)+H_{W}(a-b-1)\qquad (0\le b < a). $$

Each of these sums also contains $J(a)$ by nesting. Start with
remainder $x$ in $H_{W}(a)$. At step $b$ write the current remainder
as $u+v$ in the displayed sum. Both the remainder and $v$ belong to
$H_{W}(a-b)$, so $u$ belongs to the intersection at index $b$ in $J(a)$.
Set it aside and continue with $v$. The last remainder lies in
$H_{W}(0)$ and in $H_{V}(a)$, since every term set aside belongs to
$H_{V}(a)$. It too belongs to $J(a)$. This proves
$H_{T}(a)\subseteq J(a)$ in the [flag calculation](../../../StanleyConj/HoneycombFlags.lean).

Here is the dimension argument in [`geometric_split`](../../../StanleyConj/HoneycombDegree.lean#L222).
Take a square bound $n$ and a cutoff $N$ larger than $2n$ and both
indices under consideration. At a fixed leg put

$$ d(K)=\sum_{a=0}^{N-1}\dim K(a),\qquad w_X=\sum_{a=0}^{N-1}\dim W_{X}(a,\ell). $$

Each row enters the kept space when $a$ reaches its width drop. Width
drops add at a horizontal split. Consequently

$$ d(E_{T})+N\dim R=d(E_{V})+d(E_{W}). $$

For the intersections define the sum of dimensions on an antidiagonal by

$$ D_k=\sum_{i+j=k-1}\dim\bigl(H_{V}(i)\cap H_{W}(j)\bigr)\quad(k\ge1),\qquad D_0=0. $$

Two adjacent terms of $J(a)$ overlap in the intersection one level
below. Subtracting those overlaps gives $\dim J(a)\le D_{a+1}-D_a$.
Summing gives $d(J)\le D_N$. In each term of $D_N$ at least one index
is at least $n$, so at least one space is all of $R$. The dimension of
the intersection is then the sum of the two dimensions minus $\dim R$.
This gives

$$ d(J)+N\dim R\le d(H_{V})+d(H_{W}). $$

Since $d(E_{X})=d(H_{X})+w_X$, the two comparisons imply

$$ 0\le d(J)-d(H_{T})\le w_T-w_V-w_W. $$

Sum over the legs below $N$. The total of $w_X$ is the size of the
output of $X$, by the weight-zero hook theorem. Output sizes add.
The sum of the right side is therefore zero. Every gap vanishes, first
at each leg and then at each arm. This proves equality of the spaces.
The weight-zero input here comes from the earlier smoothness argument,
before any particular honeycomb diagram has been selected.

## 7. From row spaces to a canonical representative

The [induction on trees](../../../StanleyConj/HoneycombFormula.lean)
now identifies the calculated relations with the geometric ones over
$\mathbb C$. [Rational comparison](../../../StanleyConj/HoneycombRational.lean)
preserves each membership test, including tests after adjoining the
previous box rows. Each box tests a particular functional on the
tangent space, independent of the amount of padding. Thus changing
the tree or the common bound preserves every individual rank decision.

One last point is needed. Some kept rows supply no exact box. For
example $x_1,y_1$ were free in the mixed class of the rectangle.
In general the [row difference lemma](../../../StanleyConj/HoneycombBasis.lean)
identifies such a kept row with the next row modulo the relations.
Iterating reaches a row with the required box or a zero vector.
Hence the scanned rows span the quotient. The number of rank
increases is exactly its dimension.

This proves [`honeycomb_formula`](../../../StanleyConj/HoneycombProduct.lean#L162).
The general proof uses the [five existing published inputs](../../progress/arm_leg_counts.md#transitive-admissions)
of the smoothness argument. The finite tree in `stanleyDiagram` is
chosen by classical choice. The [executable calculation](../../../scripts/stanley_honeycomb_pair.py)
takes a tableau or hive and chooses cuts separately. Lean proves the
formula for any valid binary cuts. The extraction of primitive roots,
the simultaneous interval formula and the Python implementation are
outside that formal statement.
