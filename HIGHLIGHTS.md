# Highlights

This guide states Stanley's conjectures and the results that the library proves about them. It
describes how the geometry behind the proofs was found, and it outlines each proof. Every section
names the main Lean declarations and the results they assume. The [notes](notes/README.md) give
the full proofs, more examples and the computations.

The main results are

* [nonnegativity for hooks](#nonnegativity-for-every-hook-input): Stanley's Conjecture 8.3 and its
  Macdonald form hold when one input is a hook;
* [Stanley's Conjecture 8.5](#stanleys-conjecture-85): a Jack coefficient with Schur coefficient one
  is a product of hooks, and an explicit rule gives the hooks;
* [Geometric KTT](#geometric-ktt): the tangent cone that determines a coefficient is the product of
  two smaller ones when an essential Horn inequality is an equality;
* [Dołęga's conjecture on Macdonald cumulants](#schur-positivity-of-macdonald-cumulants): their Schur
  coefficients are polynomials in $q$ and $t$ with nonnegative integer coefficients.

**Reading the status**

* **Proved**: the proof uses no `sorry` and only the standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
* **Proved, up to cited results**: the proof depends on published results that Lean admits with
  `sorry`. [What is left as `sorry`](#what-is-left-as-sorry) lists all of them.
* **Conditional**: the theorem takes a named proposition as an explicit hypothesis.
* **Stated**: Lean has the statement and no proof.

**Contents**

* [The conjectures](#the-conjectures)
* [How the geometry was found](#how-the-geometry-was-found)
* [The geometry: the union correspondence](#the-geometry-the-union-correspondence)
* [Geometric KTT](#geometric-ktt)
* [Stanley's conjectures](#stanleys-conjectures)
  * [Nonnegativity for every hook input](#nonnegativity-for-every-hook-input)
  * [Stanley's Conjecture 8.5](#stanleys-conjecture-85)
  * [The canonical Stanley diagram](#the-canonical-stanley-diagram)
  * [Jack Stanley sums](#jack-stanley-sums)
* [The flow polytope of a triple](#the-flow-polytope-of-a-triple)
* [Other results proved along the way](#other-results-proved-along-the-way)
* [Geometric symmetries](#geometric-symmetries)
* [What remains open or unformalized](#what-remains-open-or-unformalized)
* [What is left as `sorry`](#what-is-left-as-sorry)
* [Papers](#papers)
* [Using the library](#using-the-library)

## The conjectures

Let $J_\lambda$ be the integral Jack symmetric function with parameter $\alpha$. It is the
monic Jack function $P_\lambda$ times the lower hooks, defined below, of all the boxes of
$\lambda$. For a triple $T=(\mu,\nu;\lambda)$ of partitions with $|\mu|+|\nu|=|\lambda|$, the
integral pairing is

$$ g_{\mu\nu;\lambda}:=\langle J_\mu J_\nu,J_\lambda\rangle_\alpha. $$

Dividing by the squared norm $j_\lambda$ of $J_\lambda$ gives the coefficient
$g^\lambda_{\mu\nu}$ of $J_\lambda$ in $J_\mu J_\nu$. Write $c_{T}=c^\lambda_{\mu\nu}$ for
the Littlewood–Richardson coefficient of Schur functions, which we also call the Schur
coefficient of $T$.

The Jack scalar product $\langle\cdot,\cdot\rangle_\alpha$, and the scalar product
$\langle\cdot,\cdot\rangle_{q,t}$ used for Macdonald polynomials below, make the power sums
$p_\rho$ orthogonal, with

```math
\langle p_\rho,p_\rho\rangle_\alpha=z_\rho\,\alpha^{\ell(\rho)},\qquad
\langle p_\rho,p_\rho\rangle_{q,t}=z_\rho\prod_{i=1}^{\ell(\rho)}\frac{1-q^{\rho_i}}{1-t^{\rho_i}}.
```

Here $\ell(\rho)$ is the number of parts of $\rho$, and $`z_\rho=\prod_k k^{m_k}m_k!`$ when
$\rho$ has $m_k$ parts of size $k$.

**Conjecture 8.3** (Stanley, *Some combinatorial properties of Jack symmetric functions*,
Adv. Math. 77 (1989), [p. 110](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35)).
The pairing $g_{\mu\nu;\lambda}$ is a polynomial in $\alpha$ with nonnegative integer
coefficients.

The arm $a$ of a box is the number of boxes to its right in its row, and the leg $\ell$ is
the number of boxes above it in its column. The box has the upper hook $(a+1)\alpha+\ell$
and the lower hook $a\alpha+\ell+1$.

**Conjecture 8.5** (Stanley 1989, [p. 111](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=36)).
If $c_{T}=1$, then

```math
g_{\mu\nu;\lambda}=\prod_{b\in\mu}h_\mu(b)\,\prod_{b\in\nu}h_\nu(b)\,\prod_{b\in\lambda}h_\lambda(b),
```

where each factor is the upper or the lower hook of its box, and $|\lambda|$ of the
$2|\lambda|$ factors are upper hooks.

Stanley found this factorization in each case computed with $c_{T}=1$. Since every hook has
nonnegative integer coefficients, Conjecture 8.5 implies Conjecture 8.3 for the triples
with $c_{T}=1$.

Conjecture 8.5 prompts the following definition (Mickler, *The Stanley Conjecture Revisited*,
[arXiv:2401.01582v3, Definition 1.4, p. 2](https://arxiv.org/pdf/2401.01582v3#page=2);
*Revisited* below).

**Definition.** A **Stanley diagram** $D$ for $T$ makes a hook choice, U (upper) or L (lower),
at each box of $\mu$, $\nu$ and $\lambda$. Its value $`[D]_\alpha`$ is the product of the chosen
hooks on the boxes of $\mu$ and $\nu$ and the opposite hooks on the boxes of $\lambda$. Its
weight $\mathrm{wt}(D)$ is the number of L boxes in $\mu$ and $\nu$ minus the number in
$\lambda$.

The value takes the opposite hooks on $\lambda$ because *Revisited* works with the coefficient
$g^\lambda_{\mu\nu}=g_{\mu\nu;\lambda}/j_\lambda$ and puts the chosen hooks of $\lambda$ in the
denominator. The norm $j_\lambda$ is the product of the upper and the lower hooks of all boxes
of $\lambda$, so multiplying by it leaves the opposite hooks in the numerator.

We draw partitions in French notation, with the longest row at the bottom, and a Stanley diagram
with the inputs $\mu$ and $\nu$ above a line and the output $\lambda$ below it. Here is a Stanley
diagram for $T=((1),(2);(2,1))$, which has $c_{T}=1$.

![The inputs (1) and (2), with hook choices L and U L, above a line, and the output (2,1), with U L in its bottom row and L above.](docs/stanley-diagram.svg)

Its weight is $2-2=0$. The hooks chosen on the inputs are $1$, $2\alpha$ and $1$. The opposite
hooks on the output are $\alpha+2$ and $\alpha$ in the bottom row and $\alpha$ above. Their product
is the Jack pairing of this triple.

```math
[D]_\alpha=2\alpha^3(\alpha+2)=\langle J_{(1)}J_{(2)},J_{(2,1)}\rangle_\alpha.
```

**Conjecture 8.5, restated** (*Revisited*, [Conjecture 1.5, p. 3](https://arxiv.org/pdf/2401.01582v3#page=3)).
If $c_{T}=1$, then there is a Stanley diagram $D$ of weight zero with
$`g_{\mu\nu;\lambda}=[D]_\alpha`$.

Weight zero means that $|\lambda|$ of the $2|\lambda|$ hooks in $`[D]_\alpha`$ are upper, so
this is equivalent to Stanley's statement. Lean proves the equivalence
(`stanley1989_conj_8_5_c1_hook_product_iff_mickler_2401_01582v3_conj_1_5_c1_diagram_exists`).

For $c_{T}>1$, Stanley asked whether $g_{\mu\nu;\lambda}$ is a sum of $c_{T}$ products of
hooks of this form, each possibly multiplied by a power of $\alpha$, and gave a counterexample
([p. 114](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=39)). *Revisited* allows any
number of diagrams, with integer coefficients that can be negative. A **Stanley sum** is a
linear combination $`\sum_D c_D D`$ of Stanley diagrams for $T$ with integer coefficients. Its
value is $`\sum_D c_D[D]_\alpha`$ and its weight is $`\sum_D c_D\,\mathrm{wt}(D)`$.

**General structure conjecture** (*Revisited*, [Conjecture 1.7, pp. 3–4](https://arxiv.org/pdf/2401.01582v3#page=3)).
For every triple $T$, the pairing $g_{\mu\nu;\lambda}$ is the value of a Stanley sum of weight
zero.

This conjecture is open. Lean proves part of it from an explicit hypothesis
([Jack Stanley sums](#jack-stanley-sums)).

**Macdonald polynomials.** Write $J_\lambda$ also for the integral Macdonald polynomial, which is
again the monic polynomial $P_\lambda$ times the lower hooks of its boxes. The **Macdonald
coefficient** of $T$ is $G_{T}=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$. The upper hook of a
box is now $1-q^{a+1}t^{\ell}$ and the lower hook is $1-q^{a}t^{\ell+1}$. Write $`[D]_{q,t}`$ for
the value of $D$ with these hooks. If $`G_{T}=[D]_{q,t}`$, then $D$ has weight zero
(`SymFun.weight_eq_zero_of_macPair_eq_value`), so the Macdonald form of Conjecture 8.5 needs no
condition on the weight. In a Stanley sum for Macdonald hooks we allow Laurent polynomials as
coefficients.

**Ben Dali and D'Adderio's Conjecture 3** (*Macdonald characters from a new formula for
Macdonald polynomials*, [arXiv:2404.03904v2, §5.2.2, pp. 18–19](https://arxiv.org/pdf/2404.03904v2#page=19)).
Divide $G_{T}$ by $(1-t)^{2|\lambda|}$, which normalizes each of the three integral polynomials
$J_\rho$ by $(1-t)^{|\rho|}$, and set $q=1+\alpha\gamma$ and $t=1+\gamma$. The result, the
**normalized Macdonald coefficient**, is a polynomial in $\alpha$ and $\gamma$ with nonnegative
integer coefficients.

Its constant term in $\gamma$ is the Jack pairing, so this conjecture implies Conjecture 8.3.

## How the geometry was found

**Windowing.** The work began with the spectral theory of the Nazarov–Sklyanin Lax operator,
developed with Moll. It gave an identity that constrains Jack Littlewood–Richardson
coefficients, and with Alexandersson we used it to compute every coefficient in which $\lambda$
is the union of $\mu$ with a rectangle. The answer also follows from a theorem of Cai and Jing
together with a conjectural property that we call windowing.

King, Tollu and Toumazet proved that when an essential Horn inequality of $T$ is an
equality, $c_{T}$ is the product of the coefficients of two smaller triples (*Factorisation
of Littlewood–Richardson coefficients*, J. Combin. Theory Ser. A 116 (2009), Theorem 1.4;
KTT below). A **window** of $T$ is a larger triple $W$ that contains the boxes of $T$ and
that reduces to $T$ when we apply such factorizations and remove rows and columns that an
input shares with the output (Mickler, *Hidden Structure of Jack Littlewood–Richardson
Coefficients*, §2.1; *Hidden Structure* below). Windowing says that the coefficient of $W$
is a product $F_W$ of hooks of the boxes of $W$ outside $T$, the **exterior factor**, times
a formula for the coefficient of $T$ evaluated at the hooks that the boxes of $T$ have in
$W$.

**The Petersen symmetry.** The smallest triple with $c_{T}>1$ is
$T_\star=((2,1),(2,1);(3,2,1))$, with $c_{T}=2$. For two families of windows $W$ of $T_\star$,
each with seven parameters, we computed the coefficients and solved for integers $c_D$ with

```math
g_W = F_W \sum_D c_D\,[D]_W .
```

Here $D$ runs over Stanley diagrams for $`T_\star`$, and $`[D]_W`$ is the value of $D$ at the
hooks that the boxes of $`T_\star`$ have in $W$. The solution has 26 terms
([the 26-term sum](#micklers-26-term-petersen-sum)): a reference diagram, ten diagrams that differ
from it by one flip, and fifteen that differ by two. A flip exchanges U and L at one box, except
for one flip that does so at three boxes. The ten flips are the vertices of the Petersen graph and
the fifteen pairs are its edges. We therefore call $T_\star$ the Petersen
triple. As the window varies, the sum is a polynomial of degree ten in six variables, the
**window polynomial**. The automorphism group $`S_5`$ of the Petersen graph preserves the sum
(November 2025).

**From $S_5$ to Gr(3,6).** The symmetry group of the window polynomial is larger, namely
$S_6\times ℤ_2$ (*Hidden Structure*, [Lemma 5.12](https://arxiv.org/pdf/2605.10608v1#page=33);
December 2025 to January 2026). The elements outside $S_5$ send the 26-term sum to other Stanley
sums with the same value. This suggested looking for a variety with a torus action whose Weyl
group is $S_6\times ℤ_2$, whose equivariant class is the window polynomial, and whose
degenerations give the different Stanley sums.

The group $S_6\times ℤ_2$ acts on the twenty three-element subsets of $`\{1,\dots,6\}`$, by
permutations and by taking complements. These subsets index the Plücker coordinates of the
Grassmannian Gr(3,6). The **multidegree** of a cone stable under a torus is its equivariant
cohomology class, written as a polynomial in the torus weights. Up to sign, the window polynomial
is the multidegree of the affine cone over Gr(3,6), which has dimension ten in a space of
dimension twenty.

**Congruences.** A pivot moves one box of a partition to a shorter row, and the move determines a
hook, the pivot hook. *Hidden Structure* conjectured that the coefficients of two triples related
by a pivot agree modulo the pivot hook, after a normalization. Mickler, *Congruences of shifted
Jack Littlewood–Richardson coefficients* (*Congruences* below), proves this and suggests that the
congruences come from the projective lines joining torus-fixed points of Hilbert schemes of
points in the plane.

**A matrix variety for $\nu=(2,1^k)$.** From June 2026 we looked for the same structure for
$\nu=(2,1^k)$. Suppose that $\lambda/\mu$ is a **vertical strip** in $n$ columns, that is, it
has at most one box in each row and its boxes occupy exactly $n$ columns. The hooks that vary with
the window form an $n\times n$ matrix with entries $a_i+b_j$. The symmetry group of this matrix
is $(S_n\times S_n)\rtimes ℤ_2$, which suggested a variety of matrices with an action of
$GL_n\times GL_n$. We then found it: the **matrix variety** $Y_n$ is the closure of the set of
points $(a,A,B,b)$, with $A$ and $B$ two $n\times n$ matrices, $b\ne 0$, $A=\mathrm{adj}(B)/b$ and
$a=-\det(B)/b^2$.

**The union correspondence.** On 6 December 2026, in a conversation with Claude, we took up the
union correspondence that Grojnowski defined on the Hilbert schemes of points of a surface. By
Grojnowski's union theorem, its class induces the product of symmetric functions. Each
Littlewood–Richardson coefficient should therefore be an invariant of the correspondence at the
torus-fixed point of its triple. This made the examples above instances of one construction. Up to
a factor of affine space, the tangent cone of the correspondence at $T_\star$ is the cone over
Gr(3,6), and for $\nu=(2,1^k)$ and $n\ge 4$ it is the tangent cone of $Y_n$ at zero.

**The flow polytope.** On 12 and 13 December 2026, a sum over lattice points in Mickler's work on
$\nu=(2,1^k)$ led to a polytope for every triple. A signed sum over its lattice points gives the
Macdonald coefficient, and up to a monomial the same sum is the K-polynomial of the tangent cone
([the flow polytope of a triple](#the-flow-polytope-of-a-triple)).

## The geometry: the union correspondence

Write $H_n$ for the Hilbert scheme of $n$ points in $ℂ^2$ and set $N=|\lambda|$. Two subschemes
with disjoint supports determine a third, their union. The closure of the graph of this map is
the **union correspondence**

$$ 𝔏\subset H_{|\mu|}\times H_{|\nu|}\times H_N. $$

The torus that scales the two coordinates of the plane acts on $H_n$. Its fixed points are the
monomial ideals, one for each partition of $n$, so the triple $T$ gives a fixed point $I_{T}$ of
the product. Let $V_{T}$ be the tangent space of the product at $I_{T}$, and let
$`\mathrm{TC}_{T}\subset V_{T}`$ be the tangent cone of $𝔏$ at $I_{T}$, which is empty when
$I_{T}$ is not on $𝔏$. Each box of the three partitions contributes two coordinates to $V_{T}$,
and their torus weights correspond to the upper and the lower hook of the box.

**The cone determines the coefficients.** The **K-polynomial** $`𝒦_V(C)`$ of a cone $C$ in a
space $V$ is the numerator of the Hilbert series of its coordinate ring, graded by the
torus. Write $n(\rho)=\sum_{i\ge 1}(i-1)\rho_i$ and $\rho'$ for the transpose of $\rho$. For
every triple with $|\mu|+|\nu|=|\lambda|$, the K-polynomial of the cone gives the Macdonald
coefficient,

```math
G_T(q,t) = (-1)^N q^{n(\mu')+n(\nu')}\, t^{n(\lambda)+N}\, 𝒦_{V_T}(\mathrm{TC}_T)(q,t^{-1}),
```

and its multidegree $`[\mathrm{TC}_T]_{V_T}`$, with the weights of the two coordinates $x$
and $y$ of the plane set to $\alpha$ and $-1$, gives the Jack pairing,

```math
g_{\mu\nu;\lambda}(\alpha) = (-1)^N\, [\mathrm{TC}_T]_{V_T}(\alpha,-1).
```

When $I_{T}$ is not on $𝔏$ the cone is empty and both sides are zero. We call the first formula
**Claim K**. It is equivalent to
[the K-theoretic Grojnowski union theorem](#the-k-theoretic-grojnowski-union-theorem), and Lean
proves this equivalence without `sorry`
([`TangentSpaceProof.lean`](StanleyConj/TangentSpaceProof.lean)). The Jack formula is the limit of
Claim K at $q=1+\alpha\epsilon$ and $t=1+\epsilon$ as $\epsilon\to 0$. When $I_T$ lies on
$𝔏$, the cone $`\mathrm{TC}_{T}`$ has dimension $2N$. Its multidegree is then, up to sign, the
coefficient of the lowest power of $\epsilon$ in its K-polynomial, and Claim K compares that
coefficient with the Jack pairing
([`UnionCorr.unionJack`](StanleyConj/UnionJackTheorem.lean),
[proof](notes/grojnowski_union/k_theoretic_union_theorem.md#the-jack-limit)).

**Stanley diagrams.** A Stanley diagram $D$ corresponds to the coordinate subspace of $V_{T}$ on
which, for each box, the coordinate whose weight is the hook in $[D]$ vanishes. The value $[D]$ is
the class of this subspace. A generic weight vector degenerates the cone to a union of coordinate
subspaces with multiplicities. When these subspaces come from Stanley diagrams, the class of the
cone is a Stanley sum ([Stanley sums of chambers](#stanley-sums-of-chambers)). When $𝔏$ is smooth
at $I_{T}$, the cone is itself a linear subspace, and $G_{T}$ is the value of one diagram
([Conjecture 8.5](#stanleys-conjecture-85)).

### The K-theoretic Grojnowski union theorem

**Proved, up to two cited results.** Classes in the equivariant K-theory of the Hilbert schemes
are recorded by their restrictions to the torus-fixed points. For each partition $\rho$, let
$\delta_\rho$ be the class of the point $I_\rho$. Pulling two classes back to $𝔏$ and pushing the
result forward to the output Hilbert scheme defines a product $a\star b$ (`corrProdK`). Let $\iota$
(`toSymK`) be the linear map that sends $\delta_\rho$ to
$`(-1)^{|\rho|}q^{-n(\rho')}t^{-|\rho|}J_\rho`$. The theorem says that for all classes $a$ and $b$,

```math
\iota(a\star b)=\iota(a)\,\iota(b).
```

The result is due to Grojnowski, who states without proof in *Instantons and affine algebras
I: the Hilbert scheme and vertex operators*, Math. Res. Lett. 3 (1996), §3, Theorem 2, that
the class of the union correspondence defines a product on the cohomology of the Hilbert
schemes of a surface, and in other cohomology theories. Costello and Grojnowski restate it
in [arXiv:math/0310189v1](https://arxiv.org/abs/math/0310189v1), Theorem 6.1.1. The formula
above is its form in equivariant K-theory for the plane. As far as our searches found, our
unpublished note on the union correspondence (7 December 2026; the union note below) is the
first place where this form is written down. The note and the Lean files call it Statement
$F_K$.
[A comparison of the two forms](notes/grojnowski_union/k_theoretic_union_theorem.md#grojnowskis-theorem-and-the-k-theoretic-version)
lists the searches.

**Proof.** By linearity it suffices to compare the coefficients at one triple. Let $R_{T}$
be the local ring of $𝔏$ at $I_{T}$. The torus acts on its derived fibre, the groups
$`\mathrm{Tor}_i(R_{T},ℂ)`$, and the proof computes the alternating sum of their traces in
two ways. The first uses the tangent cone and gives its K-polynomial divided by that of
$V_{T}$. The second uses a free resolution of $R_{T}$ built from ordered lists of points of
the plane. It expresses the trace through the fibres of Haiman's isospectral Hilbert scheme,
whose characters are modified Macdonald polynomials, and gives a monomial times $G_{T}$.
Equating the two gives Claim K. The
[main note](notes/grojnowski_union/k_theoretic_union_theorem.md#how-the-theorem-is-proved)
and the [affine calculations](notes/grojnowski_union/affine_calculations.md) give the
details.

The two admitted results are Haiman's, from
[arXiv:math/0010246v2](https://arxiv.org/abs/math/0010246v2): Theorem 1, which gives the flatness
of the ordered cover ([Lean statement](StanleyConj/UnionProcesiFreeOpen.lean)), and Theorem 2, which
gives the characters of its fibres ([Lean statement](StanleyConj/UnionFKHaimanCited.lean)).

| Result | Lean declaration |
| --- | --- |
| The union theorem | [`UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_holds`](StanleyConj/UnionFKTheorem.lean) |
| Claim K at every triple with $`\lvert\mu\rvert+\lvert\nu\rvert=\lvert\lambda\rvert`$ | [`UnionCorr.unionMacAll`](StanleyConj/UnionFKTheorem.lean#L60) |
| Vanishing of the Macdonald coefficient off the correspondence | [`UnionCorr.offUnionVanish`](StanleyConj/UnionFKOffUnion.lean#L96) |
| The union theorem in cohomology, for Jack polynomials, deduced from Claim K through the Jack formula | [`UnionCorr.statementF`](StanleyConj/UnionJackTheorem.lean) |

**The union correspondence is Gorenstein.** In every product of Hilbert charts with nonempty
inputs, the coordinate ring of $𝔏$ is Gorenstein, including at its singular points
([`UnionCorr.Isospectral.union_isGorensteinRing`](StanleyConj/UnionGorensteinRing.lean)). The proof
shows that the last Betti number of the resolution above is one. It uses Haiman's Theorem 1 and
the results leading to it ([proof note](notes/grojnowski_union/gorenstein.md)). The theorem says
nothing about the tangent cone.

**The union correspondence is a linear section of a Grassmannian.** Fix an output ideal $I$ of
colength $N=a+b$ with $a,b>0$, and let $R=ℂ[x,y]/I$. A point of $𝔏$ above $I$ gives two quotient
algebras of $R$, of dimensions $a$ and $b$, but not every two such algebras come from a point of
$𝔏$. Take any two quotients of $R$ as a vector space, given by matrices $P$ and $Q$ with $a$ and
$b$ rows. Let $\Gamma$ be the span of the functions
$`d_f(U,W)=\det[\,m_fU\mid W\,]`$ for $f\in R$, where $m_f$ is multiplication by $f$ and $U$ and $W$
are matrices with $a$ and $b$ columns. Then $\Gamma$ has dimension $\binom{N}{a}$, and

```math
(P,Q)\text{ comes from a point of }𝔏\quad\Longleftrightarrow\quad\det(PU)\,\det(QW)\in\Gamma .
```

Lean proves this for families over any local $ℂ$-algebra, including algebras with nilpotent elements
([`UnionCorr.Plucker.GrassmannianLinearSection_holds`](StanleyConj/UnionPluckerTheorem.lean)). It
uses the same results of Haiman as the Gorenstein theorem. The
[note](notes/grojnowski_union/grassmannian_section.md) gives the proof and two examples.

## Geometric KTT

**Proved, up to seven cited results.** King, Tollu and Toumazet (KTT) proved that some
Littlewood–Richardson coefficients are products of two smaller ones. Geometric KTT says that the
tangent cones of the union correspondence factor in the same way.

**The theorem.** Choose sets $I$, $J$ and $K$ of rows of $\mu$, $\nu$ and $\lambda$, with the same
number of elements. Let $A$ be the triple of the chosen rows and $B$ the triple of the remaining
rows. Number the rows from 0, and let $p(I)$ be the partition with parts $i_a-a$, where
$i_0,i_1,\dots$ are the elements of $I$ in increasing order. Assume that

* the chosen rows of $\mu$ and $\nu$ have the same total length as those of $\lambda$;
* the Schur coefficient of $(p(I),p(J);p(K))$ is one.

This says that an essential Horn inequality of $T$ is an equality. King, Tollu and Toumazet proved
that then $c_{T}=c_{A}c_{B}$ if $c_{T}>0$. Geometric KTT says that $I_{T}$ lies on $𝔏$ if and only if
$I_{A}$ and $I_{B}$ lie on their union correspondences, and that in this case there is a linear
isomorphism of schemes

$$ \mathrm{TC}_T\cong\mathrm{TC}_A\times\mathrm{TC}_B $$

for every positive value of $c_{T}$
([`UnionCorr.KTT.kttStatement_holds`](StanleyConj/GenKTTTheorem.lean)). Mickler conjectured this
statement.

**Example.** Let $T=((2,1,1),(2,1,1);(3,2,2,1))$. Choose the second row of each input and the third
row of the output. Then $A=((1),(1);(2))$, and $B=((2,1),(2,1);(3,2,1))$ is the Petersen triple
$T_\star$. Since $c_{A}=1$, the cone of $A$ is a linear space, of dimension 4. Thus

$$ \mathrm{TC}_T\cong ℂ^4\times\mathrm{TC}_{T_\star}, $$

and up to a factor of affine space the cone of $T$ is again the cone over Gr(3,6).

**The refined equivariant Geometric KTT product.** The isomorphism respects the dilation of the cones
and the horizontal scaling of the plane. The vertical scalings of the two sides differ by a
one-parameter group of symmetries on each factor, $\gamma_A$ and $\gamma_B$. Let $u$ be the parameter
of the dilation and put $t=su$. Write $G_T(q,s,u;\zeta)$ for the equivariant Macdonald coefficient
with $u$ as a further variable, where $\zeta$ is an element of a torus of symmetries of the cone. Let
$a_j$ and $b_j$ be the heights of column $j$ in the output diagrams of $A$ and $B$. Then

```math
\begin{aligned}
G_T(q,s,u;\zeta)={}&(su)^{\Delta}\,G_A\big(q,s,u;\gamma_A((su)^{-1})\zeta_A\big)
\\ &\cdot G_B\big(q,s,u;\gamma_B((su)^{-1})\zeta_B\big),\qquad \Delta:=\sum_j a_j b_j,
\end{aligned}
```

where $\zeta_A$ and $\zeta_B$ are independent elements of the tori acting on the two factors, and
$\zeta$ is the pair. The formula holds for all nonzero $q$, $s$ and $u$ in any field
([`UnionCorr.KTT.scaledEquivariantMacdonald_factorization`](StanleyConj/GenKTTScaled.lean)). At $u=1$
it becomes the **equivariant Geometric KTT product**, the formula for $G_T(q,t;\zeta)$
([`UnionCorr.KTT.equivariantMacdonald_factorization`](StanleyConj/GenKTTMacdonald.lean)). If also
$\zeta=1$, the left side is the Macdonald coefficient of $T$. The corrections remain on the right, so
the two factors there need not be the Macdonald coefficients of $A$ and $B$. The formula does not
assert that the coefficients are nonnegative.

If $c_{A}=1$, the cone of $A$ is a linear space and $G_A$ is a signed monomial times a product of
$2|\lambda_A|$ factors $1-q^it^j$ with integers $i$ and $j$, where $\lambda_A$ is the output of $A$.
Up to a signed monomial, the coefficient of $T$ is then a product of such factors times the
equivariant coefficient of $B$ at one point. This has the shape that
[windowing](#how-the-geometry-was-found) predicts when $T$ is a window of $B$. The theorem does not
identify the factors with hooks of $T$.

**It contains the numerical theorem.** Lean deduces $c_{T}=c_{A}c_{B}$ from the statement of
Geometric KTT ([`UnionCorr.KTT.GeometricKTT.lrCoeff_factorization`](StanleyConj/GenKTTNumerical.lean)).
Let $\varepsilon_1$ and $\varepsilon_2$ be the characters of the torus of the plane and $\sigma$
that of the dilation. If $\varepsilon_1+\varepsilon_2+2\sigma=0$, the equivariant class of
$`\mathrm{TC}_{T}`$ is, up to sign, $c_{T}$ times an explicit product over the boxes, and the class of a
product of cones is the product of the classes. In Lean this is not an independent proof, because our
proof of Geometric KTT uses the numerical theorem, which is
[proved in Lean](#hives-and-the-horn-inequalities) with no admitted result. A
[written argument](notes/geometric_ktt/horn_separation.md#9-a-proof-without-the-numerical-theorem),
not yet formalized, avoids this input.

**The proof** moves the chosen rows away from the remaining ones along a Hamiltonian vector field
that preserves $𝔏$, and compares the singularity at $I_{T}$ with the one at a pair of separated
points. This requires that the dimension of the tangent space at $I_{T}$ is the sum of the dimensions
at $I_{A}$ and $I_{B}$. The equality follows from Schubert calculus and from the smoothness of $𝔏$ at
triples with Schur coefficient one. The [note](notes/geometric_ktt/geometric_ktt.md) gives the proof,
and a [second note](notes/geometric_ktt/gktt_weights.md) constructs the corrections and gives examples.

## Stanley's conjectures

### Nonnegativity for every hook input

**Proved, up to three cited results.** Let $\nu=(1+r,1^l)$ be a hook, with $r,l\ge 0$, let $\mu$
and $\lambda$ be any partitions, and put $N=|\lambda|$. Lean proves
[Ben Dali and D'Adderio's Conjecture 3](https://arxiv.org/pdf/2404.03904v2#page=19) for
$T=(\mu,\nu;\lambda)$, and with it Stanley's Conjecture 8.3. It also proves two stronger statements.
Every positive value of $c_{T}$ occurs for hook inputs. To our knowledge, they are the first infinite
family of triples with $c_{T}>1$ for which Conjecture 8.3 has been proved.

**The integral expansion.** There are polynomials $H_i$ with

```math
G_{T}(q,t)=\sum_{i=0}^{2N}(q-1)^i(t-1)^{2N-i}H_i(q,t),\qquad H_i\in ℕ[q,t].
```

For $q=1+\alpha\gamma$ and $t=1+\gamma$ the $i$-th term is $\gamma^{2N}\alpha^iH_i$. Dividing by
$\gamma^{2N}$ gives Conjecture 3, and the constant term in $\gamma$ gives the Jack pairing

$$ g_{\mu\nu;\lambda}=\sum_{i=0}^{2N}H_i(1,1)\alpha^i. $$

The expansion asks for more than Conjecture 3. For example, $(q-1)^2/\gamma=\alpha^2\gamma$ has a
nonnegative coefficient, but $(q-1)^2$ is not $(q-1)H_1+(t-1)H_0$ with $H_0,H_1\in ℕ[q,t]$, since
$t=1$ would give $H_1(q,1)=q-1$. The form of the expansion is due to GPT Astra 6.3, building on this
collaboration.

**The equivariant expansion.** A larger torus acts on the tangent cone $`\mathrm{TC}_{T}`$, so the
coefficient has a version in more variables, the
[equivariant Macdonald coefficient](#the-equivariant-macdonald-coefficient). For the characters
[described in the notes](notes/hook_family/refined_equivariant.md#which-characters-are-allowed), in
variables $x=(x_i)$, it is zero or, up to a sign and a Laurent monomial, equal to

```math
\sum_{|a|=2N}\Bigl(\prod_i(x_i-1)^{a_i}\Bigr)H_a(x),\qquad H_a\in ℕ[x].
```

When $c_{T}>1$ the variables can be $q$, $s$, $u$, the lengths of the ribbons of $\lambda/\mu$ and the
gaps between them, all independent. Here $u$ is a dilation of the cone and $t$ is $s$ times a power
of $u$. A [companion result](notes/hook_family/scaled_dilation.md) computes the exact power of $u$
that divides the coefficient under one such dilation.

**The proof** ([note](notes/hook_family/refined_equivariant.md)) is geometric. The approach, to find
the coefficient as an invariant of a variety with a torus action and to prove nonnegativity by
degenerating the variety, is Mickler's ([how the geometry was found](#how-the-geometry-was-found)).

1. If $c_{T}>0$, then $\lambda/\mu$ is a union of $p$ ribbons. When $c_{T}>1$, the tangent cone is, up
   to free variables and linear equations, the tangent cone of an explicit variety of pairs of
   $p\times p$ matrices $A,B$ with two further coordinates. Setting those two coordinates to zero
   does not change the K-polynomial and leaves the equations $AB=BA=0$ with bounds on the ranks of
   $A$ and $B$.
2. The initial ideal of these equations is squarefree. Its simplicial complex, the
   [circular complex](notes/hook_family/circular_complex.md), has facets described by pairs of
   noncrossing matchings.
3. Its faces are partitioned by one Boolean interval for each facet. Each interval contributes one
   monomial times $p^2+1$ differences, and the linear equations contribute the other $2N-p^2-1$.
4. For the characters $q$ and $t$ the sign and the monomial are 1, because $G_{T}$ is a polynomial
   with value $c_{T}$ at $q=t=0$.

The Lean names are relative to `SymFun.HookRibbon`.

| Statement | Lean | Cited results |
| --- | --- | --- |
| Conjecture 8.3 | [`stanley1989_conj_8_3_nonnegativity_for_hook_inputs_holds`](StanleyConj/HookRibbonPhysical.lean) | 3 |
| Conjecture 3 | [`bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs_holds`](StanleyConj/HookRibbonPhysical.lean) | 3 |
| Integral expansion | [`hook_mixedDifference_holds`](StanleyConj/HookRibbonPhysical.lean) | 3 |
| Equivariant expansion | [`Characters.refinedHookNonnegativity_holds`](StanleyConj/HookRibbonNonnegativity.lean) | 4 |
| Independent variables, $c_{T}>1$ | [`Characters.weightedHookNonnegativity`](StanleyConj/HookRibbonNonnegativity.lean) | 1 |

The three results are Haiman's two theorems, through [Claim K](#the-geometry-the-union-correspondence), and
the theorem of Gangopadhyay, Rasul and Sebastian on [nested pairs](StanleyConj/WGANested.lean). The
equivariant expansion also uses the result of Belkale listed for
[Conjecture 8.5](#what-is-left-as-sorry). When $r\le 1$ or $l\le 1$ the integral expansion has
[a separate proof](notes/hook_family/hook_inputs.md) that uses no cited results. The theorems
concern the whole coefficient. They leave open the sign of its individual Schubert contributions.

#### The L family

The triples with $\nu=(2,1^k)$, the hook with $r=1$ and $l=k$, form the **L family**. We proved this
case first, and the results above generalize it. The proofs below follow an earlier strategy, closer
to Mickler's work on [windows](#how-the-geometry-was-found): they write the coefficient as a product
of hooks times one function of the remaining hooks, and prove that this function is nonnegative. An
example is the **staircase triple** $\mu=(n-1,\dots,1)$, $\nu=(2,1^{n-2})$, $\lambda=(n,\dots,1)$,
which has $c_{T}=n-1$.

* **The Pieri proof** uses no cited results
  ([Conjecture 8.3](StanleyConj/Hook21Combined.lean#L42),
  [Conjecture 3 and the integral expansion](StanleyConj/Hook21MixedRibbon.lean)). When
  $c_{T}\ge 2$, two applications of the vertical Pieri rule write $G_{T}$ as a product of hooks times a
  rational function of the hooks of the boxes that meet $\lambda/\mu$. A division of a lattice into
  disjoint cones writes this function as a sum of monomials times binomials $q^{a}t^{b}-1$, with $2N$
  binomials in each term of $G_{T}$. Mickler found the form of $G_{T}$ for this
  family, and GPT Astra 6.2 found the proof of nonnegativity
  ([note](notes/hook_family/hook_family_nonnegativity.md)).
* **The first geometric proof of Conjecture 8.3.** The Jack pairing is a product of hooks times the
  multidegree of a matrix variety $Y_n$, up to sign. A degeneration of $Y_n$ to coordinate subspaces
  writes the multidegree as a sum of products of hooks. Lean also proves the additivity and
  positivity of multidegrees that this step needs, which are theorems of Knutson and Miller
  ([file](StanleyConj/GeoMultidegreeProofs.lean)). The proof uses
  [three published results](#what-is-left-as-sorry)
  ([theorem](StanleyConj/Hook21Target.lean#L99),
  [comparison of the two proofs](notes/hook_family/examples.md#one-case-split-two-proofs)).

### Stanley's Conjecture 8.5

**Proved, up to three cited results.** If $c_{T}=1$, then the integral Jack pairing
$g_{\mu\nu;\lambda}$ is a product of $2|\lambda|$ hooks, one for each box of $\mu$, $\nu$ and
$\lambda$, of which $|\lambda|$ are upper and $|\lambda|$ are lower. The same hook choices, with
Macdonald hooks, give the Macdonald coefficient $G_{T}$.

The proof is constructive. The honeycomb rule determines the hook at each box from the three
partitions ([the canonical Stanley diagram](#the-canonical-stanley-diagram)). This is stronger than
Conjecture 8.5, which does not specify the hooks.

The theorems are in the namespace `UnionCorr.StanleySmooth`, in
[`SmoothHornFinal.lean`](StanleyConj/SmoothHornFinal.lean).

| Result | Lean declaration |
| --- | --- |
| [Stanley, Conjecture 8.5, (58), p. 111](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=36), with both hook counts | [`stanley1989_conj_8_5_c1_hook_product_holds`](StanleyConj/SmoothHornFinal.lean#L45) |
| *Revisited*, Conjecture 1.5: there is a Stanley diagram of weight zero with value $`g_{\mu\nu;\lambda}`$ | [`mickler_2401_01582v3_conj_1_5_c1_diagram_exists_holds`](StanleyConj/SmoothHornFinal.lean#L60) |
| One weight-zero diagram gives both the Jack pairing and the Macdonald coefficient | [`stanley_conj_8_5_macdonald_c1_common_diagram_exists_holds`](StanleyConj/SmoothHornFinal.lean#L51) |
| The canonical diagram $D_{T}$ gives both | [`Honeycomb.honeycomb_formula`](StanleyConj/HoneycombProduct.lean#L162) |
| Statement (S), below | [`statementS_holds`](StanleyConj/SmoothHornFinal.lean#L29) |

**Statement (S).** If $c_{T}=1$, then $𝔏$ is smooth at $I_{T}$.

**(S) implies Conjecture 8.5.** At a smooth point the tangent cone is a linear subspace of
$V_{T}$. It is Lagrangian for the symplectic form $\omega_\mu+\omega_\nu-\omega_\lambda$.
The two weights of a box have the same sum for every box, and the form pairs only
coordinates whose weights have this sum. A torus-stable Lagrangian subspace is cut out by
equations whose weights are one of the two weights of each box, so its K-polynomial is, up
to a signed monomial, the value $[D]$ of a Stanley diagram. By Claim K the same holds for
$G_{T}$. The symmetry of $G_{T}$ under inverting $q$ and $t$, and its value $c_{T}=1$ at
$q=t=0$, show that the signed monomial is 1 and that $D$ has weight zero. The Jack limit
gives Conjecture 8.5
([the steps in full](notes/stanley_8_5/smoothness_and_8_5.md#from-the-tangent-cone-to-the-hook-product)).

#### How (S) is proved

GPT Astra 6.2 and Claude Opus 5.5 found the proof of (S). The dimension of $𝔏$ is $2N$, which is
also the largest dimension of a subspace of $V_{T}$ on which the symplectic form vanishes. So it
suffices to show that the form vanishes on the Zariski tangent space of $𝔏$ at $I_{T}$. The proof
is by induction on $N$.

1. **A tight Horn inequality.** The Horn inequalities bound the total length of a set of rows of
   $\lambda$ by the total lengths of sets of rows of $\mu$ and $\nu$, and by Fulton's theorem
   $c_{T}>0$ exactly when they all hold. If both inputs are nonempty and $c_{T}=1$, the proof
   finds an inequality that is an equality and deduces from it that translating the two input
   subschemes relative to each other in one coordinate direction is not tangent to $𝔏$.
2. **Splitting the support.** If two tangent vectors at $I_{T}$ had nonzero pairing, a polynomial
   vector field would move them to a point of $𝔏$ whose support splits into two groups. Near
   that point $𝔏$ is a product of two smaller union correspondences.
3. **Induction.** The Schur coefficients of the two smaller triples are positive, and by an
   inequality of Gutschwager each is at most $c_{T}=1$. So the form vanishes on their tangent
   spaces, which contradicts the nonzero pairing.

The induction runs over all points of $𝔏$ in a chart that are fixed by scaling the first
coordinate, not only over monomial points. The
[proof note](notes/stanley_8_5/smoothness_and_8_5.md) gives the details and a
[guide to the Lean proof](notes/stanley_8_5/smoothness_and_8_5.md#reading-the-lean-proof).

Besides the two theorems of Haiman behind Claim K, the proof uses three published results. Lean
[proves two of them](#hives-and-the-horn-inequalities) and admits the one of Belkale.

| Published result | Use | In Lean |
| --- | --- | --- |
| [Fulton, v3, Theorems 11–12 and (18)](https://arxiv.org/pdf/math/9908012v3#page=14) | The [Horn criterion](StanleyConj/SmoothHornSupport.lean) for $c_{T}>0$ | proved |
| [Belkale, v1, Definition 2.4 and §3.5](https://arxiv.org/pdf/math/0511664v1#page=6) | The [flag sections](StanleyConj/SmoothHornSections.lean) that detect transversality | admitted |
| [Knutson, Tao and Woodward, v2, §6.1](https://arxiv.org/pdf/math/0107011v2#page=26) | [Stretching](StanleyConj/SmoothHornDilation.lean) the three partitions by the same factor preserves $c_{T}=1$ | proved |

### The canonical Stanley diagram

**Proved, up to the three cited results of Conjecture 8.5.** Let $c_{T}=1$. The **honeycomb rule**
defines a Stanley diagram $D_{T}$ of weight zero from the three partitions, and

$$ \langle J_\mu J_\nu,J_\lambda\rangle_\alpha=[D_{T}]_\alpha,\qquad \langle J_\mu J_\nu,J_\lambda\rangle_{q,t}=[D_{T}]_{q,t} $$

([`honeycomb_formula`](StanleyConj/HoneycombProduct.lean#L162)). The diagram drawn in
[the conjectures](#the-conjectures) is $D_{T}$ for $T=((1),(2);(2,1))$.

The rule is named after the honeycombs of Knutson and Tao (*The honeycomb model of
$`GL_n(ℂ)`$ tensor products I*,
[arXiv:math/9807160v4](https://arxiv.org/pdf/math/9807160v4#page=34)). The coefficient $c_{T}$ is
the number of honeycombs with integer coordinates whose boundary is given by $\mu$, $\nu$ and
$\lambda$. When $c_{T}=1$ there is exactly one. Writing it as a sum of smaller honeycombs cuts $T$
into smaller triples, and the rule is a recursion over these cuts.

For each pair $(a,\ell)$, the rule treats all boxes of the three partitions with arm $a$ and
leg $\ell$ together. The recursion computes a space of linear relations among vectors
attached to the rows of the three partitions. Read the boxes of $\mu$, then $\nu$, then
$\lambda$, from the bottom row up. A box contributes a lower hook to the product if the
vector of its row is independent, modulo the relations, of the vectors of the boxes already
read, and an upper hook otherwise. On $\mu$ and $\nu$ this is the hook choice of $D_{T}$,
and on $\lambda$ the hook choice is the opposite one. The result does not depend on the cuts
([`Honeycomb.Cuts.common_iff`](StanleyConj/HoneycombCuts.lean#L158)). The
[note on the canonical diagram](notes/stanley_8_5/canonical_diagram/canonical_diagram.md)
states the recursion, and
[five worked examples](notes/stanley_8_5/canonical_diagram/examples.md) apply it by hand.

**All diagrams.** Lean also proves which weight-zero diagrams give both the Jack pairing and the
Macdonald coefficient. They are the diagrams whose product has, for every $(a,\ell)$, the same
number of lower hooks as that of $D_{T}$
([`canonical_arm_leg_counts`](StanleyConj/SmoothArmLeg.lean#L268)). A
[count formula](notes/stanley_8_5/canonical_diagram/arm_leg_counts.md) gives these numbers from the
three partitions.

**Safonkin's formula.** Nikita Safonkin (*Remarks on Stanley's conjecture for Macdonald
polynomials*, [arXiv:2612.37640v1, Theorem 4, p. 4](https://arxiv.org/pdf/2612.37640v1#page=4),
22 December 2026) announces a product formula for the Macdonald coefficient of every triple with
$c_{T}=1$. The paper cites this repository and says that its results were obtained independently.
Its hook choice is symmetric in $\mu$ and $\nu$. Version 1 does not include the proof. The
[note on the canonical diagram](notes/stanley_8_5/canonical_diagram/canonical_diagram.md#safonkins-product-formula)
states the formula in terms of Stanley diagrams.

**Computing it.** [`stanley_honeycomb_pair.py`](scripts/stanley_honeycomb_pair.py) computes the
diagram by the honeycomb rule, and [`stanley_tableau_hooks.py`](scripts/stanley_tableau_hooks.py)
computes the hook counts from the unique Littlewood–Richardson tableau of $T$. An
[offline explorer](notes/stanley_8_5/canonical_diagram/explorer.html) draws examples.

### Jack Stanley sums

The [general structure conjecture](#the-conjectures) says that every Jack pairing is the
value of a Stanley sum of weight zero. **Proved, up to cited results:** for every triple with
$|\lambda|=|\mu|+|\nu|$ there are integers $c_{D}$ with

$$ g_{\mu\nu;\lambda}=\sum_D c_{D}[D]_\alpha,\qquad \sum_D c_{D}=c_{T}, $$

and $c_{D}\ge 0$ if the weight of $D$ is even, $c_{D}\le 0$ if it is odd
([`jack_stanley_sum_with_sign_rule_exists_holds`](StanleyConj/StanleySumDegeneration.lean)). This is
the conjecture without its condition on the weights. For triples that contain boxes with arm and
leg $(1,0)$, $(0,1)$ and $(0,0)$, Lean also proves that the sum can be chosen with weight zero. Both
results use the Jack formula of [the geometry section](#the-geometry-the-union-correspondence) and
its two admitted results.

**The proof** degenerates the tangent cone of the union correspondence at $I_{T}$ to a union of
coordinate subspaces, one pair of symplectic coordinates at a time. Each subspace corresponds to a
Stanley diagram, and the integers count the subspaces with multiplicity. This step uses no admitted
result ([`stanleyDegeneration_holds`](StanleyConj/StanleySumDegeneration.lean)). The
[note](notes/stanley_sums/degeneration.md) gives the proof.

**Proved.** At $\alpha=1$ the integral Jack pairing equals $c_{T}$ times the product of the hook
lengths of all boxes of $\mu$, $\nu$ and $\lambda$
([`UnionCorr.StanleySum.jackAtOne_holds`](StanleyConj/StanleySumJackAtOne.lean)).

## The flow polytope of a triple

**Proved.** The Macdonald coefficient of a triple is a product of binomials in $q$ and $t$
times a signed sum over the lattice points of a polytope. The polytope depends on only three
numbers read off the triple. When both inputs are nonempty and $c_{T}>0$, the same sum is,
up to a monomial, the K-polynomial of the tangent cone $`\mathrm{TC}_{T}`$. This comparison
uses Claim K. So the polytope connects Macdonald's difference operators, which give the
formula, with the geometry of the union correspondence.

**The three numbers.** Let $T=(\mu,\nu;\lambda)$ with $\mu$ nonempty, $\nu\subseteq\lambda$ and
$|\lambda|=|\mu|+|\nu|$. A column of $\lambda$ is **growing** if it is longer in $\lambda$ than in
$\nu$. Let $n$ be the number of growing columns, $`R:=|\mu|-\mu'_1`$ the number of boxes of $\mu$
outside its first column, and $`s:=\mu'_2`$ the height of the second column of $\mu$. For
$T_\star=((2,1),(2,1);(3,2,1))$ they are $n=3$ and $R=s=1$.

**The polytope.** Take a network with $n$ sources and $n$ sinks, both indexed by the growing
columns, and $R$ intermediate vertices in a fixed order. It has the following edges.

* One edge goes from each source to each intermediate vertex, and one from each intermediate
  vertex to each sink.
* Two edges, of types A and B, go from each intermediate vertex to each later one.
* There are $s$ **direct edges** of capacity one from each source to each sink.
* A **return edge** of capacity $s$ goes from each sink to each source.

A circulation is feasible if it is nonnegative, balanced at every vertex and within these
capacities. The **flow polytope** $`𝒫_{n,R,s}`$ is the set of vectors obtained from the
feasible circulations by dropping the values on the return edges. Its vertices are integral,
and each of its lattice points extends to an integral feasible circulation.

**The formula.** For a lattice point $F$, let $r_i(F)$ be the total flow into sink $i$ and $c_j(F)$
the total flow out of source $j$. Lean proves

```math
G_T=E_s\sum_{F}W_\mu(F)\,Z^{r(F)}X^{c(F)},
```

where $F$ runs over the lattice points of $`𝒫_{n,R,s}`$. The weight $`W_\mu(F)`$ is a
rational function of $q$ and $t$ that depends on $\mu$ and $F$ only. The growing column with
zero-based index $a$, of height $L$ in $\lambda$ and $V$ in $\nu$, has $X=q^{-a}t^{L}$ and
$`Z=q^{a+1}t^{-V-1}`$. The endpoint factor $`E_s`$ is a product of binomials determined by
$\nu$, $\lambda$ and $s$. The formula holds for every value of $c_{T}$, including zero. For
$T_\star$ the polytope has 26,732 lattice points. The proof expands $J_\mu$ in products of
Macdonald's functions $e_r$ and $g_r$, writes each term as a word in difference operators,
and evaluates each word as a sum over flows. It uses no geometry.

**The geometry.** For nonempty inputs with $c_{T}>0$, the
[ambient theorem](notes/inprogress/macdonald_flow_polytope/ambient_theorem.md) embeds
$`\mathrm{TC}_{T}`$ in a representation $`𝒱_s`$ of dimension $`2N+|\mu|+n^2s`$. The
K-polynomial of the cone in $`𝒱_s`$ is a monomial times the lattice sum above. Lean proves
this using Claim K, so up to the two theorems of Haiman.
[Three ways to compute a Macdonald coefficient](notes/inprogress/macdonald_flow_polytope/three_computations.md)
follows $T_\star$ through the operators, the polytope and the cone over Gr(3,6). The **flow
resolution conjecture** says that the coordinate ring of $`\mathrm{TC}_{T}`$ has a free
resolution over the polynomial ring of $`𝒱_s`$ whose generators are assigned to sets of
lattice points. It is open. Lean derives it from two explicit hypotheses.

**Facets and codegree.** Lean determines the facets of $`𝒫_{n,R,s}`$, its dimension and its
codegree, the least $k$ for which the dilate $`k\,𝒫_{n,R,s}`$ has a lattice point in its
relative interior ([Facets and codegree](notes/flow_polytope/facets_and_codegree.md)). For
$n\ge 2$ and $R,s\ge 1$ the number of facets is

```math
2nR+R(R-1)+2n^2s+(2^n-2)^2+2n.
```

**History.** The polytope generalizes a kernel in Mickler's manuscript *Macdonald
Littlewood–Richardson coefficients via congruences* for the L family. A literature search
found no earlier source for one polytope of this kind shared by all triples with the same
three numbers. The search was not exhaustive, and we claim no priority
([comparison with earlier work](notes/inprogress/macdonald_flow_polytope/three_computations.md#2-where-the-polytope-comes-from)).

The [Lean note](notes/inprogress/macdonald_flow_polytope/lean_formalization.md) gives the steps of
the proofs. The results marked Claim K use the two theorems of Haiman. The others have no
admissions.

| Result | Lean declaration |
| --- | --- |
| The polytope is compact with integral vertices | [`MacdonaldFlow.triplePolytope_integral`](StanleyConj/MacdonaldFlowPolytope.lean) |
| Description by cut inequalities | [`MacdonaldFlow.mem_polytope_iff_cuts`](StanleyConj/MacdonaldFlowCuts.lean) |
| The facets and their number | [`MacdonaldFlow.isFacet_polytope_iff`](StanleyConj/MacdonaldFlowRelativeInterior.lean), [`MacdonaldFlow.ncard_facets`](StanleyConj/MacdonaldFlowRelativeInterior.lean) |
| Dimension and codegree | [`MacdonaldFlow.polytopeDim_polytope`](StanleyConj/MacdonaldFlowRelativeInterior.lean), [`MacdonaldFlow.isLeast_codegree_intrinsicInterior`](StanleyConj/MacdonaldFlowRelativeInterior.lean) |
| The formula above | [`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`](StanleyConj/MacdonaldFlowLatticeFormula.lean) |
| A formula for every triple, including the remaining cases | [`MacdonaldFlow.macPair_eq_flowPairing`](StanleyConj/MacdonaldFlowLatticeFormula.lean) |
| Factorization of the sum where $`t^{-p}Z_iX_j`$ is 1 or $q/t$ | [`MacdonaldFlow.Wall.latticeSum_factorization`](StanleyConj/MacdonaldFlowLatticeWalls.lean) |
| Ambient theorem (Claim K) | [`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](StanleyConj/MacdonaldFlowAmbient.lean) |
| Flow resolution conjecture from two hypotheses | [`MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`](StanleyConj/MacdonaldFlowDiagramCriterion.lean) |

### The hook flow polytope

Let the first input be $\mu=(2,1^k)$, so $R=s=1$ and the network has one intermediate vertex. The
flows through this vertex are the lattice points of a cone in $ℝ^{2n}$ with one generator
$\mathbf e_i+\mathbf e_{n+j}$ for each pair $(i,j)$ of growing columns. We call the pair a box. The
cone is the cone over the root polytope of the complete bipartite graph $K_{n,n}$, a product of two
simplices. Root polytopes of bipartite graphs are studied by Postnikov (*Permutohedra, associahedra,
and beyond*, IMRN 2009, §12) and by Kálmán and Postnikov (*Root polytopes, Tutte polynomials, and a
duality theorem for bipartite graphs*, [arXiv:1602.04449v1](https://arxiv.org/abs/1602.04449v1)).

**The Macdonald case.** Each box $e$ has a monomial $M_e$, a product of a factor for its row and a
factor for its column, such that $1-M_e$ and $1-BM_e$ with $B=t/q$ are its upper and lower hooks.
Mickler's manuscript assigns to $e$ the **Mészáros variable** $x_e=\eta M_e/(1-M_e)$ with
$\eta=1-B$. These variables satisfy the relation of the subdivision algebra of Mészáros (*Root
polytopes, triangulations, and the subdivision algebra*, Trans. Amer. Math. Soc. 363 (2011)). The
manuscript's **triangulation expansion** writes the sum of its kernel over the lattice points of
the cone as a sum over the faces of any triangulation, including the empty face,

```math
\Phi_n=\sum_{G}\eta^{c(G)}\prod_{e\in G}x_e ,
```

where $c(G)$ is the number of connected components of the face $G$, viewed as a subgraph of
$K_{n,n}$. The **wall factorization** says that when $M_b=1$ at one box $b$, the sum with
denominators cleared is the product of the lower hooks of the boxes in the row and the column of
$b$ and the upper hooks of the other boxes. Lean proves both. It also proves that the Macdonald
coefficient of a triple with first input $(2,1^k)$ is an endpoint factor times such a face sum, and,
with Claim K, that the face sum gives the K-polynomial of $`\mathrm{TC}_{T}`$.

**The Jack case.** Write $\beta=\alpha-1$, and let $t_e$ and $t_e-\beta$ be the upper and lower Jack
hooks of the box $e$. A degeneration of the Macdonald identities gives the polynomial

```math
J_D=n\prod_e t_e+\sum_{G}(-\beta)^{|G|}\prod_{e\notin G}t_e ,
```

where $G$ runs over the nonempty connected faces of the triangulation $D$. Lean proves that
$J_D$ is the same for every triangulation, that it factors into hooks when $t_b=0$, and that
its terms for spanning trees give the volume theorem of the manuscript. The Jack limits of
the endpoint factor and of the weights of the faces are not yet proved, so Lean does not yet
write the Jack pairing as a Jack face sum.

The [comparison note](notes/inprogress/macdonald_flow_polytope/hook_triangulation.md) gives the
proofs.

| Result | Lean declaration |
| --- | --- |
| Root polytope of $K_{n,n}$ as a product of simplices | [`MacdonaldFlow.Hook.mickler2026_rootPolytope_eq_product`](StanleyConj/Hook21FlowPolytope.lean) |
| Triangulation expansion | [`MacdonaldFlow.Hook.Triangulation.mickler2026_triangulation_expansion`](StanleyConj/Hook21FlowMeszaros.lean) |
| Wall factorization | [`MacdonaldFlow.Hook.mickler2026_lattice_wall_factorization`](StanleyConj/Hook21FlowPivot.lean) |
| Macdonald coefficient as a face sum | [`MacdonaldFlow.Hook.macPair_eq_faces`](StanleyConj/Hook21FlowPairing.lean) |
| Face sum and K-polynomial (Claim K) | [`MacdonaldFlow.Hook.exists_presentation_faces`](StanleyConj/Hook21FlowCone.lean) |
| Jack face sum, the same for every triangulation | [`MacdonaldFlow.Hook.Triangulation.jackFaceSum_eq`](StanleyConj/Hook21FlowJack.lean) |
| Jack wall factorization | [`MacdonaldFlow.Hook.Triangulation.jack_wall_factorization`](StanleyConj/Hook21FlowJack.lean) |
| Volume theorem | [`MacdonaldFlow.Hook.Triangulation.mickler2026_volume_expansion`](StanleyConj/Hook21FlowVolume.lean) |

## Other results proved along the way

### Mickler's 26-term Petersen sum

**Proved.** The triple $T_\star=((2,1),(2,1);(3,2,1))$ has $c_{T}=2$, and its Jack pairing is a
Stanley sum with 26 terms (*Hidden Structure*,
[Observation 1.9, (15)](https://arxiv.org/pdf/2605.10608v1#page=4); *Revisited*,
[(48)](https://arxiv.org/pdf/2401.01582v3#page=20)).

```math
g_{21,21;321}=7[D_{\varnothing}]_\alpha - 2\sum_{b\in B}[D_{\{b\}}]_\alpha + \sum_{\{b,c\}\in E(\Theta)}[D_{\{b,c\}}]_\alpha .
```

![The Petersen graph, and the reference diagram of the triple with its twelve boxes named.](docs/petersen.svg)

At the right is the reference diagram $D_\varnothing$, with each box named. At the left is
the Petersen graph $\Theta$, whose ten vertices form the set $B$. Each vertex is a flip of
$D_\varnothing$. Nine of them exchange U and L at the box with the same name. The tenth,
$\tilde b_3$, exchanges U and L at the three boxes $b_3$, $c_1$ and $c_6$. For
$F\subseteq B$, the diagram $D_{F}$ is obtained from $D_\varnothing$ by the flips in $F$.
The sum has one term for $D_\varnothing$, one for each of the ten vertices and one for each
of the fifteen edges. Its value is

$$ g_{21,21;321} = 6\alpha^4(2+\alpha)(1+2\alpha)(2+11\alpha+2\alpha^2). $$

Lean proves the identity
([`MacStanleySums.C2.jackPair_eq_petersenJackValue`](StanleyConj/S6DirectStanleySum.lean)) and a
Macdonald form with the same 26 diagrams and Laurent polynomial coefficients
(`MacStanleySums.C2.phiPetersen_represents`). The
[note on the Petersen triple](notes/stanley_sums/petersen_triple.md) describes the two
seven-parameter families of windows. Mickler's conjecture that the 26-term sum gives the
coefficients of all of these windows ([*Hidden Structure*, Conjecture
1.7](https://arxiv.org/pdf/2605.10608v1#page=4)) remains open in Lean.

### Pivot congruences

**Proved.** Let $`J^\#_\rho`$ be the shifted integral Macdonald function: the inhomogeneous function
of degree $|\rho|$ whose part of top degree is $J_\rho$, with the $i$-th variable scaled by
$t^{1-i}$, and which vanishes at the points $q^\kappa$ of all other partitions $\kappa$ with
$|\kappa|\le|\rho|$. Let $`G^\#_{\mu\nu;\lambda}`$ be the coefficient of $`J^\#_\lambda`$ in
$`J^\#_\mu J^\#_\nu`$ times the squared norm of $J_\lambda$. When $|\mu|+|\nu|=|\lambda|$ it is the
Macdonald coefficient. It is always a Laurent polynomial in $q$ and $t$ with rational coefficients
([`mickler_2606_17822v3_thm_2_mac_lr_laurent`](StanleyConj/MacCongruenceMain.lean#L102)).

A pivot moves one box of a partition $\sigma$ from row $a$ to a row $b$ with $a < b$ and
gives a partition $\tilde\sigma$. Its pivot hook is
$h_\sigma=1-q^{\sigma_a-\sigma_b-1}t^{b-a}$. Theorem 2 of *Congruences*
([arXiv:2606.17822v3](https://arxiv.org/abs/2606.17822v3)) says that for a pivot of
$\lambda$,

```math
t^{-n(\lambda)}\,G^\#_{\mu\nu;\lambda}\equiv t^{-n(\tilde\lambda)}\,G^\#_{\mu\nu;\tilde\lambda}\pmod{h_\lambda},
```

and that the same holds for a pivot of $\mu$ or of $\nu$. For example, moving the last box of the
bottom row of $(3,2,1)$ to a new fourth row gives

$$ t^{-4}G_{321}\equiv t^{-7}G_{2211}\pmod{1-q^2t^3}, $$

where both inputs are $(2,1)$. The Schur coefficient is two for the first output and one for the
second ([details](notes/stanley_sums/petersen_triple.md#a-pivot-at-the-petersen-triple)).

| Result | Lean declaration, in the namespace `MacCongruence` |
| --- | --- |
| Theorem 2, pivots of $\lambda$, $\mu$ and $\nu$ | [`mickler_2606_17822v3_thm_2_pivot_congruence_lambda`](StanleyConj/MacCongruenceMain.lean#L177), [`…_mu`](StanleyConj/MacCongruenceMain.lean#L202), [`…_nu`](StanleyConj/MacCongruenceMain.lean#L189) |
| The congruences for ordinary Macdonald coefficients | [`macPair_pivot`](StanleyConj/UnionMacWalls.lean#L108) |
| Theorem 3: a combination of the $J_\rho$ has Laurent polynomial coefficients exactly when the same combination of the $`J^\#_\rho`$ does | [`mickler_2606_17822v3_thm_3_laurent_shift_iff`](StanleyConj/MacShiftLaurentMain.lean#L204) |
| Propositions 5–7 and Lemma 8 | [`MacCongruenceMain.lean`](StanleyConj/MacCongruenceMain.lean), [`MacSkewDualityMain.lean`](StanleyConj/MacSkewDualityMain.lean) |

### Rectangles

**Proved.** Let $\lambda=(r^s)$ be a rectangle. The Jack pairing is nonzero exactly when
$\nu$ fits inside $\lambda$ and $\mu$ is the rest of $\lambda$ rotated by 180°. It is then
an explicit product of hooks (Cai and Jing, *Jack vertex operators and realization of Jack
functions*, [arXiv:1108.2007v2, Theorem 4.7](https://arxiv.org/pdf/1108.2007v2#page=13);
[`SymFun.CaiJing.cai_jing_1108_2007v2_thm_4_7_rectangular_pairing`](StanleyConj/CaiJingRectangle.lean#L548)).
Lean also proves the theorems of Alexandersson and Mickler (*New cases of the Strong Stanley
Conjecture*, [arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=4), Theorems 1.6
and 1.7), which give explicit Stanley diagrams for these triples and for triples in which
$\lambda$ is the union of $\mu$ with a rectangle
([statements and an example](notes/stanley_8_5/cases/rectangles.md)).

### Polynomiality for all triples

**Proved.** For every triple, the Jack pairing is a polynomial in $\alpha$ and the Macdonald
coefficient is a polynomial in $q$ and $t$, both with integer coefficients. The normalized Macdonald
coefficient is a polynomial in $\alpha$ and $\gamma$ with rational coefficients, and its constant
term in $\gamma$ is the Jack pairing. Nonnegativity of the coefficients is open for general triples.

| Result | Lean declaration |
| --- | --- |
| Jack pairing in $ℤ[\alpha]$ | [`SymFun.jackPair_integral`](StanleyConj/JackIntegrality.lean#L147) |
| Macdonald coefficient in $ℤ[q,t]$ | [`SymFun.macPair_integral`](StanleyConj/MacPairIntegral.lean#L256) |
| Normalized Macdonald coefficient in $ℚ[\alpha,\gamma]$, with the Jack pairing at $\gamma=0$ | [`SymFun.bddPair_polynomial_with_jack_specialization`](StanleyConj/BddPairPolynomial.lean#L166) |

The [note](notes/polynomiality/polynomiality.md) describes the proofs. It also covers the
integrality theorems of Lapointe and Vinet and of Knop and Sahi, which Lean proves.

### Shifted Jack products

Let $`J^\#_\mu`$ now be the integral shifted Jack function, whose part of top degree is $J_\mu$ and
which vanishes at every other partition of size at most $|\mu|$. Let $`G^\#`$ be the coefficient of
$`J^\#_\lambda`$ in $`J^\#_\mu J^\#_\nu`$ times the norm $j_\lambda$.

**Proved, up to one cited result.** If both inputs are nonempty and $d=|\mu|+|\nu|-|\lambda|$, then

```math
\alpha^{d-2}\,G^\#\in ℤ[\alpha].
```

This strengthens Proposition 2 of Alexandersson and Féray
([arXiv:1912.05203v1, p. 4](https://arxiv.org/pdf/1912.05203v1#page=4)) from rational to integer
coefficients (`ShiftedJack.alexandersson_feray_1912_05203v1_prop_2_integer_strengthening`). Their
conjecture that the coefficients are nonnegative is open. The
[proof](StanleyConj/ShiftedJackCharacters.lean) uses Ben Dali's theorem on Jack characters
([arXiv:2402.14668v2, Corollary 3.6](https://arxiv.org/pdf/2402.14668v2#page=14)). A
[second proof](StanleyConj/ShiftedJackInterpolation.lean) shows, with no admitted result, that
$`G^\#`$ is an integer Laurent polynomial in $\alpha$. It uses
[Lassalle's shift theorem](StanleyConj/ShiftedJackLassalleProof.lean) and a
[theorem of Naqvi, Sahi and Sergel](notes/shifted_jack/bar_monomials_and_molev.md#1-the-bar-monomial-theorem),
and Lean proves both. The [exponent bound](StanleyConj/ShiftedJackBound.lean) then follows from
Alexandersson and Féray's rational polynomiality.

**The shifted strong Stanley conjecture: proved, up to three cited results.** Conjecture 4.1 of
Alexandersson and Mickler ([arXiv:2309.13870v3, p. 23](https://arxiv.org/pdf/2309.13870v3#page=23))
concerns the triples for which the coefficient of the monic shifted functions at $\alpha=1$ is one.
It says that $`G^\#`$ is then a product of hooks, one for each box, with $|\lambda|$ upper hooks and
$|\mu|+|\nu|$ lower hooks ([Lean theorem](StanleyConj/ShiftedStrongStanley.lean)). The proof shows
that $d$ is 0 or 1, using a rule of Molev for these coefficients that
[Lean also proves](notes/shifted_jack/bar_monomials_and_molev.md#2-molevs-rule). If $d=0$, this is
Conjecture 8.5. If $d=1$, the three partitions have a unique common removable box, and deleting it
gives a triple with $c_{T}=1$. The [proof note](notes/shifted_jack/shifted_strong_stanley.md) gives
the details.

### Jack and Macdonald polynomials

**Proved.** The library constructs both families of polynomials from their orthogonality and
triangularity. References are to I. G. Macdonald,
[*Symmetric Functions and Hall Polynomials*](https://academic.oup.com/book/52932), 2nd ed.,
Chapter VI.

| Result | Lean declaration |
| --- | --- |
| Jack existence and uniqueness over $ℚ(\alpha)$, §10 | [`SymFun.macdonald1995_vi_sec_10_jack_exists_unique`](StanleyConj/JackLimitMain.lean#L78) |
| Macdonald existence and uniqueness over $ℚ(q,t)$, (4.7) | [`SymFun.macdonald1995_vi_eq_4_7_exists_unique`](StanleyConj/MacdonaldExists.lean#L36) |
| Norm of the integral Jack polynomial | [`SymFun.jackForm_jackJ_self`](StanleyConj/JackLimitMain.lean#L42) |
| Macdonald norm formula, (6.19) | [`MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds`](StanleyConj/MacNormFormula.lean#L377) |
| Macdonald vertical Pieri rule, (6.24)(iv) | [`macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds`](StanleyConj/MacVPieri.lean#L409) |
| Macdonald horizontal Pieri rule, (6.24)(i) | [`macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds`](StanleyConj/MacPieriHolds.lean#L46) |

Lean also proves Macdonald's eigenvalue equation (4.15), the vertical Pieri rule for Jack
polynomials (Knop and Sahi, Theorem 6.3), and Stanley's one-row Pieri rule (Theorem 6.1) and
duality (Corollary 3.5).

### Matveev–Wei, and the weight of a Stanley diagram

* **Matveev and Wei** ([arXiv:2301.06500v1](https://arxiv.org/abs/2301.06500v1)) treat
  triples for which exactly one semistandard tableau has shape $\nu$ and content
  $\lambda-\mu$. Their Theorem 1.4 gives the coefficient of $P_\lambda$ in $P_\mu P_\nu$ for
  Macdonald polynomials, and Lean proves it (`matveev_wei_2301_06500v1_thm_1_4_as_printed`).
  When the differences between successive rows of $\mu$ are large enough, Lean also proves a
  rule of ours that reads from the tableau a weight-zero Stanley diagram with value $G_{T}$
  (`mw_rule_holds`). Both Lean statements assume the column condition of Matveev and Wei's
  Proposition 1.3, which is equivalent to theirs.
* **The weight.** If the Macdonald coefficient is the value of a Stanley diagram $D$, then $D$ has
  weight zero ([`weight_eq_zero_of_macPair_eq_value`](StanleyConj/WeightZero.lean#L283)). This fails
  for Jack: an exact [Sage computation](checks/jack_weight_counterexample.sage) finds a diagram of
  weight $-1$ whose value is the Jack pairing $8\alpha^4(\alpha+1)(\alpha+2)$ of $((2),(2);(2,2))$.
  This triple also has diagrams of weight zero with that value, as Conjecture 8.5 requires.

### Schur positivity of Macdonald cumulants

**Proved, up to cited results.** For partitions $\lambda^1,\ldots,\lambda^r$ and a set $B$ of indices, let $\lambda^B$ be
the rowwise sum of the $\lambda^i$ with $i\in B$. Write $\widetilde H_\lambda$ for the modified
Macdonald functions. Dołęga
([arXiv:1707.02656v2](https://arxiv.org/pdf/1707.02656v2#page=4), Conjecture 1.2, p. 4) conjectured that
the Schur coefficients of

```math
\frac{1}{(q-1)^{r-1}}\sum_{\pi}(-1)^{|\pi|-1}(|\pi|-1)!\prod_{B\in\pi}\widetilde H_{\lambda^B}
```

lie in $ℕ[q,t]$, where $\pi$ runs over the set partitions of the indices. For two partitions the sum is
$\widetilde H_{\mu+\nu}-\widetilde H_\mu\widetilde H_\nu$, and two single boxes give $s_{11}$.

A [preprint contributed by Axel Hu](https://hexagonmath.org/2612.09825v1) gives a proof by way of LLT
polynomials. Our [note](notes/macdonald_cumulants/schur_positivity.md) proves it geometrically. Move the
diagram of each $\lambda^i$ horizontally by a parameter $u_i$, with $u_1=0$. For each set partition the
isospectral Hilbert schemes of the blocks give an algebra over $ℂ[u_2,\ldots,u_r]$. These algebras form
the complex of Hu's preprint, which is exact below its last degree. Its last cohomology is a
bigraded representation of the symmetric group, and the sum above is its character.

Lean proves the conjecture for every $r$, following the note
([`Dolega.dolega_1707_02656v2_conj_1_2_macdonald_positivity_holds`](StanleyConj/DolegaEndpointsFinal.lean)).
The proof uses Haiman's theorems on the flatness of the isospectral Hilbert schemes and on their fibres
at monomial ideals. The theorem does not imply Ben Dali and D'Adderio's conjecture, which concerns the
basis of Macdonald polynomials.

### Classical Littlewood–Richardson coefficients

**Proved.** The library writes symmetric functions as polynomials in the power sums, and
takes Schur functions and [Littlewood–Richardson coefficients](StanleyConj/Schur.lean) from
[Axiom Math's EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L5228).
Over a field of characteristic zero,
[`SymFun.seriesEquiv`](StanleyConj/SymFunComparison.lean) identifies the two rings of
symmetric functions and their Hall scalar products. Lean then proves
[the count of Littlewood–Richardson tableaux](StanleyConj/SchurLittlewoodRichardson.lean#L39),
[the symmetry under transposing all three partitions](StanleyConj/SchurLittlewoodRichardson.lean#L55)
and the [inequality of Gutschwager](StanleyConj/SmoothHornInduction.lean) used in the proof
of (S).

### Horizontal flags and the union cone

**Proved in Lean.** A second [proof of the Littlewood–Richardson rule](notes/skew_flag_lr/reflection.md#7-lean-proof-on-coordinate-flags)
counts coordinate flags of the skew module. For all partitions $\mu,\nu,\lambda$,
[`UnionCorr.Horizontal.Ballot.lrCoeff_eq_card_tableaux`](StanleyConj/UnionBallot.lean)
states that $c^\lambda_{\mu\nu}$ is the number of Littlewood–Richardson tableaux of shape
$\lambda/\mu$ and content $\nu$. It uses no admitted result and does not use the earlier tableau count.
The cancellation is a [known sign-reversing involution](notes/skew_flag_lr/reflection.md), described
here by orthogonal complements of invariant subspaces.

For $|\lambda|=|\mu|+|\nu|$,
[`UnionCorr.Horizontal.restriction_eq_card`](StanleyConj/UnionHorizontalVerification.lean)
combines this count with Jack specialization. Writing $H_\rho$ for the product of the hook lengths of
$\rho$, it states

```math
[\mathrm{TC}_T]_{V_T}(1,-1)=(-1)^{|\lambda|}H_\mu H_\nu H_\lambda\,c^\lambda_{\mu\nu}.
```

It uses the two admitted theorems of Haiman.

The ballot locus consists of the flags of submodules of the skew module whose pivots satisfy the
ballot condition. Lean describes it by polynomial charts, one for each ballot filling, and proves that
each chart has Euler integral one
([`UnionCorr.Horizontal.Ballot.chiC_eq_card_fixed`](StanleyConj/UnionBallotEuler.lean)). The integral
is therefore the number of torus-fixed flags. Lean also proves, from two admitted results of Joyce, that
the integral is the compactly supported Euler characteristic of the charts
([`UnionCorr.Horizontal.Ballot.chiC_eq_compactSupportChi`](StanleyConj/UnionBallotComparison.lean)). The
[note](notes/skew_flag_lr/reflection.md#8-euler-integration-on-the-full-complex-ballot-locus) proves on
paper that the charts cover the locus.

**Written proofs.** The formula for the cone has two direct proofs, from the
[coordinate axes of the ordered cover](notes/skew_flag_lr/union_axis.md) and from
[horizontal correspondences](notes/skew_flag_lr/flag_pushforward.md). In Lean the second is a deduction
from [explicit hypotheses on refined products](notes/skew_flag_lr/flag_pushforward.md#8-lean-proof-status).

### Hives and the Horn inequalities

**Proved.** Knutson and Tao's hives are functions on a triangular grid of size $n$ that satisfy one
linear inequality on each unit rhombus. For partitions of length at most $n$, the coefficient
$c^\lambda_{\mu\nu}$ is the number of integer hives whose boundary is given by $\mu$, $\nu$ and $\lambda$
([`Hive.lrCoeff_eq_card_intHive`](StanleyConj/HiveLR.lean)). From this count, and from the puzzles of
Knutson, Tao and Woodward, Lean proves four published theorems.

* **The Horn criterion** ([Fulton, v3](https://arxiv.org/pdf/math/9908012v3#page=14), Theorems 11 and
  12). If $|\lambda|=|\mu|+|\nu|$, then $c^\lambda_{\mu\nu}>0$ if and only if the Horn inequalities hold
  ([`fulton2000_thm_11_12_horn`](StanleyConj/SmoothHornSupport.lean)).
* **Saturation** (Knutson and Tao). If the coefficient of $p\mu$, $p\nu$, $p\lambda$ is positive for some
  $p\ge 1$, then $c^\lambda_{\mu\nu}>0$
  ([`Hive.lrCoeff_pos_of_stretch_pos`](StanleyConj/HiveSaturation.lean)).
* **Fulton's conjecture** ([Knutson, Tao and Woodward, v2](https://arxiv.org/pdf/math/0107011v2#page=26),
  §6.1). If $c^\lambda_{\mu\nu}=1$, then the coefficient of $p\mu$, $p\nu$, $p\lambda$ is 1 for every
  $p\ge 1$ ([`knutson_tao_woodward2004_sec_6_1_stretch`](StanleyConj/SmoothHornDilation.lean)).
* **Factorization** ([King, Tollu and Toumazet](https://doi.org/10.1016/j.jcta.2008.06.005), Theorem
  1.4). If $c^\lambda_{\mu\nu}>0$ and an essential Horn inequality is an equality, then
  $c^\lambda_{\mu\nu}$ is the product of the coefficients of the two smaller triples
  ([`king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn`](StanleyConj/GenKTT.lean)).

The proof of [Conjecture 8.5](#stanleys-conjecture-85) uses the Horn criterion and Fulton's conjecture.
[Geometric KTT](#geometric-ktt) uses these and the factorization. The
[note on hives and puzzles](notes/hive_library/hives_and_puzzles.md) gives the definitions and the
proofs.

## Geometric symmetries

The symmetries of the window polynomial described in
[How the geometry was found](#how-the-geometry-was-found) are symmetries of tangent cones. Consider
the linear maps of the ambient space that preserve the ideal of a cone and permute the coordinate
lines. The permutations that they induce, when they also preserve the pairs of coordinates of the
boxes, form the **Weyl symmetry group** of the cone. Lean proves that these permutations preserve
the multidegree and the K-polynomial, once the action on the torus weights is taken into account
([`GenGeometricWeyl.lean`](StanleyConj/GenGeometricWeyl.lean),
[`GenGeometricWeylK.lean`](StanleyConj/GenGeometricWeylK.lean)).

| Cone | Weyl symmetry group | Lean |
| --- | --- | --- |
| The cone over Gr(3,6), for $\nu=(2,1^k)$ and $\lambda/\mu$ a vertical strip in three columns ($c_{T}=2$) | $S_6\times ℤ_2$ | [`frameSymmC2`](StanleyConj/S6StanleySums.lean), [`S6WeylInvariance.lean`](StanleyConj/S6WeylInvariance.lean) |
| The tangent cone of $Y_n$ at zero, for $\nu=(2,1^k)$ and $\lambda/\mu$ a vertical strip in $n\ge 4$ columns ($c_{T}=n-1$) | $(S_n\times S_n)\rtimes ℤ_2$ | [`ZetaStripWeyl.lean`](StanleyConj/ZetaStripWeyl.lean) |
| A proposed model, by 67 quadratic forms in 32 variables, of the tangent cone at $((3,2,1),(2,2);(4,3,2,1))$ | the Weyl group of type $D_6$, of order 23,040 | [`case2GeometricWeyl_card`](StanleyConj/Case2GeometricWeyl.lean#L50) |

Lean does not prove that the model in the last row is the tangent cone. These symmetries act
on the class of the cone, which is one factor of the Jack pairing, and not on the full
pairing. The [note on Weyl symmetry](notes/geometric_symmetries/weyl_symmetry.md) gives the
definitions and the exact scope of each result. For $n\ge 4$ the full group of linear
symmetries of the cone is computed in
[the note on the matrix cone](notes/geometric_symmetries/hook_matrix_cone.md), which also
arranges the boxes of the staircase triple in an $n\times n$ lattice.

### The equivariant Macdonald coefficient

The tangent cone $`\mathrm{TC}_{T}`$ often has a larger torus of symmetries than the torus
of the plane. The **equivariant Macdonald coefficient** $`G_T(q,t,\zeta)`$, a name of ours,
is the K-polynomial of the cone for the larger torus, multiplied by the signed monomial of
Claim K. Restricting to the torus of the plane recovers $G_{T}$
([`UnionCorr.evalEquivariantMacPair_physical`](StanleyConj/UnionMacEquivariant.lean), using
Claim K).

* **Component characters.** Suppose that $\nu\subseteq\lambda$ and $c_{T}>0$. Give each
  connected component of $\lambda/\nu$ its own scalar. For nonempty inputs, Lean writes the
  resulting equivariant coefficient as a sum over the lattice points of
  [the flow polytope](#the-flow-polytope-of-a-triple) with the same weights $`W_\mu(F)`$, in
  which each scalar multiplies the variables $Z$ of its columns and divides the variables
  $X$
  ([`MacdonaldFlow.Component.exists_component_polytope_sum`](StanleyConj/MacdonaldFlowSliceTransport.lean);
  [note](notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md)).
* **The core formula.** Let $\nu=(2,1^k)$ and let $\lambda/\mu$ be a vertical strip in
  $n\ge 3$ columns. Lean proves that $G_{T}$ is a signed monomial times a product of hooks
  times $G_{T'}(q,t,\zeta)$, where $T'$ is the staircase triple with $c_{T'}=n-1$ and
  $\zeta$ depends on $T$
  ([`UnionCorr.Zeta.coreFormula_exists`](StanleyConj/Hook21CoreGrading.lean);
  [note](notes/geometric_symmetries/equivariant_macdonald.md#6-the-core-formula)). So one
  equivariant coefficient determines $G_{T}$ for all these triples with the same $n$.
* **Hook inputs.** For every hook input the equivariant coefficient has a
  [nonnegative expansion](#nonnegativity-for-every-hook-input) in the differences of all the variables.
* **Products of hooks (open).** We conjecture that the equivariant coefficient of
  the staircase triple is, up to a signed monomial, a sum of products of hooks
  (`Geo.KWindowNonneg n`). Lean proves this for $n=2$ and proves that the case $n$ implies a
  hook expansion of $G_{T}$ for every triple of the L family with $n\ge 3$ strip columns.

These results use the two theorems of Haiman and the theorem of Gangopadhyay, Rasul and Sebastian on
[nested pairs](StanleyConj/WGANested.lean).

### Stanley sums of chambers

Generic weight vectors that degenerate the cone to the same union of coordinate subspaces
form a **chamber**, and each chamber can give a different Stanley sum with the same value.
For $T_\star=((2,1),(2,1);(3,2,1))$, whose cone is the cone over Gr(3,6), an exact
computation finds 912 chambers in six orbits of the Weyl symmetry group. Each has a Stanley
sum with one diagram of largest multiplicity. In one orbit, that multiplicity is 7 and the
sum is [the 26-term sum](#micklers-26-term-petersen-sum), up to signs that the evaluation
introduces.

Lean proves that the Weyl symmetry group permutes the chambers and their sums
([`GenStanleyChambers.lean`](StanleyConj/GenStanleyChambers.lean)). It proves how the sum changes
between neighbouring chambers with 26 and 27 terms
([`S6StanleyChamberWall.lean`](StanleyConj/S6StanleyChamberWall.lean)). It does not prove that the
initial ideals are those computed or that the 912 chambers are all of them. The
[note on the chambers](notes/geometric_symmetries/c2_chambers.md) gives a rule for the sum of each
chamber in terms of the Petersen graph, with figures and checks.

## What remains open or unformalized

These conjectures are stated in Lean as propositions. The library proves the cases in the last
column.

| Conjecture | Lean proposition | Proved cases |
| --- | --- | --- |
| [Stanley, Conjecture 8.3](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35), for all triples | [`stanley1989_conj_8_3_nonnegativity`](StanleyConj/Conjectures.lean#L75) | [every hook input](#nonnegativity-for-every-hook-input); $c_{T}=1$, by [Conjecture 8.5](#stanleys-conjecture-85) |
| [Ben Dali and D'Adderio, §5.2.2, Conjecture 3](https://arxiv.org/html/2404.03904v2#S5.SS2) | [`bendali_daddario_2404_03904v2_conj_3_nonnegativity`](StanleyConj/Conjectures.lean#L126) | [every hook input](#nonnegativity-for-every-hook-input); [polynomiality over `ℚ`](#polynomiality-for-all-triples) |
| [*Revisited*, Conjecture 1.7](https://arxiv.org/abs/2401.01582v3), Jack case | [`mickler_2401_01582v3_conj_1_7_general_structure_jack`](StanleyConj/Conjectures.lean#L136) | [without the weight condition](#jack-stanley-sums), and in full for triples with three small boxes |
| [*Hidden Structure*, Conjecture 1.7, (11)](https://arxiv.org/pdf/2605.10608v1#page=4) | [`MacStanleySums.C2.MicklerPetersenWindowConjecture`](StanleyConj/S6MicklerWindows.lean#L138) | [The Petersen triple](#micklers-26-term-petersen-sum) |

* **The flow resolution conjecture**
  ([`MacdonaldFlow.Cone.FlowResolutionConjecture`](StanleyConj/MacdonaldFlowCone.lean)) is
  described in [the flow polytope of a triple](#the-flow-polytope-of-a-triple).
* **Equivariant nonnegativity of the core**
  ([`Geo.KWindowNonneg`](StanleyConj/GeoStatements.lean)) is open for $n\ge 3$
  ([above](#the-equivariant-macdonald-coefficient)).
* **The factorization conjecture for Jack coefficients** (*Revisited*, Conjecture 4.4) is open.
  [Geometric KTT](#geometric-ktt) gives a product of equivariant coefficients at corrected values.
* **Statement (W)** (`UnionCorr.StanleySmooth.StatementW`) says that at a smooth point $I_{T}$ every
  Stanley diagram in a degeneration of the tangent cone has exactly $|\lambda|$ lower hooks. Only an
  earlier route to Conjecture 8.5 uses it, and the proof above does not.
* **The maximal-filling theorem** (*Revisited*, Theorem 1.11; Stanley, Proposition 8.6)
  gives an explicit Stanley diagram when $c_{T}=1$ and each column of the unique
  Littlewood–Richardson tableau has the entries 1, 2, 3, … in order. Lean proves the hook
  cancellation and the weight of the diagram (`MaxFill.maxFill_cancellation`,
  `weight_maxFillDiagram`), but not yet the whole theorem.

## What is left as `sorry`

A theorem admitted with `sorry` has no Lean proof, and every result that uses it depends on it.
Every admitted theorem here is a published result. Its docstring gives the source, the location and
any change made in the Lean statement.

| Result | Admitted published results |
| --- | --- |
| Conjecture 8.3, Ben Dali–D'Adderio and the integral expansion for every hook input, and the geometric proof of Conjecture 8.3 for $\nu=(2,1^k)$ | Haiman, [arXiv:math/0010246v2](https://arxiv.org/abs/math/0010246v2), Theorems 1 and 2. With our translation: Gangopadhyay, Rasul and Sebastian, [arXiv:2209.09003v2](https://arxiv.org/abs/2209.09003v2), Theorem 3.8 |
| The equivariant expansion for every hook input | the three above and the result of Belkale listed below for Conjecture 8.5 |
| Conjecture 8.3 and Ben Dali–D'Adderio for the L family, $\nu=(2,1^k)$ | none |
| Conjecture 8.5, the diagram $D_{T}$, and the first proof of Ben Dali–D'Adderio for $\nu=(2,1^k)$ | Haiman, [arXiv:math/0010246v2](https://arxiv.org/abs/math/0010246v2), Theorems 1 and 2. Belkale, [arXiv:math/0511664v1](https://arxiv.org/abs/math/0511664v1), §3.5 |
| The shifted Conjecture 4.1 | the three above |
| Laurent integrality of shifted Jack coefficients, by interpolation | none |
| Laurent integrality of shifted Jack coefficients, by characters, and the integer form of Alexandersson and Féray's Proposition 2 | Ben Dali, [arXiv:2402.14668v2](https://arxiv.org/abs/2402.14668v2), Corollary 3.6 |
| Gorensteinness of the union correspondence, and the theorem that it is a linear section of a Grassmannian | Haiman, [arXiv:math/0010246v2](https://arxiv.org/pdf/math/0010246v2#page=19), Proposition 3.7.2, (38)–(39), p. 17, Proposition 3.7.3, pp. 17–18, proof of Proposition 3.7.4, (44)–(45), and Theorem 1, p. 19 |
| [Geometric KTT](#geometric-ktt) and the formula for the coefficient | the results of Haiman and Belkale listed above for Conjecture 8.5. Fulton, [arXiv:math/9908012v3](https://arxiv.org/abs/math/9908012v3), (20)–(23) and Proposition 3. A second statement from Belkale, [arXiv:math/0511664v1](https://arxiv.org/abs/math/0511664v1), §3.5. Bruns and Gubeladze, *Polytopes, Rings, and K-Theory* (2009), Proposition 5.1 and Theorems 5.2–5.3 |
| [Jack Stanley sums](#jack-stanley-sums), and the numerical theorem of King, Tollu and Toumazet as a consequence of the statement of Geometric KTT | Haiman, [arXiv:math/0010246v2](https://arxiv.org/abs/math/0010246v2), Theorems 1 and 2 |
| The [Horn criterion, saturation, stretching at multiplicity one and the factorization of King, Tollu and Toumazet](#hives-and-the-horn-inequalities) | none |
| Comparison of the ballot Euler integral with compactly supported cohomology | Joyce, [arXiv:math/0403305v7](https://arxiv.org/pdf/math/0403305v7#page=6), Proposition 3.6(i),(v) and Theorem 3.8 |
| Dołęga's Conjecture 1.2 on [Macdonald cumulants](#schur-positivity-of-macdonald-cumulants) | Haiman, [arXiv:math/0010246v2](https://arxiv.org/abs/math/0010246v2), Theorems 1 and 2 |

The library has 12 admitted declarations. Eleven are external results. The other is the theorem on
[nested pairs in charts](StanleyConj/WGANested.lean), whose statement in Lean uses an argument from
our notes.

The library declares no axioms. In Lean, `#sorry_deps c` from
[`tools/SorryDeps.lean`](tools/SorryDeps.lean) lists the admitted declarations that `c` depends on.
CI compares the dependencies of the main theorems with
[`scripts/highlights.expected`](scripts/highlights.expected) and publishes the report of
[`scripts/sorry_report.py`](scripts/sorry_report.py).

## Papers

The papers are in order of first arXiv posting.

* Ryan Mickler and Alexander Moll (2022).
  [Spectral Theory of the Nazarov–Sklyanin Lax Operator](https://arxiv.org/abs/2211.01586).
  *SIGMA* (2023).
* Ryan Mickler (2023).
  [Jack Littlewood–Richardson Coefficients and the Nazarov–Sklyanin Lax Operator](https://arxiv.org/abs/2306.11115).
* Per Alexandersson and Ryan Mickler (2023).
  [New cases of the Strong Stanley Conjecture](https://arxiv.org/abs/2309.13870).
* Ryan Mickler (2024).
  [The Stanley Conjecture Revisited](https://arxiv.org/abs/2401.01582v3).
* Ryan Mickler (2026).
  [Hidden Structure of Jack Littlewood–Richardson Coefficients](https://arxiv.org/abs/2605.10608).
* Ryan Mickler (2026).
  [Congruences of shifted Jack Littlewood–Richardson coefficients](https://arxiv.org/abs/2606.17822v3).
* Ryan Mickler (2026).
  [On the Nazarov–Sklyanin Lax operator for Macdonald functions](https://arxiv.org/abs/2610.12326).

The library cites our unpublished notes (June–December 2026) as
`[Mickler, Unpublished notes 2026]`. They are not in this repository. This guide and the notes refer
to five of them by short names.

| Short name | File and version |
| --- | --- |
| the union note, or union correspondence note | `union_correspondence_note.tex`, 7 December 2026 |
| the window germ note | `window_germ_algebraic.tex`, 8 December 2026 |
| the KTT note | `ktt_tangent_cones_note.tex`, 8 December 2026 |
| the positivity notes | `positivity_notes.md`, 10 December 2026 |
| *Macdonald Littlewood–Richardson coefficients via congruences* | `wall_factorization.tex`, 5 September 2026, and `wall_factorization_2.tex`, 7 December 2026 |

Other published sources are cited where they are used.

## Using the library

The [README](README.md#building) explains how to build the library.

### The statements

The conjectures are stated in [`Conjectures.lean`](StanleyConj/Conjectures.lean) and
[`ShiftedStrongStanley.lean`](StanleyConj/ShiftedStrongStanley.lean). Each is a
`def … : Prop` quantified over all families satisfying the Jack or Macdonald
characterization. The library proves that each family exists and is unique, so the
statements concern the usual polynomials.

| Lean name | Statement | Source |
| --- | --- | --- |
| `stanley1989_conj_8_3_nonnegativity` | the integral Jack pairing has nonnegative integer coefficients | Stanley (1989), Conjecture 8.3 |
| `stanley1989_conj_8_5_c1_hook_product` | if $c_{T}=1$, the Jack pairing is a product of one hook per box, with equally many upper and lower hooks | Stanley (1989), Conjecture 8.5 |
| `mickler_2401_01582v3_conj_1_5_c1_diagram_exists` | the same, with a Stanley diagram of weight zero; proved equivalent | *Revisited*, Conjecture 1.5 |
| `stanley_conj_8_5_macdonald_c1_common_diagram_exists` | if $c_{T}=1$, one weight-zero diagram gives both the Jack pairing and the Macdonald coefficient | our unpublished notes |
| `ShiftedJack.alexandersson_mickler_2309_13870v3_conj_4_1_shifted_strong_stanley` | the shifted hook product when the monic shifted Schur coefficient is one | Alexandersson–Mickler, Conjecture 4.1 |
| `bendali_daddario_2404_03904v2_conj_3_nonnegativity` | the normalized Macdonald coefficient lies in $ℕ[\alpha,\gamma]$ | Ben Dali–D'Adderio, Conjecture 3 |
| `mickler_2401_01582v3_conj_1_7_general_structure_jack` | the general structure conjecture, Jack case | *Revisited*, Conjecture 1.7 |

Ben Dali and D'Adderio place the output partition in the middle of their pairing. The
library writes every triple as $(\mu,\nu;\lambda)$.

For the definitions, start with [`SymFun.lean`](StanleyConj/SymFun.lean), where the power
sums generate the ring of symmetric functions. Then read [`Jack.lean`](StanleyConj/Jack.lean),
[`Macdonald.lean`](StanleyConj/Macdonald.lean) and
[`StanleyDiagram.lean`](StanleyConj/StanleyDiagram.lean). The Sage scripts in
[`checks/`](checks) test the conventions against exact computations, independently of Lean.

### Layout

* [`StanleyConj/`](StanleyConj) has the Lean modules, and [`StanleyConj.lean`](StanleyConj.lean)
  imports all of them.
* [`notes/`](notes) has written proofs and guides to the Lean proofs, in one folder per result
  area. [Its index](notes/README.md) lists the notes and the status of each.
* [`checks/`](checks) has Sage and Python scripts for exact calculations.
* [`scripts/`](scripts) has the source audit, the dependency snapshot and the `sorry` report.
* [`tools/`](tools) has the dependency-graph generator, the `#sorry_deps` command and a check
  that the general modules do not import the modules specific to $`\nu=(2,1^k)`$.
* [`blueprint/`](blueprint) is a [leanblueprint](https://github.com/PatrickMassot/leanblueprint)
  source generated from the library.

CI audits the source, builds the library, rechecks it with the Lean kernel and compares the
dependency snapshot. Pull requests to `main` require the **CI passed** check. See the
[contributor guide](AGENTS.md).
